"""Continuous centre-line scans. keV, radians, beam and physical axis in crystal coordinates at zero.
Geometry uses rational vector products and Arb enclosures. Reported energies and angles
are rounded to binary64. A float query whose energy rounding cell straddles a stationary
value raises ArithmeticError ("undetermined within tolerance"). atol (angles) and rtol (energies) are numerical coincidence tolerances.
A DipSet with whole=True denotes the closed scan interval. Otherwise angles are distinct.
Window, direction, angle and energy inputs are finite rationals in the binary64 reporting range.
"""
from dataclasses import dataclass, field
from fractions import Fraction
if __package__:
    from .rationals import rational, _flag
else:
    from rationals import rational, _flag
from functools import cached_property, lru_cache, reduce, total_ordering
from math import gcd, isqrt, lcm, nextafter, ulp
from flint import arb, ctx, fmpq
from itertools import combinations, product
from math import floor, hypot, inf, isfinite, sin

C = 12.39842 / (2 * 3.5668)
ATOL = Fraction(1e-10)
RTOL = Fraction(1e-11)


def allowed(f):
    f = tuple(rational(x, "Miller index") for x in f)
    if len(f) != 3 or any(i.denominator != 1 for i in f):
        raise ValueError("expected three integral Miller indices")
    return _allowed(f)


def _allowed(f):
    return any(f) and (all(x % 2 for x in f) or
                       (all(x % 2 == 0 for x in f) and sum(f) % 4 == 0))


def dot(v, w):
    return _dot(tuple(rational(x, "coordinate") for x in v),
                tuple(rational(x, "coordinate") for x in w))


def _dot(v, w):
    return sum(x*y for x,y in zip(v,w))


def unit(v):
    values = tuple(rational(x,"direction coordinate") for x in v)
    if len(values)!=3 or not any(values):
        raise ValueError("expected a finite nonzero three-vector")
    # Preserve the advertised binary64 unit vector in its ordinary range.
    try:
        norm=hypot(*values)
    except OverflowError:
        norm=inf
    if isfinite(norm) and norm>=float.fromhex("0x1p-1022"):
        return tuple(float(x)/norm for x in values)
    coords = _integer_direction(values)
    scale = max(map(abs,coords))
    scaled = [x/scale for x in coords]
    norm = hypot(*scaled)
    return tuple(x/norm for x in scaled)


def _integer_direction(v):
    try:
        coords = [rational(x,"direction coordinate") for x in v]
    except (ValueError, TypeError, OverflowError) as err:
        raise ValueError("expected a finite nonzero three-vector") from err
    if len(coords)!=3 or not any(coords):
        raise ValueError("expected a finite nonzero three-vector")
    den = lcm(*(q.denominator for q in coords))
    ints = [int(q*den) for q in coords]
    div = reduce(gcd,ints)
    return tuple(i//div for i in ints)


def _input_ball(value):
    if isinstance(value,Fraction):
        return arb(fmpq(value.numerator,value.denominator))
    if isinstance(value,(int,float,arb)):
        return arb(value)
    return _input_ball(rational(value,"angle or energy"))


@lru_cache(maxsize=512)
def _observation_cell(value):
    """Exact midpoint bounds of a binary64 reading, singleton for other rationals."""
    q = Fraction(value)
    nearest = float(q)
    if q != Fraction(nearest):
        return q, q
    below = Fraction(nextafter(nearest, -inf))
    above = nextafter(nearest, inf)
    high = Fraction(above) if isfinite(above) else q + Fraction(ulp(nearest))
    return (below + q)/2, (q + high)/2


def _surd_sign(a, b, n):
    """Sign of a+b sqrt(n) over Q, including cancellation at a perfect square."""
    if not b or a*b >= 0:
        value = a or b
        return (value > 0) - (value < 0)
    delta = a*a-b*b*n
    return ((delta > 0) - (delta < 0)) * (1 if a > 0 else -1)


def _surd_ball(a, b, n):
    # Rationalize the difference before approximating a near cancellation.
    radical = _input_ball(b)*arb(n).sqrt()
    if a*b < 0:
        return _input_ball(a*a-b*b*n)/(_input_ball(a)-radical)
    return _input_ball(a)+radical


def _rounded(ball):
    lo,hi=float(ball.lower()),float(ball.upper())
    if lo != hi:
        raise ArithmeticError("undetermined within tolerance at a rounding boundary")
    return lo


def cross(v, w):
    return _cross(tuple(rational(x, "coordinate") for x in v),
                tuple(rational(x, "coordinate") for x in w))


def _cross(v, w):
    x,y,z = v
    a,b,c = w
    return (y*c-z*b, z*a-x*c, x*b-y*a)


def _distinct(values, close):
    out = []
    for x in sorted(values):
        if not out or not close(x, out[-1]):
            out.append(x)
    return tuple(out)


def _angular(x, y):
    return abs(rational(x,"angle")-rational(y,"angle")) <= ATOL


def _equal(x, y):
    if x in (inf,-inf) or y in (inf,-inf):
        return x == y
    a,b = rational(x,"energy"), rational(y,"energy")
    return abs(a-b) <= RTOL*max(abs(a),abs(b))


def _scan_angles(phase, start, end, zero_is_root=False):
    """Enumerate periodic roots in the closed range of reported binary64 angles."""
    period=2*arb.pi()
    # Include neighbours before rounding, including roots at a scan endpoint.
    low=int(((_input_ball(start)-phase)/period).lower().floor().unique_fmpz())-1
    high=int(((_input_ball(end)-phase)/period).upper().ceil().unique_fmpz())+1
    for k in range(low,high+1):
        value=phase+k*period
        angle=0. if zero_is_root and value.contains(0) else _rounded(value)
        if start<=angle<=end:
            yield angle


@dataclass(frozen=True)
class DipSet:
    angles: tuple = ()
    whole: bool = False

    def __post_init__(self):
        object.__setattr__(self, "whole", _flag(self.whole, "whole"))
        object.__setattr__(self, "angles", tuple(self.angles))


@total_ordering
class _Edge:
    """An Arb enclosure with an exact expression for overlapping enclosures."""
    def __init__(self, ball, expression):
        self.ball = ball
        self._expression = expression

    @cached_property
    def exact(self):
        import sympy as sp
        return sp.sympify(self._expression())

    def _compare(self, other):
        if self.ball < other.ball:
            return -1
        if self.ball > other.ball:
            return 1
        if self is other or self.exact == other.exact:
            return 0
        import sympy as sp
        difference = sp.factor_terms(self.exact - other.exact)
        if difference.is_zero:
            return 0
        for bits in (256, 2304, 4608, 9216):
            with ctx.workprec(bits):
                value = _evaluate(difference)
                if value > 0:
                    return 1
                if value < 0:
                    return -1
        if sp.simplify(difference) == 0:
            return 0
        raise ArithmeticError("undetermined within tolerance comparing coverage endpoints")

    def __lt__(self, other):
        return self._compare(other) < 0

    def __eq__(self, other):
        return self._compare(other) == 0


def _evaluate(expr):
    """Re-enclose one exact endpoint expression at the active Arb precision."""
    import sympy as sp
    if expr.is_Rational:
        return arb(fmpq(int(expr.p), int(expr.q)))
    args = [_evaluate(a) for a in expr.args]
    if expr.is_Add:
        return sum(args)
    if expr.is_Mul:
        return reduce(lambda a, b: a*b, args)
    if expr.is_Pow:
        return args[0]**args[1]
    return {sp.Abs: abs, sp.sin: arb.sin, sp.cos: arb.cos}[expr.func](*args)


def _edge(q):
    if isinstance(q, _Edge):
        return q
    q = Fraction(q)
    edge = _Edge(_input_ball(q), lambda: q)
    edge.report = q
    return edge


def _angular_domain(start, end):
    # Preimage of the closed interval of reported binary64 angles.
    first, last = float(start), float(end)
    if first < start:
        first = nextafter(first, inf)
    if last > end:
        last = nextafter(last, -inf)
    if first > last:
        return None
    return _observation_cell(first)[0], _observation_cell(last)[1]


@dataclass(frozen=True)
class Interval:
    lo: float
    hi: float
    left: bool = True
    right: bool = True

    _bounds: tuple = field(default=(), repr=False, compare=False)
    _observations: tuple = field(default=(), repr=False, compare=False)

    def _edges(self):
        return self._bounds or (_edge(self.lo), _edge(self.hi))

    def __post_init__(self):
        for name in ("left", "right"):
            object.__setattr__(self, name, _flag(getattr(self, name), name))
        for name in ("lo","hi"):
            v=getattr(self,name)
            if type(v) not in (float,int,Fraction):
                object.__setattr__(self,name,rational(v,"interval endpoint"))

    def contains(self, x):
        x=rational(x,"interval query")
        if self._observations:
            return x in self._observations
        if self._bounds:
            lo, hi = self._bounds
            q = _edge(x)
            return (lo < q or self.left and lo == q) and (q < hi or self.right and hi == q)
        return ((x > self.lo or self.left and x == self.lo) and
                (x < self.hi or self.right and x == self.hi))


def _interval(lo, hi, left=True, right=True, exact_rationals=False):
    def display(edge):
        if exact_rationals and edge.exact.is_Rational:
            return Fraction(edge.exact)
        if hasattr(edge, "report"):
            return edge.report
        q = float(edge.ball)
        # Preserve rational cuts that would round to zero or overflow.
        return Fraction(edge.exact) if (not isfinite(q) or q == 0) and edge.exact.is_Rational else q
    return Interval(display(lo), display(hi), left, right, (lo, hi))


@dataclass(frozen=True)
class Band:
    hkl: tuple
    numerator: float
    offset: float
    amplitude: float
    phase: float

    # (numerator, offset, cosine coefficient, sine coefficient), before rounding.
    coefficients: tuple = field(default=(),repr=False,compare=False)

    at_zero: object = field(default=None,repr=False,compare=False)

    constant_energy_squared: object = field(default=None,repr=False,compare=False)

    # numerator, squared beam norm, and the offset and squared amplitude in
    # projection units scaled by the beam norm.
    geometry: tuple = field(default=(),repr=False,compare=False)

    initial_scaled: object = field(default=None,repr=False,compare=False)

    def __post_init__(self):
        if self.geometry:
            return
        num,off,amp,phase = (rational(x,"band "+name) for x,name in
                             ((self.numerator,"numerator"),(self.offset,"offset"),
                              (self.amplitude,"amplitude"),(self.phase,"phase")))
        for name,value in zip(("numerator","offset","amplitude","phase"),(num,off,amp,phase)):
            object.__setattr__(self,name,value)
        if num<=0 or amp<0:
            raise ValueError("band needs a positive numerator and nonnegative amplitude")
        object.__setattr__(self,"geometry",(num,1,off,amp**2))
        if phase==0:
            object.__setattr__(self,"initial_scaled",off+amp)
        if amp==0 and off:
            object.__setattr__(self,"constant_energy_squared",(num/off)**2)

    def _level(self, energy, sign):
        numerator, uu, offset, amp2 = self.geometry
        f = sign*numerator/energy
        # target = f sqrt(uu) - offset. D = target² - amplitude².
        a, b = f*f*uu + offset*offset - amp2, -2*f*offset
        side = _surd_sign(-offset,f,uu)
        disc = _surd_sign(a,b,uu)
        return side,disc,(a,b,uu),(-offset,f,uu)

    def _exact_roots(self, energy, start, end, phase, sine_zero):
        reading = isinstance(energy, float)
        energy = rational(energy,"query energy")
        low, high = _observation_cell(energy)
        roots = []
        for sign in (1,-1):
            side,disc,D,target = self._level(energy,sign)
            if reading and disc and low < high:
                ends = [self._level(q,sign)[:2] for q in (low,high)]
                for polarity,extremum in ((1,phase),(-1,phase+arb.pi())):
                    # Sign of target-extremum in scaled projection units.
                    signs = [polarity*d if s==polarity else -polarity for s,d in ends]
                    straddles = (signs[0]*signs[1]<0 or any(
                        sign_at_end==0 and float(bound)==energy
                        for sign_at_end,bound in zip(signs,(low,high))))
                    if straddles and next(
                            _scan_angles(extremum,start,end,sine_zero),None) is not None:
                        raise ArithmeticError("undetermined within tolerance at tangency")
            if disc > 0:
                continue
            if disc == 0:
                alpha = arb(0) if side > 0 else arb.pi()
            else:
                alpha = arb.atan2((-_surd_ball(*D)).sqrt(),_surd_ball(*target))
            # The phase difference can cancel at angle zero. Check that site
            # from the rational dot product, independently of Arb subtraction.
            numerator, uu, _, _ = self.geometry
            initial = self.initial_scaled
            zero = initial is not None and sign*initial > 0 and numerator**2*uu == energy**2*initial**2
            for ph in (phase-alpha,phase+alpha):
                roots.extend(_scan_angles(ph,start,end,zero))
        return DipSet(_distinct(roots,_angular))

    def _harmonic(self):
        if self.coefficients:
            return self.coefficients
        phase=_input_ball(self.phase)
        return (_input_ball(self.numerator),_input_ball(self.offset),
                _input_ball(self.amplitude)*phase.cos(),_input_ball(self.amplitude)*phase.sin())

    def _projection(self,t):
        _,off,p,s=self._harmonic()
        angle=_input_ball(t)
        if self.at_zero is not None:
            # The projection at zero is a single integer dot product. Preserve
            # exact cancellation there, including when the scan starts at zero.
            return self.at_zero-2*p*(angle/2).sin()**2+s*angle.sin()
        sn,cs=angle.sin_cos()
        return off+p*cs+s*sn

    def signed(self, t):
        with ctx.workprec(160):
            return _rounded(self._projection(t))

    def energy(self, t):
        with ctx.workprec(160):
            d=abs(self._projection(t))
            if d==0:
                return inf
            if d.contains(0):
                raise ArithmeticError("undetermined within tolerance at a zero projection")
            return _rounded(self._harmonic()[0]/d)

    def angle_error(self, angle, sigma):
        """Absolute log-energy slope, finite relative E and direct-scale error caps."""
        angle, sigma = rational(angle, "angle"), rational(sigma, "sigma")
        g = abs(self.signed(angle))
        if g == 0 or not isfinite(sigma) or sigma < 0:
            raise ValueError("finite branch and nonnegative angular cap required")
        slope = abs(self.amplitude*sin(angle-self.phase))/g
        direct = slope*sigma + self.amplitude*sigma*sigma/(2*g)
        return slope, direct/(1-direct) if direct<1 else inf, direct

    def swept(self, start, end):
        start, end = rational(start, "start"), rational(end, "end")
        with ctx.workprec(160):
            num,off,p,s=self._harmonic()
            amp=(p*p+s*s).sqrt()
            vals=[self._projection(start),self._projection(end)]
            phase=arb.atan2(s,p) if amp>0 else arb(0)
            for phase,sign in ((phase,1),(phase+arb.pi(),-1)):
                if next(_scan_angles(phase,start,end,s==0),None) is not None:
                    vals.append(off+sign*amp)
            lo,hi=reduce(arb.min,vals),reduce(arb.max,vals)
            peak=abs(lo).max(abs(hi))
            if peak==0:
                return inf,inf
            trough=abs(lo).min(abs(hi))
            if lo>0 or hi<0:
                upper=_rounded(num/trough)
            elif lo<=0 and hi>=0:
                upper=inf
            else:
                raise ArithmeticError("undetermined within tolerance at a zero projection")
            return _rounded(num/peak),upper

    def _coverage(self, start, end):
        """Exact energy cuts of a nonconstant Scan band. None denotes a pole."""
        import sympy as sp
        bounds = _angular_domain(start, end)
        if bounds is None:
            return None
        num, uu, off, amp2 = self.geometry
        _, _, cosine, sine = self._harmonic()
        phase = arb.atan2(sine, cosine)
        p = self.initial_scaled - off
        # The sign comes from the original integer sine coefficient.
        b = sp.sign(int(sine > 0) - int(sine < 0))*sp.sqrt(amp2 - p*p)
        def endpoint(t):
            def expression():
                return (off + p*sp.cos(t) + b*sp.sin(t))/sp.sqrt(uu)
            return _Edge(self._projection(t), expression)
        values = list(map(endpoint, bounds))
        for angle, sign in ((phase, 1), (phase + arb.pi(), -1)):
            if next(_scan_angles(angle, start, end, sine == 0), None) is not None:
                _projection = (_input_ball(off) + sign*_input_ball(amp2).sqrt())/arb(uu).sqrt()
                values.append(_Edge(_projection, lambda sign=sign:
                                    (off + sign*sp.sqrt(amp2))/sp.sqrt(uu)))
        low, high = min(values), max(values)
        def magnitude(edge):
            return _Edge(abs(edge.ball), lambda: abs(edge.exact))
        def energy(edge):
            return _Edge(_input_ball(num)/edge.ball, lambda: num/edge.exact)
        a, b_abs = magnitude(low), magnitude(high)
        upper = None if low <= _edge(0) <= high else energy(min(a, b_abs))
        return energy(max(a, b_abs)), upper

    def roots(self, energy, start, end):
        start, end = rational(start, "start"), rational(end, "end")
        with ctx.workprec(160):
            num,off,p,s=self._harmonic()
            amp=(p*p+s*s).sqrt()
            if amp==0:
                if off == 0:
                    return DipSet()
                q = rational(energy,"query energy")
                squared = self.constant_energy_squared
                if q*q == squared:
                    return DipSet(whole=True)
                lo,hi = _observation_cell(q)
                match = lo*lo < squared < hi*hi
                for bound in (lo,hi):
                    if squared == bound*bound:
                        match = float(bound) == q
                return DipSet(whole=match)
            return self._exact_roots(energy,start,end,arb.atan2(s,p),s==0)


class Scan:
    def __init__(self, window, axis, beam, angles, constant=C, keep=None, include_weak=False):
        include_weak = _flag(include_weak, "include_weak")
        window = tuple(rational(x,"window endpoint") for x in window)
        constant = rational(constant,"energy constant")
        self.low, self.high = (float(q) if q == float(q) else q for q in window)
        angles = tuple(rational(v,"scan angle") for v in angles)
        self.start, self.end = (float(q) if q == float(q) else q for q in angles)
        if (not all(map(isfinite, (*window, *angles, constant))) or
                not 0 < self.low <= self.high or constant <= 0 or self.start > self.end):
            raise ValueError("invalid scan range, energy window or energy constant")
        a,u=_integer_direction(axis),_integer_direction(beam)
        aa,uu=_dot(a,a),_dot(u,u)
        axial=_dot(a,u)
        normal=_cross(u,a)
        limit = _observation_cell(self.high)[1]/Fraction(constant)
        nmax = floor(limit)
        self.bands = []
        for f in product(range(-nmax, nmax+1), repeat=3):
            extra = include_weak and all(x and x % 2 == 0 for x in f)
            if f <= (0, 0, 0) or not (_allowed(f) or extra) or (keep and not keep(f)):
                continue
            q = _dot(f, f)
            if q > limit*limit:
                continue
            with ctx.workprec(160):
                base=axial*_dot(a,f)
                norm=arb(uu).sqrt()
                off=arb(fmpq(base,aa))/norm
                p=arb(fmpq(aa*_dot(u,f)-base,aa))/norm
                s=arb(_dot(normal,f))/arb(aa*uu).sqrt()
                num=_input_ball(constant)*q
                amp=(p*p+s*s).sqrt()
                phase=float(arb.atan2(s,p)) if amp>0 else 0.
                constant_squared = (Fraction(constant)**2*q*q*aa**2*uu/base**2
                                    if base and aa*_dot(u,f)==base and _dot(normal,f)==0 else None)
                b = Fraction(base,aa)
                amp2 = (_dot(u,f)-b)**2 + Fraction(_dot(normal,f)**2,aa)
                geometry = (constant*q,uu,b,amp2)
                self.bands.append(Band(f,float(num),float(off),float(amp),phase,
                                       coefficients=(num,off,p,s),at_zero=arb(_dot(u,f))/norm,
                                       constant_energy_squared=constant_squared,
                                       geometry=geometry,initial_scaled=_dot(u,f)))

    def _intervals(self, band, start, end):
        with ctx.workprec(160):
            low, high = _edge(self.low), _edge(self.high)
            squared = band.constant_energy_squared
            if squared is not None:
                # Rational queries can equal the true value or its report.
                a, b = isqrt(squared.numerator), isqrt(squared.denominator)
                exact = Fraction(a, b)
                values = {_rounded(_input_ball(squared).sqrt())}
                if exact*exact == squared:
                    values.add(exact)
                for value in sorted(values):
                    if self.low <= value <= self.high:
                        yield Interval(value, value)
                return
            if not band.geometry[3]:
                return
            cuts = band._coverage(start, end)
            if cuts is None:
                return
            a, b = cuts
            lo, hi = max(a, low), high if b is None else min(b, high)
            if lo <= hi:
                yield _interval(lo, hi)

    @cached_property
    def _bands_in_window(self):
        return [(band, interval) for band in self.bands
                for interval in self._intervals(band, self.start, self.end)]

    def band_map(self):
        """Report one band per reflection. Use contains for exact membership."""
        out = {}
        for b, interval in self._bands_in_window:
            if b.constant_energy_squared is not None:
                old = out.get(b.hkl)
                points = (interval.lo,) if old is None else (*old._observations, interval.lo)
                out[b.hkl] = Interval(min(points), max(points), _observations=points)
                continue
            lo, hi = b.swept(self.start, self.end)
            # Retain the established display at the nominal angular endpoints.
            out[b.hkl] = Interval(max(self.low, lo), min(self.high, hi),
                                  _bounds=interval._edges()) if lo <= self.high and hi >= self.low else interval
        return out

    def gaps(self):
        """Relative complement of the same closed intervals queried by dips."""
        ranges = sorted((i._edges() for _,i in self._bands_in_window), key=lambda t:t[0])
        cursor, left, gaps = _edge(self.low), True, []
        for lo, hi in ranges:
            if cursor < lo:
                gaps.append(_interval(cursor, lo, left, False, exact_rationals=True))
            cursor, left = max(cursor, hi), False
        high = _edge(self.high)
        if left or cursor < high:
            gaps.append(_interval(cursor, high, left, True, exact_rationals=True))
        return gaps

    def dips(self, energy):
        q = rational(energy, "query energy")
        if not self.low <= q <= self.high:
            raise ValueError("energy outside scan window")
        hits = [b for b, i in self._bands_in_window if i.contains(q)]
        if any(b.constant_energy_squared is not None for b in hits):
            return DipSet(whole=True) if self.start < self.end else DipSet((self.start,))
        if isinstance(energy, float):
            # Rounding a stationary value can place it just outside even
            # a singleton window. Preserve the ambiguity warning for readings.
            covered = {b.hkl for b in hits}
            for band in self.bands:
                if band.hkl not in covered and band.constant_energy_squared is None:
                    band.roots(energy, self.start, self.end)
        points = []
        for band in hits:
            roots = band.roots(energy, self.start, self.end)
            if not roots.angles:
                raise ArithmeticError("undetermined within tolerance at a covered angle")
            points.extend(roots.angles)
        return DipSet(_distinct(points, _angular))

    def invert_angle_intervals(self, observations):
        """Positive hits with bounded angle errors. Each range must contain its true angle."""
        feasible = [Interval(self.low, self.high)]
        for lo, hi in observations:
            lo,hi = rational(lo,"angle"), rational(hi,"angle")
            if not self.start <= lo <= hi <= self.end:
                raise ValueError("angular uncertainty intervals must lie in the scan")
            swept = sorted((r._edges() for b in self.bands for r in self._intervals(b, lo, hi)),
                           key=lambda bounds: bounds[0])
            merged = []
            for l, h in swept:
                if merged and l <= merged[-1][1]:
                    merged[-1] = (merged[-1][0], max(merged[-1][1], h))
                else:
                    merged.append((l, h))
            feasible = [v for x in feasible for l,h in merged
                        if (v := intersect(x, _interval(l, h))) is not None]
        return feasible

    def invert(self, observed, complete=False):
        """List of solution intervals (points have lo==hi). DipSet() is empty data."""
        complete = _flag(complete, "complete")
        if observed.whole and observed.angles:
            raise ValueError("whole interval already includes every angle")
        points = _distinct((rational(t,"observed angle") for t in observed.angles), _angular)
        if any(not self.start <= t <= self.end for t in points):
            raise ValueError("angle outside scan")
        if not points and not observed.whole:
            return self.gaps() if complete else [Interval(self.low, self.high)]
        if observed.whole and self.start < self.end:
            # A finite union of nonconstant harmonics has only finitely many
            # hits at a fixed energy. A whole interval requires a constant line.
            energies = {r.lo for band in self.bands if band.constant_energy_squared is not None
                        for r in self._intervals(band, self.start, self.end)}
            return [Interval(e, e) for e in sorted(energies)]
        anchor = self.start if observed.whole else points[0]
        candidates = []
        for band in self.bands:
            e = band.energy(anchor)
            if (self.low <= e <= self.high or _equal(e, self.low) or _equal(e, self.high)):
                candidates.append(min(self.high, max(self.low, e)))
        result = []
        for e in _distinct(candidates, _equal):
            if observed.whole or complete:
                pred = self.dips(e)
                if observed.whole:
                    ok = pred.whole or self.start == self.end and bool(pred.angles)
                elif pred.whole:
                    ok = False
                else:
                    ok = (len(points) == len(pred.angles) and
                          all(_angular(x, y) for x, y in zip(points, pred.angles)))
            else:
                ok = all(any(_equal(b.energy(t), e) for b in self.bands) for t in points)
            if ok:
                result.append(Interval(e, e))
        return result


def minimum_hits(scan, hits, prior):
    """Shortest identifying subset of positive (nominal energy, angle) hits; None if ambiguous or inconsistent.
    Assumes the modeled spots' in-window constraints have already been applied to prior.
    Exhaustive in the number of supplied hits.
    """
    if prior.lo == prior.hi and prior.left and prior.right:
        return () if scales(scan, [(k,DipSet((t,))) for k,t in hits], prior) else None
    data = [(k, DipSet((t,))) for k,t in hits]
    if len(scales(scan, data, prior)) != 1:
        return None
    for size in range(1,len(data)+1):
        for indices in combinations(range(len(data)),size):
            subset=[data[i] for i in indices]
            solutions=scales(scan,subset,prior)
            if len(solutions)==1 and solutions[0].lo==solutions[0].hi:
                return indices
    return None


def intersect(x, y):
    if x._observations or y._observations:
        points = tuple(p for p in (x._observations or y._observations)
                       if x.contains(p) and y.contains(p))
        return Interval(min(points), max(points), _observations=points) if points else None
    a,b = x._edges()
    c,d = y._edges()
    lo,hi = max(a,c),min(b,d)
    left = (a < lo or x.left) and (c < lo or y.left)
    right = (hi < b or x.right) and (hi < d or y.right)
    if lo < hi or (lo == hi and left and right):
        return _interval(lo, hi, left, right)
    if a == b and c == d and x.left and x.right and y.left and y.right and _equal(x.lo,y.lo):
        return x
    return None


def scales(scan, observations, prior, complete=False):
    """Each item (k, data) models one known reflection order, E=k*s, s>0."""
    complete = _flag(complete, "complete")
    if not 0 < prior.lo <= prior.hi:
        raise ValueError("expected positive scale prior")
    result = [] if prior.lo==prior.hi and not prior.contains(prior.lo) else [prior]
    for k, data in observations:
        k=rational(k,"nominal energy")
        if k <= 0:
            raise ValueError("expected positive nominal energy")
        if not result:
            return []
        def scaled(edge):
            if hasattr(edge, "report"):
                return _edge(edge.report/k)
            return _Edge(edge.ball/_input_ball(k), lambda: edge.exact/k)
        admissible = [_interval(*(scaled(edge) for edge in i._edges()), i.left, i.right)
                      for i in scan.invert(data, complete)]
        result = [z for x in result for y in admissible if (z := intersect(x, y)) is not None]
    return result
