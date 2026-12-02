"""Independent integer censuses. Standard library, one worker, <1 GB."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from operator import itemgetter


def normalized(points):
    if not points:
        return ()
    r = min(x for x, y in points)
    c = min(y for x, y in points)
    return tuple(sorted((x-r, y-c) for x, y in points))


def orbit(points):
    return min(normalized(points), normalized([(-x,-y) for x,y in points]))


def cyclic(points, p, q):
    return min((tuple(sorted(((s*(x-a))%p,(s*(y-b))%q) for x,y in points))
                for a,b in points for s in (-1,1)), default=())


def cdi(h, w):
    grid = list(product(range(h),range(w)))
    # Wide row pitch prevents carries between rows in bit-shift intersections.
    stride = 2*w+1
    lags = list(product(range(1-h,h),range(1-w,w)))
    bins = defaultdict(set)
    counts = Counter()
    info = {}
    for bits in range(1<<(w*h)):
        points = [pt for k,pt in enumerate(grid) if bits >> k & 1]
        rep = orbit(points)
        counts[rep] += 1
        if rep in info:
            continue
        mask = sum(1<<(r*stride+c) for r,c in rep)
        full = bytes((mask & (mask << abs(r*stride+c))).bit_count() for r,c in lags)
        tight = bool(rep) and max(r for r,c in rep)==h-1 and max(c for r,c in rep)==w-1
        info[rep] = full,tight
        bins[full].add(rep)
    unique = {next(iter(v)) for v in bins.values() if len(v)==1}
    for p,q in product(range(h,2*h),range(w,2*w)):
        groups = defaultdict(list)
        residues = defaultdict(list)
        for i,(r,c) in enumerate(lags):
            residues[r%p,c%q].append(i)
        for full,reps in bins.items():
            key = bytes(sum(full[i] for i in inds) for inds in residues.values())
            groups[key].extend(reps)
        losses = Counter()
        min_tight = None
        torus_sizes = []
        for group in groups.values():
            if len(group)==1:
                continue
            tight_count = sum(info[a][1] for a in group)
            for a in group:
                if a not in unique:
                    continue
                losses['all'] += counts[a]
                if info[a][1]:
                    losses['tight'] += counts[a]
                    if tight_count>1:
                        losses['both'] += counts[a]
                        min_tight = len(a) if min_tight is None else min(min_tight,len(a))
                if (h,w,p,q)==(3,3,4,5) and any(cyclic(b,p,q)!=cyclic(a,p,q) for b in group):
                    losses['torus'] += counts[a]
                    torus_sizes.append(len(a))
        if (h,w,p,q)==(3,3,4,5):
            assert min(torus_sizes)==4 and losses['torus']==28
        print('CDI',h,w,p,q,sum(counts[a] for a in unique),
              *(losses[k] for k in ('all','tight','both')),min_tight,losses['torus'])


def lag_map(points, weights):
    data = Counter()
    for (r,c),a in zip(points, weights):
        for (s,d),b in zip(points, weights):
            data[r-s,c-d] += a*b
    return tuple(sorted(data.items()))


def pinholes():
    total = 0
    for w,h in [(2,2),(3,2),(3,3),(4,3)]:
        grid = list(product(range(w),range(h)))
        images = [list(s) for n in range(len(grid)+1) for s in combinations(grid,n)]
        for j,g,alpha in product(range(h),range(w),(1,2)):
            ref = (w+g,j)
            fibres = defaultdict(list)
            for obj in images:
                pts = obj+[ref]
                fibres[lag_map(pts,[1]*len(obj)+[alpha])].append(pts)
            total += len(images)
            pairs = [v for v in fibres.values() if len(v)>1]
            assert all(len(v)==2 for v in pairs)
            inverted = sum(normalized(a)==normalized([(-x,-y) for x,y in b]) for a,b in pairs)
            print('PIN',w,h,j,g,alpha,len(pairs),inverted)
    print('PIN cases',total)


def diffgroups(s):
    terms = defaultdict(list)
    for i,j in combinations(range(len(s)),2):
        a,b=s[i]
        c,d=s[j]
        terms[max((a-c,b-d),(c-a,d-b))].append((i,j))
    return terms.values()


def weight_fibres(s, alphabet):
    groups = diffgroups(s)
    fibres = defaultdict(list)
    for v in product(alphabet,repeat=len(s)):
        sig = (sum(a*a for a in v),) + tuple(sum(v[i]*v[j] for i,j in group) for group in groups)
        fibres[sig].append(v)
    return fibres


def supports():
    grid=list(product(range(3),range(4)))
    classes=Counter()
    for n in (3,4,5):
        eligible=0
        for s in combinations(grid,n):
            a,b=s[0]
            c,d=s[1]
            if all((c-a)*(y-b)==(d-b)*(x-a) for x,y in s):
                continue
            if normalized(s)==normalized([(-x,-y) for x,y in s]):
                continue
            eligible+=1
            twins=[v for v in weight_fibres(s,range(1,4)).values() if len(v)>1]
            if twins:
                assert len(twins)==1 and len(twins[0])==2
                classes[orbit(s)]+=1
        print('SUPPORT',n,eligible)
    print('SUPPORT classes',len(classes),sum(classes.values()),sorted(classes.items()))
    fibres=weight_fibres([(0,0),(1,0),(2,0),(0,1),(1,1)],range(1,7))
    for members in fibres.values():
        for a,b,c,d,e in members:
            partner=(Fraction(a*e,d),a+c,Fraction(c*d,e),e,d)
            predicted={ (a,b,c,d,e) }
            if d!=e and b==partner[0]+partner[2] and all(x in range(1,7) for x in partner):
                predicted.add(partner)
            assert predicted==set(members)
    print('SUPPORT formula',Counter(map(len,fibres.values())))


def strips():
    def measure(v):
        # Coefficients of v(t)*t^4*v(1/t), including negative lags.
        return tuple(sum(v[i]*v[4+i-k] for i in range(5) if 0<=4+i-k<5)
                     for k in range(9))

    bank=[]
    for x in product((1,2),repeat=9):
        for w in product((1,2),repeat=5):
            exits=[tuple(a*b for a,b in zip(x[s:],w)) for s in range(5)]
            bank.append((x,w,exits,list(map(measure,exits))))
    baseline = Counter(itemgetter(0,2,4)(data) for _,_,_,data in bank)
    for scan in [(0,2,4),(0,1,2,4),(0,2,3,4),tuple(range(5))]:
        fibres=defaultdict(list)
        take=itemgetter(*scan)
        for i,(_,_,_,data) in enumerate(bank):
            fibres[take(data)].append(i)
        for screen in (False,True):
            hist=Counter()
            newly_unique=0
            paircounts=Counter()
            involved=defaultdict(set)
            for key,ids in fibres.items():
                if screen and len(set(key))<len(scan):
                    continue
                hist[len(ids)]+=1
                if len(ids)==1 and baseline[itemgetter(0,2,4)(bank[ids[0]][3])]>1:
                    newly_unique+=1
                for i,j in combinations(ids,2):
                    x,w,e,_=bank[i]
                    y,v,f,_=bank[j]
                    if all(a*x[0]==b*y[0] for a,b in zip(y,x)) and all(a*y[0]==b*x[0] for a,b in zip(v,w)):
                        kind='scale'
                    elif take(e)==take(f):
                        kind='equal exits'
                    else:
                        kind='different exits'
                    if len(scan)>3 and kind!='scale':
                        assert kind=='different exits' and x==y and x[2:]==x[:-2] and w==v[::-1]
                    paircounts[kind]+=1
                    involved[kind].update((i,j))
            print('BLIND',scan,screen,hist,paircounts,{k:len(v) for k,v in involved.items()},'newly unique',newly_unique)


if __name__=='__main__':
    for h,w in [(2,2),(3,3),(3,4),(4,4)]:
        cdi(h,w)
    pinholes()
    supports()
    strips()
