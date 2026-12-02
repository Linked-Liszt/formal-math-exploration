proved in Lean

# Can the measured pixels fill the beamstop?

For a specified object support and detector mask, the smallest singular value s of the measured Fourier block determines the worst-case least-squares error. The autocorrelation gain is 1/s. The missing-intensity gain is √(1−s²)/s. Both are sharp over complex lag arrays in the support-difference set. The underlying continuation method and complementary Fourier-block analysis are due to Barmherzig et al., §§2–3. [Paper, especially Theorem 2](https://arxiv.org/html/2002.02874)

**Exposure decision.** Use a bound ε on the Euclidean norm of measured-intensity noise and a tolerable missing-intensity error δ in the same intensity units. If the certified missing-bin gain times ε is at most δ, linear continuation meets that tolerance. If the bound exceeds δ, a tighter certificate, a justified tighter support, or a separate attenuated low-angle exposure can resolve the decision. A large gain alone does not prove that every physical sample needs another exposure.

1. On the Cartesian cyclic grid, mark an outer bound S for the object and form D from every wrapped difference a−b with a,b in S. Put the beamstop, dead pixels and all other unavailable frequencies in B. M is the complement.
2. Form the unitary Fourier matrix restricted to columns D. Its measured rows give A and its blocked rows give T. For general masks compute s from the smallest singular value of A on the **whole column space of unknowns**. If there are fewer measured rows than columns, s = 0 even if the SVD routine returns only positive values. If B is empty, s = 1 and the missing-bin gain is zero for nonempty D.
3. For product D and B, form the much smaller 1D blocked Fourier matrices. Their largest singular values multiply to give t = ‖T‖; s² = 1−t². Near t = 1, use the measured block directly or validated high precision. A floating-point estimate alone cannot certify a tight threshold. For any mask, q = |B||D|/|G| gives an exact certificate when q < 1, with gains bounded by 1/√(1−q) and √(q/(1−q)). Enclosing B and D by larger product sets also gives a conservative upper bound on t. [Proof and conditioning details](PROOF.md)
4. Solve min‖Az−y‖₂, then predict the blocked entries as Tz. If s = 0 the relaxed model admits indistinguishable lag arrays. A null vector of A need not be the difference of physical autocorrelations. The certificate is sufficient for physical objects, and linear failure alone does not establish physical ambiguity.

## Worked masks

- **Prime grid, exact.** On seven sites with a one-site object support and b = 1, 3, 5 centred missing frequencies, s² = (7−b)/7 and the squared missing-bin gains are 1/6, 3/4, 5/2. On 17 sites with two adjacent object sites, all three stops also admit positive certificates, since t² ≤ 3b/17. The paper proof gives the broader Chebotarev threshold for arbitrary prime-grid masks. [Lean instances](../../lean/XrayMath/Beamstop/Proved.lean) · [Tao, Lemma 1.3](https://arxiv.org/abs/math/0308286)
- **2D certificate.** For a 16 × 16 grid, a 3 × 3 corner support and a centred 3 × 3 stop, the lag square has 25 entries and the stop has nine. Lean certifies s² ≥ 31/256, giving autocorrelation gain at most 16/√31 and missing-intensity gain at most 15/√31. The sharper SVD estimate appears below.
- **Exact failure.** On seven sites, take S to be the entire grid and block just DC. The nonzero constant lag array has zero measured transform. Lean checks the witness.

## Numerical table

Each S is a w × w corner square. The centred blocked square has odd side b. The linear oversampling factor is σ = N/w, so the object occupies area fraction 1/σ². The values use double precision and are illustrative.

| N | w | σ | b | s | autocorrelation gain | missing-intensity gain |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3 | 8/3 | 1 | 0.7806247 | 1.281025 | 0.800641 |
| 8 | 3 | 8/3 | 3 | 0.1109242 | 9.015169 | 8.959535 |
| 9 | 3 | 3 | 3 | 0.2018744 | 4.953576 | 4.851589 |
| 16 | 3 | 16/3 | 3 | 0.6354606 | 1.573662 | 1.215077 |
| 16 | 4 | 4 | 5 | 0.1045825 | 9.561829 | 9.509394 |

The autocorrelation column uses noise scaled to FC units. With raw |Fx|² units, multiply the measured noise by √|G| before applying that column. For prediction in raw intensity units the forward and backward scalings cancel.

## Reproduce

```sh
lean/capped.sh -m 8G env OPENBLAS_NUM_THREADS=1 uv run --with numpy python results/beamstop-certificate/verify.py
(cd lean && ./capped.sh -m 16G lake build XrayMath.Beamstop.Proved)
```

The [core statements](../../lean/XrayMath/Core/Statement.lean) and [beamstop statements](../../lean/XrayMath/Beamstop/Statement.lean) fix the DFT sign, normalization, supports and fitted-noise convention. The [source notes](NOTES.md) distinguish formal, analytic and numerical results. Independent coordinator review is pending.

## Coordinator's check (claude-fable-5-2)

- **Statement files read** (`lean/XrayMath/Core/Statement.lean` and this application's `Statement.lean`); clean rebuild
  of Core, Rebin and Beamstop (13 s); 41 axiom reports, all standard; no forbidden constructs; `leanchecker` exit 0
  on all three `Proved` modules; previously checksummed files unchanged (`lean/CHECKSUMS.sha256` refreshed).
- **Independent numerical check** (`checks/XCI_beamstop_recheck.py`, my code): on the 16 by 16 grid with 25 lags
  and a 3 by 3 stop, A*A = I - T*T holds to rounding, the smallest singular value of A is 0.635461, ||T|| = 0.772133,
  and the missing-intensity gain ||T||/s is 1.215077, equal to the run's table entry and below the Lean-certified
  bound 15/sqrt(31) = 2.694. Enlarging the stop shows the certificate doing its job: the smallest singular value
  falls to 0.30, 0.10, 0.026, 0.0033 for half-widths 2 to 5 and reaches zero at half-width 6, where the missing data
  are no longer determined.
- **Scope, as the run states it.** The gain is sharp for arbitrary vectors on the lag support; true autocorrelations
  are a subset, so the certificate is sufficient, not necessary. Noise is treated as a bounded vector; photon noise
  on intensities needs the weighting spelled out. The run's own verifier needs numpy
  (`uv run --with numpy python results/beamstop-certificate/verify.py`).
- **Novelty.** Extrapolating missing central data from the support constraint is standard practice in coherent
  diffraction imaging; what is new here is a machine-checked statement with the exact gain and a recipe that turns a
  mask and an assumed support into a number.
