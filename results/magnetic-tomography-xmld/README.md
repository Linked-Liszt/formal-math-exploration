> Two ordinary absolute-polarisation tilt series and one oblique full-polarimetry tilt are different designs. A Laue spot centroid need not give the uniformly weighted chord strain required by the theorem. [Independent cross-check](CROSSCHECK.md)

paper proof (unverified)

# A15. Magnetic dichroism and one-axis Laue strain tomography

## 1. Which continuous magnetisations can the two dichroism measurements distinguish?

HUL-02 proposes that all-direction XMCD plus XMLD determines a continuous unit field except for reversals of normal-magnetised shells, and that one XMCD tilt plus a complementary field-probe series supplies the solenoidal data. The observables here are the line integrals of m·u and (m·e)², with e perpendicular to beam u.

**Result.** On a connected magnetic domain the only possible partner is −m, and it survives exactly when the zero extension of m has distributional curl zero. On isolated bounded C² bodies these are precisely the constant-thickness layers magnetised along their straight normals. The proof gives all component sign choices for arbitrary bounded open sets. A slit connecting the two walls of a spherical layer disproves the connected-boundary claim under the lead's bare continuity assumptions.

**Measurement design.** Two nonparallel ordinary rotation axes suffice with both helicities and calibrated absolute XMLD. One concrete design uses perpendicular axes with V,H,45° on the first and V,H on the second. The known tensor trace is essential to the five-row inversion. Each modality needs two axes for a guarantee on *all* continuous unit fields: a uniform ball defeats one XMCD axis, and a smooth vortex pair defeats one XMLD axis even with complete XMCD. If the electronics or background subtraction retains only linear-polarization differences, the same five-row result does not apply. Complete differences on three axes recover the director tensor. The proof distinguishes direct tensor inversion, full-circle series counts and angle-switched acquisition; optimality among nonlinear estimators with fewer fixed channels is unresolved.

**Previous witnesses.** Radial reversal in the ball and shell and pure cube-hedgehog reversal survive XMLD. The nonradial circulating pair, tilted cube, six-site lattice pair and smooth torus pair separate. The cube has absolute projections 163/100 and 19/100 on one specified chord. A smooth torus example has an exact 1/8 difference on a ray parallel to the tilt axis, which explains why the ordinary single-axis scan misses it. A same-axis *electron holography* series supplies a second odd linear row and recovers all XMCD information, including its gradient ambiguity.

## 2. Can one Laue rotation axis determine the full strain?

HUL-01 assumes each pencil ray yields five equally weighted deviatoric strain integrals and asks for the dilatation and the torsion missed by transverse ring data. The candidate sharp isotropic bound for trace strain was 2μ/K.

**Result.** One complete perpendicular-axis rotation recovers five scalar images. For a homogeneous traction-free cubic crystal under global equilibrium they determine the full elastic strain, including the zero mode. For k≠0, θ̂=−nᵀ(C:Ê)n/K, with E the deviatoric strain and n=k/|k|. The sharp isotropic factor from Frobenius image error to trace error is √(2/3)·2μ/K; 2μ/K is sharp for spectral matrix norm. The paper gives the sharp direction-uniform cubic factor. The ordinary scalar tomographic inversion still amplifies high-frequency projection noise.

The earlier transverse torsion gives a nonzero Laue mixed shear. One beam-axis shear channel added to transverse data suffices for the predecessor's isotropic one-dimensional kernel. A finite-angle full diffraction ring retaining odd harmonics can already see it. The Ge study measures selected spot energies and uses a local zero-normal-stress hypothesis on suspended structures. [Tardif et al., §§3.3–3.5](https://arxiv.org/html/1603.06370)

**Beamline implication.** A spot-centroid fit licenses this inversion if the indexed reflections sample the same uniform chord and the linearized spot geometry recovers all five strain entries with rotation as a nuisance parameter. A two-depth reference with opposite deviatoric strains gives zero ideal signal but a residual of one third of the local shift for 2:1 depth weights. Such a check directly tests the acquisition assumption before applying the equilibrium formula to bulk data. No experimental validation of these conditions or full-strain recovery from conventional LabDCT data is claimed.

### Verification

[Proofs, forward models and exact witness calculations](PROOF.md) · [Sources and search limits](NOTES.md) · [Exact verifier](verify.py) · [Standalone Lean algebra](Check.lean)

From the repository root:

```sh
lean/capped.sh -m 6G python3 results/magnetic-tomography-xmld/verify.py
(cd lean && ./capped.sh -m 12G lake env lean ../results/magnetic-tomography-xmld/Check.lean)
```

The standard-library verifier runs in under a second. Lean checks the director sign, the known-trace two-plane calculation, the Fourier equilibrium contraction and the trace-free Frobenius bound. The continuum arguments await independent review.

**For an independent referee**

1. Check whether the proposed XMLD signal isolates the same magnetic dyad as XMCD, and whether absolute channels survive background subtraction.
2. Check the known-trace step, single-axis torus parity and regular-boundary argument against the slit counterexample.
3. Check the reflection weights and rank of the centroid fit, boundary traction, and whether the available ring processing preserves its first angular harmonics.
