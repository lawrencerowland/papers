# Verification of the mountain pass draft

Lawrence Rowland · 21 December 2026 · **Draft 1 · Not reviewed**

[Paper](paper.pdf) · [Run output](output.txt) · [Source](paper.tex)

The theorems rest on mathematical arguments. The numerical tests check selected formulas at finite scales. They neither certify the proofs nor establish priority.

## Repeating the checks

From this directory with assertions enabled, run

```sh
python3 verify.py
python3 transport.py
```

The recorded run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. ReportLab 4.4.10 was used only for the figures. Last digits may vary. The tolerances are in the scripts.

## 1. Area near a single saddle

[verify.py](verify.py) uses the model in Sections 5–7 before division by the constant in equation (10). It implements the smooth step and the fourth power of the cutoff in equation (6). Where the seam factor is inactive, its continuation does not enter the calculation. The symmetric bump for the mean correction has integral one.

The five power moduli have exponents 0.1, 0.5, 0.9, 0.99 and 0.9999. The four logarithmic cases use exponents 1.02, 1.25, 1.5 and 2. In the latter family the primitive is

```math
U_b(r)=\frac{r^2(1+\log(1/r)/4)^b}{2-b/4},\qquad \omega_b=U_b'.
```

The derivative is comparable to the logarithmic modulus of exponent `b`. This choice gives a closed form for the integral `J`. It differs from the precise normalisation in the example in Section 2.

The script first uses a fixed Gauss–Legendre rule for the correction to the squared radii. It then integrates the area by rays with adaptive quadrature. It clips each sector to the test disc and inverts the flank formula in radius, so a level leaving the disc can spoil the test. The comparison uses the exact linear area predicted by equation (4). Both calculations share the analytic radial formulas.

| Test | Recorded observation |
| --- | --- |
| Nine moduli, eleven heights each | 99 bands |
| Maximum relative area error | Below 5.99 × 10⁻¹² |
| Maximum relative error in the angular mean | Below 5.99 × 10⁻¹² |
| Logarithmic slope in equation (7) | 1.00005 to 1.818182 in 47,916 samples, within [1/3, 3] |
| Seam identity | Maximum absolute log error below 1.5 × 10⁻¹⁴ |
| Inverse radius | Maximum relative error below 6.4 × 10⁻¹⁴ in 990 tests |

## 2. A separate transport calculation

[transport.py](transport.py) tests the direction of the change of variables and the collar formulas in Section 11 with one non-radial weight. Take `b = 0.12` and `a = 0.024`. For a smooth increasing step from radius 0.25 to 0.65, set

```math
u=b+(a\cos\phi-b/2)\frac{\eta'(r)}{r},\quad w=1-u,\quad
\int_0^r s u(s,\phi)\,ds=br^2/2+(a\cos\phi-b/2)\eta(r).
```

The weight is at least 0.88 and is identically 0.88 near the centre and the boundary. The integral at radius one is `a cos φ`. The velocity correction uses a different step, from 0.34 to 0.74. Independent quadrature checks the radial primitive at the endpoint. An adaptive ODE solution and centred finite differences test the resulting flow.

At 64 interior points the maximum absolute error in `w(T) det DT = 1` was 2.66 × 10⁻⁹. The central scaling and outer annulus errors were below 5 × 10⁻¹⁶. The centre and eight sampled boundary points were fixed. This example exercises the angular correction and the sign of the transport. It leaves the off-centre adjustments, the global branch construction and the regularity for all parameters to the proof.

## Where a proof check should concentrate

1. **Pass topology.** The last point of a fine chain in the closure of one open component and its successor give a common critical limit. The remaining chain forces a point on each small circle outside the open component. The proof never assumes that the limiting connected set is path connected.
2. **Angular estimates.** The ratio of target to edge squared radii can grow without bound. The fourth power in equation (6) and the reciprocal estimates in (8) control both angular derivatives even in that case.
3. **At a merger.** A radial cutoff gives half the smooth total density on either upper branch. Outside it, regular boxes carry the densities across the merger. The correction to the weight is constant near the saddle.
4. **Area and positions.** The flow sends ordinary area to the weighted measure. The last map preserves area and moves the marks. Reversing either composition would change the conclusion.

## Relation to earlier work

[Elgindi and Zlatoš](https://arxiv.org/pdf/1809.09614#page=13) equalise circulation periods in a square. Section 13 shows how their estimates imply a reflected saddle with constant density for a Hölder gradient. [Izosimov and Khesin](https://arxiv.org/pdf/1702.01843#page=12) vary branch measures at fixed critical heights. Our question allows the critical heights themselves to vary under a fixed total law. The comparison is selective. This draft has not received independent mathematical review.
