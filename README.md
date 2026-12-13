<div align="center">

# Spirals of Erlangen

### *A Formal Atlas of Mathematical Spirals: Classical Geometry, Homotopy Topology, Hilbert Helices & Gödel's Rotating Spacetime*

[![Agda 2.8 (--safe & SVG Engine)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/agda.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/agda.yml)
[![Arend 1.10 (HoTT Topology)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/arend.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/arend.yml)
[![Lean 4.8 (Mathlib Analysis)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/lean.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/lean.yml)

<br/>

<img src="assets/spirals/00-unification-map.svg" width="920" alt="Grand Unification of Mathematical Spirals (Vol. I – VI)"/>

</div>

---

## Architecture: Code Is Proof, Proof Is Animation (*Single Source of Truth*)

This repository is a zero-frontend, self-contained **museum of 24 canonical mathematical spirals and 4 unifying duality theorems**, formalized simultaneously across three complementary proof assistants:

| Proof Assistant | Mathematical Role | Verified Scope in This Repository |
| :--- | :--- | :--- |
| **[Agda 2.8](agda/src/MathSpirals.agda)** (`--safe --without-K`) | **Constructive Algebra & Dynamic SVG Engine** | Typed algebraic invariants across Volumes I–VI (zero postulates) **plus** the pure functional SVG renderer ([`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)) compiled via `agda --js` to emit all **25 animated SVG exhibits** directly from the formal catalog. |
| **[Arend 1.10](arend/src/MathSpirals.ard)** (HoTT) | **Homotopy & Covering-Space Topology** | First-principles Higher Inductive Types for $S^1$, $T^2$, and $\Sigma S^1$: contractibility of the **Universal Covering Helix** $E \to S^1$, winding isomorphism $\Omega(S^1) = \mathbb{Z}$, $(p,q)$-torus knot bidegree $\Omega(T^2) = \mathbb{Z} \times \mathbb{Z}$, $S^1$ H-space Hopf clutching, and isometric screw lines. |
| **[Lean 4.8 + Mathlib](lean/MathSpirals.lean)** (`v4.8.0`) | **Classical Real Analysis, Hilbert Spaces & General Relativity** | Real derivatives (`HasDerivAt`), complex conformal Smith Chart half-plane equivalence, Lancret's theorem via Frenet differentiation, arbitrary-dimensional `InnerProductSpace` Schoenberg & Wiener helices, Halley's stereographic theorem, and Kurt Gödel's exact critical radius $r_c = \frac{2}{\omega}\ln(1+\sqrt{2})$ for **Closed Timelike Curves (CTCs)**. |

---

## Table of Contents

- **[Volume I · Planar & Complex Spirals (Exhibits #01 – #11)](#volume-i--planar--complex-spirals)**
  - [01 · Archimedean Spiral](#01--archimedean-spiral) · [02 · Fermat's Parabolic Spiral](#02--fermats-parabolic-spiral) · [03 · Hyperbolic Spiral](#03--hyperbolic-spiral) · [04 · Lituus Spiral](#04--lituus-spiral) · [05 · Logarithmic Spiral (*Spira Mirabilis*)](#05--logarithmic-spiral-spira-mirabilis) · [06 · Golden & Fibonacci Spiral](#06--golden--fibonacci-spiral) · [07 · Euler / Cornu Spiral (Clothoid)](#07--euler--cornu-spiral-clothoid) · [08 · Cotes's Central-Force Spiral](#08--cotess-central-force-spiral) · [09 · Spiral of Theodorus](#09--spiral-of-theodorus) · [10 · Ulam Prime Spiral](#10--ulam-prime-spiral) · [11 · Möbius Loxodromic Spiral & Smith Chart](#11--möbius-loxodromic-spiral--smith-chart)
- **[Volume II · 3D Space Spirals & Helices (Exhibits #12 – #18)](#volume-ii--3d-space-spirals--helices)**
  - [12 · Circular Helix](#12--circular-helix) · [13 · Generalized Helix (Lancret Curve)](#13--generalized-helix-lancret-curve) · [14 · Spherical Loxodrome (Rhumb Line)](#14--spherical-loxodrome-rhumb-line) · [15 · Conical Spiral](#15--conical-spiral) · [16 · $(p, q)$-Toroidal Spiral & Torus Knot](#16--p-q-toroidal-spiral--torus-knot) · [17 · DNA Antiparallel Double Helix](#17--dna-antiparallel-double-helix) · [18 · Superhelix (Coiled Coil)](#18--superhelix-coiled-coil)
- **[Volume III · Higher-Dimensional Spirals: $\mathbb{R}^{2k}$ & $S^3$ (Exhibits #19 – #20)](#volume-iii--higher-dimensional-spirals)**
  - [19 · Multi-Frequency Lie Orbit Spiral](#19--multi-frequency-lie-orbit-spiral) · [20 · Hopf Fibration Spiral on $S^3$](#20--hopf-fibration-spiral-on-s³)
- **[Volume IV · Infinite-Dimensional Hilbert-Space Spirals (Exhibits #21 – #23)](#volume-iv--infinite-dimensional-hilbert-space-spirals)**
  - [21 · Hilbert Space Screw Line (von Neumann–Schoenberg Helix)](#21--hilbert-space-screw-line-von-neumannschoenberg-helix) · [22 · Wiener & Fractional Brownian Helix in $L^2(\Omega)$](#22--wiener--fractional-brownian-helix-in-l²ω) · [23 · Quantum Unitary Evolution Spiral in $\ell^2$](#23--quantum-unitary-evolution-spiral-in-ℓ²)
- **[Volume V · Lorentzian Spacetime & General Relativity (Exhibit #24)](#volume-v--lorentzian-spacetime--general-relativity)**
  - [24 · Gödel Rotating Universe & Closed Timelike Curve (CTC)](#24--gödel-rotating-universe--closed-timelike-curve-ctc)
- **[Volume VI · Grand Unification & Dualities](#volume-vi--grand-unification--dualities)**
  - [Theorem Set I · Steiner–Magnus–Bellavitis Circle Inversion Duality](#theorem-set-i--steinermagnusbellavitis-circle-inversion-duality)
  - [Theorem Set II · Halley–Möbius–Smith Stereographic & Conformal Bridge](#theorem-set-ii--halleymöbiussmith-stereographic--conformal-bridge)
  - [Theorem Set III · Ernesto Cesàro's Intrinsic Curvature Spectrum](#theorem-set-iii--ernesto-cesàros-intrinsic-curvature-spectrum)
  - [Theorem Set IV · Poincaré–Klein–Lie–Schoenberg Universal Covering & Group-Orbit Unification](#theorem-set-iv--poincarékleinlieschoenberg-universal-covering--group-orbit-unification)
  - [Epilogue · From the Erlangen Program Toward the Langlands Horizon](#epilogue--from-the-erlangen-program-toward-the-langlands-horizon)
- **[Reproducing Formal Verification & Regenerating SVGs Locally](#reproducing-formal-verification--regenerating-svgs-locally)**

---

## Volume I · Planar & Complex Spirals

### 01 · Archimedean Spiral
**Conon of Samos & Archimedes of Syracuse (c. 225 BC)**

<p align="center"><img src="assets/spirals/01-archimedean.svg" width="840" alt="01 Archimedean Spiral"/></p>

$$r(\theta) = a + b\theta, \qquad r(\theta + 2\pi) - r(\theta) = 2\pi b, \qquad \frac{dr}{d\theta} = b$$

> **Historical Footnote — Antiquity's Kinematic Curve:** First conceived by **Conon of Samos** and sent as an unsolved challenge to **Archimedes of Syracuse**, who devoted his masterpiece *On Spirals* (*Περὶ ἑλίκων*, c. 225 BC) to its properties. By combining uniform radial motion along a ray with uniform rotation of the ray, Archimedes used the method of exhaustion to prove that the area swept in the first turn equals one-third of the enclosing circle ($\frac{1}{3}\pi(2\pi b)^2$) and constructed its subtangent to **rectify the circle** and **trisect arbitrary angles**.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`Vol1Planar.PlanarTheory.archimedean-turn-spacing`](agda/src/Vol1Planar.agda): `archimedeanR a b (θ +# 2π#) -# archimedeanR a b θ ≡ b *# 2π#`
  - **Lean 4 (Mathlib)** — [`archimedean_turn_separation`](lean/MathSpirals/Vol1Planar.lean) & [`archimedean_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean): `HasDerivAt (archimedeanR a b) b θ`

---

### 02 · Fermat's Parabolic Spiral
**Pierre de Fermat (1636)**

<p align="center"><img src="assets/spirals/02-fermat.svg" width="840" alt="02 Fermat's Parabolic Spiral"/></p>

$$r^2 = a^2\theta \quad \Longleftrightarrow \quad r_\pm(\theta) = \pm a\sqrt{\theta}, \qquad r^2(\theta + \Delta\theta) - r^2(\theta) = a^2\Delta\theta$$

> **Historical Footnote — From Mersenne's Salon to Sunflower Phyllotaxis:** In a letter of June 3, 1636 to **Marin Mersenne**, **Pierre de Fermat** asked what happens when the ordinate-squared law $y^2 = px$ of Apollonius's parabola is transplanted from Cartesian to polar coordinates. Because successive turns sweep equal annular areas ($\pi r_{k+1}^2 - \pi r_k^2 = \text{const}$), **Helmut Vogel (1979)** proved that nature packs sunflower florets along a discrete Fermat spiral stepped by the golden angle $2\pi / \varphi^2 \approx 137.508^\circ$.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`fermat-central-symmetry`](agda/src/Vol1Planar.agda) & [`fermat-annular-area`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`fermat_branches_satisfy_parabolic_eq`](lean/MathSpirals/Vol1Planar.lean) & [`fermat_annular_sweep`](lean/MathSpirals/Vol1Planar.lean)

---

### 03 · Hyperbolic Spiral
**Pierre Varignon (1704) & Johann Bernoulli (1710)**

<p align="center"><img src="assets/spirals/03-hyperbolic.svg" width="840" alt="03 Hyperbolic Spiral"/></p>

$$r(\theta) = \frac{a}{\theta}, \qquad r(\theta)\cdot\theta = a, \qquad \lim_{\theta \to 0^+} y(\theta) = \lim_{\theta \to 0^+} a\frac{\sin\theta}{\theta} = a$$

> **Historical Footnote — The Spiral Born at Infinity:** Presented by **Pierre Varignon** to the Paris Academy of Sciences in 1704 as part of a systematic treatise on generalized polar curves $r = a\theta^k$, and analyzed dynamically by **Johann Bernoulli** (1710–1713). Unlike Archimedes' spiral, which starts at the pole, the hyperbolic spiral glides inward from a finite horizontal asymptote $y = a$ at $\theta \to 0^+$ and winds infinitely many times around the origin as $\theta \to \infty$.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`hyperbolic-product-invariant`](agda/src/Vol1Planar.agda) & [`archimedean-hyperbolic-duality`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`hyperbolic_polar_product`](lean/MathSpirals/Vol1Planar.lean) & [`hyperbolic_asymptote_slope`](lean/MathSpirals/Vol1Planar.lean) (`HasDerivAt (fun θ => a * sin θ) a 0`)

---

### 04 · Lituus Spiral
**Roger Cotes (1722) & Colin Maclaurin (1722)**

<p align="center"><img src="assets/spirals/04-lituus.svg" width="840" alt="04 Lituus Spiral"/></p>

$$r^2 \theta = a^2 \quad \Longleftrightarrow \quad r(\theta) = \frac{a}{\sqrt{\theta}}, \qquad \text{Sector Area}(0,\theta) = \frac{1}{2}r^2\theta = \frac{a^2}{2}$$

> **Historical Footnote — The Roman Augur's Staff:** Discovered by Newton's brilliant young collaborator **Roger Cotes** in *Harmonia Mensurarum* (published posthumously in 1722 by Robert Smith) as the curve whose circular sector bounded by the radius vector and polar axis maintains constant area $a^2/2$. **Colin Maclaurin** christened it *Lituus* in 1722 after the curved divination wand carried by ancient Roman augurs and cavalry trumpeters.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`lituus-sector-invariant`](agda/src/Vol1Planar.agda) & [`fermat-lituus-duality`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`lituus_sector_invariant`](lean/MathSpirals/Vol1Planar.lean): `lituusR a θ ^ 2 * θ = a ^ 2`

---

### 05 · Logarithmic Spiral (*Spira Mirabilis*)
**René Descartes (1638), Evangelista Torricelli (1645) & Jacob Bernoulli (1692)**

<p align="center"><img src="assets/spirals/05-logarithmic.svg" width="840" alt="05 Logarithmic Spiral"/></p>

$$r(\theta) = a e^{b\theta}, \qquad r(\theta + \alpha) = e^{b\alpha} r(\theta), \qquad \frac{r'(\theta)}{r(\theta)} = b = \cot\psi$$

> **Historical Footnote — *"Eadem mutata resurgo"*:** **René Descartes** first encountered the equiangular spiral in 1638 while studying curves cutting all radial rays at a constant angle $\psi$. **Evangelista Torricelli** astonished seventeenth-century Europe in 1645 by proving that despite making infinitely many turns into the origin, its total arc length to the pole is **finite**. Captivated that the curve reproduces itself under scaling, inversion, evolute, pedal, and caustic transformations, **Jacob Bernoulli** (1692) named it *Spira Mirabilis* and requested it on his Basel tombstone with the motto *"Eadem mutata resurgo"* (*"Though changed, I arise the same"*—ironically, the stonemason carved an Archimedean spiral by mistake!).

- **Formal Verification:**
  - **Agda (`--safe`)** — [`logarithmic-self-similarity`](agda/src/Vol1Planar.agda) & [`logSpiralErlangenFlow`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`logarithmic_self_similarity`](lean/MathSpirals/Vol1Planar.lean) & [`logarithmic_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean)

---

### 06 · Golden & Fibonacci Spiral
**Leonardo of Pisa / Fibonacci (1202) & Jacques Philippe Marie Binet (1843)**

<p align="center"><img src="assets/spirals/06-golden-fibonacci.svg" width="840" alt="06 Golden and Fibonacci Spiral"/></p>

$$F_{n+2} = F_{n+1} + F_n, \qquad \varphi = \frac{1 + \sqrt{5}}{2}, \qquad \varphi^2 = \varphi + 1, \qquad r\!\left(\theta + \frac{\pi}{2}\right) = \varphi\, r(\theta)$$

> **Historical Footnote — Discrete Tiling Meets Continuous Self-Similarity:** **Leonardo of Pisa (Fibonacci)** introduced the sequence $1, 1, 2, 3, 5, 8, 13, \dots$ in *Liber Abaci* (1202). By **Johannes Kepler's** observation (1611) and **Jacques Binet's** closed-form formula (1843), consecutive ratios $F_{n+1}/F_n$ converge to the golden ratio $\varphi$. Tiling squares of side $F_n$ in a whirling rectangle and inscribing quarter-circles yields the discrete Fibonacci spiral, which converges exponentially to the unique logarithmic spiral expanding by $\varphi$ every quarter turn ($\pi/2$).

- **Formal Verification:**
  - **Agda (`--safe`)** — [`fib`](agda/src/Vol1Planar.agda) & [`golden-half-turn-recurrence`](agda/src/Vol1Planar.agda): `(sq φ ≡ φ +# 1#) → φ *# (φ *# r₀) ≡ (φ *# r₀) +# r₀`
  - **Lean 4 (Mathlib)** — [`goldenRatio_sq`](lean/MathSpirals/Vol1Planar.lean) & [`goldenSpiral_quarter_turn`](lean/MathSpirals/Vol1Planar.lean)

---

### 07 · Euler / Cornu Spiral (Clothoid)
**Jacob Bernoulli (1694), Leonhard Euler (1744), Augustin-Jean Fresnel (1818) & Marie Alfred Cornu (1874)**

<p align="center"><img src="assets/spirals/07-euler-clothoid.svg" width="840" alt="07 Euler Cornu Clothoid"/></p>

$$\bigl(C(s),\, S(s)\bigr) = \left(\int_0^s \cos\!\left(\frac{a t^2}{2}\right)dt,\ \int_0^s \sin\!\left(\frac{a t^2}{2}\right)dt\right), \qquad \kappa(s) = \frac{d\psi}{ds} = a \cdot s$$

> **Historical Footnote — Four Independent Discoveries Across Mechanics, Optics & Railways:** Few curves boast a richer pedigree: **Jacob Bernoulli** (1694) wrote down its differential equation when asking what pre-curved elastic spring bends flat under a tip load; **Leonhard Euler** (1744, *Methodus inveniendi*) derived its analytic series and discovered its asymptotic foci in 1781; **Augustin-Jean Fresnel** (1818) reinvented the exact same integrals to explain wave diffraction past a knife-edge; **Marie Alfred Cornu** (1874) plotted the double-vortex diagram for optical phase interference; and **Arthur Talbot** (1890s) made it the universal highway and high-speed railway transition curve because linear curvature $\kappa(s) = as$ prevents sudden lateral jerk!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`clothoid-inflection-at-origin`](agda/src/Vol1Planar.agda), [`clothoid-antisymmetry`](agda/src/Vol1Planar.agda), and 70-point midpoint Fresnel quadrature in [`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)
  - **Lean 4 (Mathlib)** — [`clothoid_curvature_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean) (`HasDerivAt (clothoidTangentAngle a) (a * s) s`) & [`clothoid_fresnel_unit_speed`](lean/MathSpirals/Vol1Planar.lean)

---

### 08 · Cotes's Central-Force Spiral
**Isaac Newton (1687) & Roger Cotes (1722)**

<p align="center"><img src="assets/spirals/08-cotes.svg" width="840" alt="08 Cotes's Central-Force Spiral"/></p>

$$F(r) = -\frac{\mu}{r^3} \quad \Longrightarrow \quad \frac{d^2 u}{d\theta^2} + (1 - k^2) u = 0 \quad \left(u = \frac{1}{r}\right)$$

> **Historical Footnote — Orbits on the Razor's Edge of Collapse:** In Book I, Proposition IX of the *Principia* (1687), **Isaac Newton** asked what central force law allows a body to spiral inward along a logarithmic spiral—finding an inverse-cube force $F \propto -1/r^3$. Extending Newton's analysis in *Harmonia Mensurarum* (1722), **Roger Cotes** solved the full Binet orbital equation across all angular-momentum regimes, uncovering **five orbital species** (epispirals $1/r = A\cos k\theta$, hyperbolic spirals $1/r = A\theta$, Poinsot/cosh spirals $1/r = A\cosh k\theta$, sinh spirals $1/r = A\sinh k\theta$, and the critical logarithmic spiral)—later appearing in relativistic Schwarzschild photon capture and quantum $1/r^2$ Efimov fall-to-the-center potentials.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`cotes-critical-threshold`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`cotes_cos_binet_first_deriv`](lean/MathSpirals/Vol1Planar.lean) & [`cotes_cos_binet_second_deriv`](lean/MathSpirals/Vol1Planar.lean)

---

### 09 · Spiral of Theodorus
**Theodorus of Cyrene (c. 5th century BC) & Philip J. Davis (1993)**

<p align="center"><img src="assets/spirals/09-theodorus.svg" width="840" alt="09 Spiral of Theodorus"/></p>

$$r_1 = 1, \qquad r_{n+1}^2 = r_n^2 + 1 \implies r_n = \sqrt{n}, \qquad \theta_{n} = \sum_{k=1}^{n-1} \arctan\!\left(\frac{1}{\sqrt{k}}\right)$$

> **Historical Footnote — Why Did Theodorus Stop at $\sqrt{17}$?:** In Plato's dialogue *Theaetetus* (147d), the young Theaetetus recounts how his master **Theodorus of Cyrene** demonstrated geometrically that $\sqrt{3}, \sqrt{5}, \dots, \sqrt{17}$ are incommensurable with the unit—and curiously stopped at $17$. In 1918 **Jakob Heinrich Anderhub** noticed that concatenating right triangles of outer leg $1$ and inner leg $\sqrt{n}$ creates a polygonal spiral where the **17th triangle is the last one before the curve overlaps its initial axis** ($\theta_{17} \approx 351.15^\circ < 360^\circ < \theta_{18} \approx 364.78^\circ$)! **Erich Teuffel (1958)** later proved no two radial spokes ever coincide, and **Philip J. Davis (1993)** constructed its analytic Euler-gamma interpolation.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`theodorus-radSq-exact`](agda/src/Vol1Planar.agda): `(n : Nat) → theodorusRadSq n ≡ n`
  - **Lean 4 (Mathlib)** — [`theodorus_pythagorean_step`](lean/MathSpirals/Vol1Planar.lean): `theodorusR n ^ 2 + 1 ^ 2 = theodorusR (n + 1) ^ 2`

---

### 10 · Ulam Prime Spiral
**Stanisław Ulam (1963)**

<p align="center"><img src="assets/spirals/10-ulam-prime.svg" width="840" alt="10 Ulam Prime Spiral"/></p>

$$\Phi_{\text{Ulam}} : \mathbb{N}_{\ge 1} \xrightarrow{\sim} \mathbb{Z}^2, \qquad \text{Shell}_k \text{ corner} = (2k+1)^2, \qquad f(n) = 4n^2 + bn + c$$

> **Historical Footnote — A Bored Doodle That Made *Scientific American*'s Cover:** In 1963, while listening to a "long and very boring paper" at a scientific meeting, **Stanisław Ulam** doodled positive integers in a counter-clockwise square spiral on scratch paper and circled the primes. To his astonishment, the primes lined up along unbroken 45° diagonal filaments! Programming a 65,000-point plot on Los Alamos's **MANIAC II** with Myron Stein and Mark Wells (featured on the March 1964 cover of *Scientific American*), Ulam revealed visually how quadratic polynomials such as **Leonhard Euler's** $n^2 + n + 41$ (1772) attain extraordinary prime densities governed by the **Hardy–Littlewood Hypothesis F (1923)**.

- **Formal Verification:**
  - **Agda (`--safe`)** — Constructive primality decider [`isPrimeNat`](agda/src/Vol1Planar.agda) (which directly lights up every prime node in `10-ulam-prime.svg`!) & [`euler-diag-0..3-prime`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`ulam_shell_perimeter`](lean/MathSpirals/Vol1Planar.lean) & [`ulam_euler_diagonal_primes`](lean/MathSpirals/Vol1Planar.lean)

---

### 11 · Möbius Loxodromic Spiral & Smith Chart
**August Ferdinand Möbius (1855) & Phillip Hagar Smith (1939)**

<p align="center"><img src="assets/spirals/11-mobius-smith.svg" width="840" alt="11 Mobius Loxodromic Spiral and Smith Chart"/></p>

$$\Gamma(z) = \frac{z - 1}{z + 1}, \qquad |z + 1|^2 - |z - 1|^2 = 4\operatorname{Re}(z), \qquad \operatorname{Re}(z) > 0 \iff |\Gamma(z)| < 1$$

> **Historical Footnote — Conformal Geometry Inside Every Radio & Radar:** **August Ferdinand Möbius** (1855) classified fractional linear transformations $w = \frac{az+b}{cz+d}$ on the Riemann sphere $\mathbb{CP}^1$, discovering *loxodromic* maps whose orbits spiral from a repelling fixed point to an attracting fixed point. Eighty-four years later at Bell Telephone Laboratories, radio engineer **Phillip H. Smith** (1939, *Electronics*) applied the Cayley-Möbius reflection map $\Gamma(z) = \frac{z-1}{z+1}$ to squash the entire infinite right half-plane of passive electrical impedances ($\operatorname{Re}(z) \ge 0$) into the unit circle $|\Gamma| \le 1$. Along a lossy transmission line of length $\ell$, the reflection coefficient $\Gamma(\ell) = \Gamma_0 e^{(-2\alpha - 2i\beta)\ell}$ traces an exact logarithmic-Möbius spiral into the matched center $\Gamma = 0$!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`smith-chart-norm-difference`](agda/src/Vol1Planar.agda): `smithDenomNormSq R X -# smithNumerNormSq R X ≡ 4# *# R`
  - **Lean 4 (Mathlib)** — [`smith_chart_normSq_diff`](lean/MathSpirals/Vol1Planar.lean) & [`smith_chart_passive_iff_unit_disk`](lean/MathSpirals/Vol1Planar.lean) over $\mathbb{C}$

---

## Volume II · 3D Space Spirals & Helices

### 12 · Circular Helix
**Apollonius of Perga (c. 200 BC), Jean Frédéric Frenet (1847) & Joseph Alfred Serret (1851)**

<p align="center"><img src="assets/spirals/12-circular-helix.svg" width="840" alt="12 Circular Helix"/></p>

$$\gamma(t) = (R\cos t,\, R\sin t,\, h t), \qquad \|\gamma'(t)\|^2 = R^2 + h^2, \qquad \kappa = \frac{R}{R^2 + h^2}, \qquad \tau = \frac{h}{R^2 + h^2}$$

> **Historical Footnote — The Screw of Archimedes & the Fundamental Theorem of Space Curves:** Inspired by Archimedes' water-lifting screw, **Apollonius of Perga** wrote an entire treatise *On the Cochlias* (preserved via **Pappus** and **Proclus**, who marvelled that the cylindrical helix is the *only* curve other than the line and circle whose every arc is congruent to every other arc of equal length—**Michel Chasles's** 1830 screw-displacement theorem for $SE(3)$). When **Jean Frédéric Frenet** (1847 doctoral thesis) and **Joseph Alfred Serret** (1851) discovered the moving triad $(T, N, B)$, the circular helix emerged as the unique 3D curve of constant positive curvature $\kappa$ and constant nonzero torsion $\tau$.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`circular-helix-speed-sq`](agda/src/Vol2Space.agda)
  - **Arend (HoTT)** — [`UniversalHelix`](arend/src/UniversalCover.ard) & [`universalHelixContr`](arend/src/UniversalCover.ard)
  - **Lean 4 (Mathlib)** — [`circularHelix_deriv_coords`](lean/MathSpirals/Vol2Space.lean), [`circularHelix_speed_sq`](lean/MathSpirals/Vol2Space.lean) & [`circularHelix_torsion_over_curvature`](lean/MathSpirals/Vol2Space.lean)

---

### 13 · Generalized Helix (Lancret Curve)
**Michel Ange Lancret (1802) & Adhémar Jean Claude Barré de Saint-Venant (1845)**

<p align="center"><img src="assets/spirals/13-lancret-helix.svg" width="840" alt="13 Generalized Helix (Lancret Curve)"/></p>

$$\langle T(s),\, u \rangle = \cos\alpha = \text{const} \quad \Longrightarrow \quad \langle N(s),\, u \rangle = 0 \quad \Longleftrightarrow \quad \frac{\tau(s)}{\kappa(s)} = \cot\alpha$$

> **Historical Footnote — From Napoleon's Expedition in Egypt to Differential Geometry:** While accompanying **Gaspard Monge** on Napoleon's scientific expedition to Egypt (where he helped document the Rosetta Stone!), young geometer **Michel Ange Lancret** studied space curves whose tangent maintains a fixed inclination $\alpha$ to an axis $u$ (curves drawn as straight lines when a general cylinder is unrolled). Reading his *Mémoire sur les courbes à double courbure* to the French Institute in April 1802, Lancret announced that constant tangent angle holds if and only if the ratio of "second curvature" (torsion $\tau$) to "first curvature" ($\kappa$) is constant—a theorem given its first complete proof by **Barré de Saint-Venant** in 1845.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`lancret-cross-ratio-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`lancret_principal_normal_orthogonal`](lean/MathSpirals/Vol2Space.lean) (proved directly by differentiating $\langle T(s), u\rangle = \cos\alpha$ via `HasDerivAt`!)

---

### 14 · Spherical Loxodrome (Rhumb Line)
**Pedro Nunes (1537) & Gerardus Mercator (1569)**

<p align="center"><img src="assets/spirals/14-spherical-loxodrome.svg" width="840" alt="14 Spherical Loxodrome"/></p>

$$\gamma(\theta) = \bigl(\operatorname{sech}(k\theta)\cos\theta,\ \operatorname{sech}(k\theta)\sin\theta,\ \tanh(k\theta)\bigr) \in S^2, \qquad k = \cot\beta$$

> **Historical Footnote — The Navigator's Paradox of the Age of Discovery:** Sixteenth-century Portuguese pilots believed that steering a ship at a fixed compass bearing $\beta$ (other than due N/S/E/W) traced a great circle. In his *Tratado em defensam da carta de marear* (1537), Royal Cosmographer **Pedro Nunes** proved this false: because meridians converge toward the poles, a constant-bearing path (*rhumb line*, later coined *loxodrome* by **Willebrord Snellius** in 1624 from Greek *loxos* "oblique" + *dromos* "course") is a spherical spiral coiling infinitely many times around both poles yet having finite total length $\Delta s = R\,\Delta\varphi \sec\beta$! Nunes's discovery directly inspired **Gerardus Mercator's** 1569 conformal world map, which straightens loxodromes into lines.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`loxodrome-on-unit-sphere`](agda/src/Vol2Space.agda) & [`halley-stereographic-loxodrome-bridge`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`sphericalLoxodrome_on_unit_sphere`](lean/MathSpirals/Vol2Space.lean) & [`halley_loxodrome_projects_to_logarithmic_spiral`](lean/MathSpirals/Vol6Unification.lean)

---

### 15 · Conical Spiral
**Pappus of Alexandria (c. 340 AD) & Evangelista Torricelli (1644)**

<p align="center"><img src="assets/spirals/15-conical-spiral.svg" width="840" alt="15 Conical Spiral"/></p>

$$\gamma(\theta) = \bigl(r(\theta)\cos\theta,\ r(\theta)\sin\theta,\ c\,r(\theta)\bigr), \qquad c^2(x^2 + y^2) = z^2$$

> **Historical Footnote — Shells, Vortices & Broadband Space Antennas:** Studied geometrically since **Pappus of Alexandria** (*Collection*, Book IV) and rectified in the logarithmic case by **Evangelista Torricelli** (1644), conical spirals lift planar Archimedean or logarithmic spirals onto a right circular cone. In 1838 **Canon Henry Moseley** proved that gastropod seashells (*Turritella*) grow by self-similar dilation along a conical logarithmic spiral; in the 1950s **John D. Dyson** realized that self-similar conical logarithmic spiral antennas remain frequency-independent across ultra-wide bandwidths for deep-space telemetry.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`conical-manifold-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`conicalSpiral_on_cone`](lean/MathSpirals/Vol2Space.lean)

---

### 16 · $(p, q)$-Toroidal Spiral & Torus Knot
**Henri Poincaré (1895), Wilhelm Wirtinger (1905) & Max Dehn (1910)**

<p align="center"><img src="assets/spirals/16-toroidal-knot.svg" width="840" alt="16 Toroidal Spiral and Torus Knot"/></p>

$$\gamma(t) = \bigl((R + r\cos qt)\cos pt,\ (R + r\cos qt)\sin pt,\ r\sin qt\bigr) \in T^2, \qquad [\gamma] = (p, q) \in \pi_1(T^2) \cong \mathbb{Z} \times \mathbb{Z}$$

> **Historical Footnote — Topology's Dichotomy Between Knots and Ergodic Flows:** Winding $p$ times longitudinally and $q$ times meridionally around a 2-torus $T^2$ exhibits a razor-sharp number-theoretic dichotomy: when $p/q \in \mathbb{Q}$ (coprime integers $p, q$), the spiral closes into a **$(p, q)$-torus knot**—whose fundamental group $\langle a, b \mid a^p = b^q\rangle$ enabled **Max Dehn (1910)** and **Otto Schreier (1924)** to prove for the first time that the left-handed and right-handed trefoil knots ($(2, \pm 3)$) are topologically inequivalent! Conversely, when $\omega_2/\omega_1 \notin \mathbb{Q}$, **Leopold Kronecker's** density theorem forces the open spiral to weave densely across the entire torus surface—used today to confine fusion plasmas in **tokamaks and stellarators**.

- **Formal Verification:**
  - **Arend (HoTT)** — [`Torus_S1xS1_Equiv`](arend/src/TorusWinding.ard) & [`torusSpiral_bidegree`](arend/src/TorusWinding.ard): `torusBidegree (torusSpiralLoop p q) = (p, q)`
  - **Agda (`--safe`)** — [`toroidal-surface-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`toroidalSpiral_quartic_torus_eq`](lean/MathSpirals/Vol2Space.lean)

---

### 17 · DNA Antiparallel Double Helix
**Rosalind Franklin, Raymond Gosling, James D. Watson & Francis Crick (1953)**

<p align="center"><img src="assets/spirals/17-dna-double-helix.svg" width="840" alt="17 DNA Antiparallel Double Helix"/></p>

$$\gamma_1(t) = (R\cos t,\, R\sin t,\, h t), \quad \gamma_2(t) = (R\cos(t+\Delta\phi),\, R\sin(t+\Delta\phi),\, h t), \quad \|\gamma_2(t) - \gamma_1(t)\|^2 = 2R^2(1 - \cos\Delta\phi)$$

> **Historical Footnote — Photo 51 and the Missing Fourth Layer Line:** In May 1952 at King's College London, **Rosalind Franklin** and her PhD student **Raymond Gosling** captured *Photo 51*, an X-ray fiber diffraction image of hydrated B-DNA. Using the **Cochran–Crick–Vand (1952)** Bessel-function Fourier transform theory of helices, **Francis Crick** and **James Watson** (April 1953, *Nature*) deduced two decisive geometric facts: the X-shaped cross proved a helix of pitch $34\text{ Å}$ with $10$ base pairs per turn, while the **vanishing of the 4th diffraction layer line** proved there were *two* coaxial antiparallel sugar-phosphate helices offset by $\Delta\phi \approx \frac{3}{8}(2\pi) = 135^\circ\text{–}144^\circ$ rather than $180^\circ$—creating the biologically crucial **minor groove** and **major groove** where transcription proteins read the genetic code!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`dna-groove-conservation`](agda/src/Vol2Space.agda): `Δφ +# dnaMajorGroove Δφ ≡ 2π#`
  - **Lean 4 (Mathlib)** — [`dna_interstrand_chord_sq`](lean/MathSpirals/Vol2Space.lean): constant base-pair chord length $2R^2(1 - \cos\Delta\phi)$

---

### 18 · Superhelix (Coiled Coil)
**Francis Crick (1953) & Linus Pauling (1953)**

<p align="center"><img src="assets/spirals/18-superhelix.svg" width="840" alt="18 Superhelix Coiled Coil"/></p>

$$\gamma_{\text{super}}(t) = \gamma_0(t) + a\bigl(\cos(\omega t)\,N(t) + \sin(\omega t)\,B(t)\bigr), \qquad \bigl\|\gamma_{\text{super}}(t) - \gamma_0(t)\bigr\|^2 = a^2$$

> **Historical Footnote — The 5.15 Å α-Keratin Mystery:** Two years after **Linus Pauling** discovered the protein $\alpha$-helix (1951), a glaring puzzle remained: X-ray diffraction of hair and muscle $\alpha$-keratin showed a meridian reflection at $5.15\text{ Å}$ instead of the $5.4\text{ Å}$ pitch predicted for a straight $\alpha$-helix. Almost simultaneously in 1953, **Francis Crick** (*Acta Crystallographica*, "knobs-into-holes" packing) and **Linus Pauling & Robert Corey** (*Nature*) solved the riddle: two or more $\alpha$-helices twist around one another along a moving Frenet normal-binormal tube into a **coiled-coil superhelix**! In 1971 **James H. White** and **F. Brock Fuller** elevated superhelices into global differential topology via the celebrated **Călugăreanu–White–Fuller theorem** $\operatorname{Lk} = \operatorname{Tw} + \operatorname{Wr}$ governing DNA supercoiling.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`superhelix-tubular-radius`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`superhelix_tubular_radius_sq`](lean/MathSpirals/Vol2Space.lean)

---

## Volume III · Higher-Dimensional Spirals

### 19 · Multi-Frequency Lie Orbit Spiral
**Sophus Lie (1870s) & Camille Jordan (1870)**

<p align="center"><img src="assets/spirals/19-lie-multifrequency.svg" width="840" alt="19 Multi-Frequency Lie Orbit Spiral"/></p>

$$\gamma(t) = \exp(tA)\,v_0 = \bigoplus_{j=1}^{k} e^{\alpha_j t} \begin{pmatrix} \cos\omega_j t & -\sin\omega_j t \\ \sin\omega_j t & \cos\omega_j t \end{pmatrix} v_{0,j} \in \mathbb{R}^{2k}, \qquad \Phi(t + s) = \Phi(t) \circ \Phi(s)$$

> **Historical Footnote — How Spirals Acquire Multiple Independent Clocks in $\ge 4$ Dimensions:** In 3D space $\mathbb{R}^3$, **Leonhard Euler's** rotation theorem dictates that every rigid rotation fixes an axis, leaving room for only *one* rotational frequency $\omega$. When **Camille Jordan** (1870, canonical normal form) and **Sophus Lie** (1870s, continuous transformation groups $\exp(tA)$) analyzed skew-symmetric generators $A \in \mathfrak{so}(2k) \oplus \mathbb{R}I$ in $2k$ dimensions, a qualitatively new phenomenon emerged: space splits into $k$ mutually orthogonal 2-planes rotating simultaneously at independent frequencies $(\omega_1, \dots, \omega_k)$! When $\alpha_j = 0$, the undamped orbit winds across a $k$-dimensional **Clifford torus** inside $S^{2k-1}$, giving the complete classification of constant-Frenet-curvature curves $(\kappa_1, \dots, \kappa_{2k-1} = \text{const})$ in $\mathbb{R}^{2k}$.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`clifford-spiral-on-S3-sphere`](agda/src/Vol3HigherDim.agda) & [`scale2D-comp`](agda/src/Vol3HigherDim.agda)
  - **Lean 4 (Mathlib)** — [`liePlaneBlock_add`](lean/MathSpirals/Vol3HigherDim.lean) & [`lieMultiSpiral_group_law`](lean/MathSpirals/Vol3HigherDim.lean) ($\Phi(t+s) = \Phi(t)\circ\Phi(s)$ across arbitrary $k$ orthogonal eigenplanes)

---

### 20 · Hopf Fibration Spiral on S³
**Heinz Hopf (1931)**

<p align="center"><img src="assets/spirals/20-hopf-fibration.svg" width="840" alt="20 Hopf Fibration Spiral on S3"/></p>

$$\gamma(t) = \bigl(\cos\eta\, e^{i\omega_1 t},\ \sin\eta\, e^{i\omega_2 t}\bigr) \in S^3 \subset \mathbb{C}^2, \qquad \pi_{\text{Hopf}}(z_1, z_2) = \bigl(2\operatorname{Re}(z_1\bar z_2),\ 2\operatorname{Im}(z_1\bar z_2),\ |z_1|^2 - |z_2|^2\bigr) \in S^2$$

> **Historical Footnote — The Paper That Gave Birth to Modern Homotopy Theory:** Before 1931, mathematicians widely expected higher homotopy groups $\pi_m(S^n)$ ($m > n$) to vanish just like higher homology. Then **Heinz Hopf** published *"Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche"* (*Mathematische Annalen*, 1931), exhibiting a map $\pi_{\text{Hopf}} : S^3 \to S^2$ whose preimage over every point of $S^2$ is a great circle $S^1 \subset S^3$, with **any two distinct fiber circles linked once in $S^3$** ($\pi_3(S^2) \cong \mathbb{Z}$)! Winding simultaneously along the fiber and base phases ($\omega_1, \omega_2$) traces helical Villarceau trajectories on nested Clifford tori inside $S^3$, appearing across **Paul Dirac's (1931)** magnetic monopoles, qubit Bloch-sphere geometric phases, and **Roger Penrose's (1967)** twistor Robinson congruences.

- **Formal Verification:**
  - **Arend (HoTT)** — [`circleRot`](arend/src/HopfSpiral.ard), [`circleMult`](arend/src/HopfSpiral.ard), [`hopfFiberCharge`](arend/src/HopfSpiral.ard) ($S^1$ H-space clutching & topological fiber charge in Homotopy Type Theory)
  - **Agda (`--safe`)** — [`hopf-spiral-unit-norm`](agda/src/Vol3HigherDim.agda) & [`hopf-spiral-constant-latitude`](agda/src/Vol3HigherDim.agda)
  - **Lean 4 (Mathlib)** — [`hopfMap_norm_sq`](lean/MathSpirals/Vol3HigherDim.lean), [`hopfSpiral_on_S3`](lean/MathSpirals/Vol3HigherDim.lean) & [`hopfSpiral_projects_to_S2_latitude`](lean/MathSpirals/Vol3HigherDim.lean)

---

## Volume IV · Infinite-Dimensional Hilbert-Space Spirals

### 21 · Hilbert Space Screw Line (von Neumann–Schoenberg Helix)
**Andrey Nikolaevich Kolmogorov (1940), John von Neumann & Isaac Jacob Schoenberg (1941)**

<p align="center"><img src="assets/spirals/21-hilbert-schoenberg.svg" width="840" alt="21 Hilbert Space Screw Line"/></p>

$$\bigl\|f(t + h) - f(s + h)\bigr\|_{\mathcal{H}} = \bigl\|f(t) - f(s)\bigr\|_{\mathcal{H}}, \qquad \|f(t) - f(s)\|_{\mathcal{H}}^2 = \int_0^\infty \frac{\sin^2\bigl(\lambda(t - s)/2\bigr)}{\lambda^2}\, d\mu(\lambda) + c^2(t - s)^2$$

> **Historical Footnote — The Complete Classification of Infinite-Dimensional Spirals:** How can one define a helix when there is no 3D axis or cross product? In two landmark papers published independently on opposite sides of World War II—**Andrey Kolmogorov** (*Doklady Akad. Nauk SSSR*, 1940, *"Wienersche Spiralen und einige andere interessante Kurven im Hilbertschen Raum"*) and **John von Neumann & Isaac J. Schoenberg** (*Transactions of the AMS*, 1941, *"Fourier Integrals and Metric Geometry"*)—mathematicians observed that in $\mathbb{R}^3$, a curve has congruent arcs under time translation if and only if it is a line, circle, or circular helix. Elevating this shift-invariant chord condition $\|f(t+h)-f(s+h)\| = \|f(t)-f(s)\|$ into an infinite-dimensional Hilbert space $\mathcal{H}$, von Neumann and Schoenberg proved that **all infinite-dimensional screw lines are in exact bijection with positive spectral measures $\mu$ satisfying $\int_0^\infty \frac{d\mu(\lambda)}{1+\lambda^2} < \infty$**!

- **Formal Verification:**
  - **Arend (HoTT)** — [`IsometricFlow`](arend/src/IsometricHelix.ard), [`SchoenbergScrewLine`](arend/src/IsometricHelix.ard) & [`orbitToScrewLine`](arend/src/IsometricHelix.ard)
  - **Agda (`--safe`)** — [`HilbertFlowModel.schoenberg-chord-invariance`](agda/src/Vol4InfiniteDim.agda)
  - **Lean 4 (Mathlib)** — [`IsSchoenbergHelix`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`unitary_orbit_is_schoenberg_helix`](lean/MathSpirals/Vol4InfiniteDim.lean) over arbitrary `[InnerProductSpace 𝕜 H]`

---

### 22 · Wiener & Fractional Brownian Helix in L²(Ω)
**Norbert Wiener (1923), Andrey Kolmogorov (1940), Benoit Mandelbrot & John W. Van Ness (1968)**

<p align="center"><img src="assets/spirals/22-brownian-helix.svg" width="840" alt="22 Wiener and Fractional Brownian Helix"/></p>

$$\bigl\|B_H(t) - B_H(s)\bigr\|_{L^2(\Omega, \mathbb{P})} = |t - s|^H \quad (0 < H < 1), \qquad H = \tfrac{1}{2} \implies \bigl\langle B(t) - B(s),\, B(s) - B(r)\bigr\rangle_{L^2} = 0$$

> **Historical Footnote — Random Noise Revealed as a Smooth Infinite-Dimensional Right-Angle Spiral:** Sample paths of **Norbert Wiener's (1923)** Brownian motion look jagged and nowhere differentiable in physical space. Yet in 1940 **Andrey Kolmogorov** had a breathtaking geometric insight: viewed as a deterministic map $t \mapsto B(t) \in L^2(\Omega, \mathbb{P})$ into the Hilbert space of square-integrable random variables, Brownian motion is a **continuous Schoenberg helix with chord metric $\sqrt{|t - s|}$ that turns through a strict $90^\circ$ right angle at every single instant** (because disjoint increments are uncorrelated, $\mathbb{E}[(B_t - B_s)(B_s - B_r)] = 0$)! **von Neumann & Schoenberg (1941)** showed that $|t - s|^H$ embeds isometrically as a Hilbert helix if and only if $0 < H \le 1$, laying the exact metric foundation for **Benoit Mandelbrot & John Van Ness's (1968)** fractional Brownian motion.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`HilbertFlowModel.wiener-orthogonal-helix`](agda/src/Vol4InfiniteDim.agda)
  - **Lean 4 (Mathlib)** — [`wiener_orthogonal_increment_pythagoras`](lean/MathSpirals/Vol4InfiniteDim.lean), [`fbm_chord_shift_invariant`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`fbm_hurst_self_similarity`](lean/MathSpirals/Vol4InfiniteDim.lean)

---

### 23 · Quantum Unitary Evolution Spiral in ℓ²
**Erwin Schrödinger (1926) & Marshall Harvey Stone (1932)**

<p align="center"><img src="assets/spirals/23-quantum-unitary.svg" width="840" alt="23 Quantum Unitary Evolution Spiral"/></p>

$$|\psi(t)\rangle = e^{-i H t/\hbar}|\psi_0\rangle = \sum_{n=0}^{\infty} c_n e^{-i E_n t/\hbar}|n\rangle \in \ell^2(\mathbb{N}), \qquad \bigl\|\psi(t)\bigr\|_{\ell^2}^2 = \sum_{n=0}^{\infty} |c_n|^2$$

> **Historical Footnote — Stone's Theorem & the Helical Geometry of Quantum Dynamics:** Soon after **Erwin Schrödinger** formulated wave mechanics in 1926, **John von Neumann** (1929) cast quantum states into an abstract separable complex Hilbert space $\mathcal{H} \cong \ell^2(\mathbb{N})$. In 1932 **Marshall H. Stone** proved his celebrated representation theorem: every strongly continuous one-parameter unitary group $U(t) = e^{-iHt}$ is generated by a unique self-adjoint Hamiltonian $H$. Decomposed into energy eigenstates $|n\rangle$, a quantum state rotates simultaneously at frequencies $\omega_n = E_n / \hbar$ in countably infinitely many orthogonal complex planes—making every closed quantum system trace an **infinite-dimensional Schoenberg screw line** on the unit sphere of $\ell^2$!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`QuantumSpiralTheory.quantum-spiral-norm-conservation`](agda/src/Vol4InfiniteDim.agda) (inductive proof over arbitrarily many spectral modes)
  - **Lean 4 (Mathlib)** — [`quantum_spiral_norm_conserved`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`quantum_spiral_chord_stationary`](lean/MathSpirals/Vol4InfiniteDim.lean)

---

## Volume V · Lorentzian Spacetime & General Relativity

### 24 · Gödel Rotating Universe & Closed Timelike Curve (CTC)
**Kurt Gödel (1949)**

<p align="center"><img src="assets/spirals/24-godel-ctc.svg" width="840" alt="24 Godel Rotating Universe and Closed Timelike Curve"/></p>

$$ds^2 = -dt^2 - \frac{4}{\omega}\sinh^2\!\left(\frac{\omega r}{2}\right) dt\,d\phi + dr^2 + \frac{2}{\omega^2}\sinh^2\!\left(\frac{\omega r}{2}\right)\!\left(1 - \sinh^2\!\left(\frac{\omega r}{2}\right)\right) d\phi^2 + dz^2$$

$$g_{\phi\phi}(\omega, r) < 0 \quad \Longleftrightarrow \quad \sinh\!\left(\frac{\omega r}{2}\right) > 1 \quad \Longleftrightarrow \quad r > r_c = \frac{2}{\omega}\ln(1 + \sqrt{2})$$

> **Historical Footnote — Kurt Gödel's 70th-Birthday Gift to Albert Einstein:** At the Institute for Advanced Study in Princeton, logician **Kurt Gödel** and **Albert Einstein** walked home together nearly every day. For Einstein's 70th-birthday Festschrift in 1949 (*Reviews of Modern Physics*, *"An Example of a New Type of Cosmological Solutions of Einstein's Field Equations of Gravitation"*), Gödel unveiled an exact, homogeneous, dust-filled rotating universe with cosmological constant $\Lambda = -\omega^2$ that shocked the physics world.
>
> Because the entire matter distribution rotates with vorticity $\omega$, relativistic frame-dragging tilts future light cones progressively outward in the azimuthal direction $\partial_\phi$. At the **critical null horizon** $r_c = \frac{2}{\omega}\ln(1 + \sqrt{2})$, the light cone tips to $45^\circ$ so the circle of constant $(t_0, r_c, z_0)$ becomes a closed null curve ($g_{\phi\phi} = 0$). **For every radius $r > r_c$, $g_{\phi\phi}(r)$ flips sign from positive (spacelike) to strictly negative (timelike)**: simply flying forward along the spatial circle $\gamma(\phi) = (t_0, r, \phi, z_0)$ ($\phi \in S^1$) keeps the rocket strictly inside its local future light cone at every instant while returning it to the exact spacetime event from which it departed—a **Closed Timelike Curve (CTC)**! (Topologically, the closed CTC itself is $S^1$, while lifting to the universal cover $\phi \in \mathbb{R}$ or adding axial drift $z(s) = v_z s$ yields a Lorentzian **causal helix** generated by a rotational Killing flow, inspiring **Stephen Hawking's** 1992 Chronology Protection Conjecture.)

- **Formal Verification:**
  - **Agda (`--safe`)** — [`godel-ring-interval`](agda/src/Vol5GodelCTC.agda), [`godel-critical-horizon-null`](agda/src/Vol5GodelCTC.agda) & [`godel-ctc-timelike-theorem`](agda/src/Vol5GodelCTC.agda): `godelGφφ κω (1# +# δ) ≡ - (κω *# (δ +# sq δ))`
  - **Lean 4 (Mathlib)** — Complete real-analytic proof on $\mathbb{R}$ in [`Vol5GodelCTC.lean`](lean/MathSpirals/Vol5GodelCTC.lean):
    ```lean
    theorem godel_critical_horizon_is_null {ω : ℝ} (hω : 0 < ω) :
        godelGPhiPhi ω (godelCriticalRadius ω) = 0

    theorem godel_ctc_timelike_iff {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) :
        godelGPhiPhi ω r < 0 ↔ godelCriticalRadius ω < r
    ```

---

## Volume VI · Grand Unification & Dualities

*Theoretical Axis: **Felix Klein's Erlangen Program (1872)** $\times$ **Sophus Lie's One-Parameter Subgroups (1870s)** $\times$ **Abelian Harmonic Analysis (Bochner 1933 / von Neumann–Schoenberg 1941)***

Seemingly disparate spirals across dimensions—from ancient Greek geometry and sixteenth-century navigation to microwave engineering, Brownian noise, and relativistic time loops—are secretly **avatars of a single mathematical architecture** connected by four machine-verified bridges:

### Theorem Set I · Steiner–Magnus–Bellavitis Circle Inversion Duality
*Jakob Steiner (1824), Ludwig Immanuel Magnus (1831), Giusto Bellavitis (1836) & Jacob Bernoulli (1692)*

Under polar circle inversion $\iota : r \mapsto 1/r$ (an involution $\iota \circ \iota = \mathrm{id}$), the generalized power family $r = a\theta^{1/n}$ folds into exact dual pairs, while the logarithmic spiral is **self-dual**:

$$\text{Archimedean } (r = b\theta) \;\xleftrightarrow{\;\iota\;}\; \text{Hyperbolic } \left(r = \frac{b^{-1}}{\theta}\right), \qquad \text{Fermat } (r = a\sqrt{\theta}) \;\xleftrightarrow{\;\iota\;}\; \text{Lituus } \left(r = \frac{a^{-1}}{\sqrt{\theta}}\right)$$

$$\text{Logarithmic } \bigl(r = a e^{b\theta}\bigr) \;\xleftrightarrow{\;\iota\;}\; \text{Logarithmic } \bigl(r = a^{-1} e^{-b\theta}\bigr) \quad (\text{\emph{Eadem mutata resurgo}})$$

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`inversion-involution`, `archimedean-hyperbolic-duality`, `fermat-lituus-duality`, `logarithmic-self-duality`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`archimedean_hyperbolic_duality`, `fermat_lituus_duality`, `logarithmic_self_duality`).

---

### Theorem Set II · Halley–Möbius–Smith Stereographic & Conformal Bridge
*Edmond Halley (1696), August Ferdinand Möbius (1855) & Phillip H. Smith (1939)*

In 1696 (*Philosophical Transactions of the Royal Society*), astronomer **Edmond Halley** proved a jewel unifying 3D spherical navigation with 2D planar spirals: **projecting the 3D Spherical Loxodrome from the North Pole onto the equatorial plane yields the exact 2D Logarithmic Spiral!** Combined with Möbius's Cayley transform $\Gamma(z) = \frac{z-1}{z+1}$, four classic spirals collapse into one conformal equivalence class on the Riemann sphere $\mathbb{CP}^1 \cong S^2$:

$$\pi_N\!\bigl(\operatorname{sech}(k\theta)\cos\theta,\ \operatorname{sech}(k\theta)\sin\theta,\ \tanh(k\theta)\bigr) = \frac{\operatorname{sech}(k\theta)}{1 - \tanh(k\theta)}(\cos\theta,\, \sin\theta) = \bigl(e^{k\theta}\cos\theta,\ e^{k\theta}\sin\theta\bigr)$$

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`halley-stereographic-loxodrome-bridge`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`sech_div_one_sub_tanh`, `halley_loxodrome_projects_to_logarithmic_spiral`).

---

### Theorem Set III · Ernesto Cesàro's Intrinsic Curvature Spectrum
*Ernesto Cesàro (1896, Lezioni di geometria intrinseca)*

Parameterizing planar and cylindrical curves intrinsically by arc length $s$, **Ernesto Cesàro** showed that varying a single power exponent $m \in \mathbb{Z}$ in $\kappa(s) = a \cdot s^m$ interpolates across three classical worlds:

$$\kappa(s) = a \cdot s^m \quad \Longrightarrow \quad \begin{cases} m = 0 & : \kappa(s) = a \quad (\text{Circle in 2D / Circular Helix in 3D}) \\ m = +1 & : \kappa(s) = a s \quad (\text{Euler / Cornu Clothoid}) \\ m = -1 & : \kappa(s) \cdot s = a \quad (\text{Logarithmic Spiral}) \end{cases}$$

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`cesaroCurvature`, `cesaro-m0-constant`, `cesaro-m1-is-clothoid`, `cesaro-mNeg1-scale-invariant`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`cesaro_spectrum_classification`).

---

### Theorem Set IV · Poincaré–Klein–Lie–Schoenberg Universal Covering & Group-Orbit Unification
*Felix Klein (1872), Sophus Lie (1870s), Henri Poincaré (1895) & John von Neumann–I. J. Schoenberg (1941)*

At the highest level of abstraction, every spiral with homogeneous symmetry rests on two pillars:
1. **Homotopy Backbone (verified in Arend 1.10 HoTT):** Unrolling the circle $S^1$ into its universal covering space $p : E \to S^1$ creates a **contractible infinite helix** ([`universalHelixContr`](arend/src/UniversalCover.ard)) whose deck transformations generate $\Omega(S^1) = \mathbb{Z}$ ([`FundamentalGroup_S1`](arend/src/UniversalCover.ard)), while product coverings classify toroidal knots via $\Omega(T^2) = \mathbb{Z} \times \mathbb{Z}$ ([`torusSpiral_bidegree`](arend/src/TorusWinding.ard)).
2. **Erlangen–Lie Orbit Backbone (verified across Arend, Agda & Lean 4):** Every homogeneous spiral is an orbit $\gamma(t) = \Phi(t) \cdot x_0$ of a one-parameter symmetry flow $\Phi(t + s) = \Phi(t) \circ \Phi(s)$, differing only in the ambient geometry and metric signature:
   - $\operatorname{Sim}(2)$ similarity group on $\mathbb{R}^2$ $\longrightarrow$ **Logarithmic & Golden Spirals** (Vol. I)
   - $SE(3)$ Euclidean screw group on $\mathbb{R}^3$ $\longrightarrow$ **Circular & DNA Double Helices** (Vol. II)
   - $SO(2k) \times \mathbb{R}_{>0}^k$ on $\mathbb{R}^{2k}$ / $S^3$ $\longrightarrow$ **Multi-Frequency Lie & Hopf Spirals** (Vol. III)
   - $U(\mathcal{H})$ unitary group on infinite-dimensional $\mathcal{H}$ $\longrightarrow$ **Schoenberg, Wiener & Quantum Helices** (Vol. IV)
   - Rotational Killing isometry on Lorentzian $\mathcal{M}^{3,1}$ $(-,+,+,+)$ $\longrightarrow$ **Gödel Causal Helices & CTCs** (Vol. V)

- **Verified in:** [`IsometricHelix.ard`](arend/src/IsometricHelix.ard) (`orbitToScrewLine`), [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`ErlangenGroupFlow`, `logSpiralErlangenFlow`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`ErlangenOneParamAction`, `complexSim2Flow`).

---

### Epilogue · From the Erlangen Program Toward the Langlands Horizon

While the structural unification of geometric spirals belongs directly to **Felix Klein's Erlangen Program (1872)** (*geometry as invariants of transformation groups*) rather than **Robert Langlands's Program (1967)** (*reciprocity between Galois representations and automorphic forms on reductive groups*), the two grand programs touch along two fertile mathematical borderlands present in this museum:

1. **Abelian Harmonic Analysis ($GL_1$ Characters):** In Volume IV, **von Neumann and Schoenberg's** spectral theorem decomposes every infinite-dimensional Hilbert helix into elementary helical characters $\chi_\omega(t) = e^{i\omega t} : \mathbb{R} \to U(1) \cong GL_1(\mathbb{C})$ via **Salomon Bochner's** Pontryagin duality on locally compact abelian groups. Viewed from modern representation theory, this Fourier–Bochner decomposition is the commutative **$GL_1$ prototype** of the non-abelian harmonic analysis on $GL_n(\mathbb{A})$ that powers the analytic side of the Langlands Program.
2. **Quadratic Prime Diagonals & Dirichlet / Hecke $L$-Functions:** In Exhibit #10, **Stanisław Ulam's** prime-rich diagonals correspond to binary quadratic polynomials $f(n) = 4n^2 + bn + c$ (and **Euler's** $n^2 + n + 41$, discriminant $D = 1 - 164 = -163$). Why does $n^2 + n + 41$ produce primes so relentlessly? By the ** Stark–Heegner Theorem**, $\mathbb{Q}(\sqrt{-163})$ is the largest imaginary quadratic field of **class number $h(-163) = 1$** (unique prime factorization!), and the asymptotic prime density along Ulam's diagonals is governed via the **Bateman–Horn / Hardy–Littlewood heuristic** by infinite Euler products tied to **Dirichlet quadratic $L$-functions $L(s, \chi_D)$**—the foundational 1-dimensional automorphic $L$-functions of class field theory and the Langlands correspondence.

---

## Repository Layout

```text
math-spirals/
├── README.md                        # Encyclopedia exhibition hall (English + LaTeX + 3-language formal math)
├── LICENSE
├── .github/workflows/
│   ├── agda.yml                     # Green-light CI #1: Agda 2.8 (--safe) + 25-SVG regeneration check
│   ├── arend.yml                    # Green-light CI #2: Arend 1.10 HoTT topology verification
│   └── lean.yml                     # Green-light CI #3: Lean 4.8 + Mathlib real-analysis & relativity build
├── assets/spirals/                  # 25 animated museum SVGs emitted directly by Agda (`00` .. `24`)
├── agda/                            # Agda 2.8 (--safe --without-K, zero postulates)
│   ├── MathSpirals.agda-lib
│   ├── emit-svgs.js                 # Thin I/O writer outputting Agda's compiled `allSvgFiles` strings
│   └── src/
│       ├── Core/Prelude.agda        # Constructive commutative rings, trig/hyperbolic axioms, metadata records
│       ├── Vol1Planar.agda          # Exhibits 01–11 definitions, constructive theorems & discovery history
│       ├── Vol2Space.agda           # Exhibits 12–18 3D helices, spherical loxodrome, torus, DNA, superhelix
│       ├── Vol3HigherDim.agda       # Exhibits 19–20 ℝ^{2k} Lie orbits & S³ Hopf fibration
│       ├── Vol4InfiniteDim.agda     # Exhibits 21–23 Hilbert screw lines, Wiener L² & quantum l² conservation
│       ├── Vol5GodelCTC.agda        # Exhibit 24 Gödel metric tensor & supercritical CTC sign-flip proof
│       ├── Vol6Unification.agda     # Inversive dualities, Halley bridge, Cesàro spectrum, Erlangen flows
│       └── Render/                  # Pure --safe Agda SVG layout, word-wrapping & animation engine
├── arend/                           # Arend 1.10 (pure HoTT, zero external dependencies)
│   ├── arend.yaml
│   └── src/
│       ├── HoTTFoundation.ard       # Path groupoid, dependent transport, `pathOver`, `iso` univalence
│       ├── UniversalCover.ard       # Contractible universal covering helix E → S¹, deck shifts, Ω(S¹) = ℤ
│       ├── TorusWinding.ard         # T² ≃ S¹ × S¹, (p, q)-toroidal spirals, exact bidegree Ω(T²) = ℤ × ℤ
│       ├── HopfSpiral.ard           # Coherent S¹ H-space phase multiplication & Hopf fiber winding charge
│       └── IsometricHelix.ard       # Erlangen–Lie 1-parameter orbits & von Neumann–Schoenberg screw lines
└── lean/                            # Lean 4.8.0 + Mathlib v4.8.0
    ├── lean-toolchain
    ├── lakefile.lean
    ├── MathSpirals.lean
    └── MathSpirals/
        ├── Vol1Planar.lean          # Real derivatives, golden ratio φ² = φ+1, Smith Chart over ℂ
        ├── Vol2Space.lean           # Frenet speed/curvature/torsion, Lancret via HasDerivAt, DNA chord law
        ├── Vol3HigherDim.lean       # ℝ^{2k} Lie group law & Hopf sphere-to-sphere identity over ℂ²
        ├── Vol4InfiniteDim.lean     # Arbitrary `InnerProductSpace` Schoenberg & Wiener helices, quantum ℓ²
        ├── Vol5GodelCTC.lean        # Real-analytic proof of g_φφ(ω, r) < 0 ↔ r > (2/ω)ln(1 + √2)
        └── Vol6Unification.lean     # Circle inversion dualities, Halley's S² → ℝ² theorem, Erlangen flows
```

---

## Reproducing Formal Verification & Regenerating SVGs Locally

```bash
# 1. Agda 2.8: Verify all volumes under --safe --without-K & regenerate all 25 animated SVGs
cd agda
agda --js --js-cjs --compile-dir=_build src/MathSpirals.agda
node emit-svgs.js

# 2. Arend 1.10: Verify Homotopy Type Theory spiral topology (< 1 second)
cd ../arend
java -jar Arend.jar arend.yaml

# 3. Lean 4.8 + Mathlib: Fetch precompiled Mathlib cache & verify real-analysis / Gödel CTC theorems
cd ../lean
lake exe cache get
lake build
```
