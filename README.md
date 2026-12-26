<div align="center">

# Spirals of Erlangen

### *A Formal Atlas of Mathematical Spirals: From Classical Geometry & Klein's Erlangen Program to Non-Archimedean Solenoids, Metamathematical Strange Loops & the Langlands Sanctuary*

[![Agda 2.8 (--safe & SVG Engine)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/agda.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/agda.yml)
[![Arend 1.10 (HoTT Topology)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/arend.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/arend.yml)
[![Lean 4.8 (Mathlib Analysis)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/lean.yml/badge.svg)](https://github.com/AccessNotEssence/spirals-of-erlangen/actions/workflows/lean.yml)

</div>

> "Musica est exercitium arithmeticae occultum nescientis se numerare animi."
> **"Music is a hidden arithmetic exercise of the soul, which does not know that it is counting."**
> — Gottfried Wilhelm Leibniz, letter to Christian Goldbach (April 17, 1712)

<p align="center"><img src="assets/spirals/00-leibniz-overture.svg" width="960" alt="Overture 00 — Leibniz Epigraph Discrete Fourier Transform Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-00"><b>🔊 Listen (Overture #00)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-00.mp3"><code>spiral-00.mp3</code></a> &ensp;—&ensp; <i>91-character ASCII sequence &amp; Discrete Fourier Transform epicycle overtone chord of Leibniz's 1712 epigraph</i></p>

<p align="center"><img src="assets/spirals/00-unification-map.svg" width="960" alt="Grand Unification of Mathematical Spirals (Vol. I – IX)"/></p>

<p align="center"><b>🏛️ Interactive Gallery &amp; Audio Sanctuary:</b> <a href="https://accessnotessence.github.io/spirals-of-erlangen/"><b>Open Live Web Exhibition (41 Native Audio Tracks + Animated SVGs + KaTeX)</b></a></p>

---

## Architecture: Code Is Proof, Proof Is Animation (*Single Source of Truth*)

This repository is a zero-frontend, self-contained **formal museum of canonical mathematical spirals and unifying symmetry & topology theorems**, formalized simultaneously across three complementary proof assistants with **100% zero `sorry`, zero `postulate`, and zero custom axioms**:

| Proof Assistant | Mathematical Role | Verified Scope in This Repository |
| :--- | :--- | :--- |
| **[Agda 2.8](agda/src/MathSpirals.agda)** (`--safe --without-K`) | **Constructive Algebra, Metamathematics, L-Series & Dynamic SVG Engine** | Typed algebraic & constructive invariants across Volumes I–IX (zero postulates): Noether helical momentum, Heisenberg Nil holonomy, GL(2, ℤ) continued-fraction matrices, Lamé L<sup>p</sup> shells, p-adic towers, Pascal mod 2 & Sierpiński Arrowhead L-system scaling, constructive Separable ⟹ CCC, **Cantor's pairing bijection ℕ × ℕ ≃ ℕ**, **Lawvere's Fixed-Point Theorem**, 90° Taylor robotic-arm orthogonality, χ<sub>4</sub> Dirichlet periodicity, constructive elliptic point counts #E(𝔽<sub>p</sub>), and Satake GL<sub>2</sub> Euler factorization, **plus** the pure functional SVG renderer ([`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)) compiled via `agda --js` to emit every animated SVG exhibit directly from the formal catalog. |
| **[Arend 1.10](arend/src/MathSpirals.ard)** (HoTT) | **Homotopy, Covering-Space, Thurston Nil & Solenoid Topology** | First-principles Higher Inductive Types for S¹, T², S² = ΣS¹, and S³ = ΣS²: contractibility & simple connectivity of the **Universal Covering Helix** E → S¹, Ω(S¹) = ℤ, Ω(T²) = ℤ × ℤ, S³ meridian contraction, **Thurston's Heisenberg Nil non-abelian spiral group** ([`ThurstonNilTopology.ard`](arend/src/ThurstonNilTopology.ard)), and the **Vietoris–van Dantzig p-adic Solenoid inverse-limit tower** ([`PadicSolenoid.ard`](arend/src/PadicSolenoid.ard)). |
| **[Lean 4.8 + Mathlib](lean/MathSpirals.lean)** (`v4.8.0`) | **Real/Complex Analysis, Analytic Number Theory, Set Theory, Dynamics & General Relativity** | Real & partial derivatives (`HasDerivAt`), Mathlib `riemannZeta` critical-line reflection & η-series zero equivalence, Berry–Goldberg Curlicue SL(2, ℤ) periodicity, Sacks prime spiral, Stuart–Landau limit cycles, Gödel CTCs, **Kerr black hole ergospheres** (r<sub>+</sub> &lt; r &lt; r<sub>E</sub>(θ) ⟹ g<sub>tt</sub> &gt; 0), Beltrami ABC eigenflows, **Emmy Noether's helical conservation**, **Klein Sails** in GL(2, ℤ), **Gabriel Lamé's Fibonacci Euclidean bound**, **p-adic ultrametric isosceles triangles** on ℚ<sub>p</sub>, **Lucas–Kummer mod 2 carry-free theorem**, **Suslin's Separable ⟹ CCC horizon**, **Cantor–Gödel–Lawvere diagonalization**, **Euler–Taylor `HasSum` & local vanishing order**, **Dirichlet `LSeries` convolution**, **congruent-curve Frobenius traces & BSD Rank `Prop`**, and **Satake GL<sub>2</sub> Euler factors & Langlands Reciprocity `Prop`**. |

---

## Table of Contents

- **[Volume I · Planar & Complex Spirals (Exhibits #01 – #11)](#volume-i--planar--complex-spirals)**
  - [01 · Archimedean Spiral](#01--archimedean-spiral) · [02 · Fermat's Parabolic Spiral](#02--fermats-parabolic-spiral) · [03 · Hyperbolic Spiral](#03--hyperbolic-spiral) · [04 · Lituus Spiral](#04--lituus-spiral) · [05 · Logarithmic Spiral (*Spira Mirabilis*)](#05--logarithmic-spiral-spira-mirabilis) · [06 · Golden & Fibonacci Spiral](#06--golden--fibonacci-spiral) · [07 · Euler / Cornu Spiral (Clothoid)](#07--euler--cornu-spiral-clothoid) · [08 · Cotes's Central-Force Spiral](#08--cotess-central-force-spiral) · [09 · Spiral of Theodorus](#09--spiral-of-theodorus) · [10 · Ulam Prime Spiral](#10--ulam-prime-spiral) · [11 · Möbius Loxodromic Spiral & Smith Chart](#11--möbius-loxodromic-spiral--smith-chart)
- **[Volume II · 3D Space Spirals & Helices (Exhibits #12 – #18)](#volume-ii--3d-space-spirals--helices)**
  - [12 · Circular Helix](#12--circular-helix) · [13 · Generalized Helix (Lancret Curve)](#13--generalized-helix-lancret-curve) · [14 · Spherical Loxodrome (Rhumb Line)](#14--spherical-loxodrome-rhumb-line) · [15 · Conical Spiral](#15--conical-spiral) · [16 · (p, q)-Toroidal Spiral & Torus Knot](#16--p-q-toroidal-spiral--torus-knot) · [17 · DNA Antiparallel Double Helix](#17--dna-antiparallel-double-helix) · [18 · Superhelix (Coiled Coil)](#18--superhelix-coiled-coil)
- **[Volume III · Higher-Dimensional Spirals: ℝ<sup>2k</sup> & S³ (Exhibits #19 – #20)](#volume-iii--higher-dimensional-spirals)**
  - [19 · Multi-Frequency Lie Orbit Spiral](#19--multi-frequency-lie-orbit-spiral) · [20 · Hopf Fibration Spiral on S³](#20--hopf-fibration-spiral-on-s³)
- **[Volume IV · Infinite-Dimensional Hilbert-Space Spirals (Exhibits #21 – #23)](#volume-iv--infinite-dimensional-hilbert-space-spirals)**
  - [21 · Hilbert Space Screw Line (von Neumann–Schoenberg Helix)](#21--hilbert-space-screw-line-von-neumannschoenberg-helix) · [22 · Wiener & Fractional Brownian Helix in L²(Ω)](#22--wiener--fractional-brownian-helix-in-l²ω) · [23 · Quantum Unitary Evolution Spiral in ℓ²](#23--quantum-unitary-evolution-spiral-in-ℓ²)
- **[Volume V · Lorentzian Spacetime & General Relativity (Exhibit #24)](#volume-v--lorentzian-spacetime--general-relativity)**
  - [24 · Gödel Rotating Universe & Closed Timelike Curve (CTC)](#24--gödel-rotating-universe--closed-timelike-curve-ctc)
- **[Volume VI · Grand Unification & Dualities](#volume-vi--grand-unification--dualities)**
  - [Theorem Set I · Steiner–Magnus–Bellavitis Circle Inversion Duality](#theorem-set-i--steinermagnusbellavitis-circle-inversion-duality)
  - [Theorem Set II · Halley–Möbius–Smith Stereographic & Conformal Bridge](#theorem-set-ii--halleymöbiussmith-stereographic--conformal-bridge)
  - [Theorem Set III · Ernesto Cesàro's Intrinsic Curvature Spectrum](#theorem-set-iii--ernesto-cesàros-intrinsic-curvature-spectrum)
  - [Theorem Set IV · Poincaré–Klein–Lie–Schoenberg Universal Covering & Group-Orbit Unification](#theorem-set-iv--poincarékleinlieschoenberg-universal-covering--group-orbit-unification)
  - [Theorem Set V · Emmy Noether's Symmetry–Conservation Theorem (Rotational & Helical Momentum)](#theorem-set-v--emmy-noethers-symmetryconservation-theorem-rotational--helical-momentum)
  - [Theorem Set VI · Poincaré–Thurston Topological Boundary & Heisenberg Nil Helices](#theorem-set-vi--poincaréthurston-topological-boundary--heisenberg-nil-helices)
  - [Interlude · Bridge from the Erlangen Program Toward the Langlands Sanctuary](#interlude--bridge-from-the-erlangen-program-toward-the-langlands-sanctuary)
- **[Volume VII · Beyond Erlangen: Zeta Zeros, Gauss Fractals, Limit Cycles, Black Holes & Fluid Helices (Exhibits #25 – #30)](#volume-vii--beyond-erlangen)**
  - [25 · Riemann ζ Critical-Line Spiral & Dirichlet Partial Sums](#25--riemann-ζ-critical-line-spiral--dirichlet-partial-sums) · [26 · Curlicue Fractal (Incomplete Gauss-Sum Spiral)](#26--curlicue-fractal-incomplete-gauss-sum-spiral) · [27 · Sacks Prime Spiral](#27--sacks-prime-spiral) · [28 · Poincaré–Bendixson Limit-Cycle Spiral](#28--poincarébendixson-limit-cycle-spiral) · [29 · Kerr Rotating Black Hole Ergosphere & Frame-Dragging](#29--kerr-rotating-black-hole-ergosphere--frame-dragging) · [30 · Beltrami Helical Flow (ABC Chaotic Streamlines)](#30--beltrami-helical-flow-abc-chaotic-streamlines)
- **[Volume VIII · Arithmetic, Non-Archimedean & Metamathematical Horizons (Exhibits #31 – #36)](#volume-viii--arithmetic-non-archimedean--metamathematical-horizons)**
  - [31 · Klein Sails & Caroline Series — Continued Fractions as Hyperbolic Spirals](#31--klein-sails--caroline-series--continued-fractions-as-hyperbolic-spirals) · [32 · Lamé's Theorem & the Lᵖ Superellipse Spiral](#32--lamés-theorem--the-lᵖ-superellipse-spiral) · [33 · The p-adic Solenoid & Non-Archimedean Ultrametric Spiral](#33--the-p-adic-solenoid--non-archimedean-ultrametric-spiral) · [34 · Sierpiński Arrowhead Curve & Pascal's Triangle mod 2](#34--sierpiński-arrowhead-curve--pascals-triangle-mod-2) · [35 · Suslin Tree & the Countable Chain Condition (ccc) Horizon](#35--suslin-tree--the-countable-chain-condition-ccc-horizon) · [36 · Gödel Numbering, Cantor Pairing & the Lawvere Strange Loop](#36--gödel-numbering-cantor-pairing--the-lawvere-strange-loop)
- **[Volume IX · The Langlands Sanctuary: Analytic Number Theory & Grand Unification (Exhibits #37 – #40)](#volume-ix--the-langlands-sanctuary-analytic-number-theory--grand-unification)**
  - [37 · Taylor Expansion — The Microscopic Spiral Generator](#37--taylor-expansion--the-microscopic-spiral-generator) · [38 · Dirichlet Series — The Universal Spiral Engine of L-Functions](#38--dirichlet-series--the-universal-spiral-engine-of-l-functions) · [39 · The Birch and Swinnerton-Dyer Conjecture — Elliptic Curve L(E, s) at the Eye of the Storm](#39--the-birch-and-swinnerton-dyer-conjecture--elliptic-curve-le-s-at-the-eye-of-the-storm) · [40 · Langlands L-Functions & Modularity — The Grand Unification Horizon](#40--langlands-l-functions--modularity--the-grand-unification-horizon)
- **[Epilogue · Across Twenty-Three Centuries — From Syracuse's Sand to the Langlands Sanctuary](#epilogue--across-twenty-three-centuries--from-syracuses-sand-to-the-langlands-sanctuary)**
- **[Reproducing Formal Verification, Axiom Audit & Regenerating SVGs Locally](#reproducing-formal-verification-axiom-audit--regenerating-svgs-locally)**

---

## Volume I · Planar & Complex Spirals

### 01 · Archimedean Spiral
**Conon of Samos & Archimedes of Syracuse (c. 225 BC)**

<p align="center"><img src="assets/spirals/01-archimedean.svg" width="840" alt="01 Archimedean Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-01"><b>🔊 Listen (#01)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-01.mp3"><code>spiral-01.mp3</code></a> &ensp;—&ensp; <i>Uniform linear radial pitch glide & constant-turn harmonic spacing</i></p>


<div align="center"><b>r(θ) = a + bθ &emsp; r(θ + 2π) − r(θ) = 2πb &emsp; dr / dθ = b</b></div>

> **Historical Footnote — Antiquity's Kinematic Curve:** First conceived by **Conon of Samos** and sent as an unsolved challenge to **Archimedes of Syracuse**, who devoted his masterpiece *On Spirals* (*Περὶ ἑλίκων*, c. 225 BC) to its properties. By combining uniform radial motion along a ray with uniform rotation of the ray, Archimedes used the method of exhaustion to prove that the area swept in the first turn equals one-third of the enclosing circle ((1/3)π(2πb)²) and constructed its subtangent to **rectify the circle** and **trisect arbitrary angles**.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`Vol1Planar.PlanarTheory.archimedean-turn-spacing`](agda/src/Vol1Planar.agda): `archimedeanR a b (θ +# 2π#) -# archimedeanR a b θ ≡ b *# 2π#`
  - **Lean 4 (Mathlib)** — [`archimedean_turn_separation`](lean/MathSpirals/Vol1Planar.lean) & [`archimedean_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean): `HasDerivAt (archimedeanR a b) b θ`

---

### 02 · Fermat's Parabolic Spiral
**Pierre de Fermat (1636)**

<p align="center"><img src="assets/spirals/02-fermat.svg" width="840" alt="02 Fermat's Parabolic Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-02"><b>🔊 Listen (#02)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-02.mp3"><code>spiral-02.mp3</code></a> &ensp;—&ensp; <i>Square-root parabolic pitch expansion with golden-angle stereo phyllotaxis</i></p>


<div align="center"><b>r² = a²θ &emsp; ⟺ &emsp; r<sub>±</sub>(θ) = ±a√θ &emsp; r²(θ + Δθ) − r²(θ) = a²Δθ</b></div>

> **Historical Footnote — From Mersenne's Salon to Sunflower Phyllotaxis:** In a letter of June 3, 1636 to **Marin Mersenne**, **Pierre de Fermat** asked what happens when the ordinate-squared law y² = px of Apollonius's parabola is transplanted from Cartesian to polar coordinates. Because successive turns sweep equal annular areas (π r<sub>k+1</sub>² − π r<sub>k</sub>² = const), **Helmut Vogel (1979)** proved that nature packs sunflower florets along a discrete Fermat spiral stepped by the golden angle 2π / φ² ≈ 137.508°.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`fermat-central-symmetry`](agda/src/Vol1Planar.agda) & [`fermat-annular-area`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`fermat_branches_satisfy_parabolic_eq`](lean/MathSpirals/Vol1Planar.lean) & [`fermat_annular_sweep`](lean/MathSpirals/Vol1Planar.lean)

---

### 03 · Hyperbolic Spiral
**Pierre Varignon (1704) & Johann Bernoulli (1710)**

<p align="center"><img src="assets/spirals/03-hyperbolic.svg" width="840" alt="03 Hyperbolic Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-03"><b>🔊 Listen (#03)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-03.mp3"><code>spiral-03.mp3</code></a> &ensp;—&ensp; <i>Hyperbolic reciprocal pitch descent gliding inward from asymptotic overtones</i></p>


<div align="center"><b>r(θ) = a / θ &emsp; r(θ)·θ = a &emsp; lim<sub>θ → 0⁺</sub> y(θ) = lim<sub>θ → 0⁺</sub> a·(sin θ / θ) = a</b></div>

> **Historical Footnote — The Spiral Born at Infinity:** Presented by **Pierre Varignon** to the Paris Academy of Sciences in 1704 as part of a systematic treatise on generalized polar curves r = aθ<sup>k</sup>, and analyzed dynamically by **Johann Bernoulli** (1710–1713). Unlike Archimedes' spiral, which starts at the pole, the hyperbolic spiral glides inward from a finite horizontal asymptote y = a at θ → 0⁺ and winds infinitely many times around the origin as θ → ∞.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`hyperbolic-product-invariant`](agda/src/Vol1Planar.agda) & [`archimedean-hyperbolic-duality`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`hyperbolic_polar_product`](lean/MathSpirals/Vol1Planar.lean) & [`hyperbolic_asymptote_slope`](lean/MathSpirals/Vol1Planar.lean) (`HasDerivAt (fun θ => a * sin θ) a 0`)

---

### 04 · Lituus Spiral
**Roger Cotes (1722) & Colin Maclaurin (1722)**

<p align="center"><img src="assets/spirals/04-lituus.svg" width="840" alt="04 Lituus Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-04"><b>🔊 Listen (#04)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-04.mp3"><code>spiral-04.mp3</code></a> &ensp;—&ensp; <i>Constant-sector-area inverse-root pitch taper</i></p>


<div align="center"><b>r²θ = a² &emsp; ⟺ &emsp; r(θ) = a / √θ &emsp; Sector Area(0, θ) = (1/2) r²θ = a² / 2</b></div>

> **Historical Footnote — The Roman Augur's Staff:** Discovered by Newton's brilliant young collaborator **Roger Cotes** in *Harmonia Mensurarum* (published posthumously in 1722 by Robert Smith) as the curve whose circular sector bounded by the radius vector and polar axis maintains constant area a² / 2. **Colin Maclaurin** christened it *Lituus* in 1722 after the curved divination wand carried by ancient Roman augurs and cavalry trumpeters.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`lituus-sector-invariant`](agda/src/Vol1Planar.agda) & [`fermat-lituus-duality`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`lituus_sector_invariant`](lean/MathSpirals/Vol1Planar.lean): `lituusR a θ ^ 2 * θ = a ^ 2`

---

### 05 · Logarithmic Spiral (*Spira Mirabilis*)
**René Descartes (1638), Evangelista Torricelli (1645) & Jacob Bernoulli (1692)**

<p align="center"><img src="assets/spirals/05-logarithmic.svg" width="840" alt="05 Logarithmic Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-05"><b>🔊 Listen (#05)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-05.mp3"><code>spiral-05.mp3</code></a> &ensp;—&ensp; <i>Equiangular self-similar geometric overtone cascade (Spira Mirabilis)</i></p>


<div align="center"><b>r(θ) = a e<sup>bθ</sup> &emsp; r(θ + α) = e<sup>bα</sup> r(θ) &emsp; r'(θ) / r(θ) = b = cot ψ</b></div>

> **Historical Footnote — *"Eadem mutata resurgo"*:** **René Descartes** first encountered the equiangular spiral in 1638 while studying curves cutting all radial rays at a constant angle ψ. **Evangelista Torricelli** astonished seventeenth-century Europe in 1645 by proving that despite making infinitely many turns into the origin, its total arc length to the pole is **finite**. Captivated that the curve reproduces itself under scaling, inversion, evolute, pedal, and caustic transformations, **Jacob Bernoulli** (1692) named it *Spira Mirabilis* and requested it on his Basel tombstone with the motto *"Eadem mutata resurgo"* (*"Though changed, I arise the same"*—ironically, the stonemason carved an Archimedean spiral by mistake!).

- **Formal Verification:**
  - **Agda (`--safe`)** — [`logarithmic-self-similarity`](agda/src/Vol1Planar.agda) & [`logSpiralErlangenFlow`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`logarithmic_self_similarity`](lean/MathSpirals/Vol1Planar.lean) & [`logarithmic_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean)

---

### 06 · Golden & Fibonacci Spiral
**Leonardo of Pisa / Fibonacci (1202) & Jacques Philippe Marie Binet (1843)**

<p align="center"><img src="assets/spirals/06-golden-fibonacci.svg" width="840" alt="06 Golden and Fibonacci Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-06"><b>🔊 Listen (#06)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-06.mp3"><code>spiral-06.mp3</code></a> &ensp;—&ensp; <i>Golden-ratio φ harmonic intervals in self-similar quarter-turn bloom</i></p>


<div align="center"><b>F<sub>n+2</sub> = F<sub>n+1</sub> + F<sub>n</sub> &emsp; φ = (1 + √5) / 2 &emsp; φ² = φ + 1 &emsp; r(θ + π/2) = φ · r(θ)</b></div>

> **Historical Footnote — Discrete Tiling Meets Continuous Self-Similarity:** **Leonardo of Pisa (Fibonacci)** introduced the sequence 1, 1, 2, 3, 5, 8, 13, … in *Liber Abaci* (1202). By **Johannes Kepler's** observation (1611) and **Jacques Binet's** closed-form formula (1843), consecutive ratios F<sub>n+1</sub> / F<sub>n</sub> converge to the golden ratio φ. Tiling squares of side F<sub>n</sub> in a whirling rectangle and inscribing quarter-circles yields the discrete Fibonacci spiral, which converges exponentially to the unique logarithmic spiral expanding by φ every quarter turn (π/2).

- **Formal Verification:**
  - **Agda (`--safe`)** — [`fib`](agda/src/Vol1Planar.agda) & [`golden-half-turn-recurrence`](agda/src/Vol1Planar.agda): `(sq φ ≡ φ +# 1#) → φ *# (φ *# r₀) ≡ (φ *# r₀) +# r₀`
  - **Lean 4 (Mathlib)** — [`goldenRatio_sq`](lean/MathSpirals/Vol1Planar.lean) & [`goldenSpiral_quarter_turn`](lean/MathSpirals/Vol1Planar.lean)

---

### 07 · Euler / Cornu Spiral (Clothoid)
**Jacob Bernoulli (1694), Leonhard Euler (1744), Augustin-Jean Fresnel (1818) & Marie Alfred Cornu (1874)**

<p align="center"><img src="assets/spirals/07-euler-clothoid.svg" width="840" alt="07 Euler Cornu Clothoid"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-07"><b>🔊 Listen (#07)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-07.mp3"><code>spiral-07.mp3</code></a> &ensp;—&ensp; <i>Quadratic Fresnel phase modulation mirroring linear curvature κ(s) = s</i></p>


<div align="center"><b>(C(s), S(s)) = (∫<sub>0</sub><sup>s</sup> cos(a t² / 2) dt, ∫<sub>0</sub><sup>s</sup> sin(a t² / 2) dt) &emsp; κ(s) = dψ / ds = a · s</b></div>

> **Historical Footnote — Four Independent Discoveries Across Mechanics, Optics & Railways:** Few curves boast a richer pedigree: **Jacob Bernoulli** (1694) wrote down its differential equation when asking what pre-curved elastic spring bends flat under a tip load; **Leonhard Euler** (1744, *Methodus inveniendi*) derived its analytic series and discovered its asymptotic foci in 1781; **Augustin-Jean Fresnel** (1818) reinvented the exact same integrals to explain wave diffraction past a knife-edge; **Marie Alfred Cornu** (1874) plotted the double-vortex diagram for optical phase interference; and **Arthur Talbot** (1890s) made it the universal highway and high-speed railway transition curve because linear curvature κ(s) = as prevents sudden lateral jerk!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`clothoid-inflection-at-origin`](agda/src/Vol1Planar.agda), [`clothoid-antisymmetry`](agda/src/Vol1Planar.agda), and 70-point midpoint Fresnel quadrature in [`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)
  - **Lean 4 (Mathlib)** — [`clothoid_curvature_hasDerivAt`](lean/MathSpirals/Vol1Planar.lean) (`HasDerivAt (clothoidTangentAngle a) (a * s) s`) & [`clothoid_fresnel_unit_speed`](lean/MathSpirals/Vol1Planar.lean)

---

### 08 · Cotes's Central-Force Spiral
**Isaac Newton (1687) & Roger Cotes (1722)**

<p align="center"><img src="assets/spirals/08-cotes.svg" width="840" alt="08 Cotes's Central-Force Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-08"><b>🔊 Listen (#08)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-08.mp3"><code>spiral-08.mp3</code></a> &ensp;—&ensp; <i>Inverse-cube central-force cosh / exp orbital harmonic triad</i></p>


<div align="center"><b>F(r) = −μ / r³ &emsp; ⟹ &emsp; d²u / dθ² + (1 − k²) u = 0 &emsp; (u = 1 / r)</b></div>

> **Historical Footnote — Orbits on the Razor's Edge of Collapse:** In Book I, Proposition IX of the *Principia* (1687), **Isaac Newton** asked what central force law allows a body to spiral inward along a logarithmic spiral—finding an inverse-cube force F ∝ −1 / r³. Extending Newton's analysis in *Harmonia Mensurarum* (1722), **Roger Cotes** solved the full Binet orbital equation across all angular-momentum regimes, uncovering **five orbital species** (epispirals 1/r = A cos kθ, hyperbolic spirals 1/r = Aθ, Poinsot/cosh spirals 1/r = A cosh kθ, sinh spirals 1/r = A sinh kθ, and the critical logarithmic spiral)—later appearing in relativistic Schwarzschild photon capture and quantum 1/r² Efimov fall-to-the-center potentials.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`cotes-critical-threshold`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`cotes_cos_binet_first_deriv`](lean/MathSpirals/Vol1Planar.lean) & [`cotes_cos_binet_second_deriv`](lean/MathSpirals/Vol1Planar.lean)

---

### 09 · Spiral of Theodorus
**Theodorus of Cyrene (c. 5th century BC) & Philip J. Davis (1993)**

<p align="center"><img src="assets/spirals/09-theodorus.svg" width="840" alt="09 Spiral of Theodorus"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-09"><b>🔊 Listen (#09)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-09.mp3"><code>spiral-09.mp3</code></a> &ensp;—&ensp; <i>Discrete √n Pythagorean triangle crystalline plucks</i></p>


<div align="center"><b>r<sub>1</sub> = 1 &emsp; r<sub>n+1</sub>² = r<sub>n</sub>² + 1 ⟹ r<sub>n</sub> = √n &emsp; θ<sub>n</sub> = ∑<sub>k=1</sub><sup>n−1</sup> arctan(1 / √k)</b></div>

> **Historical Footnote — Why Did Theodorus Stop at √17?:** In Plato's dialogue *Theaetetus* (147d), the young Theaetetus recounts how his master **Theodorus of Cyrene** demonstrated geometrically that √3, √5, …, √17 are incommensurable with the unit—and curiously stopped at 17. In 1918 **Jakob Heinrich Anderhub** noticed that concatenating right triangles of outer leg 1 and inner leg √n creates a polygonal spiral where the **17th triangle is the last one before the curve overlaps its initial axis** (θ<sub>17</sub> ≈ 351.15° &lt; 360° &lt; θ<sub>18</sub> ≈ 364.78°)! **Erich Teuffel (1958)** later proved no two radial spokes ever coincide, and **Philip J. Davis (1993)** constructed its analytic Euler-gamma interpolation.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`theodorus-radSq-exact`](agda/src/Vol1Planar.agda): `(n : Nat) → theodorusRadSq n ≡ n`
  - **Lean 4 (Mathlib)** — [`theodorus_pythagorean_step`](lean/MathSpirals/Vol1Planar.lean): `theodorusR n ^ 2 + 1 ^ 2 = theodorusR (n + 1) ^ 2`

---

### 10 · Ulam Prime Spiral
**Stanisław Ulam (1963)**

<p align="center"><img src="assets/spirals/10-ulam-prime.svg" width="840" alt="10 Ulam Prime Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-10"><b>🔊 Listen (#10)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-10.mp3"><code>spiral-10.mp3</code></a> &ensp;—&ensp; <i>Prime-diagonal crystalline bell accents along Euler's k² + k + 41 polynomial</i></p>


<div align="center"><b>Φ<sub>Ulam</sub> : ℕ<sub>≥1</sub> ≃ ℤ² &emsp; Shell<sub>k</sub> corner = (2k + 1)² &emsp; f(n) = 4n² + bn + c</b></div>

> **Historical Footnote — A Bored Doodle That Made *Scientific American*'s Cover:** In 1963, while listening to a "long and very boring paper" at a scientific meeting, **Stanisław Ulam** doodled positive integers in a counter-clockwise square spiral on scratch paper and circled the primes. To his astonishment, the primes lined up along unbroken 45° diagonal filaments! Programming a 65,000-point plot on Los Alamos's **MANIAC II** with Myron Stein and Mark Wells (featured on the March 1964 cover of *Scientific American*), Ulam revealed visually how quadratic polynomials such as **Leonhard Euler's** n² + n + 41 (1772) attain extraordinary prime densities governed by the **Hardy–Littlewood Hypothesis F (1923)**.

- **Formal Verification:**
  - **Agda (`--safe`)** — Constructive primality decider [`isPrimeNat`](agda/src/Vol1Planar.agda) (which directly lights up every prime node in `10-ulam-prime.svg`!) & [`euler-diag-0..3-prime`](agda/src/Vol1Planar.agda)
  - **Lean 4 (Mathlib)** — [`ulam_shell_perimeter`](lean/MathSpirals/Vol1Planar.lean) & [`ulam_euler_diagonal_primes`](lean/MathSpirals/Vol1Planar.lean)

---

### 11 · Möbius Loxodromic Spiral & Smith Chart
**August Ferdinand Möbius (1855) & Phillip Hagar Smith (1939)**

<p align="center"><img src="assets/spirals/11-mobius-smith.svg" width="840" alt="11 Mobius Loxodromic Spiral and Smith Chart"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-11"><b>🔊 Listen (#11)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-11.mp3"><code>spiral-11.mp3</code></a> &ensp;—&ensp; <i>Exponentially damped loxodromic decay with unit-circle reflection echo</i></p>


<div align="center"><b>Γ(z) = (z − 1) / (z + 1) &emsp; |z + 1|² − |z − 1|² = 4 Re(z) &emsp; Re(z) &gt; 0 ⟺ |Γ(z)| &lt; 1</b></div>

> **Historical Footnote — Conformal Geometry Inside Every Radio & Radar:** **August Ferdinand Möbius** (1855) classified fractional linear transformations w = (az + b) / (cz + d) on the Riemann sphere ℂP¹, discovering *loxodromic* maps whose orbits spiral from a repelling fixed point to an attracting fixed point. Eighty-four years later at Bell Telephone Laboratories, radio engineer **Phillip H. Smith** (1939, *Electronics*) applied the Cayley-Möbius reflection map Γ(z) = (z − 1) / (z + 1) to squash the entire infinite right half-plane of passive electrical impedances (Re(z) ≥ 0) into the unit circle |Γ| ≤ 1. Along a lossy transmission line of length ℓ, the reflection coefficient Γ(ℓ) = Γ<sub>0</sub> e<sup>(−2α − 2iβ)ℓ</sup> traces an exact logarithmic-Möbius spiral into the matched center Γ = 0!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`smith-chart-norm-difference`](agda/src/Vol1Planar.agda): `smithDenomNormSq R X -# smithNumerNormSq R X ≡ 4# *# R`
  - **Lean 4 (Mathlib)** — [`smith_chart_normSq_diff`](lean/MathSpirals/Vol1Planar.lean) & [`smith_chart_passive_iff_unit_disk`](lean/MathSpirals/Vol1Planar.lean) over ℂ

---

## Volume II · 3D Space Spirals & Helices

### 12 · Circular Helix
**Apollonius of Perga (c. 200 BC), Jean Frédéric Frenet (1847) & Joseph Alfred Serret (1851)**

<p align="center"><img src="assets/spirals/12-circular-helix.svg" width="840" alt="12 Circular Helix"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-12"><b>🔊 Listen (#12)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-12.mp3"><code>spiral-12.mp3</code></a> &ensp;—&ensp; <i>3D constant-slope quadrature rotary Doppler helix</i></p>


<div align="center"><b>γ(t) = (R cos t, R sin t, h t) &emsp; ‖γ'(t)‖² = R² + h² &emsp; κ = R / (R² + h²) &emsp; τ = h / (R² + h²)</b></div>

> **Historical Footnote — The Screw of Archimedes & the Fundamental Theorem of Space Curves:** Inspired by Archimedes' water-lifting screw, **Apollonius of Perga** wrote an entire treatise *On the Cochlias* (preserved via **Pappus** and **Proclus**, who marvelled that the cylindrical helix is the *only* curve other than the line and circle whose every arc is congruent to every other arc of equal length—**Michel Chasles's** 1830 screw-displacement theorem for SE(3)). When **Jean Frédéric Frenet** (1847 doctoral thesis) and **Joseph Alfred Serret** (1851) discovered the moving triad (T, N, B), the circular helix emerged as the unique 3D curve of constant positive curvature κ and constant nonzero torsion τ.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`circular-helix-speed-sq`](agda/src/Vol2Space.agda)
  - **Arend (HoTT)** — [`UniversalHelix`](arend/src/UniversalCover.ard) & [`universalHelixContr`](arend/src/UniversalCover.ard)
  - **Lean 4 (Mathlib)** — [`circularHelix_deriv_coords`](lean/MathSpirals/Vol2Space.lean), [`circularHelix_speed_sq`](lean/MathSpirals/Vol2Space.lean) & [`circularHelix_torsion_over_curvature`](lean/MathSpirals/Vol2Space.lean)

---

### 13 · Generalized Helix (Lancret Curve)
**Michel Ange Lancret (1802) & Adhémar Jean Claude Barré de Saint-Venant (1845)**

<p align="center"><img src="assets/spirals/13-lancret-helix.svg" width="840" alt="13 Generalized Helix (Lancret Curve)"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-13"><b>🔊 Listen (#13)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-13.mp3"><code>spiral-13.mp3</code></a> &ensp;—&ensp; <i>Constant κ/τ Lancret slope rotary harmonic orbit</i></p>


<div align="center"><b>⟨T(s), u⟩ = cos α = const &emsp; ⟹ &emsp; ⟨N(s), u⟩ = 0 &emsp; ⟺ &emsp; τ(s) / κ(s) = cot α</b></div>

> **Historical Footnote — From Napoleon's Expedition in Egypt to Differential Geometry:** While accompanying **Gaspard Monge** on Napoleon's scientific expedition to Egypt (where he helped document the Rosetta Stone!), young geometer **Michel Ange Lancret** studied space curves whose tangent maintains a fixed inclination α to an axis u (curves drawn as straight lines when a general cylinder is unrolled). Reading his *Mémoire sur les courbes à double courbure* to the French Institute in April 1802, Lancret announced that constant tangent angle holds if and only if the ratio of "second curvature" (torsion τ) to "first curvature" (κ) is constant—a theorem given its first complete proof by **Barré de Saint-Venant** in 1845.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`lancret-cross-ratio-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`lancret_principal_normal_orthogonal`](lean/MathSpirals/Vol2Space.lean) (proved directly by differentiating ⟨T(s), u⟩ = cos α via `HasDerivAt`!)

---

### 14 · Spherical Loxodrome (Rhumb Line)
**Pedro Nunes (1537) & Gerardus Mercator (1569)**

<p align="center"><img src="assets/spirals/14-spherical-loxodrome.svg" width="840" alt="14 Spherical Loxodrome"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-14"><b>🔊 Listen (#14)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-14.mp3"><code>spiral-14.mp3</code></a> &ensp;—&ensp; <i>Mercator–Halley tanh latitude climb spiraling toward polar stereo focus</i></p>


<div align="center"><b>γ(θ) = (sech(kθ) cos θ, sech(kθ) sin θ, tanh(kθ)) ∈ S² &emsp; k = cot β</b></div>

> **Historical Footnote — The Navigator's Paradox of the Age of Discovery:** Sixteenth-century Portuguese pilots believed that steering a ship at a fixed compass bearing β (other than due N/S/E/W) traced a great circle. In his *Tratado em defensam da carta de marear* (1537), Royal Cosmographer **Pedro Nunes** proved this false: because meridians converge toward the poles, a constant-bearing path (*rhumb line*, later coined *loxodrome* by **Willebrord Snellius** in 1624 from Greek *loxos* "oblique" + *dromos* "course") is a spherical spiral coiling infinitely many times around both poles yet having finite total length Δs = R · Δφ · sec β! Nunes's discovery directly inspired **Gerardus Mercator's** 1569 conformal world map, which straightens loxodromes into lines.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`loxodrome-on-unit-sphere`](agda/src/Vol2Space.agda) & [`halley-stereographic-loxodrome-bridge`](agda/src/Vol6Unification.agda)
  - **Lean 4 (Mathlib)** — [`sphericalLoxodrome_on_unit_sphere`](lean/MathSpirals/Vol2Space.lean) & [`halley_loxodrome_projects_to_logarithmic_spiral`](lean/MathSpirals/Vol6Unification.lean)

---

### 15 · Conical Spiral
**Pappus of Alexandria (c. 340 AD) & Evangelista Torricelli (1644)**

<p align="center"><img src="assets/spirals/15-conical-spiral.svg" width="840" alt="15 Conical Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-15"><b>🔊 Listen (#15)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-15.mp3"><code>spiral-15.mp3</code></a> &ensp;—&ensp; <i>Conical radial-axial pitch expansion with 3D azimuthal panning</i></p>


<div align="center"><b>γ(θ) = (r(θ) cos θ, r(θ) sin θ, c · r(θ)) &emsp; c²(x² + y²) = z²</b></div>

> **Historical Footnote — Shells, Vortices & Broadband Space Antennas:** Studied geometrically since **Pappus of Alexandria** (*Collection*, Book IV) and rectified in the logarithmic case by **Evangelista Torricelli** (1644), conical spirals lift planar Archimedean or logarithmic spirals onto a right circular cone. In 1838 **Canon Henry Moseley** proved that gastropod seashells (*Turritella*) grow by self-similar dilation along a conical logarithmic spiral; in the 1950s **John D. Dyson** realized that self-similar conical logarithmic spiral antennas remain frequency-independent across ultra-wide bandwidths for deep-space telemetry.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`conical-manifold-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`conicalSpiral_on_cone`](lean/MathSpirals/Vol2Space.lean)

---

### 16 · (p, q)-Toroidal Spiral & Torus Knot
**Henri Poincaré (1895), Wilhelm Wirtinger (1905) & Max Dehn (1910)**

<p align="center"><img src="assets/spirals/16-toroidal-knot.svg" width="840" alt="16 Toroidal Spiral and Torus Knot"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-16"><b>🔊 Listen (#16)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-16.mp3"><code>spiral-16.mp3</code></a> &ensp;—&ensp; <i>(3, 5)-toroidal winding ratio frequency modulation on T²</i></p>


<div align="center"><b>γ(t) = ((R + r cos qt) cos pt, (R + r cos qt) sin pt, r sin qt) ∈ T² &emsp; [γ] = (p, q) ∈ π<sub>1</sub>(T²) ≅ ℤ × ℤ</b></div>

> **Historical Footnote — Topology's Dichotomy Between Knots and Ergodic Flows:** Winding p times longitudinally and q times meridionally around a 2-torus T² exhibits a razor-sharp number-theoretic dichotomy: when p/q ∈ ℚ (coprime integers p, q), the spiral closes into a **(p, q)-torus knot**—whose fundamental group ⟨a, b | a<sup>p</sup> = b<sup>q</sup>⟩ enabled **Max Dehn (1910)** and **Otto Schreier (1924)** to prove for the first time that the left-handed and right-handed trefoil knots ((2, ±3)) are topologically inequivalent! Conversely, when ω<sub>2</sub> / ω<sub>1</sub> ∉ ℚ, **Leopold Kronecker's** density theorem forces the open spiral to weave densely across the entire torus surface—used today to confine fusion plasmas in **tokamaks and stellarators**.

- **Formal Verification:**
  - **Arend (HoTT)** — [`Torus_S1xS1_Equiv`](arend/src/TorusWinding.ard) & [`torusSpiral_bidegree`](arend/src/TorusWinding.ard): `torusBidegree (torusSpiralLoop p q) = (p, q)`
  - **Agda (`--safe`)** — [`toroidal-surface-invariant`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`toroidalSpiral_quartic_torus_eq`](lean/MathSpirals/Vol2Space.lean)

---

### 17 · DNA Antiparallel Double Helix
**Rosalind Franklin, Raymond Gosling, James D. Watson & Francis Crick (1953)**

<p align="center"><img src="assets/spirals/17-dna-double-helix.svg" width="840" alt="17 DNA Antiparallel Double Helix"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-17"><b>🔊 Listen (#17)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-17.mp3"><code>spiral-17.mp3</code></a> &ensp;—&ensp; <i>Antiparallel twin-strand counterpoint (2.40 rad groove offset + 10.5 bp/turn pulse)</i></p>


<div align="center"><b>γ<sub>1</sub>(t) = (R cos t, R sin t, h t) &emsp; γ<sub>2</sub>(t) = (R cos(t + Δφ), R sin(t + Δφ), h t) &emsp; ‖γ<sub>2</sub>(t) − γ<sub>1</sub>(t)‖² = 2R²(1 − cos Δφ)</b></div>

> **Historical Footnote — Photo 51 and the Missing Fourth Layer Line:** In May 1952 at King's College London, **Rosalind Franklin** and her PhD student **Raymond Gosling** captured *Photo 51*, an X-ray fiber diffraction image of hydrated B-DNA. Using the **Cochran–Crick–Vand (1952)** Bessel-function Fourier transform theory of helices, **Francis Crick** and **James Watson** (April 1953, *Nature*) deduced two decisive geometric facts: the X-shaped cross proved a helix of pitch 34 Å with 10 base pairs per turn, while the **vanishing of the 4th diffraction layer line** proved there were *two* coaxial antiparallel sugar-phosphate helices offset by Δφ ≈ (3/8)(2π) = 135°–144° rather than 180°—creating the biologically crucial **minor groove** and **major groove** where transcription proteins read the genetic code!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`dna-groove-conservation`](agda/src/Vol2Space.agda): `Δφ +# dnaMajorGroove Δφ ≡ 2π#`
  - **Lean 4 (Mathlib)** — [`dna_interstrand_chord_sq`](lean/MathSpirals/Vol2Space.lean): constant base-pair chord length 2R²(1 − cos Δφ)

---

### 18 · Superhelix (Coiled Coil)
**Francis Crick (1953) & Linus Pauling (1953)**

<p align="center"><img src="assets/spirals/18-superhelix.svg" width="840" alt="18 Superhelix Coiled Coil"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-18"><b>🔊 Listen (#18)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-18.mp3"><code>spiral-18.mp3</code></a> &ensp;—&ensp; <i>Coiled-coil Crick superhelical heptad FM modulation</i></p>


<div align="center"><b>γ<sub>super</sub>(t) = γ<sub>0</sub>(t) + a (cos(ωt) N(t) + sin(ωt) B(t)) &emsp; ‖γ<sub>super</sub>(t) − γ<sub>0</sub>(t)‖² = a²</b></div>

> **Historical Footnote — The 5.15 Å α-Keratin Mystery:** Two years after **Linus Pauling** discovered the protein α-helix (1951), a glaring puzzle remained: X-ray diffraction of hair and muscle α-keratin showed a meridian reflection at 5.15 Å instead of the 5.4 Å pitch predicted for a straight α-helix. Almost simultaneously in 1953, **Francis Crick** (*Acta Crystallographica*, "knobs-into-holes" packing) and **Linus Pauling & Robert Corey** (*Nature*) solved the riddle: two or more α-helices twist around one another along a moving Frenet normal-binormal tube into a **coiled-coil superhelix**! In 1971 **James H. White** and **F. Brock Fuller** elevated superhelices into global differential topology via the celebrated **Călugăreanu–White–Fuller theorem** Lk = Tw + Wr governing DNA supercoiling.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`superhelix-tubular-radius`](agda/src/Vol2Space.agda)
  - **Lean 4 (Mathlib)** — [`superhelix_tubular_radius_sq`](lean/MathSpirals/Vol2Space.lean)

---

## Volume III · Higher-Dimensional Spirals

### 19 · Multi-Frequency Lie Orbit Spiral
**Sophus Lie (1870s) & Camille Jordan (1870)**

<p align="center"><img src="assets/spirals/19-lie-multifrequency.svg" width="840" alt="19 Multi-Frequency Lie Orbit Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-19"><b>🔊 Listen (#19)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-19.mp3"><code>spiral-19.mp3</code></a> &ensp;—&ensp; <i>Incommensurable multi-frequency ℝ²ᵏ Lie torus chord (1 : √2 : φ : √3)</i></p>


<div align="center"><b>γ(t) = exp(tA) v<sub>0</sub> = ⨁<sub>j=1</sub><sup>k</sup> e<sup>α<sub>j</sub> t</sup> R(ω<sub>j</sub> t) v<sub>0,j</sub> ∈ ℝ<sup>2k</sup> &emsp; Φ(t + s) = Φ(t) ∘ Φ(s)</b></div>

> **Historical Footnote — How Spirals Acquire Multiple Independent Clocks in ≥ 4 Dimensions:** In 3D space ℝ³, **Leonhard Euler's** rotation theorem dictates that every rigid rotation fixes an axis, leaving room for only *one* rotational frequency ω. When **Camille Jordan** (1870, canonical normal form) and **Sophus Lie** (1870s, continuous transformation groups exp(tA)) analyzed skew-symmetric generators A ∈ 𝔰𝔬(2k) ⊕ ℝI in 2k dimensions, a qualitatively new phenomenon emerged: space splits into k mutually orthogonal 2-planes rotating simultaneously at independent frequencies (ω<sub>1</sub>, …, ω<sub>k</sub>)! When α<sub>j</sub> = 0, the undamped orbit winds across a k-dimensional **Clifford torus** inside S<sup>2k−1</sup>, giving the complete classification of constant-Frenet-curvature curves (κ<sub>1</sub>, …, κ<sub>2k−1</sub> = const) in ℝ<sup>2k</sup>.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`clifford-spiral-on-S3-sphere`](agda/src/Vol3HigherDim.agda) & [`scale2D-comp`](agda/src/Vol3HigherDim.agda)
  - **Lean 4 (Mathlib)** — [`liePlaneBlock_add`](lean/MathSpirals/Vol3HigherDim.lean) & [`lieMultiSpiral_group_law`](lean/MathSpirals/Vol3HigherDim.lean) (Φ(t + s) = Φ(t) ∘ Φ(s) across arbitrary k orthogonal eigenplanes)

---

### 20 · Hopf Fibration Spiral on S³
**Heinz Hopf (1931)**

<p align="center"><img src="assets/spirals/20-hopf-fibration.svg" width="840" alt="20 Hopf Fibration Spiral on S3"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-20"><b>🔊 Listen (#20)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-20.mp3"><code>spiral-20.mp3</code></a> &ensp;—&ensp; <i>S³ → S² Hopf fiber linked circle quadrature harmonics</i></p>


<div align="center"><b>γ(t) = (cos η · e<sup>iω<sub>1</sub> t</sup>, sin η · e<sup>iω<sub>2</sub> t</sup>) ∈ S³ ⊂ ℂ² &emsp; π<sub>Hopf</sub>(z<sub>1</sub>, z<sub>2</sub>) = (2 Re(z<sub>1</sub> z̄<sub>2</sub>), 2 Im(z<sub>1</sub> z̄<sub>2</sub>), |z<sub>1</sub>|² − |z<sub>2</sub>|²) ∈ S²</b></div>

> **Historical Footnote — The Paper That Gave Birth to Modern Homotopy Theory:** Before 1931, mathematicians widely expected higher homotopy groups π<sub>m</sub>(S<sup>n</sup>) (m &gt; n) to vanish just like higher homology. Then **Heinz Hopf** published *"Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche"* (*Mathematische Annalen*, 1931), exhibiting a map π<sub>Hopf</sub> : S³ → S² whose preimage over every point of S² is a great circle S¹ ⊂ S³, with **any two distinct fiber circles linked once in S³** (π<sub>3</sub>(S²) ≅ ℤ)! Winding simultaneously along the fiber and base phases (ω<sub>1</sub>, ω<sub>2</sub>) traces helical Villarceau trajectories on nested Clifford tori inside S³, appearing across **Paul Dirac's (1931)** magnetic monopoles, qubit Bloch-sphere geometric phases, and **Roger Penrose's (1967)** twistor Robinson congruences.

- **Formal Verification:**
  - **Arend (HoTT)** — [`circleRot`](arend/src/HopfSpiral.ard), [`circleMult`](arend/src/HopfSpiral.ard), [`hopfFiberCharge`](arend/src/HopfSpiral.ard) (S¹ H-space clutching & topological fiber charge in Homotopy Type Theory)
  - **Agda (`--safe`)** — [`hopf-spiral-unit-norm`](agda/src/Vol3HigherDim.agda) & [`hopf-spiral-constant-latitude`](agda/src/Vol3HigherDim.agda)
  - **Lean 4 (Mathlib)** — [`hopfMap_norm_sq`](lean/MathSpirals/Vol3HigherDim.lean), [`hopfSpiral_on_S3`](lean/MathSpirals/Vol3HigherDim.lean) & [`hopfSpiral_projects_to_S2_latitude`](lean/MathSpirals/Vol3HigherDim.lean)

---

## Volume IV · Infinite-Dimensional Hilbert-Space Spirals

### 21 · Hilbert Space Screw Line (von Neumann–Schoenberg Helix)
**Andrey Nikolaevich Kolmogorov (1940), John von Neumann & Isaac Jacob Schoenberg (1941)**

<p align="center"><img src="assets/spirals/21-hilbert-schoenberg.svg" width="840" alt="21 Hilbert Space Screw Line"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-21"><b>🔊 Listen (#21)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-21.mp3"><code>spiral-21.mp3</code></a> &ensp;—&ensp; <i>Stationary-increment Hilbert-space screw-line spectral chord</i></p>


<div align="center"><b>‖f(t + h) − f(s + h)‖<sub>ℋ</sub> = ‖f(t) − f(s)‖<sub>ℋ</sub> &emsp; ‖f(t) − f(s)‖<sub>ℋ</sub>² = ∫<sub>0</sub><sup>∞</sup> (sin²(λ(t − s)/2) / λ²) dμ(λ) + c²(t − s)²</b></div>

> **Historical Footnote — The Complete Classification of Infinite-Dimensional Spirals:** How can one define a helix when there is no 3D axis or cross product? In two landmark papers published independently on opposite sides of World War II—**Andrey Kolmogorov** (*Doklady Akad. Nauk SSSR*, 1940, *"Wienersche Spiralen und einige andere interessante Kurven im Hilbertschen Raum"*) and **John von Neumann & Isaac J. Schoenberg** (*Transactions of the AMS*, 1941, *"Fourier Integrals and Metric Geometry"*)—mathematicians observed that in ℝ³, a curve has congruent arcs under time translation if and only if it is a line, circle, or circular helix. Elevating this shift-invariant chord condition ‖f(t + h) − f(s + h)‖ = ‖f(t) − f(s)‖ into an infinite-dimensional Hilbert space ℋ, von Neumann and Schoenberg proved that **all infinite-dimensional screw lines are in exact bijection with positive spectral measures μ satisfying ∫<sub>0</sub><sup>∞</sup> dμ(λ) / (1 + λ²) &lt; ∞**!

- **Formal Verification:**
  - **Arend (HoTT)** — [`IsometricFlow`](arend/src/IsometricHelix.ard), [`SchoenbergScrewLine`](arend/src/IsometricHelix.ard) & [`orbitToScrewLine`](arend/src/IsometricHelix.ard)
  - **Agda (`--safe`)** — [`HilbertFlowModel.schoenberg-chord-invariance`](agda/src/Vol4InfiniteDim.agda)
  - **Lean 4 (Mathlib)** — [`IsSchoenbergHelix`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`unitary_orbit_is_schoenberg_helix`](lean/MathSpirals/Vol4InfiniteDim.lean) over arbitrary `[InnerProductSpace 𝕜 H]`

---

### 22 · Wiener & Fractional Brownian Helix in L²(Ω)
**Norbert Wiener (1923), Andrey Kolmogorov (1940), Benoit Mandelbrot & John W. Van Ness (1968)**

<p align="center"><img src="assets/spirals/22-brownian-helix.svg" width="840" alt="22 Wiener and Fractional Brownian Helix"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-22"><b>🔊 Listen (#22)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-22.mp3"><code>spiral-22.mp3</code></a> &ensp;—&ensp; <i>Hurst H = 1/2 fractional Brownian rough harmonic shimmer</i></p>


<div align="center"><b>‖B<sub>H</sub>(t) − B<sub>H</sub>(s)‖<sub>L²(Ω, ℙ)</sub> = |t − s|<sup>H</sup> &emsp; (0 &lt; H &lt; 1) &emsp; H = 1/2 ⟹ ⟨B(t) − B(s), B(s) − B(r)⟩<sub>L²</sub> = 0</b></div>

> **Historical Footnote — Random Noise Revealed as a Smooth Infinite-Dimensional Right-Angle Spiral:** Sample paths of **Norbert Wiener's (1923)** Brownian motion look jagged and nowhere differentiable in physical space. Yet in 1940 **Andrey Kolmogorov** had a breathtaking geometric insight: viewed as a deterministic map t ↦ B(t) ∈ L²(Ω, ℙ) into the Hilbert space of square-integrable random variables, Brownian motion is a **continuous Schoenberg helix with chord metric √|t − s| that turns through a strict 90° right angle at every single instant** (because disjoint increments are uncorrelated, 𝔼[(B<sub>t</sub> − B<sub>s</sub>)(B<sub>s</sub> − B<sub>r</sub>)] = 0)! **von Neumann & Schoenberg (1941)** showed that |t − s|<sup>H</sup> embeds isometrically as a Hilbert helix if and only if 0 &lt; H ≤ 1, laying the exact metric foundation for **Benoit Mandelbrot & John Van Ness's (1968)** fractional Brownian motion.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`HilbertFlowModel.wiener-orthogonal-helix`](agda/src/Vol4InfiniteDim.agda)
  - **Lean 4 (Mathlib)** — [`wiener_orthogonal_increment_pythagoras`](lean/MathSpirals/Vol4InfiniteDim.lean), [`fbm_chord_shift_invariant`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`fbm_hurst_self_similarity`](lean/MathSpirals/Vol4InfiniteDim.lean)

---

### 23 · Quantum Unitary Evolution Spiral in ℓ²
**Erwin Schrödinger (1926) & Marshall Harvey Stone (1932)**

<p align="center"><img src="assets/spirals/23-quantum-unitary.svg" width="840" alt="23 Quantum Unitary Evolution Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-23"><b>🔊 Listen (#23)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-23.mp3"><code>spiral-23.mp3</code></a> &ensp;—&ensp; <i>Norm-preserving unitary Schrödinger eigenmode evolution in ℓ²(ℂ)</i></p>


<div align="center"><b>|ψ(t)⟩ = e<sup>−iHt/ℏ</sup> |ψ<sub>0</sub>⟩ = ∑<sub>n=0</sub><sup>∞</sup> c<sub>n</sub> e<sup>−i E<sub>n</sub> t / ℏ</sup> |n⟩ ∈ ℓ²(ℕ) &emsp; ‖ψ(t)‖<sub>ℓ²</sub>² = ∑<sub>n=0</sub><sup>∞</sup> |c<sub>n</sub>|²</b></div>

> **Historical Footnote — Stone's Theorem & the Helical Geometry of Quantum Dynamics:** Soon after **Erwin Schrödinger** formulated wave mechanics in 1926, **John von Neumann** (1929) cast quantum states into an abstract separable complex Hilbert space ℋ ≅ ℓ²(ℕ). In 1932 **Marshall H. Stone** proved his celebrated representation theorem: every strongly continuous one-parameter unitary group U(t) = e<sup>−iHt</sup> is generated by a unique self-adjoint Hamiltonian H. Decomposed into energy eigenstates |n⟩, a quantum state rotates simultaneously at frequencies ω<sub>n</sub> = E<sub>n</sub> / ℏ in countably infinitely many orthogonal complex planes—making every closed quantum system trace an **infinite-dimensional Schoenberg screw line** on the unit sphere of ℓ²!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`QuantumSpiralTheory.quantum-spiral-norm-conservation`](agda/src/Vol4InfiniteDim.agda) (inductive proof over arbitrarily many spectral modes)
  - **Lean 4 (Mathlib)** — [`quantum_spiral_norm_conserved`](lean/MathSpirals/Vol4InfiniteDim.lean) & [`quantum_spiral_chord_stationary`](lean/MathSpirals/Vol4InfiniteDim.lean)

---

## Volume V · Lorentzian Spacetime & General Relativity

### 24 · Gödel Rotating Universe & Closed Timelike Curve (CTC)
**Kurt Gödel (1949)**

<p align="center"><img src="assets/spirals/24-godel-ctc.svg" width="840" alt="24 Godel Rotating Universe and Closed Timelike Curve"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-24"><b>🔊 Listen (#24)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-24.mp3"><code>spiral-24.mp3</code></a> &ensp;—&ensp; <i>Gödel light-cone tipping & symmetric closed-timelike-curve time-fold</i></p>


<div align="center"><b>ds² = −dt² − (4/ω) sinh²(ωr/2) dt dφ + dr² + (2/ω²) sinh²(ωr/2)(1 − sinh²(ωr/2)) dφ² + dz²</b></div>
<br/>
<div align="center"><b>g<sub>φφ</sub>(ω, r) &lt; 0 &emsp; ⟺ &emsp; sinh(ωr / 2) &gt; 1 &emsp; ⟺ &emsp; r &gt; r<sub>c</sub> = (2 / ω) ln(1 + √2)</b></div>

> **Historical Footnote — Kurt Gödel's 70th-Birthday Gift to Albert Einstein:** At the Institute for Advanced Study in Princeton, logician **Kurt Gödel** and **Albert Einstein** walked home together nearly every day. For Einstein's 70th-birthday Festschrift in 1949 (*Reviews of Modern Physics*, *"An Example of a New Type of Cosmological Solutions of Einstein's Field Equations of Gravitation"*), Gödel unveiled an exact, homogeneous, dust-filled rotating universe with cosmological constant Λ = −ω² that shocked the physics world.
>
> Because the entire matter distribution rotates with vorticity ω, relativistic frame-dragging tilts future light cones progressively outward in the azimuthal direction ∂<sub>φ</sub>. At the **critical null horizon** r<sub>c</sub> = (2/ω) ln(1 + √2), the light cone tips to 45° so the circle of constant (t<sub>0</sub>, r<sub>c</sub>, z<sub>0</sub>) becomes a closed null curve (g<sub>φφ</sub> = 0). **For every radius r &gt; r<sub>c</sub>, g<sub>φφ</sub>(r) flips sign from positive (spacelike) to strictly negative (timelike)**: simply flying forward along the spatial circle γ(φ) = (t<sub>0</sub>, r, φ, z<sub>0</sub>) (φ ∈ S¹) keeps the rocket strictly inside its local future light cone at every instant while returning it to the exact spacetime event from which it departed—a **Closed Timelike Curve (CTC)**! (Topologically, the closed CTC itself is S¹, while lifting to the universal cover φ ∈ ℝ or adding axial drift z(s) = v<sub>z</sub> s yields a Lorentzian **causal helix** generated by a rotational Killing flow, inspiring **Stephen Hawking's** 1992 Chronology Protection Conjecture.)

- **Formal Verification:**
  - **Agda (`--safe`)** — [`godel-ring-interval`](agda/src/Vol5GodelCTC.agda), [`godel-critical-horizon-null`](agda/src/Vol5GodelCTC.agda) & [`godel-ctc-timelike-theorem`](agda/src/Vol5GodelCTC.agda): `godelGφφ κω (1# +# δ) ≡ - (κω *# (δ +# sq δ))`
  - **Lean 4 (Mathlib)** — Complete real-analytic proof on ℝ in [`Vol5GodelCTC.lean`](lean/MathSpirals/Vol5GodelCTC.lean):
    ```lean
    theorem godel_critical_horizon_is_null {ω : ℝ} (hω : 0 < ω) :
        godelGPhiPhi ω (godelCriticalRadius ω) = 0

    theorem godel_ctc_timelike_iff {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) :
        godelGPhiPhi ω r < 0 ↔ godelCriticalRadius ω < r
    ```

---

## Volume VI · Grand Unification & Dualities

*Theoretical Axis: **Felix Klein's Erlangen Program (1872)** × **Emmy Noether's Variational Symmetries (1918)** × **William Thurston's 3-Manifold Geometries (1982)** × **Abelian Harmonic Analysis (von Neumann–Schoenberg 1941)***

Seemingly disparate spirals across dimensions—from ancient Greek geometry and sixteenth-century navigation to microwave engineering, Brownian noise, and relativistic time loops—are secretly **avatars of a single mathematical architecture** connected by six machine-verified bridges:

### Theorem Set I · Steiner–Magnus–Bellavitis Circle Inversion Duality
*Jakob Steiner (1824), Ludwig Immanuel Magnus (1831), Giusto Bellavitis (1836) & Jacob Bernoulli (1692)*

Under polar circle inversion ι : r ↦ 1/r (an involution ι ∘ ι = id), the generalized power family r = aθ<sup>1/n</sup> folds into exact dual pairs, while the logarithmic spiral is **self-dual**:

<div align="center"><b>Archimedean (r = bθ) &emsp; ⟷<sub>ι</sub> &emsp; Hyperbolic (r = b⁻¹ / θ) &emsp;&emsp; Fermat (r = a√θ) &emsp; ⟷<sub>ι</sub> &emsp; Lituus (r = a⁻¹ / √θ)</b></div>
<br/>
<div align="center"><b>Logarithmic (r = a e<sup>bθ</sup>) &emsp; ⟷<sub>ι</sub> &emsp; Logarithmic (r = a⁻¹ e<sup>−bθ</sup>) &emsp; (<i>Eadem mutata resurgo</i>)</b></div>

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`inversion-involution`, `archimedean-hyperbolic-duality`, `fermat-lituus-duality`, `logarithmic-self-duality`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`archimedean_hyperbolic_duality`, `fermat_lituus_duality`, `logarithmic_self_duality`).

---

### Theorem Set II · Halley–Möbius–Smith Stereographic & Conformal Bridge
*Edmond Halley (1696), August Ferdinand Möbius (1855) & Phillip H. Smith (1939)*

In 1696 (*Philosophical Transactions of the Royal Society*), astronomer **Edmond Halley** proved a jewel unifying 3D spherical navigation with 2D planar spirals: **projecting the 3D Spherical Loxodrome from the North Pole onto the equatorial plane yields the exact 2D Logarithmic Spiral!** Combined with Möbius's Cayley transform Γ(z) = (z − 1) / (z + 1), four classic spirals collapse into one conformal equivalence class on the Riemann sphere ℂP¹ ≅ S²:

<div align="center"><b>π<sub>N</sub>(sech(kθ) cos θ, sech(kθ) sin θ, tanh(kθ)) = (sech(kθ) / (1 − tanh(kθ))) (cos θ, sin θ) = (e<sup>kθ</sup> cos θ, e<sup>kθ</sup> sin θ)</b></div>

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`halley-stereographic-loxodrome-bridge`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`sech_div_one_sub_tanh`, `halley_loxodrome_projects_to_logarithmic_spiral`).

---

### Theorem Set III · Ernesto Cesàro's Intrinsic Curvature Spectrum
*Ernesto Cesàro (1896, Lezioni di geometria intrinseca)*

Parameterizing planar and cylindrical curves intrinsically by arc length s, **Ernesto Cesàro** showed that varying a single power exponent m ∈ ℤ in κ(s) = a · s<sup>m</sup> interpolates across three classical worlds:

<div align="center"><b>m = 0 : κ(s) = a (Circle / Circular Helix) &emsp; | &emsp; m = +1 : κ(s) = a·s (Euler Clothoid) &emsp; | &emsp; m = −1 : κ(s)·s = a (Logarithmic Spiral)</b></div>

- **Verified in:** [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`cesaroCurvature`, `cesaro-m0-constant`, `cesaro-m1-is-clothoid`, `cesaro-mNeg1-scale-invariant`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`cesaro_spectrum_classification`).

---

### Theorem Set IV · Poincaré–Klein–Lie–Schoenberg Universal Covering & Group-Orbit Unification
*Felix Klein (1872), Sophus Lie (1870s), Henri Poincaré (1895) & John von Neumann–I. J. Schoenberg (1941)*

At the highest level of abstraction, every spiral with homogeneous symmetry rests on two pillars:
1. **Homotopy Backbone (verified in Arend 1.10 HoTT):** Unrolling the circle S¹ into its universal covering space p : E → S¹ creates a **contractible infinite helix** ([`universalHelixContr`](arend/src/UniversalCover.ard)) whose deck transformations generate Ω(S¹) = ℤ ([`FundamentalGroup_S1`](arend/src/UniversalCover.ard)), while product coverings classify toroidal knots via Ω(T²) = ℤ × ℤ ([`torusSpiral_bidegree`](arend/src/TorusWinding.ard)).
2. **Erlangen–Lie Orbit Backbone (verified across Arend, Agda & Lean 4):** Every homogeneous spiral is an orbit γ(t) = Φ(t) · x<sub>0</sub> of a one-parameter symmetry flow Φ(t + s) = Φ(t) ∘ Φ(s), differing only in the ambient geometry and metric signature:
   - Sim(2) similarity group on ℝ² ⟶ **Logarithmic & Golden Spirals** (Vol. I)
   - SE(3) Euclidean screw group on ℝ³ ⟶ **Circular & DNA Double Helices** (Vol. II)
   - SO(2k) × ℝ<sub>&gt;0</sub><sup>k</sup> on ℝ<sup>2k</sup> / S³ ⟶ **Multi-Frequency Lie & Hopf Spirals** (Vol. III)
   - U(ℋ) unitary group on infinite-dimensional ℋ ⟶ **Schoenberg, Wiener & Quantum Helices** (Vol. IV)
   - Rotational Killing isometry on Lorentzian ℳ<sup>3,1</sup> (−,+,+,+) ⟶ **Gödel Causal Helices & CTCs** (Vol. V)

- **Verified in:** [`IsometricHelix.ard`](arend/src/IsometricHelix.ard) (`orbitToScrewLine`), [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`ErlangenGroupFlow`, `logSpiralErlangenFlow`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`ErlangenOneParamAction`, `complexSim2Flow`).

---

### Theorem Set V · Emmy Noether's Symmetry–Conservation Theorem (Rotational & Helical Momentum)
*Amalie Emmy Noether (July 23, 1918, Göttinger Nachrichten, "Invariante Variationsprobleme")*

<p align="center"><img src="assets/spirals/vol6-thm5-noether-helical.svg" width="840" alt="Theorem Set V Emmy Noether Helical Symmetry and Conservation"/></p>

Felix Klein and David Hilbert invited **Emmy Noether** to Göttingen in 1915 to resolve the energy-conservation crisis of General Relativity. Her resulting 1918 First Theorem revealed that every continuous one-parameter Lie symmetry of a variational Lagrangian yields an exact conserved current:

1. **Planar SO(2) Rotational Symmetry ⟹ Angular Momentum Conservation:** Whenever the force field has vanishing azimuthal generator pairing x F<sub>y</sub> − y F<sub>x</sub> = 0 (such as any central potential V(x² + y²)), axial angular momentum J<sub>z</sub> = m(x v<sub>y</sub> − y v<sub>x</sub>) satisfies dJ<sub>z</sub> / dt = 0.
2. **3D SE(3) Helical Screw Symmetry ⟹ Helical Momentum Conservation:** In a 3D screw-symmetric system—such as a helical waveguide, cholesteric liquid crystal, or DNA electrostatic groove potential V(r, φ − z/h) invariant under (φ ↦ φ + ε, z ↦ z + hε)—**neither** angular momentum J<sub>z</sub> **nor** axial linear momentum P<sub>z</sub> = m v<sub>z</sub> is conserved individually. Yet virtual work along the helical Killing vector ξ<sub>h</sub> = ∂<sub>φ</sub> + h ∂<sub>z</sub> = (−y, x, h) vanishes, locking the **Noether Helical Momentum** K<sub>h</sub> into an exact constant of motion:

<div align="center"><b>(x F<sub>y</sub> − y F<sub>x</sub>) + h F<sub>z</sub> = 0 &emsp; ⟹ &emsp; d/dt (J<sub>z</sub>(t) + h P<sub>z</sub>(t)) = 0 &emsp; K<sub>h</sub>|<sub>helix</sub> = m(R² + h²)</b></div>

- **Verified in:** [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`noether_rotational_angular_momentum_conserved`, `noether_central_potential_conserves_Jz`, `noether_helical_screw_momentum_conserved`, `noether_circularHelix_helical_momentum` via `HasDerivAt`) & [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`noether-rotational-conservation`, `noether-helical-conservation`, `noether-circular-helix-value`).

---

### Theorem Set VI · Poincaré–Thurston Topological Boundary & Heisenberg Nil Helices
*Henri Poincaré (1895 / 1904), Werner Heisenberg & Hermann Weyl (1927), William P. Thurston (1982)*

<p align="center"><img src="assets/spirals/vol6-thm6-thurston-nil.svg" width="840" alt="Theorem Set VI Poincare-Thurston Nil Geometry and Helical Holonomy"/></p>

Why do some 3D spirals unwind to triviality while others trap non-abelian topological twist forever? Across **Henri Poincaré's** *Analysis Situs* and **William Thurston's** Geometrization classification of the eight homogeneous 3-manifold geometries, three distinct spiral worlds emerge:

<div align="center"><b>(x<sub>1</sub>, y<sub>1</sub>, z<sub>1</sub>) ⋆<sub>Nil</sub> (x<sub>2</sub>, y<sub>2</sub>, z<sub>2</sub>) = (x<sub>1</sub> + x<sub>2</sub>, y<sub>1</sub> + y<sub>2</sub>, z<sub>1</sub> + z<sub>2</sub> + x<sub>1</sub> y<sub>2</sub>) &emsp; [X(u), Y(v)]<sub>Nil</sub> = Z(u · v)</b></div>

1. **Simply Connected Covering & Spherical Worlds (E → S¹ and S³ = ΣS²):** Unrolling S¹ into its universal covering helix E kills all homotopy (Ω(E) = 1, while `ploop ≠ idp` on S¹); compactifying into Hopf's 3-sphere S³ collapses meridian loops across S² poles (`s3MeridLoop_south_trivial`).
2. **Abelian Euclidean / Toroidal World (T² ≃ S¹ × S¹):** Meridian and longitude spiral generators commute (`productTorus_loops_commute`), giving π<sub>1</sub>(T²) ≅ ℤ × ℤ.
3. **Non-Abelian Heisenberg Nil World:** In Thurston's Nil geometry (the twisted line/circle bundle over ℝ² / T²), no flat horizontal surface exists: walking around a closed horizontal rectangle X(u) · Y(v) · X(u)⁻¹ · Y(v)⁻¹ automatically climbs vertically up the central helical fiber by symplectic area u · v, making its discrete deck group Heis<sub>3</sub>(ℤ) strictly non-abelian!

- **Verified in:** [`ThurstonNilTopology.ard`](arend/src/ThurstonNilTopology.ard) (`universalHelix_simplyConnected`, `circle_ploop_nontrivial`, `s3MeridLoop_south_trivial`, `productTorus_loops_commute`, `NilSymGroup`, `discreteHeis_nonAbelian`), [`Vol6Unification.agda`](agda/src/Vol6Unification.agda) (`ThurstonNilGeometry.nil-commutator-helical-pitch`) & [`Vol6Unification.lean`](lean/MathSpirals/Vol6Unification.lean) (`Group NilHeisenberg`, `nilHeisenberg_commutator_pitch`, `nilHeisenberg_non_abelian`).

---

### Interlude · Bridge from the Erlangen Program Toward the Langlands Sanctuary

While the structural unification of geometric spirals belongs directly to **Felix Klein's Erlangen Program (1872)** (*geometry as invariants of transformation groups*) rather than **Robert Langlands's Program (1967)** (*reciprocity between Galois representations and automorphic forms on reductive groups*), the two grand programs touch along two fertile mathematical borderlands present in this museum:

1. **Abelian Harmonic Analysis (GL<sub>1</sub> Characters):** In Volume IV, **von Neumann and Schoenberg's** spectral theorem decomposes every infinite-dimensional Hilbert helix into elementary helical characters χ<sub>ω</sub>(t) = e<sup>iωt</sup> : ℝ → U(1) ≅ GL<sub>1</sub>(ℂ) via **Salomon Bochner's** Pontryagin duality on locally compact abelian groups. Viewed from modern representation theory, this Fourier–Bochner decomposition is the commutative **GL<sub>1</sub> prototype** of the non-abelian harmonic analysis on GL<sub>n</sub>(𝔸) that powers the analytic side of the Langlands Program.
2. **Quadratic Prime Diagonals & Dirichlet / Hecke L-Functions:** In Exhibit #10 and Exhibit #27, **Stanisław Ulam's** diagonals and **Robert Sacks's** smooth quadratic arcs correspond to binary quadratic polynomials f(n) = 4n² + bn + c (and **Euler's** n² + n + 41, discriminant D = 1 − 164 = −163). By the **Stark–Heegner Theorem**, ℚ(√−163) is the largest imaginary quadratic field of **class number h(−163) = 1** (unique prime factorization!), and asymptotic prime density along these curves is governed via the **Bateman–Horn / Hardy–Littlewood heuristic** by infinite Euler products tied to **Dirichlet L-functions L(s, χ<sub>D</sub>)**—whose critical-line spiral geometry opens **Volume VII** below.

---

## Volume VII · Beyond Erlangen

*Where Volumes I–V classify homogeneous spirals generated by global Erlangen–Lie symmetry groups, **Volume VII** ventures beyond group homogeneity into six frontier spirals driven by analytic L-series, modular Gauss-sum renormalization, arithmetic square-root embeddings, dissipative nonlinear attractors, black hole frame-dragging, and topological fluid helicity.*

### 25 · Riemann ζ Critical-Line Spiral & Dirichlet Partial Sums
**Peter Gustav Lejeune Dirichlet (1837), Bernhard Riemann (1859), G. H. Hardy (1914) & Carl Ludwig Siegel (1932)**

<p align="center"><img src="assets/spirals/25-riemann-zeta.svg" width="840" alt="25 Riemann Zeta Critical-Line Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-25"><b>🔊 Listen (#25)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-25.mp3"><code>spiral-25.mp3</code></a> &ensp;—&ensp; <i>First four Riemann ζ critical-line zeros (γ₁..γ₄) pulsing at zero crossings</i></p>


<div align="center"><b>ζ(1/2 + it) = (1 − 2<sup>1/2 − it</sup>)⁻¹ η(1/2 + it) &emsp; η(s) = ∑<sub>n=1</sub><sup>∞</sup> (−1)<sup>n−1</sup> / n<sup>s</sup> &emsp; γ<sub>1..4</sub> ≈ 14.135, 21.022, 25.011, 30.425</b></div>

> **Historical Footnote — From Riemann's *Nachlass* to the Spiral Piercing the Origin:** In his sole eight-page number-theory memoir presented to the Berlin Academy in November 1859 (*"Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse"*), **Bernhard Riemann** analytically continued Euler's product ∑ n<sup>−s</sup> = ∏ (1 − p<sup>−s</sup>)⁻¹ to ℂ and conjectured that every non-trivial zero lies on the critical line Re(s) = 1/2. In 1914 **G. H. Hardy** proved infinitely many zeros lie on this line; in 1932 **Carl Ludwig Siegel** excavated Riemann's unpublished calculations from Göttingen's archives to reveal the **Riemann–Siegel formula**: the partial-sum polygon ∑<sub>n=1</sub><sup>N</sup> n<sup>−1/2</sup> e<sup>−it ln n</sup> coils into opposing discrete Cornu spirals whose interference drives ζ(1/2 + it) repeatedly through 0 ∈ ℂ at γ<sub>1</sub> ≈ 14.1347, γ<sub>2</sub> ≈ 21.0220, γ<sub>3</sub> ≈ 25.0109, γ<sub>4</sub> ≈ 30.4249, …!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`critical-line-reflection-is-conj`](agda/src/Vol7BeyondErlangen.agda), [`dirichlet-crit-chord-normSq`](agda/src/Vol7BeyondErlangen.agda), [`dirichlet-eta-alternating-identity`](agda/src/Vol7BeyondErlangen.agda), plus 64-term Euler binomial η-acceleration in [`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)
  - **Lean 4 (Mathlib)** — [`riemannZeta_differentiableAt_criticalLine`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`completedRiemannZeta_criticalLine_symm`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`dirichlet_criticalLine_step_modulus`](lean/MathSpirals/Vol7BeyondErlangen.lean) & [`riemannZeta_criticalLine_zero_iff_eta_zero`](lean/MathSpirals/Vol7BeyondErlangen.lean)

---

### 26 · Curlicue Fractal (Incomplete Gauss-Sum Spiral)
**Carl Friedrich Gauss (1801), G. H. Hardy & J. E. Littlewood (1914), Michael V. Berry & Jonathan Goldberg (1988)**

<p align="center"><img src="assets/spirals/26-curlicue-gauss.svg" width="840" alt="26 Curlicue Incomplete Gauss-Sum Fractal"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-26"><b>🔊 Listen (#26)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-26.mp3"><code>spiral-26.mp3</code></a> &ensp;—&ensp; <i>Berry–Goldberg golden Gauss-sum quadratic phase renorm FM</i></p>


<div align="center"><b>S<sub>N</sub>(τ) = ∑<sub>n=0</sub><sup>N−1</sup> exp(iπτ n²) &emsp; Δφ<sub>n</sub> = φ<sub>n+1</sub> − φ<sub>n</sub> = πτ(2n + 1) &emsp; S<sub>N</sub>(τ + 2) = S<sub>N</sub>(τ)</b></div>

> **Historical Footnote — Optical Diffraction Meets SL(2, ℤ) Modular Renormalization:** Evaluating quadratic exponential sums ∑ e<sup>iπτ n²</sup> began with **Carl Friedrich Gauss's** *Disquisitiones Arithmeticae* (1801) at rational τ = p/q, and was extended to irrational Diophantine bounds by **G. H. Hardy & J. E. Littlewood** (1914, *Acta Mathematica*). In 1988 physicists **Michael Berry & Jonathan Goldberg** (*Nonlinearity*, *"Renormalisation of curlicues"*) discovered why plotting unit vectors of linearly increasing turn angle Δφ<sub>n</sub> = πτ(2n + 1) explodes into a hierarchy of miniature Euler–Cornu spirals: whenever Δφ<sub>n</sub> passes an integer multiple of 2π, stationary phase rolls up a local curlicue whose effective centers renormalize via the Gauss–modular map τ ↦ −1/τ (mod 2) in SL(2, ℤ)—making the golden ratio τ = φ (1 / (φ − 1) = φ) strictly self-similar across all scales!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`curlicue-unit-step`](agda/src/Vol7BeyondErlangen.agda), [`curlicue-linear-turn-angle`](agda/src/Vol7BeyondErlangen.agda) & [`curlicue-mod2-step-periodic`](agda/src/Vol7BeyondErlangen.agda)
  - **Lean 4 (Mathlib)** — [`curlicuePhase_linear_turn_angle`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`curlicueSum_periodic_two`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`curlicueStep_shift_one`](lean/MathSpirals/Vol7BeyondErlangen.lean) & [`curlicue_golden_renormalization_fixed_point`](lean/MathSpirals/Vol7BeyondErlangen.lean)

---

### 27 · Sacks Prime Spiral
**Leonhard Euler (1772) & Robert Sacks (2003)**

<p align="center"><img src="assets/spirals/27-sacks-prime.svg" width="840" alt="27 Sacks Prime Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-27"><b>🔊 Listen (#27)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-27.mp3"><code>spiral-27.mp3</code></a> &ensp;—&ensp; <i>Archimedean √n prime-arc crystalline plucks aligned on square-number rays</i></p>


<div align="center"><b>Φ<sub>Sacks</sub>(n) = (√n cos(2π√n), √n sin(2π√n)) &emsp; Φ<sub>Sacks</sub>(k²) = (k, 0) ∈ ℝ<sub>≥0</sub> × {0}</b></div>

> **Historical Footnote — Straightening Square Corners into Smooth Quadratic Prime Galaxies:** Forty years after Ulam's square lattice doodle, software engineer **Robert Sacks** (2003) asked what happens if integers are placed along a continuous Archimedean–Fermat spiral making **one exact revolution between consecutive perfect squares** k² and (k + 1)². Setting r(n) = √n and θ(n) = 2π√n aligns every square 1, 4, 9, 16, 25, … along the positive eastward axis (k, 0) with unit turn separation Δr = 1, while transforming Ulam's piecewise-linear 45° prime rays into single unbroken, non-branching curves—most famously **Leonhard Euler's** 1772 polynomial n² + n + 41, which sweeps across the western half-plane (`θ → π` asymptotically) studded with primes!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`sacks-squares-align-pos-axis`](agda/src/Vol7BeyondErlangen.agda) (inductive proof over all k ∈ ℕ), [`sacks-euler-arc-4..5-prime`](agda/src/Vol7BeyondErlangen.agda), and live `isPrimeNat` rendering in [`27-sacks-prime.svg`](assets/spirals/27-sacks-prime.svg)
  - **Lean 4 (Mathlib)** — [`sacksPoint_perfect_square`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`sacksPoint_pos_real_axis`](lean/MathSpirals/Vol7BeyondErlangen.lean) & [`sacksRadius_turn_pitch`](lean/MathSpirals/Vol7BeyondErlangen.lean)

---

### 28 · Poincaré–Bendixson Limit-Cycle Spiral
**Henri Poincaré (1881–1882), Ivar Otto Bendixson (1901), Lev Landau (1944) & John Trevor Stuart (1958)**

<p align="center"><img src="assets/spirals/28-poincare-limit-cycle.svg" width="840" alt="28 Poincare-Bendixson Limit-Cycle Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-28"><b>🔊 Listen (#28)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-28.mp3"><code>spiral-28.mp3</code></a> &ensp;—&ensp; <i>Stuart–Landau inner & outer trajectories converging onto stable limit-cycle chord</i></p>


<div align="center"><b>dr / dt = r(μ − r²), &ensp; dθ / dt = ω &ensp; (μ &gt; 0) &emsp; ⟹ &emsp; r(t) = √μ r<sub>0</sub> / √(r<sub>0</sub>² + (μ − r<sub>0</sub>²) e<sup>−2μt</sup>) ⟶ √μ</b></div>

> **Historical Footnote — Birth of Qualitative Nonlinear Dynamics & Self-Sustained Clocks:** Linear Erlangen flows exp(tA)v<sub>0</sub> either decay to 0, explode to ∞, or foliate space into neutral circles whose amplitude depends fragilely on initial conditions. In his groundbreaking *Mémoire sur les courbes définies par une équation différentielle* (1881–1882), **Henri Poincaré** coined *cycles limites* for isolated closed orbits attracting neighboring spirals from **both inside and outside**; Swedish mathematician **Ivar Bendixson** (1901) completed the celebrated **Poincaré–Bendixson Theorem** showing planar bounded trajectories free of fixed points *must* spiral onto a periodic limit cycle. Derived by **Lev Landau (1944)** and **J. T. Stuart (1958)** for hydrodynamic instability, ż = (μ + iω)z − |z|² z is the universal normal form of every supercritical Andronov–Hopf bifurcation—governing lasers, cardiac pacemakers, and neural rhythms.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`stuart-landau-limit-cycle-invariant`](agda/src/Vol7BeyondErlangen.agda), [`stuart-landau-inner-outward`](agda/src/Vol7BeyondErlangen.agda), [`stuart-landau-outer-inward`](agda/src/Vol7BeyondErlangen.agda) & [`stuart-landau-lyapunov-decay`](agda/src/Vol7BeyondErlangen.agda)
  - **Lean 4 (Mathlib)** — [`stuartLandau_drift_trichotomy`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`stuartLandauRadius_hasDerivAt`](lean/MathSpirals/Vol7BeyondErlangen.lean) (exact `HasDerivAt` verification of the closed-form nonlinear solution) & [`stuartLandauRadius_tendsto_limit_cycle`](lean/MathSpirals/Vol7BeyondErlangen.lean) (`Tendsto` convergence to √μ for all r<sub>0</sub> &gt; 0)

---

### 29 · Kerr Rotating Black Hole Ergosphere & Frame-Dragging
**Josef Lense & Hans Thirring (1918), Roy Patrick Kerr (1963) & Roger Penrose (1969)**

<p align="center"><img src="assets/spirals/29-kerr-ergosphere.svg" width="840" alt="29 Kerr Black Hole Ergosphere and Frame-Dragging"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-29"><b>🔊 Listen (#29)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-29.mp3"><code>spiral-29.mp3</code></a> &ensp;—&ensp; <i>Kerr frame-dragging azimuthal chirp across the ergosphere boundary</i></p>


<div align="center"><b>r<sub>+</sub> = M + √(M² − a²) &lt; r &lt; r<sub>E</sub>(θ) = M + √(M² − a² cos²θ) &emsp; ⟹ &emsp; g<sub>tt</sub>(r, θ) = −(1 − 2Mr / (r² + a² cos²θ)) &gt; 0</b></div>

> **Historical Footnote — Where Spacetime Swirls Faster Than Light Can Stand Still:** For forty-seven years after Karl Schwarzschild's 1916 spherical solution, finding the exact metric of a rotating mass in Einstein's vacuum field equations R<sub>μν</sub> = 0 defeated everyone—until New Zealand mathematician **Roy P. Kerr** cracked it in a 1.5-page *Physical Review Letters* paper in July 1963. In **Robert Boyer & Richard Lindquist's** (1967) coordinates, black hole spin a = J/M splits Schwarzschild's single r = 2M surface into two distinct shells: the spherical **outer event horizon** r<sub>+</sub> (Δ = 0) and the oblate **static-limit surface** r<sub>E</sub>(θ) (g<sub>tt</sub> = 0). Between them lies the **ergosphere** (coined by **Remo Ruffini & John Archibald Wheeler** in 1971 from Greek *ergon*, "work"): because g<sub>tt</sub> &gt; 0, the asymptotic time-translation Killing vector ∂<sub>t</sub> turns **spacelike**, forcing even counter-aimed photons to spiral irrevocably with the black hole's spin and enabling **Roger Penrose's (1969)** rotational energy-extraction mechanism powering relativistic astrophysical jets!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`kerr-ergosphere-horizon-gap`](agda/src/Vol7BeyondErlangen.agda) ((2Mr − Σ) + Δ ≡ (a sin θ)²), [`kerr-horizon-inside-ergosphere`](agda/src/Vol7BeyondErlangen.agda) & [`kerr-ergosphere-factorization`](agda/src/Vol7BeyondErlangen.agda)
  - **Lean 4 (Mathlib)** — Complete real-analytic proof on ℝ in [`Vol7BeyondErlangen.lean`](lean/MathSpirals/Vol7BeyondErlangen.lean):
    ```lean
    theorem kerr_ergosphere_gtt_pos {M a r θ : ℝ}
        (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2)
        (hLower : kerrOuterHorizon M a < r)
        (hUpper : r < kerrStaticLimit M a θ) :
        0 < kerrGtt M a r θ
    ```

---

### 30 · Beltrami Helical Flow (ABC Chaotic Streamlines)
**Eugenio Beltrami (1889), Vladimir Igorevich Arnold (1965), Keith Moffatt (1969) & Stephen Childress (1970)**

<p align="center"><img src="assets/spirals/30-beltrami-abc-flow.svg" width="840" alt="30 Beltrami Helical Flow ABC Streamlines"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-30"><b>🔊 Listen (#30)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-30.mp3"><code>spiral-30.mp3</code></a> &ensp;—&ensp; <i>Beltrami ABC divergence-free three-phase rotary triad</i></p>


<div align="center"><b>u(x, y, z) = (A sin z + C cos y, B sin x + A cos z, C sin y + B cos x) &emsp; ⟹ &emsp; ∇ · u = 0, &ensp; ∇ × u = u</b></div>

> **Historical Footnote — How Steady Euler Flows Breed 3D Lagrangian Chaos:** In 3D inviscid hydrodynamics, the nonlinear convective acceleration reads (<b>u</b>·∇)<b>u</b> = ∇((1/2)|<b>u</b>|²) + (∇×<b>u</b>)×<b>u</b>. In 1889 Italian differential geometer **Eugenio Beltrami** (*"Considerazioni idrodinamiche"*) observed that if vorticity <b>ω</b> = ∇×<b>u</b> is everywhere parallel to velocity (∇×<b>u</b> = λ<b>u</b>), the Lamb cross product (∇×<b>u</b>)×<b>u</b> vanishes identically—yielding exact steady solutions of the 3D Euler equations whose vortex lines and streamlines spiral around one another with maximal **Moffatt topological helicity** <b>u</b>·(∇×<b>u</b>) = |<b>u</b>|² (1969)! In 1965 **Vladimir Arnold** (*Comptes Rendus*) stunned fluid mechanics by pointing out that whereas steady integrable Euler flows stratify into invariant tori, the three-wave **Arnold–Beltrami–Childress (ABC) flow** breaks integrability on 𝕋³, generating **Lagrangian turbulence** (chaotic knotted 3D helical streamlines in a completely stationary velocity field) and **Stephen Childress's (1970)** fast kinematic magnetic dynamo!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`abc-divergence-free`](agda/src/Vol7BeyondErlangen.agda), [`abc-beltrami-curl-eigenfield`](agda/src/Vol7BeyondErlangen.agda), [`abc-steady-euler-lamb-zero`](agda/src/Vol7BeyondErlangen.agda), [`abc-maximal-helicity`](agda/src/Vol7BeyondErlangen.agda), and pure 4th-order Runge–Kutta streamline integration in [`Render/GenerateAll.agda`](agda/src/Render/GenerateAll.agda)
  - **Lean 4 (Mathlib)** — [`abcFlow_partial_hasDerivAt_div`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`abcFlow_divergence_eq_zero`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`abcFlow_partial_hasDerivAt_curl`](lean/MathSpirals/Vol7BeyondErlangen.lean), [`abcFlow_curl_eq_self`](lean/MathSpirals/Vol7BeyondErlangen.lean) & [`abcFlow_steady_euler_and_helicity`](lean/MathSpirals/Vol7BeyondErlangen.lean)

---

## Volume VIII · Arithmetic, Non-Archimedean & Metamathematical Horizons

*Crossing beyond real and complex continuum differential geometry, **Volume VIII** enters discrete Diophantine lattices, GL(2, ℤ) hyperbolic cutting sequences, algorithmic Euclidean complexity, Kurt Hensel's non-Archimedean ultrametric worlds, carry-free mod-2 fractal recursion, ZFC set-theoretic independence horizons, and the self-referential metamathematical Strange Loop.*

### 31 · Klein Sails & Caroline Series — Continued Fractions as Hyperbolic Spirals
**Felix Klein (1895) & Caroline Series (1985)**

<p align="center"><img src="assets/spirals/31-klein-sails-hyperbolic.svg" width="840" alt="31 Klein Sails and Hyperbolic Continued-Fraction Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-31"><b>🔊 Listen (#31)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-31.mp3"><code>spiral-31.mp3</code></a> &ensp;—&ensp; <i>Klein Sails alternating Left/Right Fibonacci convergent dyads locking onto φ</i></p>


<div align="center"><b>C<sub>n</sub> = ∏<sub>k=0</sub><sup>n</sup> [[a<sub>k</sub>, 1], [1, 0]] ∈ GL(2, ℤ) &emsp; |p<sub>n</sub> q<sub>n−1</sub> − p<sub>n−1</sub> q<sub>n</sub>| = 1 &emsp; p<sub>2k</sub> / q<sub>2k</sub> &lt; α &lt; p<sub>2k+1</sub> / q<sub>2k+1</sub></b></div>

> **Historical Footnote — Convex Lattice Sails & Hyperbolic Cutting Geodesics:** In an 1895 Göttingen lecture (*"Über eine geometrische Auffassung der gewöhnlichen Kettenbruchentwicklung"*), **Felix Klein** imagined driving pegs into every nonzero integer lattice point of ℤ² and stretching two taut threads on either side of an irrational ray y = αx: the vertices of the lower and upper convex hulls—christened **Klein's Sails**—are *precisely* the even and odd continued-fraction convergents (q<sub>2k</sub>, p<sub>2k</sub>) and (q<sub>2k+1</sub>, p<sub>2k+1</sub>), alternating across the ray with unimodular determinant p<sub>n</sub> q<sub>n−1</sub> − p<sub>n−1</sub> q<sub>n</sub> = (−1)<sup>n+1</sup>! Ninety years later, **Caroline Series** (1985, *"The Modular Surface and Continued Fractions"*, *Journal of the London Mathematical Society*) unveiled its hyperbolic dual on ℍ²: lifting the Farey tessellation into the hyperbolic plane turns every continued fraction [a<sub>0</sub>; a<sub>1</sub>, a<sub>2</sub>, …] into the left-right **cutting sequence** L<sup>a<sub>0</sub></sup> R<sup>a<sub>1</sub></sup> L<sup>a<sub>2</sub></sup> … of a geodesic spiraling asymptotically into the irrational boundary cusp α!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`cf-step-is-mat2Mul`](agda/src/Vol8ArithmeticHorizons.agda), [`cf-step-det-alternates`](agda/src/Vol8ArithmeticHorizons.agda) & [`cf-convergents-unimodular-sq`](agda/src/Vol8ArithmeticHorizons.agda)
  - **Lean 4 (Mathlib)** — [`cfStepGL`](lean/MathSpirals/Vol8ArithmeticHorizons.lean) (`GL (Fin 2) ℤ`), [`cfConvergentGL_eq_frame`](lean/MathSpirals/Vol8ArithmeticHorizons.lean), [`cfConvergent_det_alternating`](lean/MathSpirals/Vol8ArithmeticHorizons.lean), [`cfConvergent_unimodular_abs`](lean/MathSpirals/Vol8ArithmeticHorizons.lean) & [`klein_sails_even_below_and_odd_above`](lean/MathSpirals/Vol8ArithmeticHorizons.lean)

---

### 32 · Lamé's Theorem & the Lᵖ Superellipse Spiral
**Gabriel Lamé (1818 & 1844)**

<p align="center"><img src="assets/spirals/32-lame-superellipse-spiral.svg" width="840" alt="32 Lame Theorem and Lp Superellipse Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-32"><b>🔊 Listen (#32)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-32.mp3"><code>spiral-32.mp3</code></a> &ensp;—&ensp; <i>Lamé Fibonacci Euclidean division rhythmic pulses + continuous Lᵖ waveshaping morph</i></p>


<div align="center"><b>euclidSteps(a, b) = n &ensp; (a &gt; b &gt; 0) &emsp; ⟹ &emsp; a ≥ F<sub>n+2</sub>, &ensp; b ≥ F<sub>n+1</sub> &emsp; | &emsp; |x / a|<sup>p</sup> + |y / b|<sup>p</sup> = 1</b></div>

> **Historical Footnote — The Engineer Who Bridged Lᵖ Metric Geometry and Algorithmic Complexity:** Few mathematicians left twin legacies in two more distant eras than **Gabriel Lamé**. As a 23-year-old École Polytechnique graduate in 1818 (*Examen des différentes méthodes employées pour résoudre les problèmes de géométrie*), Lamé generalized Apollonius's ellipse into the L<sup>p</sup> curve family |x/a|<sup>p</sup> + |y/b|<sup>p</sup> = 1—continuously morphing across four-cusped astroids (p = 1/2), Manhattan taxicab diamonds (p = 1), Euclidean circles (p = 2), and Piet Hein's architectural **squircles** (p = 4 → ∞). Twenty-six years later in 1844 (*"Note sur la limite du nombre des divisions dans la recherche du plus grand commun diviseur entre deux nombres entiers"*, *Comptes Rendus*), Lamé founded **computational complexity theory**: proving that Euclid's GCD algorithm never exceeds five times the decimal digit count of the smaller input because consecutive **Fibonacci pairs (F<sub>n+2</sub>, F<sub>n+1</sub>)** form the unique slowest-possible logarithmic spiral descent!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`lame-fib-unit-quotient-step`](agda/src/Vol8ArithmeticHorizons.agda), [`euclidStepsNat`](agda/src/Vol8ArithmeticHorizons.agda) (`lame-fib-steps-1..7`) & [`lame-superellipse-Lp-invariant`](agda/src/Vol8ArithmeticHorizons.agda)
  - **Lean 4 (Mathlib)** — [`lame_euclidean_fib_lower_bound`](lean/MathSpirals/Vol8ArithmeticHorizons.lean), [`lame_theorem_exact`](lean/MathSpirals/Vol8ArithmeticHorizons.lean), [`lame_fibonacci_worst_case_sharp`](lean/MathSpirals/Vol8ArithmeticHorizons.lean) & [`lameSuperellipse_on_Lp_shell`](lean/MathSpirals/Vol8ArithmeticHorizons.lean)

---

### 33 · The p-adic Solenoid & Non-Archimedean Ultrametric Spiral
**Kurt Hensel (1897), Leopold Vietoris (1927) & David van Dantzig (1930)**

<p align="center"><img src="assets/spirals/33-padic-solenoid.svg" width="840" alt="33 The p-adic Solenoid and Ultrametric Spiral"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-33"><b>🔊 Listen (#33)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-33.mp3"><code>spiral-33.mp3</code></a> &ensp;—&ensp; <i>p-adic (p = 2) nested octave & sub-octave Cantor-modulated ghost partials</i></p>


<div align="center"><b>|x + y|<sub>p</sub> ≤ max(|x|<sub>p</sub>, |y|<sub>p</sub>) &emsp; Σ<sub>p</sub> = lim<sub>←</sub> (… ⟶<sub>×p</sub> ℝ / p<sup>n</sup>ℤ ⟶<sub>×p</sub> S¹) &emsp; |p<sup>n</sup>|<sub>p</sub> = p<sup>−n</sup> ⟶ 0</b></div>

> **Historical Footnote — Where Every Triangle Is Isosceles and Compact Threads Never Close:** In 1897 **Kurt Hensel** (*"Über eine neue Begründung der Theorie der algebraischen Zahlen"*) transplanted power-series expansions from Riemann surfaces into arithmetic, creating the field of **p-adic numbers** ℚ<sub>p</sub> where high powers p<sup>n</sup> become *microscopically small* (|p<sup>n</sup>|<sub>p</sub> = p<sup>−n</sup> → 0) and the **strong ultrametric inequality** |x + y|<sub>p</sub> ≤ max(|x|<sub>p</sub>, |y|<sub>p</sub>) forces **every triangle in ℚ<sub>p</sub> to be isosceles**! Topologizing this arithmetic hierarchy, **Leopold Vietoris (1927)** and **David van Dantzig (1930, *"Über topologisch homogene Kontinua"*)** constructed the **p-adic solenoid** Σ<sub>p</sub> = (ℝ × ℤ<sub>p</sub>) / ℤ = lim<sub>←</sub> S¹ via iterated degree-p circle coverings: embedded inside a 3D solid torus (later revived as the **Smale–Williams hyperbolic strange attractor**), Σ<sub>p</sub> is a compact, connected 1-dimensional abelian group whose cross-section is a totally disconnected Cantor set ℤ<sub>p</sub> and whose dense solenoidal leaves wind forever without path-closing!

- **Formal Verification:**
  - **Arend (HoTT)** — [`circleWrap`](arend/src/PadicSolenoid.ard), [`circleWrap_degree`](arend/src/PadicSolenoid.ard), [`PadicSolenoid`](arend/src/PadicSolenoid.ard), [`solenoidLoop_tower_law`](arend/src/PadicSolenoid.ard) & [`dyadicSolenoid_unit_loop_obstruction`](arend/src/PadicSolenoid.ard)
  - **Agda (`--safe`)** — [`solenoid-tower-comp`](agda/src/Vol8ArithmeticHorizons.agda), [`solenoid-thread-two-stage`](agda/src/Vol8ArithmeticHorizons.agda) & [`hensel-tree-branch-diff`](agda/src/Vol8ArithmeticHorizons.agda)
  - **Lean 4 (Mathlib)** — [`padic_strong_ultrametric_inequality`](lean/MathSpirals/Vol8ArithmeticHorizons.lean), [`padic_every_triangle_is_isosceles`](lean/MathSpirals/Vol8ArithmeticHorizons.lean) & [`padic_solenoid_fiber_contraction`](lean/MathSpirals/Vol8ArithmeticHorizons.lean) over `ℚ_[p]`

---

### 34 · Sierpiński Arrowhead Curve & Pascal's Triangle mod 2
**Édouard Lucas (1878) & Wacław Sierpiński (1915)**

<p align="center"><img src="assets/spirals/34-sierpinski-arrowhead.svg" width="840" alt="34 Sierpinski Arrowhead Curve and Pascal Triangle mod 2"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-34"><b>🔊 Listen (#34)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-34.mp3"><code>spiral-34.mp3</code></a> &ensp;—&ensp; <i>Pascal's Triangle mod 2 carry-free 16-step fractal arpeggio (d_H = log₂ 3)</i></p>


<div align="center"><b>C(a + b, a) ≡ 1 (mod 2) &ensp; ⟺ &ensp; (a &amp; b) = 0 &emsp; ∑<sub>n, k &lt; 2<sup>m</sup></sub> (C(n, k) mod 2) = 3<sup>m</sup> &emsp; 2<sup>d<sub>H</sub></sup> = 3 &ensp; (d<sub>H</sub> = log<sub>2</sub> 3)</b></div>

> **Historical Footnote — Carry-Free Binary Arithmetic & the Branching Curve:** In 1878 **Édouard Lucas** (*"Théorie des fonctions numériques simplement périodiques"*, *American Journal of Mathematics*) discovered that the prime-modular residue of a binomial coefficient C(n, k) mod p factors digit-by-digit in base p—so for p = 2, C(a + b, a) is odd if and only if adding a and b in binary produces **zero carries** ((a &amp; b) = 0), bridging 2-adic valuation (#33) directly to discrete cellular geometry. Thirty-seven years later in 1915 (*"Sur une courbe dont tout point est un point de ramification"*, *Comptes Rendus*), **Wacław Sierpiński** constructed his self-similar triangular gasket of Hausdorff dimension d<sub>H</sub> = log<sub>2</sub> 3 ≈ 1.585 where every dyadic doubling triples the active cells (2<sup>d<sub>H</sub></sup> = 3). Tracing that discrete mod-2 lattice via the ±60° hexagonal L-system (A → B − A − B, B → A + B + A) unfolds a single continuous space-filling **arrowhead spiral** converging onto the gasket!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`xorB-self`](agda/src/Vol8Metamathematics.agda), [`pascal-mod2-row3-solid`](agda/src/Vol8Metamathematics.agda), [`pascal-mod2-row4-void`](agda/src/Vol8Metamathematics.agda), [`lucasMod2BitSubmask`](agda/src/Vol8Metamathematics.agda), [`arrowStep-triples-segments`](agda/src/Vol8Metamathematics.agda) & [`arrowhead-segCount-pow3`](agda/src/Vol8Metamathematics.agda)
  - **Lean 4 (Mathlib)** — [`lucas_mod_two_step`](lean/MathSpirals/Vol8Metamathematics.lean), [`lucas_kummer_carry_free_mod_two`](lean/MathSpirals/Vol8Metamathematics.lean), [`lucas_choose_odd_iff_submask`](lean/MathSpirals/Vol8Metamathematics.lean), [`sierpinski_pascal_odd_count`](lean/MathSpirals/Vol8Metamathematics.lean), [`sierpinski_hausdorff_scaling`](lean/MathSpirals/Vol8Metamathematics.lean) & [`sierpinski_dyadic_generation_scaling`](lean/MathSpirals/Vol8Metamathematics.lean)

---

### 35 · Suslin Tree & the Countable Chain Condition (ccc) Horizon
**Mikhail Suslin (1920), Ronald Jensen (1968), Robert Solovay & Stanley Tennenbaum (1971)**

<p align="center"><img src="assets/spirals/35-suslin-tree-ccc.svg" width="840" alt="35 Suslin Tree and the Countable Chain Condition Horizon"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-35"><b>🔊 Listen (#35)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-35.mp3"><code>spiral-35.mp3</code></a> &ensp;—&ensp; <i>Suslin ω₁ suspended non-periodic overtone cluster + countable antichain chimes</i></p>


<div align="center"><b>OrderSeparable(L) &ensp; ⟹ &ensp; OrderCCC(L) &ensp; [ZFC Theorem] &emsp; | &emsp; OrderCCC(L) &ensp; ⟹? &ensp; OrderSeparable(L) &ensp; [ZFC Independent]</b></div>

> **Historical Footnote — The Posthumous Problem That Split Set-Theoretic Universes:** After dying of typhus in Moscow at age 25 during the 1919 epidemic, **Mikhail Suslin** left behind a single one-sentence question published posthumously in Volume 1 of *Fundamenta Mathematicae* (1920, *Problème 3*): Georg Cantor (1895) had characterized ℝ up to order-isomorphism as the unique unbounded dense Dedekind-complete linear order possessing a countable dense subset (*separability*); does weakening separability to the **Countable Chain Condition** (*ccc*—every pairwise-disjoint family of nonempty open intervals is countable) still force L ≅ ℝ? Equivalence via **Đuro Kurepa (1935)** and **Edwin Miller (1943)** recast the question into the existence of a **Suslin Tree**—an uncountable ω<sub>1</sub>-tree with neither uncountable branches (chains) nor uncountable horizontal slices (antichains). Half a century later, Suslin's Problem proved **independent of ZFC**: **Ronald Jensen (1968)** isolated the combinatorial diamond principle ♢ in Gödel's constructible universe L to build a Suslin tree, whereas **Robert Solovay & Stanley Tennenbaum (1971, *"Iterated Cohen Extensions and Souslin's Problem"*, *Annals of Mathematics*)** invented **iterated forcing** (and Martin's Axiom MA + ¬CH) to annihilate all Suslin trees step by transfinite step!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`SuslinTreeHorizon`](agda/src/Vol8Metamathematics.agda) (pure record specification, zero postulates) & [`separable-implies-ccc`](agda/src/Vol8Metamathematics.agda)
  - **Lean 4 (Mathlib)** — [`OrderCCC`](lean/MathSpirals/Vol8Metamathematics.lean), [`OrderSeparable`](lean/MathSpirals/Vol8Metamathematics.lean), [`IsSuslinTree`](lean/MathSpirals/Vol8Metamathematics.lean) & [`SuslinHypothesisFor`](lean/MathSpirals/Vol8Metamathematics.lean) (pure `Prop` definitions, zero custom axioms), [`orderSeparable_implies_orderCCC`](lean/MathSpirals/Vol8Metamathematics.lean), [`countableCofinal_implies_posetCCC`](lean/MathSpirals/Vol8Metamathematics.lean) & [`real_orderCCC`](lean/MathSpirals/Vol8Metamathematics.lean)

---

### 36 · Gödel Numbering, Cantor Pairing & the Lawvere Strange Loop
**Georg Cantor (1878), Kurt Gödel (1931), F. William Lawvere (1969) & Douglas Hofstadter (1979)**

<p align="center"><img src="assets/spirals/36-godel-cantor-strange-loop.svg" width="840" alt="36 Godel Numbering Cantor Pairing and Lawvere Strange Loop"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-36"><b>🔊 Listen (#36)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-36.mp3"><code>spiral-36.mp3</code></a> &ensp;—&ensp; <i>Shepard–Risset 6-octave endless self-referential Strange Loop (t = 6s ≡ t = 0s)</i></p>


<div align="center"><b>π(x, y) = (x + y)(x + y + 1)/2 + y : ℕ × ℕ ≃ ℕ &emsp; g : A ↠ (A → B) &ensp; ⟹ &ensp; ∀ f : B → B, &ensp; ∃ b = g(a<sub>0</sub>)(a<sub>0</sub>) = f(b)</b></div>

> **Historical Footnote — Arithmetic Spirals That Bend Back to Speak About Themselves:** In 1878 **Georg Cantor** (*"Ein Beitrag zur Mannigfaltigkeitslehre"*, *Crelle's Journal*) stunned Dedekind ("I see it, but I don't believe it!") by winding a single diagonal zig-zag spiral π(x, y) = (x + y)(x + y + 1)/2 + y bijectively across the entire plane lattice ℕ × ℕ ≃ ℕ. Half a century later in 1931 (*"Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I"*), **Kurt Gödel** weaponized lossless pairing and prime-exponent encodings to fold formal syntax trees into natural numbers ⌜φ⌝ ∈ ℕ, enabling arithmetic formulas to substitute their own codes into themselves. In 1969 **F. William Lawvere** (*"Diagonal Arguments and Cartesian Closed Categories"*) revealed that Cantor's 1891 diagonal theorem, Russell's paradox, Turing's halting obstruction, and Gödel's self-referential diagonal lemma are all avatars of **one two-line categorical fixed-point loop**: whenever g : A ↠ B<sup>A</sup> is point-surjective, evaluating diag(a) = f(g(a)(a)) at its preimage a<sub>0</sub> yields b = g(a<sub>0</sub>)(a<sub>0</sub>) = f(b)—christened by **Douglas Hofstadter (1979, *Gödel, Escher, Bach*)** as the ultimate **Strange Loop**!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`cantorPair-unpair`](agda/src/Vol8Metamathematics.agda), [`cantorUnpair-pair`](agda/src/Vol8Metamathematics.agda), [`godelEncode-injective`](agda/src/Vol8Metamathematics.agda), [`lawvere-fixed-point`](agda/src/Vol8Metamathematics.agda) & [`cantor-no-bool-surjection`](agda/src/Vol8Metamathematics.agda)
  - **Lean 4 (Mathlib)** — [`cantorPairEquiv`](lean/MathSpirals/Vol8Metamathematics.lean) (`ℕ × ℕ ≃ ℕ`), [`two_mul_cantorPair`](lean/MathSpirals/Vol8Metamathematics.lean), [`cantorPair_unpair`](lean/MathSpirals/Vol8Metamathematics.lean), [`cantorUnpair_pair`](lean/MathSpirals/Vol8Metamathematics.lean), [`godelEncode_injective`](lean/MathSpirals/Vol8Metamathematics.lean), [`lawvere_fixed_point`](lean/MathSpirals/Vol8Metamathematics.lean), [`cantor_no_surjection_bool`](lean/MathSpirals/Vol8Metamathematics.lean) & [`cantor_no_surjection_prop`](lean/MathSpirals/Vol8Metamathematics.lean)

---

## Volume IX · The Langlands Sanctuary: Analytic Number Theory & Grand Unification

*At the summit of the museum, **Volume IX** traces how the humblest local power-series spiral e<sup>iθ</sup> = ∑ (iθ)<sup>n</sup> / n! ascends into Dirichlet's multi-frequency L-function engine, illuminates the central critical point s = 1 of elliptic curves in the **Birch and Swinnerton-Dyer Conjecture**, and culminates in **Robert Langlands's** grand reciprocity uniting Galois arithmetic with automorphic harmonic analysis.*

### 37 · Taylor Expansion — The Microscopic Spiral Generator
**Brook Taylor (1715) & Leonhard Euler (1748)**

<p align="center"><img src="assets/spirals/37-taylor-microscopic-spiral.svg" width="840" alt="37 Taylor Expansion Microscopic Spiral Generator"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-37"><b>🔊 Listen (#37)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-37.mp3"><code>spiral-37.mp3</code></a> &ensp;—&ensp; <i>90° (+π/2) orthogonal factorial harmonic convergence chord</i></p>


<div align="center"><b>e<sup>iθ</sup> = ∑<sub>n=0</sub><sup>∞</sup> (iθ)<sup>n</sup> / n! = cos θ + i sin θ &emsp; c<sub>n+1</sub> = i · (θ / (n + 1)) · c<sub>n</sub> &emsp; f(s) = c<sub>r</sub> (s − s<sub>0</sub>)<sup>r</sup> + ⋯ &ensp; (c<sub>r</sub> ≠ 0)</b></div>

> **Historical Footnote — The 90-Degree Robotic Arm That Bends Straight Lines into Circles:** When **Brook Taylor** published *Methodus Incrementorum Directa et Inversa* in 1715, he forged an infinite-degree polynomial microscope translating local derivatives at a single point into global curves. In 1748 (*Introductio in analysin infinitorum*), **Leonhard Euler** fed purely imaginary angles iθ into Taylor's exponential series and uncovered the jewel e<sup>iθ</sup> = cos θ + i sin θ: geometrically, each successive Taylor vector c<sub>n+1</sub> = i · (θ / (n + 1)) c<sub>n</sub> turns by an exact **+90° right angle** from its predecessor, bending the straight vertical tangent 1 + iθ joint-by-joint onto the unit circle! Around any critical center s = s<sub>0</sub>, the first non-vanishing Taylor term c<sub>r</sub> (s − s<sub>0</sub>)<sup>r</sup> defines the **analytic order of vanishing** r—the exact local calculus invariant that governs #39 BSD at s<sub>0</sub> = 1.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`taylor-rot90-orthogonal`](agda/src/Vol9LanglandsSanctuary.agda), [`taylor-rot90-normSq`](agda/src/Vol9LanglandsSanctuary.agda) & [`taylor-order1-tangent`](agda/src/Vol9LanglandsSanctuary.agda)
  - **Lean 4 (Mathlib)** — [`taylor_exp_orthogonal_arm_step`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`euler_taylor_spiral_hasSum`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`euler_taylor_re_im`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`HasVanishingOrderAt`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`hasVanishingOrderAt_zero_iff`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`hasVanishingOrderAt_succ_eval_zero`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) & [`hasVanishingOrderAt_mul`](lean/MathSpirals/Vol9LanglandsSanctuary.lean)

---

### 38 · Dirichlet Series — The Universal Spiral Engine of L-Functions
**Peter Gustav Lejeune Dirichlet (1837) & Bernhard Riemann (1859)**

<p align="center"><img src="assets/spirals/38-dirichlet-lseries-engine.svg" width="840" alt="38 Dirichlet Series Universal Spiral Engine"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-38"><b>🔊 Listen (#38)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-38.mp3"><code>spiral-38.mp3</code></a> &ensp;—&ensp; <i>Logarithmic ln n complex polyphony weaving χ₄(n) Left & Möbius μ(n) Right</i></p>


<div align="center"><b>L(σ + it, a) = ∑<sub>n=1</sub><sup>∞</sup> a<sub>n</sub> n<sup>−σ</sup> e<sup>−it ln n</sup> &emsp; (f ⍟ g)(n) = ∑<sub>d ∣ n</sub> f(d) g(n/d) &emsp; L(f ⍟ g, s) = L(f, s) · L(g, s)</b></div>

> **Historical Footnote — Arithmetic Characters Conducting a Logarithmic Rotor Symphony:** In 1837 (*"Beweis des Satzes, dass jede unbegrenzte arithmetische Progression..."*), **Peter Gustav Lejeune Dirichlet** shattered a millennial barrier between algebra and analysis: to prove that every coprime progression a + qk harbors infinitely many primes, he attached periodic group characters χ(n) (such as χ<sub>4</sub>(1) = +1, χ<sub>4</sub>(3) = −1) to Euler's harmonic series. Under Bernhard Riemann's complex variable s = σ + it (1859), every positive integer n ≥ 1 becomes a complex rotor of amplitude |a<sub>n</sub>| n<sup>−σ</sup> spinning at **logarithmic angular velocity −ln n**, while multiplication of L-series mirrors **Dirichlet convolution** f ⍟ g (where **August Ferdinand Möbius's** 1832 parity function satisfies μ ⍟ ζ = 1). Swapping the arithmetic score a<sub>n</sub>—from χ<sub>4</sub>(n) to μ(n), elliptic traces a<sub>p</sub>(E), or Ramanujan's τ(n)—turns one universal Dirichlet engine into the entire cosmos of modern L-functions!

- **Formal Verification:**
  - **Agda (`--safe`)** — [`chi4-periodic-4`](agda/src/Vol9LanglandsSanctuary.agda), [`chi4-even-zero`](agda/src/Vol9LanglandsSanctuary.agda) & [`dirichlet-chord-normSq`](agda/src/Vol9LanglandsSanctuary.agda)
  - **Lean 4 (Mathlib)** — [`dirichlet_convolution_comm_assoc`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`dirichlet_moebius_zeta_inversion`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) (`μ * ζ = 1`), [`dirichlet_LSeries_convolution_mul`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`dirichlet_LSeries_term_modulus`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) & [`dirichlet_LSeries_term_log_phase`](lean/MathSpirals/Vol9LanglandsSanctuary.lean)

---

### 39 · The Birch and Swinnerton-Dyer Conjecture — Elliptic Curve L(E, s) at the Eye of the Storm
**Bryan Birch & Peter Swinnerton-Dyer (1965) & Clay Mathematics Institute (2000)**

<p align="center"><img src="assets/spirals/39-bsd-elliptic-storm-eye.svg" width="840" alt="39 Birch and Swinnerton-Dyer Elliptic Curve L-Function at Storm Eye"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-39"><b>🔊 Listen (#39)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-39.mp3"><code>spiral-39.mp3</code></a> &ensp;—&ensp; <i>s = 1 Storm-Eye 55/110 Hz sub-bass resonance + congruent curve y² = x³ − x traces a_p</i></p>


<div align="center"><b>E : y² = x³ − x &emsp; a<sub>p</sub> = p + 1 − #E(𝔽<sub>p</sub>) &emsp; |a<sub>p</sub>| ≤ 2√p &emsp; L(E, s) = c<sub>r</sub> (s − 1)<sup>r</sup> + ⋯ &ensp; ⟺<sup>BSD</sup> &ensp; r = rank E(ℚ)</b></div>

> **Historical Footnote — Midnight Runs on EDSAC 2 & the Calm Eye at s = 1:** During the early 1960s in Cambridge, **Bryan Birch** and **Peter Swinnerton-Dyer** spent nocturnal hours feeding elliptic curves into the vacuum-tube computer **EDSAC 2**, tabulating products of local finite-field densities #E(𝔽<sub>p</sub>) / p across hundreds of primes (*"Notes on elliptic curves. II"*, *Crelle's Journal*, 1965). Plotting their data revealed an astonishing law bridging local modular arithmetic and global Diophantine geometry: when an elliptic curve E / ℚ possesses infinitely many rational points (Mordell–Weil rank r ≥ 1), its Hasse–Weil spiral L(E, 1 + it) is drawn irresistibly into the **eye of the storm L(E, 1) = 0** with exact Taylor vanishing order r = rank E(ℚ); whereas for rank-0 curves such as the congruent-number curve y² = x³ − x (with verified Frobenius traces a<sub>3</sub> = 0, a<sub>5</sub> = −2, a<sub>7</sub> = 0, a<sub>11</sub> = 0, a<sub>13</sub> = +6, a<sub>17</sub> = +2), the spiral clears the origin at a nonzero central value L(E, 1) ≠ 0 (proved for CM rank-0 curves by **Coates & Wiles 1977** and **Gross–Zagier / Kolyvagin 1986–1988**). Formulated here strictly as a pure `Prop` with zero unproved axioms, **BSD** stands among the seven Clay Millennium Prize Problems.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`congruentCurve-count-F3`](agda/src/Vol9LanglandsSanctuary.agda), [`congruentCurve-count-F5`](agda/src/Vol9LanglandsSanctuary.agda), [`congruentCurve-count-F7`](agda/src/Vol9LanglandsSanctuary.agda), [`congruentCurve-count-F11`](agda/src/Vol9LanglandsSanctuary.agda), [`congruentCurve-count-F13`](agda/src/Vol9LanglandsSanctuary.agda) & [`BSDRankConjectureSpec`](agda/src/Vol9LanglandsSanctuary.agda) (pure record, zero postulates)
  - **Lean 4 (Mathlib)** — [`congruentCurve_frobenius_traces_small_primes`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) (`a_3=0, a_5=-2, a_7=0, a_11=0, a_13=6, a_17=2`), [`congruentCurve_hasse_bound_small_primes`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) (`a_p² ≤ 4p`), [`BirchSwinnertonDyerRankProp`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) (pure `Prop`), [`bsd_rank_zero_iff_central_nonvanishing`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) & [`bsd_positive_rank_forces_central_zero`](lean/MathSpirals/Vol9LanglandsSanctuary.lean)

---

### 40 · Langlands L-Functions & Modularity — The Grand Unification Horizon
**Yutaka Taniyama & Goro Shimura (1955), Robert Langlands (1967 / 1970), Andrew Wiles (1995) & Breuil–Conrad–Diamond–Taylor (2001)**

<p align="center"><img src="assets/spirals/40-langlands-grand-unification.svg" width="840" alt="40 Langlands L-Functions and Modularity Grand Unification"/></p>

<p align="center"><a href="https://accessnotessence.github.io/spirals-of-erlangen/#exhibit-40"><b>🔊 Listen (#40)</b></a> &ensp;·&ensp; <a href="docs/media/spiral-40.mp3"><code>spiral-40.mp3</code></a> &ensp;—&ensp; <i>Stereo Galois Gold (Left) & Automorphic Cyan (Right) beat-locking 4:5:6:8 Just Major Triad</i></p>


<div align="center"><b>L<sub>p</sub>(s) = ((1 − α<sub>p</sub> p<sup>−s</sup>)(1 − β<sub>p</sub> p<sup>−s</sup>))<sup>−1</sup> = (1 − a<sub>p</sub> p<sup>−s</sup> + χ(p) p<sup>k−1−2s</sup>)<sup>−1</sup> &emsp; L(ρ<sub>Galois</sub>, s) = L(π<sub>Automorphic</sub>, s)</b></div>

> **Historical Footnote — A Seventeen-Page Letter & Twin Spirals Locking Phase Across Mathematical Universes:** In January 1967, a 30-year-old **Robert Langlands** handed **André Weil** a handwritten 17-page letter (*"If you are willing to read it as pure speculation, I would appreciate that; if not—I am sure you have a waste basket handy"*) that forever redrew the map of mathematics. Langlands proposed that two seemingly alien worlds—the discrete **Galois universe** of algebraic equations, Frobenius traces a<sub>p</sub>, and arithmetic motives, and the continuous **Automorphic universe** of spectral harmonic analysis, modular cusp forms on ℍ / SL(2, ℤ), and Hecke eigenvalues c<sub>p</sub>—are secretly **phase-locked mirrors** sharing identical Euler products L(ρ, s) = L(π, s)! For 2-dimensional Galois representations attached to elliptic curves over ℚ (conjectured by **Yutaka Taniyama & Goro Shimura** in 1955), **Andrew Wiles** (1995, *Annals of Mathematics*, with **Richard Taylor**, completed in full generality by **Breuil, Conrad, Diamond & Taylor** in 2001) proved this exact reciprocity—vanquishing Fermat's Last Theorem along the way and crowning Klein's 1872 Erlangen vision of symmetry with modern mathematics' deepest Grand Unification.

- **Formal Verification:**
  - **Agda (`--safe`)** — [`satake-local-euler-factorization`](agda/src/Vol9LanglandsSanctuary.agda) & [`LanglandsReciprocitySpec`](agda/src/Vol9LanglandsSanctuary.agda) (pure record, zero postulates)
  - **Lean 4 (Mathlib)** — [`localEulerPolyGL2_satake_factorization`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`satake_conjugate_ramanujan_bound`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`localEulerFactorGL2_geometric_series`](lean/MathSpirals/Vol9LanglandsSanctuary.lean), [`LanglandsReciprocityProp`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) & [`EllipticModularityProp`](lean/MathSpirals/Vol9LanglandsSanctuary.lean) (pure `Prop`s), and [`langlands_reciprocity_preserves_vanishing_order`](lean/MathSpirals/Vol9LanglandsSanctuary.lean)

---

## Epilogue · Across Twenty-Three Centuries — From Syracuse's Sand to the Langlands Sanctuary

Standing at **Exhibit #40** and looking back across all nine volumes of *Spirals of Erlangen*, a single unbroken golden thread runs through twenty-three centuries of human thought.

It began around **225 BC** with **Conon of Samos** and **Archimedes** tracing kinematic lines in the dust of Syracuse—asking how uniform motion and uniform rotation weave area and tangency. Seventeen centuries later, **René Descartes**, **Evangelista Torricelli**, and **Jacob Bernoulli** looked into the logarithmic spiral and saw eternity in self-similarity: *"Eadem mutata resurgo"* (*Though changed, I arise the same*). In **1872**, a twenty-three-year-old **Felix Klein** stood at Erlangen and gave that insight its true name: every classical spiral—planar, spherical, toroidal, higher-dimensional, or Hilbertian—is the visible orbit γ(t) = exp(tA)v<sub>0</sub> of an invisible **continuous symmetry group**, while **Emmy Noether** (1918) revealed why nature's helical symmetries guard conserved physical currents from waveguides to DNA.

Yet mathematics refused to stop where smooth group symmetry ended. Following the spiral beyond Erlangen led us through **Henri Poincaré's** limit cycles and **William Thurston's** non-abelian Heisenberg *Nil* staircases; past **Kurt Gödel's** rotating time-machine light cones and **Roy Kerr's** frame-dragging black hole ergospheres; into **Kurt Hensel's**, **Leopold Vietoris's**, and **David van Dantzig's** ultrametric p-adic solenoids where every triangle is isosceles and compact threads wind forever without closing; across **Mikhail Suslin's** 1920 set-theoretic horizon where ZFC itself bifurcates; through **Georg Cantor's**, **Kurt Gödel's**, and **William Lawvere's** self-referential Strange Loop; and finally into **Brook Taylor's**, **Lejeune Dirichlet's**, **Bernhard Riemann's**, **Bryan Birch & Peter Swinnerton-Dyer's**, **Yutaka Taniyama's**, **Goro Shimura's**, **Andrew Wiles's**, and **Robert Langlands's** sanctuary—where arithmetic primes and automorphic waves sing the exact same L-function spiral across the complex plane.

To every mathematician named in these forty plaques—those who worked by oil lamp, on naval charts, during wartime captivity, in hospital wards at twenty-five, on vacuum-tube mainframes at midnight, or in quiet attics for seven solitary years—this museum is offered in deep gratitude and reverence. Across **Agda**, **Arend**, and **Lean**, we trace the theorems they proved and stand humbly before the open conjectures and set-theoretic horizons they left for future generations to climb. Letting formal definitions breathe directly into living geometric motion, we affirm that mathematics is neither a closed ledger nor a dusty archive, but a living spiral stretching beyond every horizon—*eadem mutata resurgo*.

---

## Repository Layout

```text
spirals-of-erlangen/
├── README.md                        # Encyclopedia exhibition hall (Unicode math + 3-language formal proofs)
├── LICENSE
├── .github/workflows/
│   ├── agda.yml                     # Green-light CI #1: Agda 2.8 (--safe) + dynamic SVG regeneration check
│   ├── arend.yml                    # Green-light CI #2: Arend 1.10 HoTT, Thurston Nil & p-adic Solenoid build
│   └── lean.yml                     # Green-light CI #3: Lean 4.8 + Mathlib analysis, GR, GL(2,ℤ) & p-adic build
├── assets/spirals/                  # Animated museum SVGs emitted directly by Agda (00..40 + Vol. VI V & VI)
├── docs/                            # GitHub Pages interactive hall (KaTeX + native <audio> + WebAudio synth)
│   ├── index.html                   # 41-track (#00–#40) + Vol. VI wings web gallery with native audio controls
│   ├── audio-engine.js              # Real-time WebAudio synthesizer & exclusive playback coordinator
│   ├── audio-profiles.json          # Structured mathematical acoustic catalog emitted by Agda AudioSynth
│   └── media/                       # Batch-packaged 128 kbps stereo soundscapes (spiral-00..40.mp3)
├── scripts/
│   └── build_audio.py               # Offline 44.1 kHz stereo WAV -> 128 kbps MP3 mathematical synthesizer
├── agda/                            # Agda 2.8 (--safe --without-K, zero postulates)
│   ├── MathSpirals.agda-lib
│   ├── emit-svgs.js                 # Thin I/O writer outputting Agda's compiled allSvgFiles strings
│   ├── emit-audio-json.js           # Thin I/O writer outputting Agda's compiled allAudioProfilesJson
│   └── src/
│       ├── Core/Prelude.agda        # Constructive commutative rings, trig/hyperbolic axioms, metadata records
│       ├── Overture00Leibniz.agda   # Overture #00: Leibniz 1712 epigraph 91-char DFT epicycles & SVG
│       ├── Vol1Planar.agda          # Exhibits 01–11 definitions, constructive theorems & discovery history
│       ├── Vol2Space.agda           # Exhibits 12–18 3D helices, spherical loxodrome, torus, DNA, superhelix
│       ├── Vol3HigherDim.agda       # Exhibits 19–20 ℝ²ᵏ Lie orbits & S³ Hopf fibration
│       ├── Vol4InfiniteDim.agda     # Exhibits 21–23 Hilbert screw lines, Wiener L² & quantum ℓ² conservation
│       ├── Vol5GodelCTC.agda        # Exhibit 24 Gödel metric tensor & supercritical CTC sign-flip proof
│       ├── Vol6Unification.agda     # Theorems I–VI: Inversion, Halley, Cesàro, Erlangen, Noether & Nil
│       ├── Vol7BeyondErlangen.agda  # Exhibits 25–30: Riemann ζ, Curlicue, Sacks, Limit Cycle, Kerr, Beltrami
│       ├── Vol8ArithmeticHorizons.agda # Exhibits 31–33: Klein Sails GL(2,ℤ), Lamé Lᵖ & Euclid, p-adic tower
│       ├── Vol8Metamathematics.agda # Exhibits 34–36: Sierpiński L-system, Suslin ccc, Cantor–Gödel–Lawvere
│       ├── Vol9LanglandsSanctuary.agda # Exhibits 37–40: Taylor 90° arm, Dirichlet χ₄, #E(𝔽_p), Satake GL₂
│       ├── AudioSynth.agda          # Pure --safe acoustic invariant mapper for all 41 spiral soundscapes (#00–#40)
│       └── Render/                  # Pure --safe Agda SVG layout, Euler-η, Poincaré disk, RK4 & animations
├── arend/                           # Arend 1.10 (pure HoTT, zero external dependencies)
│   ├── arend.yaml
│   └── src/
│       ├── HoTTFoundation.ard       # Path groupoid, dependent transport, pathOver, iso univalence
│       ├── UniversalCover.ard       # Contractible universal covering helix E → S¹, deck shifts, Ω(S¹) = ℤ
│       ├── TorusWinding.ard         # T² ≃ S¹ × S¹, (p, q)-toroidal spirals, exact bidegree Ω(T²) = ℤ × ℤ
│       ├── HopfSpiral.ard           # Coherent S¹ H-space phase multiplication & Hopf fiber winding charge
│       ├── IsometricHelix.ard       # Erlangen–Lie 1-parameter orbits & von Neumann–Schoenberg screw lines
│       ├── ThurstonNilTopology.ard  # Poincaré–Thurston trichotomy: E & S³ vs abelian T² vs non-abelian Nil
│       └── PadicSolenoid.ard        # Vietoris–van Dantzig p-adic solenoid inverse limit & leaf obstruction
└── lean/                            # Lean 4.8.0 + Mathlib v4.8.0
    ├── lean-toolchain
    ├── lakefile.lean
    ├── MathSpirals.lean
    ├── AxiomAudit.lean              # Zero-sorry / zero-custom-axiom audit across all flagship theorems
    └── MathSpirals/
        ├── Vol1Planar.lean          # Real derivatives, golden ratio φ² = φ+1, Smith Chart over ℂ
        ├── Vol2Space.lean           # Frenet speed/curvature/torsion, Lancret via HasDerivAt, DNA chord law
        ├── Vol3HigherDim.lean       # ℝ²ᵏ Lie group law & Hopf sphere-to-sphere identity over ℂ²
        ├── Vol4InfiniteDim.lean     # Arbitrary InnerProductSpace Schoenberg & Wiener helices, quantum ℓ²
        ├── Vol5GodelCTC.lean        # Real-analytic proof of g_φφ(ω, r) < 0 ↔ r > (2/ω)ln(1 + √2)
        ├── Vol6Unification.lean     # Theorems I–VI incl. Noether HasDerivAt helical conservation & Nil
        ├── Vol7BeyondErlangen.lean  # Exhibits 25–30: riemannZeta, Curlicue, Sacks, Limit Cycle, Kerr, ABC
        ├── Vol8ArithmeticHorizons.lean # Exhibits 31–33: Klein Sails GL(2,ℤ), Lamé fib bound & Lᵖ, Padic ℚ_p
        ├── Vol8Metamathematics.lean # Exhibits 34–36: Lucas mod 2, Suslin Separable→CCC, Cantor–Gödel–Lawvere
        └── Vol9LanglandsSanctuary.lean # Exhibits 37–40: Taylor HasSum, LSeries, BSD Prop & Langlands Prop
```

---

## Reproducing Formal Verification, Axiom Audit & Regenerating SVGs Locally

```bash
# 1. Agda 2.8: Verify all volumes under --safe --without-K & regenerate all animated SVGs
cd agda
agda --js --js-cjs --compile-dir=_build src/MathSpirals.agda
node emit-svgs.js
node emit-audio-json.js

# 1b. Synthesize 6-second stereo mathematical soundscapes (.mp3) from Agda's acoustic JSON
cd ..
python scripts/build_audio.py --all
cd agda

# 2. Arend 1.10: Verify Homotopy Type Theory, Thurston Nil & p-adic Solenoid topology (< 1 second)
cd ../arend
java -jar Arend.jar arend.yaml

# 3. Lean 4.8 + Mathlib: Fetch precompiled Mathlib cache, verify all volumes & run #print axioms audit
cd ../lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```
