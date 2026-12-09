# Library reference

Every declaration of lean-plane-curves, module by module, with a one-line description, and how the parts fit
together. The statements here are paraphrases: the Lean files are the authority, and `#check @Name` prints the
exact statement of any declaration. For installation and conventions see [usage.md](usage.md); for worked
examples see [examples.md](examples.md).

## Contents

- [Overview: how the modules fit together](#overview-how-the-modules-fit-together)
- [`PlaneCurves.Envelope`](#planecurvesenvelope): characteristic points, the envelope of tangent lines, involutes,
  finitely many singular parameters
- [`PlaneCurves.Reflection`](#planecurvesreflection): reflection in a line, the reflected ray of a point source, the
  string construction of catacaustics
- [`PlaneCurves.RollingCurves`](#planecurvesrollingcurves): circles rolling on a line and inside each other,
  epicycle chains, determinacy, no slip, Fourier tools, the cycloid
- [`PlaneCurves`](#planecurves): the root module

Headline theorems are in **bold**. They are the 18 theorems whose axioms `scripts/check_axioms.py` checks.

## Overview: how the modules fit together

| Module | Namespace | Plane | Lines |
|---|---|---|---:|
| [`PlaneCurves.Envelope`](../PlaneCurves/Envelope.lean) | `Envelope` | `EuclideanSpace ℝ (Fin 2)` | 309 |
| [`PlaneCurves.Reflection`](../PlaneCurves/Reflection.lean) | `Reflection` | `EuclideanSpace ℝ (Fin 2)` | 386 |
| [`PlaneCurves.RollingCurves`](../PlaneCurves/RollingCurves.lean) | `RollingCurves` | `ℂ` | 787 |

Each module imports only `Mathlib`; none imports another.

**Envelope and Reflection: catacaustics.** The catacaustic of a mirror lit from a point `L` is the envelope of the
reflected rays. The two files split that statement in two:

1. `Reflection.string_construction_reflDirOf`: the mirror `m = Γ + μ • τ` of the string construction reflects the
   ray from `L` at `m t` along `τ t`, so the reflected rays are the tangent lines of `Γ`.
2. `Envelope.isCharPointOf_tangent_iff`: where `τ'(t) ≠ 0`, the only characteristic point of the tangent lines at
   `t` is the point of tangency `Γ t`, so the tangent lines of `Γ` have `Γ` as envelope.
3. `Reflection.string_singular_iff`: when `μ t ≠ 0`, the mirror is singular exactly where `τ'(t) = 0`, the
   parameters that step 2 leaves out. `Envelope.finite_zeros_Icc` and `Envelope.mem_closure_image_Ioo_sdiff` show
   that leaving out finitely many parameters loses nothing after taking a closure.

Worked examples [1](examples.md#1-catacaustics-reflection-and-envelopes-together) and
[3](examples.md#3-recovering-a-whole-curve-from-its-regular-parameters) put these together.

**RollingCurves** stands on its own. Its parts fit together like this:

- `chain_isRolling` and `chain_track` build rolling motions with any prescribed epicycle sum as their track.
- The theorems `IsRolling.unique`, `IsRolling.track_unique`, `IsRolling.track_im_nonneg`, `IsRolling.noSlip_ground`
  and `IsRolling.noSlip` hold for every rolling motion (`IsRolling`), whether or not it comes from a chain.
- To apply them to a chain you need `RadiiOK (M + 1) (chainR M ρ δ)`; the worked example
  [`WorkedExamples.chain_radiiOK`](examples.md#5-rolling-chains) proves it in five lines.
- The height (imaginary part) of a chain's track is `Σ ρ j (1 - cos (ω j t)) + δ (1 - cos (Ω t))`: a sum of the
  same shape as the sums the Fourier tools (`exists_cos_sum_near_linear`) produce.
- `ApproximableOn` is the notion of approximation by rolling curves of MathOverflow question 75205, and
  `not_approximableOn_neg_slope` is a first fact about it.

## `PlaneCurves.Envelope`

Source: [PlaneCurves/Envelope.lean](../PlaneCurves/Envelope.lean). Namespace `Envelope`; opens `Real`, `Set`,
`Filter`, `Topology` and the scoped notations of `RealInnerProductSpace` (so `⟪p, q⟫` is the real inner product)
and `ContDiff`.

A family of lines is given by two functions `m r : ℝ → Plane`: the line with parameter `s` is
`{m s + α • r s | α ∈ ℝ}`, through `m s` with direction `r s`.

### Coordinates

| Declaration | What it says |
|---|---|
| `Plane` | The Euclidean plane, `EuclideanSpace ℝ (Fin 2)` (an `abbrev`). A point `p` has coordinates `p 0` and `p 1`. |
| `mk x y` | The point with coordinates `(x, y)`. |
| `mk_apply_zero`, `mk_apply_one` | `mk x y 0 = x` and `mk x y 1 = y` (simp lemmas). |
| `plane_ext` | Two points with the same coordinates are equal. |
| `eq_mk` | `p = mk (p 0) (p 1)`. |
| `inner_coords` | `⟪p, q⟫ = p 0 * q 0 + p 1 * q 1`. |
| `norm_sq_coords` | `‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2`. |
| `hasDerivAt_mk` | If `f` and `g` have derivatives `f'` and `g'` at `t`, then `s ↦ mk (f s) (g s)` has derivative `mk f' g'` at `t`. |
| `contDiffAt_mk` | If `f` and `g` are `C^n` at `t`, so is `s ↦ mk (f s) (g s)`. |

### Characteristic points

| Declaration | What it says |
|---|---|
| `IsCharPointOf m r t α p` | `p = m t + α • r t` is a characteristic point at `t` of the family of lines through `m s` with direction `r s`: `r` has a derivative `r'` at `t`, and `deriv m t + α • r'` is a multiple of `r t`. Where `r t ≠ 0` this is the classical envelope condition `F = ∂F/∂s = 0` for `F(p, s) = r(s) × (p − m(s))`. |
| `isCharPointOf_congr` | Only the germ of the directions matters: if `r₁ = r₂` near `t`, then `IsCharPointOf m r₁ t α p ↔ IsCharPointOf m r₂ t α p`. |

### Tangent-line families

Setting (section variables): a curve `Γ : ℝ → Plane`; a unit vector field `τ : ℝ → Plane` along the tangent lines,
with `‖τ s‖ = 1` for every `s` (hypothesis `hunit`); a signed speed `lam : ℝ → ℝ` with `Γ' = lam • τ`; and a
position `μ : ℝ → ℝ` along the tangent line. The lines of the family pass through `m = Γ + μ • τ` with direction
`τ`, so they are the tangent lines of `Γ`.

| Declaration | What it says |
|---|---|
| `inner_deriv_of_unit` | The derivative of a unit vector field is orthogonal to it: `⟪τ t, τ'⟫ = 0`. |
| `hasDerivAt_string` | The point `Γ + μ • τ` moves with velocity `(lam t + μ') • τ t + μ t • τ'`. |
| `charPoint_tangent_family` | The algebraic core: if `τ' ≠ 0`, then `c • τ t + μ t • τ' + α • τ'` is a multiple of `τ t` exactly when `α = -μ t`, for any `c`. |
| **`isCharPointOf_tangent_iff`** | The tangent lines of `Γ` have `Γ` as envelope: if `τ'(t) ≠ 0` and `m = Γ + μ • τ`, then `IsCharPointOf m τ t α p ↔ α = -μ t ∧ p = Γ t`. The only characteristic point at `t` is the point of tangency. |
| **`isCharPointOf_tangent_self`** | The point of tangency is always characteristic, also where `τ'(t) = 0` (where every point of the line is): `IsCharPointOf m τ t (-μ t) (Γ t)`. |

### Involutes

A string unwound from `Γ` along its tangent lines has its end at the involute `Γ - σ • τ`, where `σ` is a signed
arc length (`σ' = lam`).

| Declaration | What it says |
|---|---|
| `hasDerivAt_involute` | The involute `Γ - σ • τ` has velocity `-(σ t) • τ'` at `t`. |
| **`inner_involute_deriv`** | That velocity is orthogonal to `τ t`: `⟪τ t, -(σ t) • τ'⟫ = 0`. The involute meets every tangent line of `Γ` at a right angle. |

### Finitely many singular parameters

| Declaration | What it says |
|---|---|
| `analyticAt_sqrt` | `Real.sqrt` is analytic at every `x > 0`. |
| **`finite_zeros_Icc`** | A function `F : ℝ → ℝ` that is analytic on all of `ℝ` (`AnalyticOnNhd ℝ F univ`) and not identically zero (`F x₀ ≠ 0`) has finitely many zeros in `[a, b]`. |
| `finite_zeros_Ioo` | The same in `(a, b)`. |
| `mem_closure_Ioo_sdiff` | If `a < b` and `F` is finite, every `θ ∈ [a, b]` lies in the closure of `(a, b) \ F`. |
| **`mem_closure_image_Ioo_sdiff`** | If `a < b`, `f` is continuous on `[a, b]` (with values in any topological space) and `F` is finite, then `f θ` lies in the closure of `f '' ((a, b) \ F)` for every `θ ∈ [a, b]`. |

The examples at the end of the file show that the tangent lines of the unit circle envelope it (every hypothesis of
`isCharPointOf_tangent_iff` discharged for a concrete curve) and that `sin` has finitely many zeros on `[0, 10]`.

## `PlaneCurves.Reflection`

Source: [PlaneCurves/Reflection.lean](../PlaneCurves/Reflection.lean). Namespace `Reflection`; opens `Filter`,
`Topology` and the scoped notations of `RealInnerProductSpace` and `ContDiff`.

### Coordinates

`Plane`, `mk`, `mk_apply_zero`, `mk_apply_one`, `plane_ext`, `eq_mk`, `inner_coords`, `norm_sq_coords`,
`hasDerivAt_mk` and `contDiffAt_mk` are the same as in `Envelope`, repeated so that the file can be used on its own.
`Reflection.Plane` and `Envelope.Plane` are the same type, and `Reflection.mk x y = Envelope.mk x y` holds by `rfl`.

### Reflection in a line

| Declaration | What it says |
|---|---|
| `reflectIn w u` | The mirror image of `u` in the line spanned by `w`: `(2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w - u`. For `w = 0` this is `-u`; the lemmas below assume `w ≠ 0`. |
| `inner_reflectIn_left` | Reflection keeps the component along the line: `⟪reflectIn w u, w⟫ = ⟪u, w⟫`. |
| `norm_reflectIn` | Reflection keeps lengths: `‖reflectIn w u‖ = ‖u‖`. |
| `reflectIn_reflectIn` | Reflecting twice gives the vector back. |
| `reflectIn_smul_left` | Only the line matters: `reflectIn (c • w) u = reflectIn w u` for `c ≠ 0`. |
| `reflectIn_self` | The direction of the line is fixed: `reflectIn w w = w`. |
| **`reflectIn_eq_of_inner_eq`** | The reflection law: two different unit vectors `u ≠ v` with the same component along `w ≠ 0` are mirror images of each other, `reflectIn w u = v`. |

### The reflected direction for a point source

| Declaration | What it says |
|---|---|
| `reflDirOf m L t` | The direction of the ray from the point source `L` after reflection at `m t` on the mirror curve `m`: the unit vector from `L` to `m t`, reflected in the tangent line (spanned by `deriv m t`). |
| `reflDirOf_congr` | It depends only on the mirror near `t`. |
| `hasDerivAt_norm_sub` | If `m t ≠ L`, the distance `‖m s - L‖` changes at the rate `⟪u, m'⟫`, where `u` is the unit vector from `L` to `m t`. |

### The string construction

Setting (section variables): `Γ`, `τ` and `lam` as in `Envelope` (`Γ' = lam • τ`, `‖τ s‖ = 1`); a signed arc length
`q` with `q' = lam`; a position `μ` along the tangent line; and the light source `L`. The mirror is `Γ + μ • τ`.
The hypotheses of the main theorem:

| Hypothesis | Meaning |
|---|---|
| `hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s` | The string condition, near `t`: a taut string of fixed length runs from `L` to the mirror point, along the tangent line, then along `Γ`. |
| `hpos : 0 < q t + μ t` | The mirror point is not the light source. |
| `hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < q t + μ t` | The light does not arrive along `τ t`. |
| `hreg : (lam t + μ') • τ t + μ t • τ' ≠ 0` | The mirror is regular at `t` (its velocity is not zero); by `string_singular_iff` this holds when `μ t ≠ 0` and `τ' ≠ 0`. |

| Declaration | What it says |
|---|---|
| `inner_deriv_of_unit`, `hasDerivAt_string`, `charPoint_tangent_family` | Copies of the `Envelope` lemmas of the same names, so that the file stands alone. |
| `inner_incoming_string` | Fermat's principle, from differentiating the string condition: the incoming unit vector (from `L` to the mirror point) has component `lam t + μ'` along the mirror's velocity. |
| `inner_tau_string` | So does `τ t`. |
| `incoming_ne_tau` | The incoming unit vector is not `τ t` when the light does not arrive along `τ t`. |
| **`reflect_string`** | At a regular point of the mirror, the incoming unit vector reflected in the line of the mirror's velocity is `τ t`. |
| **`string_singular_iff`** | If `μ t ≠ 0`, the mirror's velocity is zero exactly when `τ' = 0` (an inflection of `Γ`). |
| **`string_construction_reflDirOf`** | The string construction: if the mirror `m` agrees with `Γ + μ • τ` near `t` and the hypotheses above hold, then `reflDirOf m L t = τ t`. Every ray from `L` is reflected along a tangent line of `Γ`, so (with `Envelope.isCharPointOf_tangent_iff`) `Γ` is the catacaustic of the mirror. For a global equality `hm : m = fun s => Γ s + μ s • τ s`, pass `Filter.EventuallyEq.of_eq hm`. |

The examples at the end of the file reflect in the `x`-axis and the `y`-axis, and show that the reflected ray is a
unit vector that reflects back to the incoming ray.

## `PlaneCurves.RollingCurves`

Source: [PlaneCurves/RollingCurves.lean](../PlaneCurves/RollingCurves.lean). Namespace `RollingCurves`, with the
helper namespaces `RollingCurves.D` and `RollingCurves.F`; opens `Complex` and `Finset`.

The plane is `ℂ`. The circles `C₁, …, Cₙ` are numbered from `1`; the data are functions of the index, and values
at index `0` or above `n` are not used. Circle `i` has radius `r i`, rolling speed `s i`, centre `c i t` and
counterclockwise turning angle `A i t` at time `t ∈ ℝ`.

### Material points and the rolling predicate

| Declaration | What it says |
|---|---|
| `rimPoint c ρ A β` | The material point at body angle `β` (counterclockwise from the point that was lowest at time `0`) of a circle with centre `c` and radius `ρ` that has turned counterclockwise by `A`: `c - I ρ e^{i(A + β)}`. |
| `IsRolling n r s c A` | The circles roll. At time `0` each `Cᵢ` rests on the `x`-axis, tangent to it at the origin (`c i 0 = r i * I`, `A i 0 = 0`). `C₁` rolls on the `x`-axis: its centre is at `s 1 * t + r 1 * I`, and its material point at arc length `s 1 * t` is at `(s 1 * t, 0)`. For `i < n`, `Cᵢ₊₁` rolls on the inside of `Cᵢ`: their material points at arc length `s (i + 1) * t` coincide, and the centres are `r i - r (i + 1)` apart. |
| `track n r c A t` | The rolling curve: where the material point of the innermost circle `Cₙ` that touched the origin at time `0` is at time `t`. |
| `RadiiOK n r` | `r 1 > r 2 > ⋯ > r n > 0`. |
| `ApproximableOn f X` | `f` is approximated on `[0, X]` by rolling curves, in the sense of MathOverflow question 75205: for every `ε > 0` some rolling motion (`n ≥ 1`, decreasing positive radii) has a track that, up to a time `T ≥ 0`, stays in the strip `0 ≤ x ≤ X` within vertical distance `ε` of the graph of `f`, and is at `x = X` at time `T`. |
| `RadiiOK.pos` | Under `RadiiOK n r`, every radius `r 1, …, r n` is positive. |
| `norm_rimPoint_sub` | A rim point lies at distance `ρ` from the centre (`ρ ≥ 0`). |
| `rimPoint_congr` | `rimPoint` depends on the turning angle `A` only through `e^{iA}`. |
| `hasDerivAt_rimPoint` | The velocity of a point on a moving, turning circle: with centre velocity `c'`, turning rate `a` and body-angle rate `b` it is `c' + (a + b) I (P - c)`, where `P` is the point; with `b = 0` this is the rigid-body velocity of a material point. |
| `centre_eq_of_internal_tangent` | Two circles touching from inside (radii `ρ < R`, contact point `P`): the small centre lies on the segment from the big centre `c` to `P`, at `c + ((R - ρ) / R) (P - c)`. |
| `D.exp_split` | `e^{i(x + β)} = e^{ix} e^{iβ}`. |

### Realization: rolling equals sliding

Data: arms `j = 1, …, M` with lengths `ρ j > 0` and angular velocities `ω j`, an innermost radius `δ > 0`, and a
drift `v` (the speed of `C₁`). The chain has `M + 1` circles.

| Declaration | What it says |
|---|---|
| `chainR M ρ δ i` | The radius of circle `i`: `δ + ρ i + ⋯ + ρ M`. |
| `chainL v ρ ω i` | `v + ρ 1 ω 1 + ⋯ + ρ (i - 1) ω (i - 1)`. |
| `chainS M v ρ ω δ` | The rolling speeds: `v` for circles `0` and `1`, and `chainL v ρ ω i + chainR M ρ δ i * ω i` for circle `i + 1` when `i ≥ 1`. |
| `chainA M v ρ ω δ i t` | The turning angle of circle `i`: `-(chainL v ρ ω i / chainR M ρ δ i) * t`. |
| `chainC M v ρ ω δ i t` | The centre of circle `i`: `v t + chainR M ρ δ 1 * I - I Σ_{j=1}^{i-1} ρ j e^{i ω j t}`. |
| `chainR_succ` | `chainR i = chainR (i + 1) + ρ i` for `i ≤ M`. |
| `chainR_last` | `chainR (M + 1) = δ`. |
| `chainR_one_sub` | `chainR 1 - (ρ 1 + ⋯ + ρ (i - 1)) = chainR i`. |
| `chainR_pos` | With positive arms and `δ > 0`, every `chainR i` with `i ≥ 1` is positive. |
| `chainS_succ` | The speed of circle `i + 1` (`i ≥ 1`) is `chainL v ρ ω i + chainR M ρ δ i * ω i`. |
| **`chain_isRolling`** | Rolling equals sliding: for any `v`, `ω`, arms `ρ j > 0` and `δ > 0`, the chain is a rolling motion, `IsRolling (M + 1) (chainR M ρ δ) (chainS M v ρ ω δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ)`. |
| **`chain_track`** | Its track is the epicycle sum `v t + r₁ I - I Σ_{j=1}^{M} ρ j e^{i ω j t} - I δ e^{i Ω t}`, with outer radius `r₁ = chainR M ρ δ 1` and `Ω = -(v + Σ ρ j ω j) / δ`. |

### Determinacy

| Declaration | What it says |
|---|---|
| `D.exp_eq_of_rimPoint_eq` | Two rim points with the same centre, radius `ρ ≠ 0` and body angle are equal only if `e^{iA} = e^{iA'}`. |
| **`IsRolling.unique`** | Radii and speeds fix every position: two rolling motions with the same radii (satisfying `RadiiOK`) and speeds have the same centres, and turning angles that agree up to multiples of `2π`, at every time. |
| `IsRolling.track_unique` | So they have the same track (`n ≥ 1`). |

### Containment

| Declaration | What it says |
|---|---|
| `IsRolling.norm_centre_sub_le` | The centre of `Cᵢ` stays within `r 1 - r i` of the centre of `C₁`. |
| **`IsRolling.track_im_nonneg`** | Every track stays in the closed upper half-plane: `0 ≤ (track n r c A t).im` (for `n ≥ 1` and `RadiiOK n r`). |

### No slip

| Declaration | What it says |
|---|---|
| **`IsRolling.noSlip_ground`** | For a rolling motion (`n ≥ 1`, `RadiiOK`) whose `C₁` has a velocity `c'` and turning rate `a` at `t`, the material point of `C₁` at the ground contact has velocity `0`. |
| **`IsRolling.noSlip`** | At each inner contact (`RadiiOK`), if both circles have velocities and turning rates at `t`, their material points at the contact have the same velocity. So the arc-length definition `IsRolling` is rolling without slipping. |

### Fourier tools for epicycle sums

| Declaration | What it says |
|---|---|
| `F.cos_series` | `Σ cos (2π n u) / n² = π² (u² - u + 1/6)` for `u ∈ [0, 1]`, from Mathlib's Bernoulli-polynomial series. |
| `F.sum_Ico_one` | A sum over `1, …, N` equals the sum over `0, …, N` when the term at `0` is `0`. |
| `hasSum_one_sub_cos` | `Σ (1 - cos (2π n u)) / n² = π² (u - u²)` for `u ∈ [0, 1]`. |
| `tail_bound` | For `C ≥ 0`, the tail of `Σ C/k² (1 - cos (2π k u))` after `N` terms lies between `0` and `2C` times the tail of `Σ 1/k²`. |
| `tail_small` | The tail of `Σ 1/k²` after `N` terms is below any `η > 0` for some `N`. |
| **`exists_cos_sum_near_linear`** | For `m ≥ 0`, `T ≥ 0` and `η > 0` there are `N`, `C ≥ 0` and `h > 0` (with `C > 0` or `N = 0`) such that `|Σ_{k=1}^{N} C/k² (1 - cos (2π k h t)) - m t| < η` for every `t ∈ [0, T]`. |

### The drift coordinate

| Declaration | What it says |
|---|---|
| `xfun_mono` | For `δ > 0`, `t ↦ t - δ sin (t / δ)` (the `x`-coordinate of a cycloid drawn at unit speed) is monotone. |
| `exists_T` | For `δ, X > 0` it reaches `X`: `T - δ sin (T / δ) = X` for some `T ∈ [0, X + δ]`. |

### Examples

| Declaration | What it says |
|---|---|
| **`cycloid_track`** | One circle draws the cycloid: the chain with no arms (`M = 0`) has the track `(v t - δ sin (v t / δ)) + (δ - δ cos (v t / δ)) I`. |
| **`not_approximableOn_neg_slope`** | For `m < 0` and `X > 0`, the line `x ↦ m x` is not `ApproximableOn` `[0, X]`, because every track stays in the closed upper half-plane. |

## `PlaneCurves`

[PlaneCurves.lean](../PlaneCurves.lean) imports the three modules above, so `import PlaneCurves` brings in the whole
library. It declares nothing of its own.
