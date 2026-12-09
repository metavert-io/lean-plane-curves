# Worked examples

Two files of examples come with the library, and `lake build` checks both of them (so does CI):

- [examples/Quickstart.lean](../examples/Quickstart.lean): one short use of each module.
- [examples/WorkedExamples.lean](../examples/WorkedExamples.lean): how the modules fit together. This page explains
  each of its examples; the code below is copied from that file.

To check one file on its own, after `lake build` (see [usage.md](usage.md)):

```bash
lake env lean examples/WorkedExamples.lean
```

No output means Lean accepted every example in it. `lake env lean examples/Quickstart.lean` prints the statements
of five headline theorems, from the `#check` lines at its end.

Both files start with `import PlaneCurves`. WorkedExamples also has these lines at the top, which the code below
relies on:

```lean
open Real
open scoped RealInnerProductSpace Topology
```

`open scoped RealInnerProductSpace` provides the inner product notation `⟪x, y⟫`, and `open scoped Topology` the
neighbourhood filter `𝓝 t`.

## Contents

- [Quickstart](#quickstart)
- [1. Catacaustics: reflection and envelopes together](#1-catacaustics-reflection-and-envelopes-together)
- [2. Involutes](#2-involutes)
- [3. Recovering a whole curve from its regular parameters](#3-recovering-a-whole-curve-from-its-regular-parameters)
- [4. Coordinates](#4-coordinates)
- [5. Rolling chains](#5-rolling-chains)
- [6. Fourier tools](#6-fourier-tools)
- [Examples inside the library files](#examples-inside-the-library-files)
- [Writing your own](#writing-your-own)

## Quickstart

[examples/Quickstart.lean](../examples/Quickstart.lean) has one use of each module:

- **Rolling.** A single circle of radius `δ` rolling at speed `v` is the chain with no arms (`M = 0`).
  `chain_isRolling` says it is a rolling motion, and `cycloid_track` that its track is the cycloid
  `(v t − δ sin(v t/δ), δ − δ cos(v t/δ))`. Then `not_approximableOn_neg_slope` rules out approximating the line
  `y = −2x` on `[0, 1]` by rolling curves.
- **Reflection.** Reflecting twice in a line gives the vector back (`reflectIn_reflectIn`), and reflection keeps
  lengths (`norm_reflectIn`).
- **Envelopes.** `sin` has finitely many zeros on `[0, 10]` (`finite_zeros_Icc`, with Mathlib's
  `Real.analyticOnNhd_sin` and `sin (π/2) ≠ 0`).

## 1. Catacaustics: reflection and envelopes together

Light leaves a point `L` and is reflected by a mirror curve. The reflected rays envelope a curve, the
*catacaustic* of the mirror. The string construction runs this backwards: given a curve `Γ`, it builds a mirror
whose catacaustic is `Γ`.

Let `Γ` have unit tangent direction `τ` (so `Γ' = lam • τ` for a signed speed `lam`) and signed arc length `q`
(`q' = lam`). The mirror is `m = Γ + μ • τ`, a point on the tangent line at distance `μ` from `Γ`, where `μ` is
chosen so that `‖m − L‖ = q + μ` (hypothesis `hdist`). `hpos` says the mirror point is not the light source and
`hfwd` that the light does not arrive along `τ`.

The example combines three theorems:

- `Reflection.string_singular_iff`: since `τ' ≠ 0` and `μ t ≠ 0`, the mirror is regular at `t` (its velocity is
  not zero);
- `Reflection.string_construction_reflDirOf`: so the ray from `L` is reflected at `m t` along `τ t`, the tangent
  line of `Γ`;
- `Envelope.isCharPointOf_tangent_iff`: on the family of these lines, the only characteristic point at `t` is
  `Γ t` itself.

```lean
/-- The string construction makes `Γ` the catacaustic of the mirror `Γ + μ • τ`. At a parameter
`t` where the tangent direction of `Γ` turns (`τ' ≠ 0`) and the mirror point is off `Γ`
(`μ t ≠ 0`), the ray from `L` is reflected along `τ t`, and the only characteristic point of the
reflected lines at `t` is the point of tangency `Γ t`. -/
example {Γ τ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam q μ : ℝ → ℝ} {L : EuclideanSpace ℝ (Fin 2)}
    {t μ' α : ℝ} {τ' p : EuclideanSpace ℝ (Fin 2)}
    (hΓ : HasDerivAt Γ (lam t • τ t) t) (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t)
    (hq : HasDerivAt q (lam t) t) (hunit : ∀ s, ‖τ s‖ = 1)
    (hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s) (hpos : 0 < q t + μ t)
    (hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < q t + μ t) (hτ' : τ' ≠ 0) (hμ0 : μ t ≠ 0) :
    Reflection.reflDirOf (fun s => Γ s + μ s • τ s) L t = τ t ∧
      (Envelope.IsCharPointOf (fun s => Γ s + μ s • τ s) τ t α p ↔ α = -μ t ∧ p = Γ t) := by
  -- The mirror is regular at `t`: its velocity vanishes only where `τ' = 0`.
  have hreg : (lam t + μ') • τ t + μ t • τ' ≠ 0 := fun h =>
    hτ' ((Reflection.string_singular_iff hΓ hτ hμ hq hunit hdist hpos hfwd hμ0).1 h)
  exact ⟨Reflection.string_construction_reflDirOf (Filter.EventuallyEq.of_eq rfl) hΓ hτ hμ hq
      hunit hdist hpos hfwd hreg,
    Envelope.isCharPointOf_tangent_iff hunit hτ hτ' hΓ hμ rfl⟩
```

Things to notice:

- The points live in `EuclideanSpace ℝ (Fin 2)`, which is both `Reflection.Plane` and `Envelope.Plane`, so the
  same `Γ`, `τ` and `μ` feed both theorems.
- `string_construction_reflDirOf` asks only that the mirror agree with `Γ + μ • τ` near `t`. Here the mirror is
  that function itself, and `Filter.EventuallyEq.of_eq rfl` turns the equality into the "near `t`" form.
- Every hypothesis is about the single parameter `t`, except `hunit` (for all `s`) and `hdist` (near `t`).

## 2. Involutes

Unwind a taut string from `Γ` along its tangent lines. If `σ` is a signed arc length (`σ' = lam`), the end of the
string is at `Γ − σ • τ`, the involute of `Γ`. `hasDerivAt_involute` computes its velocity, `−(σ t) • τ'`, and
`inner_involute_deriv` shows it is orthogonal to `τ t`. Together: the involute crosses every tangent line of `Γ` at
a right angle.

```lean
/-- Unwind a string from `Γ` along its tangent lines: if `σ' = lam` (a signed arc length), the end
of the string traces the involute `Γ - σ • τ`. It has a velocity at `t`, and that velocity is
orthogonal to the tangent direction `τ t`. -/
example {Γ τ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam σ : ℝ → ℝ} {t : ℝ}
    {τ' : EuclideanSpace ℝ (Fin 2)} (hΓ : HasDerivAt Γ (lam t • τ t) t) (hτ : HasDerivAt τ τ' t)
    (hσ : HasDerivAt σ (lam t) t) (hunit : ∀ s, ‖τ s‖ = 1) :
    ∃ v, HasDerivAt (fun s => Γ s - σ s • τ s) v t ∧ ⟪τ t, v⟫ = 0 :=
  ⟨_, Envelope.hasDerivAt_involute hΓ hτ hσ, Envelope.inner_involute_deriv hτ hunit⟩
```

The `_` is the velocity: Lean fills it in from the type of `hasDerivAt_involute`.

## 3. Recovering a whole curve from its regular parameters

The envelope theorem leaves out the parameters where `τ' = 0`. To get the whole curve back, you take the closure
of the points at the remaining parameters, which works when only finitely many were left out. If the singular
parameters are the zeros of an analytic function that is not identically zero (for analytic data, `‖τ'‖²` is such
a function unless `τ` is constant), `finite_zeros_Ioo` says there are finitely many, and
`mem_closure_image_Ioo_sdiff` finishes:

```lean
/-- Let `Γ` be continuous on `[a, b]`, and let its singular parameters be the zeros of an analytic
function `F` that is not identically zero. Then every point `Γ θ` with `θ ∈ [a, b]` is a limit of
points `Γ s` at regular parameters `s ∈ (a, b)`. -/
example {X : Type*} [TopologicalSpace X] {Γ : ℝ → X} {F : ℝ → ℝ} {a b θ x₀ : ℝ} (hab : a < b)
    (hF : AnalyticOnNhd ℝ F Set.univ) (hx₀ : F x₀ ≠ 0) (hΓ : ContinuousOn Γ (Set.Icc a b))
    (hθ : θ ∈ Set.Icc a b) :
    Γ θ ∈ closure (Γ '' (Set.Ioo a b \ {x ∈ Set.Ioo a b | F x = 0})) :=
  Envelope.mem_closure_image_Ioo_sdiff hab (Envelope.finite_zeros_Ioo hF hx₀ a b) hΓ hθ
```

`X` can be any topological space: the plane, `ℂ`, or something else.

## 4. Coordinates

Both planar modules have the same coordinate helpers: `mk x y` builds a point, `inner_coords` and `norm_sq_coords`
turn inner products and norms into coordinates, and `plane_ext` proves an equality of points one coordinate at a
time. Here they compute a reflection in the diagonal:

```lean
/-- Reflection in the diagonal `y = x` swaps the coordinates. -/
example (a b : ℝ) :
    Reflection.reflectIn (Reflection.mk 1 1) (Reflection.mk a b) = Reflection.mk b a := by
  rw [Reflection.reflectIn, Reflection.inner_coords, Reflection.norm_sq_coords]
  apply Reflection.plane_ext <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Reflection.mk_apply_zero,
      Reflection.mk_apply_one] <;>
    ring
```

The two modules define their helpers separately, so that each file can be copied on its own, but they are the same
functions on the same type:

```lean
/-- `Envelope` and `Reflection` work in the same plane, `EuclideanSpace ℝ (Fin 2)`, and their
`mk` agree, so results from the two files combine directly. -/
example (x y : ℝ) : Envelope.mk x y = Reflection.mk x y := rfl
```

## 5. Rolling chains

A *chain* is the rolling motion that `RollingCurves.chain_isRolling` builds from a drift `v`, arms of lengths
`ρ 1, …, ρ M > 0` turning at angular velocities `ω 1, …, ω M`, and an innermost radius `δ > 0`. The theorems about
general rolling motions (`IsRolling.*`) ask for decreasing positive radii, `RadiiOK`. The library does not state it
for chains, but it takes five lines:

```lean
/-- The radii of a chain decrease from the outer circle to the inner one and stay positive, so the
theorems about `IsRolling` that ask for `RadiiOK` apply to chains. -/
theorem chain_radiiOK {M : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) : RadiiOK (M + 1) (chainR M ρ δ) := by
  refine ⟨fun i hi hiM => ?_, ?_⟩
  · rw [chainR_succ (by omega : i ≤ M)]
    linarith [hρ i hi (by omega)]
  · rw [chainR_last]
    exact hδ
```

(This section of the file has `open RollingCurves`, so `chainR` means `RollingCurves.chainR`, and so on.) With it,
any general theorem applies to chains. Every chain stays in the closed upper half-plane:

```lean
/-- Every chain draws a curve in the closed upper half-plane. -/
example {M : ℕ} (v : ℝ) {ρ : ℕ → ℝ} (ω : ℕ → ℝ) {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) (t : ℝ) :
    0 ≤ (track (M + 1) (chainR M ρ δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ) t).im :=
  IsRolling.track_im_nonneg (by omega) (chain_radiiOK hρ hδ) (chain_isRolling v ω hρ hδ) t
```

`chain_track` gives the chain's track as an epicycle sum. Combined with determinacy (`IsRolling.track_unique`),
the same sum is drawn by *every* rolling motion with the chain's radii and speeds, whatever its centres and turning
angles:

```lean
/-- Rolling equals sliding, in both directions: any rolling motion of `M + 1` circles with a
chain's radii and speeds, whatever its centres and turning angles, draws exactly the chain's
epicycle sum. -/
example {M : ℕ} (v : ℝ) {ρ : ℕ → ℝ} (ω : ℕ → ℝ) {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) {c : ℕ → ℝ → ℂ} {A : ℕ → ℝ → ℝ}
    (h : IsRolling (M + 1) (chainR M ρ δ) (chainS M v ρ ω δ) c A) (t : ℝ) :
    track (M + 1) (chainR M ρ δ) c A t =
      ((v * t : ℝ) : ℂ) + (chainR M ρ δ 1 : ℂ) * Complex.I -
        Complex.I * ∑ j ∈ Finset.Ico 1 (M + 1),
          (ρ j : ℂ) * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I) -
        Complex.I * (δ : ℂ) *
          Complex.exp (((-(chainL v ρ ω (M + 1) / δ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [IsRolling.track_unique (by omega) (chain_radiiOK hρ hδ) h (chain_isRolling v ω hρ hδ) t]
  exact chain_track M v ρ ω δ t
```

Finally, the height of a chain's track. The outer radius is `δ + Σ ρ j`, so the imaginary part of the epicycle sum
is a sum of terms `c (1 − cos (w t))` with `c ≥ 0` (when the arms and `δ` are positive). Sums of this shape are
what the Fourier tools of the next section produce. The proof unfolds the real and imaginary parts with `simp only`
and finishes with `ring`:

```lean
/-- The height of a chain's track is a sum of terms `c (1 - cos (w t))`: since the outer radius is
`δ + Σ ρ j`, the imaginary part of the epicycle sum is `Σ ρ j (1 - cos (ω j t)) + δ (1 - cos (Ω t))`
with `Ω = -(v + Σ ρ j ω j) / δ`. Sums of this kind, with coefficients `≥ 0`, are what
`RollingCurves.exists_cos_sum_near_linear` provides (section 6). -/
example (M : ℕ) (v : ℝ) (ρ ω : ℕ → ℝ) (δ t : ℝ) :
    (track (M + 1) (chainR M ρ δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ) t).im =
      ∑ j ∈ Finset.Ico 1 (M + 1), ρ j * (1 - Real.cos (ω j * t)) +
        δ * (1 - Real.cos (-(chainL v ρ ω (M + 1) / δ) * t)) := by
  rw [chain_track]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero, one_mul,
    mul_one, sub_zero, zero_add, add_zero]
  simp only [chainR, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring
```

## 6. Fourier tools

`exists_cos_sum_near_linear` approximates a linear function `m t` (with `m ≥ 0`) uniformly on `[0, T]` by a finite
sum `Σ_{k=1}^{N} C/k² (1 − cos (2π k h t))` with `C ≥ 0`. Its proof uses the series
`Σ (1 − cos 2πnu)/n² = π²(u − u²)` (`hasSum_one_sub_cos`) on a short interval where `u − u²` is almost `u`. Here
it is used for `2t` on `[0, 1]` with error `1/100`:

```lean
/-- A finite sum `Σ_{k=1}^{N} C/k² (1 - cos (2π k w t))` with `C ≥ 0` and `w > 0` stays within
`1/100` of `2t` for all `t ∈ [0, 1]`. -/
example : ∃ (N : ℕ) (C w : ℝ), 0 ≤ C ∧ 0 < w ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |∑ k ∈ Finset.Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - cos (2 * π * k * (w * t))) - 2 * t| <
      1 / 100 := by
  obtain ⟨N, C, w, hC, hw, -, hnear⟩ := RollingCurves.exists_cos_sum_near_linear (m := 2)
    (T := 1) (η := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨N, C, w, hC, hw, hnear⟩
```

The theorem is an existence statement: it does not compute `N`, `C` or `w` for you.

## Examples inside the library files

Each library file ends with a few examples of its own:

- [Envelope.lean, section 6](../PlaneCurves/Envelope.lean): the tangent lines of the unit circle envelope the
  circle. It is a model for applying `isCharPointOf_tangent_iff` to a concrete curve: unit length from
  `norm_sq_coords` and `sin² + cos² = 1`, derivatives from `hasDerivAt_mk`, and `τ' ≠ 0` by computing its norm.
  Also: `sin` has finitely many zeros on `[0, 10]`.
- [Reflection.lean, section 5](../PlaneCurves/Reflection.lean): reflection in the `x`-axis and the `y`-axis, and
  the reflected ray of a point source is a unit vector that reflects back to the incoming ray.
- [RollingCurves.lean, section 9](../PlaneCurves/RollingCurves.lean): `cycloid_track` and
  `not_approximableOn_neg_slope`, which are theorems of the library.

## Writing your own

- Start a file with `import PlaneCurves` (or one module, such as `import PlaneCurves.Reflection`) and put it in the
  repository folder, or in your own project that depends on this one ([usage.md](usage.md)).
- `#check @Reflection.string_construction_reflDirOf` prints a theorem with all its hypotheses, implicit ones
  included.
- For a concrete curve, build points with `mk`, derivatives with `hasDerivAt_mk`, and prove `‖τ s‖ = 1` through
  `norm_sq_coords`, as the unit-circle example does.
- `#print axioms` on your own theorem shows which axioms it depends on; anything beyond `propext`,
  `Classical.choice` and `Quot.sound` deserves a look.
