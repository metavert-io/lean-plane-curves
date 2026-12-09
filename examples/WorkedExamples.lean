/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import PlaneCurves

/-!
# Worked examples

How the three files of the library fit together; `docs/examples.md` explains each example. Build
with `lake build`, or check this file alone with `lake env lean examples/WorkedExamples.lean`.

1. Catacaustics: the string construction (`Reflection`) and the envelope theorem (`Envelope`)
   together make a curve `Γ` the catacaustic of the mirror `Γ + μ • τ`.
2. Involutes: the end of a string unwound from a curve moves at right angles to its tangent lines.
3. Closures: a whole curve is the closure of its points at the regular parameters when the
   singular parameters are the zeros of an analytic function.
4. Coordinates: reflection in the diagonal swaps the coordinates, and `Envelope` and `Reflection`
   work in the same plane.
5. Rolling chains: the radii of a chain decrease, every chain draws a curve in the closed upper
   half-plane, any rolling motion with a chain's radii and speeds draws the chain's epicycle sum,
   and the height of that curve is a sum of terms `c (1 - cos (w t))`.
6. Fourier tools: a sum `Σ C/k² (1 - cos (2π k w t))` within `1/100` of `2t` on `[0, 1]`.
-/

open Real
open scoped RealInnerProductSpace Topology

namespace WorkedExamples

/-! ## 1. Catacaustics: reflection and envelopes together -/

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

/-! ## 2. Involutes -/

/-- Unwind a string from `Γ` along its tangent lines: if `σ' = lam` (a signed arc length), the end
of the string traces the involute `Γ - σ • τ`. It has a velocity at `t`, and that velocity is
orthogonal to the tangent direction `τ t`. -/
example {Γ τ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam σ : ℝ → ℝ} {t : ℝ}
    {τ' : EuclideanSpace ℝ (Fin 2)} (hΓ : HasDerivAt Γ (lam t • τ t) t) (hτ : HasDerivAt τ τ' t)
    (hσ : HasDerivAt σ (lam t) t) (hunit : ∀ s, ‖τ s‖ = 1) :
    ∃ v, HasDerivAt (fun s => Γ s - σ s • τ s) v t ∧ ⟪τ t, v⟫ = 0 :=
  ⟨_, Envelope.hasDerivAt_involute hΓ hτ hσ, Envelope.inner_involute_deriv hτ hunit⟩

/-! ## 3. Recovering a whole curve from its regular parameters -/

/-- Let `Γ` be continuous on `[a, b]`, and let its singular parameters be the zeros of an analytic
function `F` that is not identically zero. Then every point `Γ θ` with `θ ∈ [a, b]` is a limit of
points `Γ s` at regular parameters `s ∈ (a, b)`. -/
example {X : Type*} [TopologicalSpace X] {Γ : ℝ → X} {F : ℝ → ℝ} {a b θ x₀ : ℝ} (hab : a < b)
    (hF : AnalyticOnNhd ℝ F Set.univ) (hx₀ : F x₀ ≠ 0) (hΓ : ContinuousOn Γ (Set.Icc a b))
    (hθ : θ ∈ Set.Icc a b) :
    Γ θ ∈ closure (Γ '' (Set.Ioo a b \ {x ∈ Set.Ioo a b | F x = 0})) :=
  Envelope.mem_closure_image_Ioo_sdiff hab (Envelope.finite_zeros_Ioo hF hx₀ a b) hΓ hθ

/-! ## 4. Coordinates -/

/-- Reflection in the diagonal `y = x` swaps the coordinates. -/
example (a b : ℝ) :
    Reflection.reflectIn (Reflection.mk 1 1) (Reflection.mk a b) = Reflection.mk b a := by
  rw [Reflection.reflectIn, Reflection.inner_coords, Reflection.norm_sq_coords]
  apply Reflection.plane_ext <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Reflection.mk_apply_zero,
      Reflection.mk_apply_one] <;>
    ring

/-- `Envelope` and `Reflection` work in the same plane, `EuclideanSpace ℝ (Fin 2)`, and their
`mk` agree, so results from the two files combine directly. -/
example (x y : ℝ) : Envelope.mk x y = Reflection.mk x y := rfl

/-! ## 5. Rolling chains -/

section Rolling

open RollingCurves

/-- The radii of a chain decrease from the outer circle to the inner one and stay positive, so the
theorems about `IsRolling` that ask for `RadiiOK` apply to chains. -/
theorem chain_radiiOK {M : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) : RadiiOK (M + 1) (chainR M ρ δ) := by
  refine ⟨fun i hi hiM => ?_, ?_⟩
  · rw [chainR_succ (by omega : i ≤ M)]
    linarith [hρ i hi (by omega)]
  · rw [chainR_last]
    exact hδ

/-- Every chain draws a curve in the closed upper half-plane. -/
example {M : ℕ} (v : ℝ) {ρ : ℕ → ℝ} (ω : ℕ → ℝ) {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) (t : ℝ) :
    0 ≤ (track (M + 1) (chainR M ρ δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ) t).im :=
  IsRolling.track_im_nonneg (by omega) (chain_radiiOK hρ hδ) (chain_isRolling v ω hρ hδ) t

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

end Rolling

/-! ## 6. Fourier tools -/

/-- A finite sum `Σ_{k=1}^{N} C/k² (1 - cos (2π k w t))` with `C ≥ 0` and `w > 0` stays within
`1/100` of `2t` for all `t ∈ [0, 1]`. -/
example : ∃ (N : ℕ) (C w : ℝ), 0 ≤ C ∧ 0 < w ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |∑ k ∈ Finset.Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - cos (2 * π * k * (w * t))) - 2 * t| <
      1 / 100 := by
  obtain ⟨N, C, w, hC, hw, -, hnear⟩ := RollingCurves.exists_cos_sum_near_linear (m := 2)
    (T := 1) (η := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨N, C, w, hC, hw, hnear⟩

end WorkedExamples
