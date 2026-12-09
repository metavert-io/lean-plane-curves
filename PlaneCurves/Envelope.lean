/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import Mathlib

/-!
# Envelopes of line families and involutes

A family of lines `s ↦ {m s + α • r s | α ∈ ℝ}` has the characteristic point `m t + α • r t` at `t`
(`IsCharPointOf`) when `m'(t) + α • r'(t)` is parallel to `r t`: the classical envelope condition
`F = ∂F/∂s = 0` for `F(p, s) = r(s) × (p − m(s))`. The envelope is the set of these points.
For the tangent lines of a curve `Γ` with unit direction `τ`, drawn through points `m = Γ + μ • τ`
on them, the only characteristic point at `t` is `Γ t` (with `α = -μ t`), as long as `τ'(t) ≠ 0`
(`isCharPointOf_tangent_iff`). Where `τ'(t) = 0` the line is stationary (an inflection of the
envelope) and every point of it passes the test, so those parameters must be left out. They must
also be finitely many, so that the closure over the remaining parameters gives back the whole
curve: an analytic function that is not identically zero has finitely many zeros on a compact
interval (`finite_zeros_Icc`), and `[a, b]` lies in the closure of `(a, b)` minus a finite set
(`mem_closure_Ioo_sdiff`, `mem_closure_image_Ioo_sdiff`). Involutes: the end of a string unwound
from `Γ` meets every tangent line at a right angle (`inner_involute_deriv`). Coordinates: `mk x y`.
Written for MathOverflow question 464148, which asks for a mirror whose catacaustic is the heart curve:
there the reflected rays are the tangent lines of the target curve, the mirror is a string
construction `Γ + μ • τ` (`Reflection.lean`), and the catacaustic is the closure of the characteristic
points over the regular parameters.
-/

namespace Envelope

open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## 1. Points of the plane from coordinates -/

/-- The point with coordinates `(x, y)`. -/
noncomputable def mk (x y : ℝ) : Plane :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

/-- The first coordinate of `mk x y` is `x`. -/
@[simp] lemma mk_apply_zero (x y : ℝ) : mk x y 0 = x := by
  simp [mk]

/-- The second coordinate of `mk x y` is `y`. -/
@[simp] lemma mk_apply_one (x y : ℝ) : mk x y 1 = y := by
  simp [mk]

/-- Two points of the plane with the same coordinates are equal. -/
lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  exact PiLp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- Every point is `mk` of its two coordinates. -/
lemma eq_mk (p : Plane) : p = mk (p 0) (p 1) := by
  exact plane_ext (by simp) (by simp)

/-- The inner product in coordinates: `⟪p, q⟫ = p₀ q₀ + p₁ q₁`. -/
lemma inner_coords (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The squared norm in coordinates: `‖p‖² = p₀² + p₁²`. -/
lemma norm_sq_coords (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  ring

/-- A curve `s ↦ mk (f s) (g s)` with differentiable coordinates has derivative `mk f' g'`. -/
lemma hasDerivAt_mk {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s => mk (f s) (g s)) (mk f' g') t := by
  unfold mk
  exact (hf.smul_const _).fun_add (hg.smul_const _)

/-- A curve `s ↦ mk (f s) (g s)` is `C^n` at `t` when both coordinates are. -/
lemma contDiffAt_mk {f g : ℝ → ℝ} {t : ℝ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f t)
    (hg : ContDiffAt ℝ n g t) : ContDiffAt ℝ n (fun s => mk (f s) (g s)) t := by
  unfold mk
  exact (hf.fun_smul contDiffAt_const).add (hg.fun_smul contDiffAt_const)

/-! ## 2. Characteristic points of a family of lines -/

/-- `p = m t + α • r t` is a characteristic point at `t` of the family of lines
`s ↦ {m s + α • r s | α ∈ ℝ}` (through `m s`, with direction `r s`): `m'(t) + α • r'(t)` is
parallel to `r t`. Writing the lines as the zero sets of `F(p, s) = r(s) × (p − m(s))`, this is the
classical envelope condition `F = ∂F/∂s = 0` (where `r t ≠ 0`). It depends neither on how the lines
are parametrized nor on the length of `r`. -/
def IsCharPointOf (m r : ℝ → Plane) (t α : ℝ) (p : Plane) : Prop :=
  p = m t + α • r t ∧ ∃ r' : Plane, HasDerivAt r r' t ∧ ∃ β : ℝ, deriv m t + α • r' = β • r t

/-- The characteristic condition sees only the germ of the directions `r` at `t`. -/
lemma isCharPointOf_congr {m r₁ r₂ : ℝ → Plane} {t α : ℝ} {p : Plane} (h : r₁ =ᶠ[𝓝 t] r₂) :
    IsCharPointOf m r₁ t α p ↔ IsCharPointOf m r₂ t α p := by
  have ht : r₁ t = r₂ t := h.eq_of_nhds
  constructor
  · rintro ⟨hp, r', hr', β, hβ⟩
    exact ⟨by rw [hp, ht], r', hr'.congr_of_eventuallyEq h.symm, β, by rw [hβ, ht]⟩
  · rintro ⟨hp, r', hr', β, hβ⟩
    exact ⟨by rw [hp, ht], r', hr'.congr_of_eventuallyEq h, β, by rw [hβ, ht]⟩

/-! ## 3. Tangent-line families

`Γ` is a curve with unit tangent-line direction `τ` and signed speed `lam` (`Γ' = lam • τ`). The
lines of the family pass through `m = Γ + μ • τ` (a point moving along the tangent lines, as in the
string construction) with direction `τ`, so they are the tangent lines of `Γ`. -/

section TangentFamily

variable {Γ τ : ℝ → Plane} {lam μ : ℝ → ℝ}

/-- The derivative of a unit vector field is orthogonal to it. -/
lemma inner_deriv_of_unit {τ' : Plane} {t : ℝ} (hτ : HasDerivAt τ τ' t)
    (hunit : ∀ s, ‖τ s‖ = 1) : ⟪τ t, τ'⟫ = 0 := by
  have h1 : HasDerivAt (fun s => ⟪τ s, τ s⟫) (⟪τ t, τ'⟫ + ⟪τ', τ t⟫) t :=
    HasDerivAt.inner ℝ hτ hτ
  have hc : (fun s => ⟪τ s, τ s⟫) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have h2 : HasDerivAt (fun s => ⟪τ s, τ s⟫) 0 t := by
    rw [hc]
    exact hasDerivAt_const _ _
  have h3 := h1.unique h2
  rw [real_inner_comm (τ t) τ'] at h3
  linarith

/-- The velocity of the point `Γ + μ • τ` that moves along the tangent lines of `Γ`. -/
lemma hasDerivAt_string {t μ' : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t) :
    HasDerivAt (fun s => Γ s + μ s • τ s) ((lam t + μ') • τ t + μ t • τ') t := by
  refine (hΓ.fun_add (hμ.fun_smul hτ)).congr_deriv ?_
  rw [add_smul]
  abel

/-- Envelope of the tangent lines: on the line through `m = Γ + μ • τ` with direction `τ`, the
characteristic condition `m' + α • τ'` parallel to `τ` holds at `α = -μ`, and only there if
`τ' ≠ 0`. -/
lemma charPoint_tangent_family {t c α : ℝ} {τ' : Plane} (hτ : HasDerivAt τ τ' t)
    (hunit : ∀ s, ‖τ s‖ = 1) (hτ' : τ' ≠ 0) :
    (∃ β : ℝ, c • τ t + μ t • τ' + α • τ' = β • τ t) ↔ α = -μ t := by
  have h0 : ⟪τ', τ t⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_deriv_of_unit hτ hunit
  constructor
  · rintro ⟨β, hβ⟩
    have h1 := congrArg (fun v => ⟪τ', v⟫) hβ
    simp only [inner_add_right, real_inner_smul_right] at h1
    rw [h0, real_inner_self_eq_norm_sq] at h1
    have hn : ‖τ'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hτ')
    have h2 : (μ t + α) * ‖τ'‖ ^ 2 = 0 := by
      linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_right hn
    linarith
  · intro h
    refine ⟨c, ?_⟩
    rw [h, neg_smul]
    abel

/-- The tangent lines of `Γ` envelope `Γ`: where `τ'(t) ≠ 0`, the only characteristic point at `t`
of the lines through `m = Γ + μ • τ` with direction `τ` is the point of tangency `Γ t`, reached at
`α = -μ t`. -/
theorem isCharPointOf_tangent_iff {m : ℝ → Plane} {t μ' α : ℝ} {τ' p : Plane}
    (hunit : ∀ s, ‖τ s‖ = 1) (hτ : HasDerivAt τ τ' t) (hτ' : τ' ≠ 0)
    (hΓ : HasDerivAt Γ (lam t • τ t) t) (hμ : HasDerivAt μ μ' t)
    (hm : m = fun s => Γ s + μ s • τ s) :
    IsCharPointOf m τ t α p ↔ α = -μ t ∧ p = Γ t := by
  have hmt : m t = Γ t + μ t • τ t := congrFun hm t
  have hD : deriv m t = (lam t + μ') • τ t + μ t • τ' := by
    rw [hm]
    exact (hasDerivAt_string hΓ hτ hμ).deriv
  have key := charPoint_tangent_family (μ := μ) (c := lam t + μ') (α := α) hτ hunit hτ'
  constructor
  · rintro ⟨hp, r', hr', β, hβ⟩
    rw [hr'.unique hτ, hD] at hβ
    have hα : α = -μ t := key.1 ⟨β, hβ⟩
    refine ⟨hα, ?_⟩
    rw [hp, hmt, hα, neg_smul]
    abel
  · rintro ⟨hα, hp⟩
    obtain ⟨β, hβ⟩ := key.2 hα
    refine ⟨?_, τ', hτ, β, ?_⟩
    · rw [hp, hmt, hα, neg_smul]
      abel
    · rw [hD]
      exact hβ

/-- The point of tangency is always characteristic, also where `τ'(t) = 0` (there every point of
the line is). -/
theorem isCharPointOf_tangent_self {m : ℝ → Plane} {t μ' : ℝ} {τ' : Plane}
    (hτ : HasDerivAt τ τ' t) (hΓ : HasDerivAt Γ (lam t • τ t) t) (hμ : HasDerivAt μ μ' t)
    (hm : m = fun s => Γ s + μ s • τ s) : IsCharPointOf m τ t (-μ t) (Γ t) := by
  have hmt : m t = Γ t + μ t • τ t := congrFun hm t
  have hD : deriv m t = (lam t + μ') • τ t + μ t • τ' := by
    rw [hm]
    exact (hasDerivAt_string hΓ hτ hμ).deriv
  refine ⟨?_, τ', hτ, lam t + μ', ?_⟩
  · rw [hmt, neg_smul]
    abel
  · rw [hD, neg_smul]
    abel

/-! ## 4. Involutes

A string of length `σ` (with `σ' = lam`, a signed arc length) is unwound from `Γ` along its tangent
lines; its end traces the involute `Γ - σ • τ`. -/

/-- The velocity of the involute `Γ - σ • τ` is `-σ • τ'`. -/
lemma hasDerivAt_involute {σ : ℝ → ℝ} {t : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hσ : HasDerivAt σ (lam t) t) :
    HasDerivAt (fun s => Γ s - σ s • τ s) (-(σ t) • τ') t := by
  refine (hΓ.fun_sub (hσ.fun_smul hτ)).congr_deriv ?_
  rw [neg_smul]
  abel

/-- The involute meets every tangent line of `Γ` at a right angle: its velocity `-σ • τ'` is
orthogonal to `τ`. -/
lemma inner_involute_deriv {σ : ℝ → ℝ} {t : ℝ} {τ' : Plane} (hτ : HasDerivAt τ τ' t)
    (hunit : ∀ s, ‖τ s‖ = 1) : ⟪τ t, -(σ t) • τ'⟫ = 0 := by
  rw [real_inner_smul_right, inner_deriv_of_unit hτ hunit, mul_zero]

end TangentFamily

/-! ## 5. Finitely many singular parameters -/

/-- `Real.sqrt` is analytic at every positive point. -/
lemma analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h1 : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y / 2)) x :=
    ((analyticAt_log hx).div_const (c := 2)).rexp'
  refine h1.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- An analytic function on `ℝ` that is not identically zero has finitely many zeros in `[a, b]`. -/
lemma finite_zeros_Icc {F : ℝ → ℝ} (hA : AnalyticOnNhd ℝ F univ) {x₀ : ℝ} (h0 : F x₀ ≠ 0)
    (a b : ℝ) : {x ∈ Icc a b | F x = 0}.Finite := by
  have hc : F ⁻¹' {0}ᶜ ∈ codiscreteWithin (Icc a b) :=
    codiscreteWithin_mono (subset_univ _) (hA.preimage_zero_mem_codiscrete h0)
  refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hc).subset ?_
  intro x hx
  exact ⟨hx.1, fun h => h hx.2⟩

/-- The same in `(a, b)`. -/
lemma finite_zeros_Ioo {F : ℝ → ℝ} (hA : AnalyticOnNhd ℝ F univ) {x₀ : ℝ} (h0 : F x₀ ≠ 0)
    (a b : ℝ) : {x ∈ Ioo a b | F x = 0}.Finite :=
  (finite_zeros_Icc hA h0 a b).subset fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩

/-- For `a < b`, removing finitely many parameters from `(a, b)` keeps `[a, b]` in the closure. -/
lemma mem_closure_Ioo_sdiff {a b θ : ℝ} {F : Set ℝ} (hab : a < b) (hF : F.Finite)
    (hθ : θ ∈ Icc a b) : θ ∈ closure (Ioo a b \ F) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : max a (θ - ε) < min b (θ + ε) := by
    rcases hθ with ⟨h1, h2⟩
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨y, hy, hyF⟩ := ((Set.Ioo_infinite hlt).sdiff hF).nonempty
  refine ⟨y, ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩,
    hyF⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := lt_of_le_of_lt (le_max_right _ _) hy.1
  have h2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
  constructor <;> linarith

/-- For `a < b`, a curve that is continuous on `[a, b]` lies in the closure of its points over the
parameters of `(a, b)` outside a finite set (for instance the singular parameters). -/
lemma mem_closure_image_Ioo_sdiff {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b θ : ℝ}
    {F : Set ℝ} (hab : a < b) (hF : F.Finite) (hf : ContinuousOn f (Icc a b))
    (hθ : θ ∈ Icc a b) : f θ ∈ closure (f '' (Ioo a b \ F)) := by
  have hsub : closure (Ioo a b \ F) ⊆ Icc a b :=
    closure_minimal (Set.sdiff_subset.trans Ioo_subset_Icc_self) isClosed_Icc
  exact (hf.mono hsub).image_closure ⟨θ, mem_closure_Ioo_sdiff hab hF hθ, rfl⟩

/-! ## 6. Examples -/

-- The tangent lines of the unit circle envelope the circle: `τ' = (-cos t, -sin t) ≠ 0`, so the
-- only characteristic point of the tangent line at `t` is the point of tangency.
example (t α : ℝ) (p : Plane) :
    IsCharPointOf (fun s => mk (cos s) (sin s) + (0 : ℝ) • mk (-sin s) (cos s))
      (fun s => mk (-sin s) (cos s)) t α p ↔ α = 0 ∧ p = mk (cos t) (sin t) := by
  have hunit : ∀ s, ‖mk (-sin s) (cos s)‖ = 1 := by
    intro s
    have h := norm_sq_coords (mk (-sin s) (cos s))
    rw [mk_apply_zero, mk_apply_one, neg_sq, Real.sin_sq_add_cos_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hτ : HasDerivAt (fun s => mk (-sin s) (cos s)) (mk (-cos t) (-sin t)) t :=
    hasDerivAt_mk (Real.hasDerivAt_sin t).fun_neg (Real.hasDerivAt_cos t)
  have hτ' : mk (-cos t) (-sin t) ≠ 0 := by
    intro h0
    have h := norm_sq_coords (mk (-cos t) (-sin t))
    rw [mk_apply_zero, mk_apply_one, neg_sq, neg_sq, Real.cos_sq_add_sin_sq, h0, norm_zero] at h
    norm_num at h
  have hΓ : HasDerivAt (fun s => mk (cos s) (sin s)) ((1 : ℝ) • mk (-sin t) (cos t)) t := by
    rw [one_smul]
    exact hasDerivAt_mk (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  have h := isCharPointOf_tangent_iff
    (m := fun s => mk (cos s) (sin s) + (0 : ℝ) • mk (-sin s) (cos s))
    (Γ := fun s => mk (cos s) (sin s)) (τ := fun s => mk (-sin s) (cos s))
    (lam := fun _ => 1) (μ := fun _ => 0) (α := α) (p := p)
    hunit hτ hτ' hΓ (hasDerivAt_const _ _) rfl
  rw [h]
  simp

-- An analytic function that is not identically zero has finitely many zeros on a compact
-- interval: `sin` on `[0, 10]`.
example : {x ∈ Icc (0 : ℝ) 10 | sin x = 0}.Finite :=
  finite_zeros_Icc Real.analyticOnNhd_sin (x₀ := π / 2) (by simp) 0 10

end Envelope
