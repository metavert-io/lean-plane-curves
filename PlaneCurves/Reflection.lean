/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import Mathlib

/-!
# Reflection in the plane and the string construction of catacaustics

Tools for light reflected by plane curves; only `import Mathlib` is needed.
1. Coordinates on `Plane = EuclideanSpace ℝ (Fin 2)`: `mk x y`, equality, inner products, norms and
   derivatives in coordinates.
2. `reflectIn w u`, the mirror image of `u` in the line spanned by `w`: it keeps the component along
   `w` and the length, undoes itself, depends only on the line and fixes `w`. The reflection law
   `reflectIn_eq_of_inner_eq`: two different unit vectors with the same component along `w` are
   mirror images of each other in that line.
3. `reflDirOf m L t`, where the mirror curve `m` sends the ray from a point source `L`, and
   `hasDerivAt_norm_sub`, the rate of change of the distance from `L`.
4. The string construction of a mirror with a prescribed catacaustic `Γ` for a point source `L`
   (Gergonne; C. Zwikker, Philips Res. Rep. 3 (1948) 466–473; for parallel rays see N. Hungerbühler,
   The inverse caustic problem, Amer. Math. Monthly 127 (2020) 387–400). If `Γ` has unit tangent `τ`
   and arc length `q`, the mirror is `m = Γ + μ • τ` with `‖m - L‖ = q + μ`: a taut string of fixed
   length runs from `L` to `m`, along the tangent line to `Γ`, then along `Γ`. Differentiating its
   length gives Fermat's principle, so every ray from `L` is reflected along a tangent line of `Γ`
   (`reflect_string`, `string_construction_reflDirOf`), and these lines have `Γ` as envelope
   (`charPoint_tangent_family`): `Γ` is the catacaustic of the mirror.
-/

namespace Reflection

open Filter Topology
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

/-! ## 2. Reflection in a line -/

/-- The mirror image of `u` in the line spanned by `w`. -/
noncomputable def reflectIn (w u : Plane) : Plane := (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w - u

/-- Reflection keeps the component along the line. -/
lemma inner_reflectIn_left {w u : Plane} (hw : w ≠ 0) : ⟪reflectIn w u, w⟫ = ⟪u, w⟫ := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [reflectIn, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hn]
  ring

/-- Reflection keeps lengths. -/
lemma norm_reflectIn {w u : Plane} (hw : w ≠ 0) : ‖reflectIn w u‖ = ‖u‖ := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h : ‖reflectIn w u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [reflectIn, @norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_comm u w]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Reflecting twice gives the vector back. -/
lemma reflectIn_reflectIn {w u : Plane} (hw : w ≠ 0) : reflectIn w (reflectIn w u) = u := by
  rw [reflectIn, inner_reflectIn_left hw, reflectIn, sub_sub_cancel]

/-- Only the line matters: rescaling `w` does not change the reflection. -/
lemma reflectIn_smul_left {c : ℝ} {w u : Plane} (hc : c ≠ 0) :
    reflectIn (c • w) u = reflectIn w u := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [smul_zero]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have key : 2 * (c * ⟪u, w⟫) / (c ^ 2 * ‖w‖ ^ 2) * c = 2 * ⟪u, w⟫ / ‖w‖ ^ 2 := by
    field_simp
  rw [reflectIn, reflectIn, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul, key]

/-- The direction of the line is fixed. -/
lemma reflectIn_self {w : Plane} (hw : w ≠ 0) : reflectIn w w = w := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [reflectIn, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hn, mul_one, two_smul,
    add_sub_cancel_right]

/-- The reflection law in the plane: two unit vectors with the same component along `w ≠ 0` are
equal or mirror images of each other in the line spanned by `w`. -/
lemma reflectIn_eq_of_inner_eq {w u v : Plane} (hw : w ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hinner : ⟪u, w⟫ = ⟪v, w⟫) (hne : u ≠ v) : reflectIn w u = v := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu, one_pow]
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_coords, hv, one_pow]
  have hN : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    rw [← norm_sq_coords]
    exact pow_pos (norm_pos_iff.2 hw) 2
  have hd : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    have h := norm_sq_coords (u - v)
    simp only [PiLp.sub_apply] at h
    rw [← h]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  have hi := hinner
  rw [inner_coords, inner_coords] at hi
  have hcross : w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0) = 0 := by
    have key : (w 0 * (u 1 + v 1) - w 1 * (u 0 + v 0)) *
        ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) = 0 := by
      linear_combination ((u 0 - v 0) * (u 1 + v 1) - (u 1 - v 1) * (u 0 + v 0)) * hi -
        ((u 0 - v 0) * w 1 - (u 1 - v 1) * w 0) * hu2 +
        ((u 0 - v 0) * w 1 - (u 1 - v 1) * w 0) * hv2
    exact (mul_eq_zero.1 key).resolve_right hd.ne'
  have hrefl : reflectIn w u =
      (2 * (u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2)) • w - u := by
    rw [reflectIn, inner_coords, norm_sq_coords]
  rw [hrefl]
  apply plane_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h : 2 * (u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2) * w 0 = u 0 + v 0 := by
      rw [div_mul_eq_mul_div, div_eq_iff hN.ne']
      linear_combination (w 1) * hcross + (w 0) * hi
    linarith
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h : 2 * (u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2) * w 1 = u 1 + v 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hN.ne']
      linear_combination (-(w 0)) * hcross + (w 1) * hi
    linarith

/-! ## 3. The reflected direction for a point source -/

/-- The direction of the ray from the point source `L` after reflection at `m t` on the mirror
curve `m`: the unit vector from `L` to `m t`, reflected in the tangent line at `t`. -/
noncomputable def reflDirOf (m : ℝ → Plane) (L : Plane) (t : ℝ) : Plane :=
  reflectIn (deriv m t) (‖m t - L‖⁻¹ • (m t - L))

/-- The reflected direction depends only on the mirror near `t`. -/
lemma reflDirOf_congr {m₁ m₂ : ℝ → Plane} {L : Plane} {t : ℝ} (h : m₁ =ᶠ[𝓝 t] m₂) :
    reflDirOf m₁ L t = reflDirOf m₂ L t := by
  rw [reflDirOf, reflDirOf, h.deriv_eq, h.eq_of_nhds]

/-- The distance from `L` changes at the rate of the velocity's component along the unit vector
from `L` to the moving point. -/
lemma hasDerivAt_norm_sub {m : ℝ → Plane} {m' L : Plane} {t : ℝ} (hm : HasDerivAt m m' t)
    (hL : m t ≠ L) :
    HasDerivAt (fun s => ‖m s - L‖) ⟪‖m t - L‖⁻¹ • (m t - L), m'⟫ t := by
  have hpos : 0 < ‖m t - L‖ := norm_pos_iff.2 (sub_ne_zero.2 hL)
  have h := ((hm.sub_const L).norm_sq).sqrt (pow_pos hpos 2).ne'
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  refine h.congr_deriv ?_
  rw [real_inner_smul_left]
  field_simp

/-! ## 4. The string construction

`Γ` is a curve with unit tangent-line direction `τ` and signed speed `lam` (`Γ' = lam • τ`),
`q` is a signed arc length (`q' = lam`), and the mirror is `m = Γ + μ • τ` with
`‖m - L‖ = q + μ`. -/

section StringConstruction

variable {Γ τ : ℝ → Plane} {lam q μ : ℝ → ℝ} {L : Plane}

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

/-- The velocity of the mirror point `Γ + μ • τ` is `(lam + μ') • τ + μ • τ'`. -/
lemma hasDerivAt_string {t μ' : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t) :
    HasDerivAt (fun s => Γ s + μ s • τ s) ((lam t + μ') • τ t + μ t • τ') t := by
  refine (hΓ.fun_add (hμ.fun_smul hτ)).congr_deriv ?_
  rw [add_smul]
  abel

/-- Fermat's principle for the string construction: the incoming unit vector and `τ` have the same
component along the mirror's velocity. -/
lemma inner_incoming_string {t μ' : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t) (hq : HasDerivAt q (lam t) t)
    (hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s) (hpos : 0 < q t + μ t) :
    ⟪‖Γ t + μ t • τ t - L‖⁻¹ • (Γ t + μ t • τ t - L), (lam t + μ') • τ t + μ t • τ'⟫ =
      lam t + μ' := by
  have hx : ‖Γ t + μ t • τ t - L‖ = q t + μ t := hdist.self_of_nhds
  have hL : Γ t + μ t • τ t ≠ L := by
    intro h
    rw [h, sub_self, norm_zero] at hx
    linarith
  have h1 := hasDerivAt_norm_sub (hasDerivAt_string hΓ hτ hμ) hL
  have h2 : (fun s => ‖Γ s + μ s • τ s - L‖) =ᶠ[𝓝 t] (fun s => q s + μ s) := hdist
  exact h1.unique ((hq.fun_add hμ).congr_of_eventuallyEq h2)

/-- The tangent direction `τ t` also has component `lam t + μ'` along the mirror's velocity. -/
lemma inner_tau_string {t μ' : ℝ} {τ' : Plane} (hτ : HasDerivAt τ τ' t)
    (hunit : ∀ s, ‖τ s‖ = 1) :
    ⟪τ t, (lam t + μ') • τ t + μ t • τ'⟫ = lam t + μ' := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hunit, inner_deriv_of_unit hτ hunit]
  ring

/-- The incoming unit vector is not `τ` when the light does not arrive along `τ`. -/
lemma incoming_ne_tau {t : ℝ} (hpos : 0 < ‖Γ t + μ t • τ t - L‖)
    (hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < ‖Γ t + μ t • τ t - L‖) :
    ‖Γ t + μ t • τ t - L‖⁻¹ • (Γ t + μ t • τ t - L) ≠ τ t := by
  intro h
  have key : ⟪Γ t + μ t • τ t - L, ‖Γ t + μ t • τ t - L‖⁻¹ • (Γ t + μ t • τ t - L)⟫ =
      ‖Γ t + μ t • τ t - L‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hpos.ne']
  rw [h] at key
  linarith

/-- At a regular point of the string-construction mirror (its velocity is not zero), the unit vector
from `L` to the mirror point, reflected in the line of the mirror's velocity, is `τ t`: the ray from
`L` is reflected along the tangent direction of `Γ`. -/
lemma reflect_string {t μ' : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t) (hq : HasDerivAt q (lam t) t)
    (hunit : ∀ s, ‖τ s‖ = 1)
    (hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s) (hpos : 0 < q t + μ t)
    (hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < q t + μ t)
    (hreg : (lam t + μ') • τ t + μ t • τ' ≠ 0) :
    reflectIn ((lam t + μ') • τ t + μ t • τ') (‖Γ t + μ t • τ t - L‖⁻¹ • (Γ t + μ t • τ t - L))
      = τ t := by
  have hx : ‖Γ t + μ t • τ t - L‖ = q t + μ t := hdist.self_of_nhds
  have hxpos : 0 < ‖Γ t + μ t • τ t - L‖ := by
    rw [hx]
    exact hpos
  refine reflectIn_eq_of_inner_eq hreg ?_ (hunit t) ?_ ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  · rw [inner_incoming_string hΓ hτ hμ hq hdist hpos,
      inner_tau_string (lam := lam) (μ := μ) hτ hunit]
  · refine incoming_ne_tau hxpos ?_
    rw [hx]
    exact hfwd

/-- Where the mirror point is off `Γ` (`μ t ≠ 0`), the string-construction mirror is singular
exactly where `τ` is stationary: its velocity `(lam t + μ') • τ t + μ t • τ'` is zero if and only
if `τ' = 0` (an inflection of `Γ`). -/
lemma string_singular_iff {t μ' : ℝ} {τ' : Plane} (hΓ : HasDerivAt Γ (lam t • τ t) t)
    (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t) (hq : HasDerivAt q (lam t) t)
    (hunit : ∀ s, ‖τ s‖ = 1)
    (hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s) (hpos : 0 < q t + μ t)
    (hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < q t + μ t) (hμ0 : μ t ≠ 0) :
    (lam t + μ') • τ t + μ t • τ' = 0 ↔ τ' = 0 := by
  have h0 : ⟪τ', τ t⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_deriv_of_unit hτ hunit
  constructor
  · intro h
    have h1 : ⟪τ', (lam t + μ') • τ t + μ t • τ'⟫ = 0 := by
      rw [h, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0,
      real_inner_self_eq_norm_sq] at h1
    have h2 : μ t * ‖τ'‖ ^ 2 = 0 := by
      linear_combination h1
    have h3 : ‖τ'‖ ^ 2 = 0 := (mul_eq_zero.1 h2).resolve_left hμ0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · intro h
    have hinc := inner_incoming_string hΓ hτ hμ hq hdist hpos
    subst h
    rw [smul_zero, add_zero] at hinc ⊢
    have hx : ‖Γ t + μ t • τ t - L‖ = q t + μ t := hdist.self_of_nhds
    rw [real_inner_smul_left, real_inner_smul_right, hx] at hinc
    have e := mul_inv_cancel_left₀ hpos.ne' ((lam t + μ') * ⟪Γ t + μ t • τ t - L, τ t⟫)
    rw [hinc] at e
    have key : (lam t + μ') * (⟪Γ t + μ t • τ t - L, τ t⟫ - (q t + μ t)) = 0 := by
      linear_combination -e
    have hc : lam t + μ' = 0 := (mul_eq_zero.1 key).resolve_right (sub_neg.2 hfwd).ne
    rw [hc, zero_smul]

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

/-- The string construction in one statement. Let the mirror `m` agree near `t` with
`Γ + μ • τ`, where `‖Γ + μ • τ - L‖ = q + μ` near `t`, and let its velocity
`(lam t + μ') • τ t + μ t • τ'` (`hasDerivAt_string`) be nonzero. Then the ray from `L` is
reflected at `m t` along `τ t`, the tangent direction of `Γ`. For a global equality
`hm : m = fun s => Γ s + μ s • τ s`, pass `Filter.EventuallyEq.of_eq hm`. -/
theorem string_construction_reflDirOf {m : ℝ → Plane} {t μ' : ℝ} {τ' : Plane}
    (hm : m =ᶠ[𝓝 t] fun s => Γ s + μ s • τ s)
    (hΓ : HasDerivAt Γ (lam t • τ t) t) (hτ : HasDerivAt τ τ' t) (hμ : HasDerivAt μ μ' t)
    (hq : HasDerivAt q (lam t) t) (hunit : ∀ s, ‖τ s‖ = 1)
    (hdist : ∀ᶠ s in 𝓝 t, ‖Γ s + μ s • τ s - L‖ = q s + μ s) (hpos : 0 < q t + μ t)
    (hfwd : ⟪Γ t + μ t • τ t - L, τ t⟫ < q t + μ t)
    (hreg : (lam t + μ') • τ t + μ t • τ' ≠ 0) :
    reflDirOf m L t = τ t := by
  rw [reflDirOf_congr hm, reflDirOf, (hasDerivAt_string hΓ hτ hμ).deriv]
  exact reflect_string hΓ hτ hμ hq hunit hdist hpos hfwd hreg

end StringConstruction

/-! ## 5. Examples -/

/- Reflection in the `x`-axis changes the sign of the second coordinate. -/
example (a b : ℝ) : reflectIn (mk 1 0) (mk a b) = mk a (-b) := by
  rw [reflectIn, inner_coords, norm_sq_coords]
  apply plane_ext
  · simp
    ring
  · simp

/- Reflection in the `y`-axis, spanned by any `mk 0 c` with `c ≠ 0`, changes the sign of the first
coordinate. -/
example (a b c : ℝ) (hc : c ≠ 0) : reflectIn (mk 0 c) (mk a b) = mk (-a) b := by
  have h : mk 0 c = c • mk 0 1 := by
    apply plane_ext <;> simp
  rw [h, reflectIn_smul_left hc, reflectIn, inner_coords, norm_sq_coords]
  apply plane_ext
  · simp
  · simp
    ring

/- The reflected ray is a unit vector, and reflecting it back gives the incoming ray. -/
example {m : ℝ → Plane} {L : Plane} {t : ℝ} (hm : deriv m t ≠ 0) (hL : m t ≠ L) :
    ‖reflDirOf m L t‖ = 1 ∧
      reflectIn (deriv m t) (reflDirOf m L t) = ‖m t - L‖⁻¹ • (m t - L) := by
  refine ⟨?_, reflectIn_reflectIn hm⟩
  rw [reflDirOf, norm_reflectIn hm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hL))]

end Reflection
