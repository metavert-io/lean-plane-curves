/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import Mathlib

/-!
# Rolling curves and no-slip kinematics

General tools for circles that roll on a line and inside each other (rolling epicycle chains,
cycloids, hypocycloids), and for approximating functions by the tracks such chains draw.
Written for MathOverflow question 75205 (which functions can be approximated by rolling curves?).
Every declaration is proved, and the file needs only `import Mathlib`.

The plane is `ℂ`. A circle of radius `ρ` with centre `c` that has turned counterclockwise by `A`
since time `0` carries its material point of body angle `β` (counterclockwise from the point that was
lowest at time `0`) at `rimPoint c ρ A β = c - I ρ e^{i(A + β)}`.

Contents.
1. Material points: `rimPoint`, `norm_rimPoint_sub`, `rimPoint_congr`, `hasDerivAt_rimPoint`
   (the rigid-body velocity `c' + A' I (P - c)`).
2. The rolling predicate `IsRolling n r s c A`: `C₁` rolls on the `x`-axis, each `Cᵢ₊₁` rolls on the
   inside of `Cᵢ`, and after time `t` the contact point sits at arc length `sᵢ t` on both rims. Its
   `track` is the material point of `Cₙ` that touched `(0,0)` at time `0`. `RadiiOK n r` says
   `r₁ > ⋯ > rₙ > 0`. These follow a formal statement of MathOverflow question 75205.
3. Realization, or rolling equals sliding: `chain_isRolling`, `chain_track`. Any arms (lengths
   `ρ j > 0` and angular velocities `ω j`, `j = 1, …, M`), any drift `v` and any innermost radius
   `δ > 0` come from radii and speeds, and the track is
   `v t + r₁ I − I Σ ρ_j e^{i ω_j t} − I δ e^{i Ω t}` with `Ω = −(v + Σ ρ_j ω_j) / δ`.
4. Determinacy: `IsRolling.unique`, `IsRolling.track_unique` (radii and speeds fix every position).
5. Containment: `IsRolling.norm_centre_sub_le`, `IsRolling.track_im_nonneg` (every track stays in the
   closed upper half-plane).
6. No slip: `IsRolling.noSlip_ground`, `IsRolling.noSlip`. For any differentiable rolling motion the
   material point at the ground contact has velocity `0`, and at each inner contact the two circles'
   material points have the same velocity. So the arc-length definition is rolling without slipping.
7. Fourier tools for epicycle sums: `hasSum_one_sub_cos` (`Σ (1 − cos 2πnu)/n² = π²(u − u²)` on
   `[0, 1]`), `tail_bound`, `tail_small`, `exists_cos_sum_near_linear` (a finite sum
   `Σ c_k (1 − cos w_k t)` with `c_k ≥ 0` is uniformly within `η` of `m t` on `[0, T]`).
8. The drift coordinate `t − δ sin (t / δ)`: `xfun_mono`, `exists_T`.
9. Examples: `cycloid_track`; `not_approximableOn_neg_slope` (lines of negative slope through `(0,0)`
   cannot be approximated, in the sense of `ApproximableOn`).
-/

namespace RollingCurves

open Complex Finset

/-! ## 1–2. Material points, the rolling predicate, the track -/

/-- The point of a circle with centre `c` and radius `ρ`, turned counterclockwise by the angle `A`
since time `0`, that lies at angle `β` counterclockwise from the circle's lowest point at time `0`. -/
noncomputable def rimPoint (c : ℂ) (ρ A β : ℝ) : ℂ :=
  c - Complex.I * (ρ : ℂ) * Complex.exp (((A + β : ℝ) : ℂ) * Complex.I)

/-- The circles `C₁, …, Cₙ` with radii `r i` and rolling speeds `s i` move with centres `c i t` and
counterclockwise turning angles `A i t`: they start resting on the `x`-axis, tangent to it at
`(0,0)`; `C₁` rolls on the `x`-axis; each `Cᵢ₊₁` rolls on the inside of `Cᵢ`. -/
def IsRolling (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → c i 0 = (r i : ℂ) * Complex.I ∧ A i 0 = 0) ∧
  (∀ t : ℝ, c 1 t = ((s 1 * t : ℝ) : ℂ) + (r 1 : ℂ) * Complex.I ∧
    rimPoint (c 1 t) (r 1) (A 1 t) (s 1 * t / r 1) = ((s 1 * t : ℝ) : ℂ)) ∧
  (∀ i, 1 ≤ i → i < n → ∀ t : ℝ,
    rimPoint (c (i + 1) t) (r (i + 1)) (A (i + 1) t) (s (i + 1) * t / r (i + 1)) =
        rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) ∧
      ‖c (i + 1) t - c i t‖ = r i - r (i + 1))

/-- The rolling curve: where the point of the innermost circle `Cₙ` that touched `(0,0)` at time
`0` is at time `t`. -/
noncomputable def track (n : ℕ) (r : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (t : ℝ) : ℂ :=
  rimPoint (c n t) (r n) (A n t) 0

/-- Radii `r 1 > r 2 > ⋯ > r n > 0`. -/
def RadiiOK (n : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n

/-- `f` is approximated on `[0, X]` by rolling curves: for every `ε > 0` some rolling curve, up to a time
`T`, stays in the strip `0 ≤ x ≤ X` within vertical distance `ε` of the graph of `f`, and is at `x = X`
at time `T` (the notion of MathOverflow question 75205). -/
def ApproximableOn (f : ℝ → ℝ) (X : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (T : ℝ),
    1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧
    IsRolling n r s c A ∧ 0 ≤ T ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ (track n r c A t).re ∧ (track n r c A t).re ≤ X ∧
      |(track n r c A t).im - f (track n r c A t).re| < ε) ∧
    (track n r c A T).re = X

/-- Under `RadiiOK n r` every radius `r 1, …, r n` is positive. -/
theorem RadiiOK.pos {n : ℕ} {r : ℕ → ℝ} (hr : RadiiOK n r) : ∀ i, 1 ≤ i → i ≤ n → 0 < r i := by
  obtain ⟨hdec, hpos⟩ := hr
  have key : ∀ k j, j + k = n → 1 ≤ j → 0 < r j := by
    intro k
    induction k with
    | zero =>
      intro j hj _
      rw [show j = n by omega]
      exact hpos
    | succ k ih =>
      intro j hj h1
      have h2 : 0 < r (j + 1) := ih (j + 1) (by omega) (by omega)
      have h3 : r (j + 1) < r j := hdec j h1 (by omega)
      linarith
  intro i hi hin
  exact key (n - i) i (by omega) hi

/-- A point of the rim lies at distance `ρ` from the centre. -/
theorem norm_rimPoint_sub (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (A β : ℝ) : ‖rimPoint c ρ A β - c‖ = ρ := by
  unfold rimPoint
  rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
  ring

namespace D

/-- `e^{i(x + β)} = e^{ix} e^{iβ}`. -/
theorem exp_split (x β : ℝ) :
    Complex.exp (((x + β : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end D

/-- `rimPoint` depends on the turning angle only through `exp (A I)`. -/
theorem rimPoint_congr (c : ℂ) (ρ : ℝ) {A A' : ℝ} (h : exp ((A : ℂ) * I) = exp ((A' : ℂ) * I))
    (β : ℝ) : rimPoint c ρ A β = rimPoint c ρ A' β := by
  unfold rimPoint
  rw [D.exp_split A β, D.exp_split A' β, h]

/-- Velocity of a point moving on a moving, turning circle: centre velocity `c'`, turning rate
`a`, body-angle rate `b`. With `b = 0` this is the rigid-body velocity `c' + a I (P - c)`. -/
theorem hasDerivAt_rimPoint {c : ℝ → ℂ} {A β : ℝ → ℝ} {c' : ℂ} {a b : ℝ} {t : ℝ} (ρ : ℝ)
    (hc : HasDerivAt c c' t) (hA : HasDerivAt A a t) (hβ : HasDerivAt β b t) :
    HasDerivAt (fun τ => rimPoint (c τ) ρ (A τ) (β τ))
      (c' + ((a + b : ℝ) : ℂ) * I * (rimPoint (c t) ρ (A t) (β t) - c t)) t := by
  have h1 : HasDerivAt (fun τ => ((A τ + β τ : ℝ) : ℂ)) ((a + b : ℝ) : ℂ) t :=
    (hA.add hβ).ofReal_comp
  have h3 : HasDerivAt (fun τ => exp (((A τ + β τ : ℝ) : ℂ) * I))
      (exp (((A t + β t : ℝ) : ℂ) * I) * (((a + b : ℝ) : ℂ) * I)) t := (h1.mul_const I).cexp
  have h4 := hc.sub (h3.const_mul (I * (ρ : ℂ)))
  have e : (fun τ => rimPoint (c τ) ρ (A τ) (β τ)) =
      fun τ => c τ - I * (ρ : ℂ) * exp (((A τ + β τ : ℝ) : ℂ) * I) := rfl
  rw [e]
  refine h4.congr_deriv ?_
  unfold rimPoint
  ring

/-- Two circles touching from inside: the centre of the small one lies on the segment from the big
centre to the contact point. -/
theorem centre_eq_of_internal_tangent {c c' P : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (h1 : ‖P - c‖ = R) (h2 : ‖P - c'‖ = ρ) (h3 : ‖c' - c‖ = R - ρ) :
    c' = c + (((R - ρ) / R : ℝ) : ℂ) * (P - c) := by
  have hR : 0 < R := by linarith
  have hsum : (c' - c) + (P - c') = P - c := by ring
  have hsr : SameRay ℝ (c' - c) (P - c') := by
    rw [sameRay_iff_norm_add, hsum, h1, h2, h3]
    ring
  have hsm := hsr.norm_smul_eq
  rw [h2, h3, Complex.real_smul, Complex.real_smul] at hsm
  push_cast at hsm
  have hk0 : (R - ρ) / R * R = R - ρ := div_mul_cancel₀ (R - ρ) hR.ne'
  have hk : (((R - ρ) / R : ℝ) : ℂ) * (R : ℂ) = (R : ℂ) - (ρ : ℂ) := by exact_mod_cast hk0
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hmul : (R : ℂ) * (c' - (c + (((R - ρ) / R : ℝ) : ℂ) * (P - c))) = 0 := by
    linear_combination (-1 : ℂ) * hsm - (P - c) * hk
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hR'
  · exact sub_eq_zero.mp h0


/-! ## 3. Realization: a rolling chain with prescribed arms

Arms `j = 1, …, M` have lengths `ρ j > 0` and angular velocities `ω j`; the innermost circle has
radius `δ > 0`; the drift (speed of `C₁`) is `v`. Circle `i` (for `1 ≤ i ≤ M + 1`) has radius
`chainR i = δ + ρ i + ⋯ + ρ M`. -/

/-- Radius of circle `i`. -/
noncomputable def chainR (M : ℕ) (ρ : ℕ → ℝ) (δ : ℝ) (i : ℕ) : ℝ :=
  δ + ∑ j ∈ Ico i (M + 1), ρ j

/-- `v + ρ 1 ω 1 + ⋯ + ρ (i-1) ω (i-1)`; circle `i` turns at the rate `-chainL i / chainR i`. -/
noncomputable def chainL (v : ℝ) (ρ ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  v + ∑ j ∈ Ico 1 i, ρ j * ω j

/-- The rolling speeds. -/
noncomputable def chainS (M : ℕ) (v : ℝ) (ρ ω : ℕ → ℝ) (δ : ℝ) : ℕ → ℝ
  | 0 => v
  | 1 => v
  | (i + 2) => chainL v ρ ω (i + 1) + chainR M ρ δ (i + 1) * ω (i + 1)

/-- Turning angle of circle `i` at time `t`. -/
noncomputable def chainA (M : ℕ) (v : ℝ) (ρ ω : ℕ → ℝ) (δ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  -(chainL v ρ ω i / chainR M ρ δ i) * t

/-- Centre of circle `i` at time `t`. -/
noncomputable def chainC (M : ℕ) (v : ℝ) (ρ ω : ℕ → ℝ) (δ : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ((v * t : ℝ) : ℂ) + (chainR M ρ δ 1 : ℂ) * I -
    I * ∑ j ∈ Ico 1 i, (ρ j : ℂ) * exp (((ω j * t : ℝ) : ℂ) * I)

/-- Each circle of the chain is wider than the next by one arm: `chainR i = chainR (i + 1) + ρ i`
for `i ≤ M`. -/
theorem chainR_succ {M : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} {i : ℕ} (hi : i ≤ M) :
    chainR M ρ δ i = chainR M ρ δ (i + 1) + ρ i := by
  unfold chainR
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < M + 1)]
  ring

/-- The innermost circle `M + 1` of the chain has radius `δ`. -/
theorem chainR_last (M : ℕ) (ρ : ℕ → ℝ) (δ : ℝ) : chainR M ρ δ (M + 1) = δ := by
  unfold chainR
  rw [Finset.Ico_self, Finset.sum_empty, add_zero]

/-- The radius of circle `i` is the outer radius minus the first `i - 1` arms:
`chainR 1 - (ρ 1 + ⋯ + ρ (i - 1)) = chainR i`. -/
theorem chainR_one_sub {M : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M + 1) :
    chainR M ρ δ 1 - ∑ j ∈ Ico 1 i, ρ j = chainR M ρ δ i := by
  unfold chainR
  rw [← Finset.sum_Ico_consecutive ρ hi hiM]
  ring

/-- With positive arms and `δ > 0`, every radius `chainR i` with `i ≥ 1` is positive. -/
theorem chainR_pos {M : ℕ} {ρ : ℕ → ℝ} {δ : ℝ} (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j)
    (hδ : 0 < δ) {i : ℕ} (hi : 1 ≤ i) : 0 < chainR M ρ δ i := by
  unfold chainR
  have hsum : 0 ≤ ∑ j ∈ Ico i (M + 1), ρ j := by
    apply Finset.sum_nonneg
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact (hρ j (by omega) (by omega)).le
  linarith

/-- The rolling speed of circle `i + 1` (for `i ≥ 1`) is `chainL i + chainR i * ω i`. -/
theorem chainS_succ {M : ℕ} {v : ℝ} {ρ ω : ℕ → ℝ} {δ : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    chainS M v ρ ω δ (i + 1) = chainL v ρ ω i + chainR M ρ δ i * ω i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

/-- Realization, or rolling equals sliding: for any drift `v`, any arms of lengths
`ρ 1, …, ρ M > 0` with any angular velocities `ω 1, …, ω M`, and any innermost radius `δ > 0`, the
circles with radii `chainR`, rolling speeds `chainS`, centres `chainC` and turning angles `chainA`
are a rolling motion of `M + 1` circles (`IsRolling`). Its track is given by `chain_track`. -/
theorem chain_isRolling {M : ℕ} (v : ℝ) {ρ : ℕ → ℝ} (ω : ℕ → ℝ) {δ : ℝ}
    (hρ : ∀ j, 1 ≤ j → j ≤ M → 0 < ρ j) (hδ : 0 < δ) :
    IsRolling (M + 1) (chainR M ρ δ) (chainS M v ρ ω δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hiM
    constructor
    · simp only [chainC, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        zero_add]
      rw [← chainR_one_sub hi hiM]
      push_cast
      ring
    · simp only [chainA, mul_zero]
  · intro t
    have hS : chainS M v ρ ω δ 1 = v := rfl
    have hL : chainL v ρ ω 1 = v := by
      unfold chainL
      rw [Finset.Ico_self, Finset.sum_empty, add_zero]
    have hC : chainC M v ρ ω δ 1 t = ((v * t : ℝ) : ℂ) + (chainR M ρ δ 1 : ℂ) * I := by
      unfold chainC
      rw [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    have hA : chainA M v ρ ω δ 1 t + v * t / chainR M ρ δ 1 = 0 := by
      rw [chainA, hL]
      ring
    rw [hS, hC]
    refine ⟨rfl, ?_⟩
    unfold rimPoint
    rw [hA]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  · intro i hi hiM t
    have hiM' : i ≤ M := by omega
    have hρi : 0 < ρ i := hρ i hi hiM'
    have hr : chainR M ρ δ i = chainR M ρ δ (i + 1) + ρ i := chainR_succ hiM'
    have hr1 : 0 < chainR M ρ δ (i + 1) := chainR_pos hρ hδ (by omega)
    have hr0 : 0 < chainR M ρ δ i := chainR_pos hρ hδ hi
    have hS : chainS M v ρ ω δ (i + 1) = chainL v ρ ω i + chainR M ρ δ i * ω i := chainS_succ hi
    have hL : chainL v ρ ω (i + 1) = chainL v ρ ω i + ρ i * ω i := by
      unfold chainL
      rw [Finset.sum_Ico_succ_top hi]
      ring
    have hA1 : chainA M v ρ ω δ (i + 1) t + chainS M v ρ ω δ (i + 1) * t / chainR M ρ δ (i + 1) =
        ω i * t := by
      rw [chainA, hL, hS, hr]
      field_simp
      ring
    have hA0 : chainA M v ρ ω δ i t + chainS M v ρ ω δ (i + 1) * t / chainR M ρ δ i =
        ω i * t := by
      rw [chainA, hS]
      field_simp
      ring
    have hC : chainC M v ρ ω δ (i + 1) t =
        chainC M v ρ ω δ i t - I * (ρ i : ℂ) * exp (((ω i * t : ℝ) : ℂ) * I) := by
      unfold chainC
      rw [Finset.sum_Ico_succ_top hi]
      ring
    constructor
    · unfold rimPoint
      rw [hA1, hA0, hC, hr]
      push_cast
      ring
    · rw [hC, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρi, hr]
      ring

/-- The track of the chain is the epicycle sum
`v t + r₁ I - I Σ_{j=1}^{M} ρ j e^{i ω j t} - I δ e^{i Ω t}`, where `r₁ = chainR M ρ δ 1` is the
outer radius and `Ω = -(v + Σ_{j=1}^{M} ρ j ω j) / δ`. -/
theorem chain_track (M : ℕ) (v : ℝ) (ρ ω : ℕ → ℝ) (δ : ℝ) (t : ℝ) :
    track (M + 1) (chainR M ρ δ) (chainC M v ρ ω δ) (chainA M v ρ ω δ) t =
      ((v * t : ℝ) : ℂ) + (chainR M ρ δ 1 : ℂ) * I -
        I * ∑ j ∈ Ico 1 (M + 1), (ρ j : ℂ) * exp (((ω j * t : ℝ) : ℂ) * I) -
        I * (δ : ℂ) * exp (((-(chainL v ρ ω (M + 1) / δ) * t : ℝ) : ℂ) * I) := by
  unfold track rimPoint chainA
  rw [chainR_last, add_zero]
  rfl

/-! ## 4. Determinacy -/

namespace D

/-- Two rim points with the same centre, radius `ρ ≠ 0` and body angle are equal only if the
turning angles agree up to a multiple of `2π`: `e^{iA} = e^{iA'}`. -/
theorem exp_eq_of_rimPoint_eq {c : ℂ} {ρ A A' β : ℝ} (hρ : ρ ≠ 0)
    (h : rimPoint c ρ A β = rimPoint c ρ A' β) :
    Complex.exp ((A : ℂ) * Complex.I) = Complex.exp ((A' : ℂ) * Complex.I) := by
  unfold rimPoint at h
  have h1 : Complex.I * (ρ : ℂ) * Complex.exp (((A + β : ℝ) : ℂ) * Complex.I) =
      Complex.I * (ρ : ℂ) * Complex.exp (((A' + β : ℝ) : ℂ) * Complex.I) := by
    linear_combination (-1 : ℂ) * h
  have hIρ : Complex.I * (ρ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hρ)
  have h2 := mul_left_cancel₀ hIρ h1
  rw [D.exp_split A β, D.exp_split A' β] at h2
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h2

end D

/-- Determinacy: two rolling motions with the same radii (satisfying `RadiiOK`) and the same speeds
have, for every circle `1, …, n` and every time, the same centre and turning angles that agree up
to a multiple of `2π` (`e^{iA} = e^{iA'}`). -/
theorem IsRolling.unique {n : ℕ} {r s : ℕ → ℝ} {c c' : ℕ → ℝ → ℂ} {A A' : ℕ → ℝ → ℝ}
    (hr : RadiiOK n r) (h : IsRolling n r s c A) (h' : IsRolling n r s c' A') :
    ∀ i, 1 ≤ i → i ≤ n → ∀ t, c i t = c' i t ∧
      exp ((A i t : ℂ) * I) = exp ((A' i t : ℂ) * I) := by
  obtain ⟨_, hg, hin⟩ := h
  obtain ⟨_, hg', hin'⟩ := h'
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro hn t
    obtain ⟨hc1, hp1⟩ := hg t
    obtain ⟨hc1', hp1'⟩ := hg' t
    have hceq : c 1 t = c' 1 t := hc1.trans hc1'.symm
    refine ⟨hceq, ?_⟩
    have hr1 : r 1 ≠ 0 := (hr.pos 1 le_rfl hn).ne'
    apply D.exp_eq_of_rimPoint_eq hr1 (c := c 1 t) (β := s 1 * t / r 1)
    rw [hp1, hceq, hp1']
  | succ k hk ih =>
    intro hkn t
    obtain ⟨hck, hak⟩ := ih (by omega) t
    have hrk1 : 0 < r (k + 1) := hr.pos (k + 1) (by omega) hkn
    have hlt : r (k + 1) < r k := hr.1 k hk (by omega)
    have hrk : 0 < r k := by linarith
    obtain ⟨hP, hd⟩ := hin k hk (by omega) t
    obtain ⟨hP', hd'⟩ := hin' k hk (by omega) t
    have hPP : rimPoint (c k t) (r k) (A k t) (s (k + 1) * t / r k) =
        rimPoint (c' k t) (r k) (A' k t) (s (k + 1) * t / r k) := by
      rw [hck]
      exact rimPoint_congr _ _ hak _
    have ha1 : ‖rimPoint (c k t) (r k) (A k t) (s (k + 1) * t / r k) - c k t‖ = r k :=
      norm_rimPoint_sub _ hrk.le _ _
    have ha2 : ‖rimPoint (c k t) (r k) (A k t) (s (k + 1) * t / r k) - c (k + 1) t‖ =
        r (k + 1) := by
      rw [← hP]
      exact norm_rimPoint_sub _ hrk1.le _ _
    have hb1 : ‖rimPoint (c' k t) (r k) (A' k t) (s (k + 1) * t / r k) - c' k t‖ = r k :=
      norm_rimPoint_sub _ hrk.le _ _
    have hb2 : ‖rimPoint (c' k t) (r k) (A' k t) (s (k + 1) * t / r k) - c' (k + 1) t‖ =
        r (k + 1) := by
      rw [← hP']
      exact norm_rimPoint_sub _ hrk1.le _ _
    have e1 := centre_eq_of_internal_tangent hrk1 hlt ha1 ha2 hd
    have e2 := centre_eq_of_internal_tangent hrk1 hlt hb1 hb2 hd'
    have hceq : c (k + 1) t = c' (k + 1) t := by
      rw [e1, e2, hPP, hck]
    refine ⟨hceq, ?_⟩
    apply D.exp_eq_of_rimPoint_eq hrk1.ne' (c := c (k + 1) t) (β := s (k + 1) * t / r (k + 1))
    rw [hP, hPP, ← hP', hceq]

/-- Radii and speeds fix the track: two rolling motions of `n ≥ 1` circles with the same radii
(satisfying `RadiiOK`) and the same speeds have the same track at every time. -/
theorem IsRolling.track_unique {n : ℕ} {r s : ℕ → ℝ} {c c' : ℕ → ℝ → ℂ} {A A' : ℕ → ℝ → ℝ}
    (hn : 1 ≤ n) (hr : RadiiOK n r) (h : IsRolling n r s c A) (h' : IsRolling n r s c' A')
    (t : ℝ) : track n r c A t = track n r c' A' t := by
  obtain ⟨hc, ha⟩ := IsRolling.unique hr h h' n hn le_rfl t
  unfold track
  rw [hc]
  exact rimPoint_congr _ _ ha _

/-! ## 5. Containment: every track stays in the closed upper half-plane -/

/-- In a rolling motion the centre of `Cᵢ` stays within `r 1 - r i` of the centre of `C₁`. -/
theorem IsRolling.norm_centre_sub_le {n : ℕ} {r s : ℕ → ℝ} {c : ℕ → ℝ → ℂ} {A : ℕ → ℝ → ℝ}
    (h : IsRolling n r s c A) (t : ℝ) : ∀ i, 1 ≤ i → i ≤ n → ‖c i t - c 1 t‖ ≤ r 1 - r i := by
  obtain ⟨_, _, hin⟩ := h
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    simp
  | succ k hk ih =>
    intro hkn
    have h1 := ih (by omega)
    have h2 := (hin k hk (by omega) t).2
    have h3 := norm_add_le (c (k + 1) t - c k t) (c k t - c 1 t)
    rw [sub_add_sub_cancel] at h3
    linarith

/-- Every rolling curve stays in the closed upper half-plane: for a rolling motion of `n ≥ 1`
circles with radii satisfying `RadiiOK`, the track has imaginary part `≥ 0` at every time. -/
theorem IsRolling.track_im_nonneg {n : ℕ} {r s : ℕ → ℝ} {c : ℕ → ℝ → ℂ} {A : ℕ → ℝ → ℝ}
    (hn : 1 ≤ n) (hr : RadiiOK n r) (h : IsRolling n r s c A) (t : ℝ) :
    0 ≤ (track n r c A t).im := by
  have hrn : 0 < r n := hr.2
  have h1 : ‖track n r c A t - c n t‖ = r n := by
    unfold track
    exact norm_rimPoint_sub _ hrn.le _ _
  have h2 : ‖c n t - c 1 t‖ ≤ r 1 - r n := h.norm_centre_sub_le t n hn le_rfl
  have h3 := norm_add_le (track n r c A t - c n t) (c n t - c 1 t)
  rw [sub_add_sub_cancel] at h3
  have h4 := Complex.abs_im_le_norm (track n r c A t - c 1 t)
  have hc1 : c 1 t = ((s 1 * t : ℝ) : ℂ) + (r 1 : ℂ) * I := (h.2.1 t).1
  have h5 : (track n r c A t - c 1 t).im = (track n r c A t).im - r 1 := by
    rw [Complex.sub_im, hc1]
    simp
  rw [h5] at h4
  have h6 := neg_abs_le ((track n r c A t).im - r 1)
  linarith

/-! ## 6. No slip -/

/-- No slip on the ground: in a rolling motion of `n ≥ 1` circles with radii satisfying `RadiiOK`,
if the centre of `C₁` has velocity `c'` and its turning angle has rate `a` at `t`, the material
point of `C₁` at the ground contact `P` has velocity `c' + a I (P - c 1 t) = 0`: it is at rest. -/
theorem IsRolling.noSlip_ground {n : ℕ} {r s : ℕ → ℝ} {c : ℕ → ℝ → ℂ} {A : ℕ → ℝ → ℝ}
    (hn : 1 ≤ n) (hr : RadiiOK n r) (h : IsRolling n r s c A) {t : ℝ} {c' : ℂ} {a : ℝ}
    (hc : HasDerivAt (c 1) c' t) (hA : HasDerivAt (A 1) a t) :
    c' + (a : ℂ) * I * (rimPoint (c 1 t) (r 1) (A 1 t) (s 1 * t / r 1) - c 1 t) = 0 := by
  have hr1 : 0 < r 1 := hr.pos 1 le_rfl hn
  have hβ : HasDerivAt (fun τ : ℝ => s 1 * τ / r 1) (s 1 / r 1) t := by
    simpa using ((hasDerivAt_id t).const_mul (s 1)).div_const (r 1)
  have hG := hasDerivAt_rimPoint (r 1) hc hA hβ
  have hfun : (fun τ => rimPoint (c 1 τ) (r 1) (A 1 τ) (s 1 * τ / r 1)) =
      fun τ : ℝ => ((s 1 * τ : ℝ) : ℂ) := by
    funext τ
    exact (h.2.1 τ).2
  rw [hfun] at hG
  have hG2 : HasDerivAt (fun τ : ℝ => ((s 1 * τ : ℝ) : ℂ)) ((s 1 : ℝ) : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul (s 1)).ofReal_comp
  have huniq := hG.unique hG2
  have hP : rimPoint (c 1 t) (r 1) (A 1 t) (s 1 * t / r 1) - c 1 t = -((r 1 : ℂ) * I) := by
    rw [(h.2.1 t).2, (h.2.1 t).1]
    ring
  rw [hP] at huniq ⊢
  have key : ∀ x : ℝ, (x : ℂ) * I * (-((r 1 : ℂ) * I)) = ((x * r 1 : ℝ) : ℂ) := by
    intro x
    push_cast
    linear_combination (-(x : ℂ) * (r 1 : ℂ)) * Complex.I_sq
  rw [key] at huniq
  rw [key]
  have hreal : (a + s 1 / r 1) * r 1 = a * r 1 + s 1 := by
    field_simp
  rw [hreal] at huniq
  push_cast at huniq ⊢
  linear_combination huniq

/-- No slip between circles: in a rolling motion with radii satisfying `RadiiOK`, if the centres and
turning angles of `Cᵢ` and `Cᵢ₊₁` (`1 ≤ i < n`) have derivatives at `t`, then the material points of
the two circles at their contact point have the same velocity. -/
theorem IsRolling.noSlip {n : ℕ} {r s : ℕ → ℝ} {c : ℕ → ℝ → ℂ} {A : ℕ → ℝ → ℝ}
    (hr : RadiiOK n r) (h : IsRolling n r s c A) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ}
    {c₀ c₁ : ℂ} {a₀ a₁ : ℝ} (hc₀ : HasDerivAt (c i) c₀ t) (hc₁ : HasDerivAt (c (i + 1)) c₁ t)
    (hA₀ : HasDerivAt (A i) a₀ t) (hA₁ : HasDerivAt (A (i + 1)) a₁ t) :
    c₁ + (a₁ : ℂ) * I *
        (rimPoint (c (i + 1) t) (r (i + 1)) (A (i + 1) t) (s (i + 1) * t / r (i + 1)) -
          c (i + 1) t) =
      c₀ + (a₀ : ℂ) * I * (rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) - c i t) := by
  have hri : 0 < r i := hr.pos i hi hin.le
  have hri1 : 0 < r (i + 1) := hr.pos (i + 1) (by omega) hin
  have hlt : r (i + 1) < r i := hr.1 i hi hin
  have hβ₁ : HasDerivAt (fun τ : ℝ => s (i + 1) * τ / r (i + 1)) (s (i + 1) / r (i + 1)) t := by
    simpa using ((hasDerivAt_id t).const_mul (s (i + 1))).div_const (r (i + 1))
  have hβ₀ : HasDerivAt (fun τ : ℝ => s (i + 1) * τ / r i) (s (i + 1) / r i) t := by
    simpa using ((hasDerivAt_id t).const_mul (s (i + 1))).div_const (r i)
  have hF := hasDerivAt_rimPoint (r (i + 1)) hc₁ hA₁ hβ₁
  have hG := hasDerivAt_rimPoint (r i) hc₀ hA₀ hβ₀
  have hfun : (fun τ => rimPoint (c (i + 1) τ) (r (i + 1)) (A (i + 1) τ) (s (i + 1) * τ / r (i + 1))) =
      fun τ => rimPoint (c i τ) (r i) (A i τ) (s (i + 1) * τ / r i) := by
    funext τ
    exact (h.2.2 i hi hin τ).1
  rw [hfun] at hF
  have huniq := hF.unique hG
  have hPeq : rimPoint (c (i + 1) t) (r (i + 1)) (A (i + 1) t) (s (i + 1) * t / r (i + 1)) =
      rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) := (h.2.2 i hi hin t).1
  have hn0 : ‖rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) - c i t‖ = r i :=
    norm_rimPoint_sub _ hri.le _ _
  have hn1 : ‖rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) - c (i + 1) t‖ = r (i + 1) := by
    rw [← hPeq]
    exact norm_rimPoint_sub _ hri1.le _ _
  have hn2 : ‖c (i + 1) t - c i t‖ = r i - r (i + 1) := (h.2.2 i hi hin t).2
  have hcen := centre_eq_of_internal_tangent hri1 hlt hn0 hn1 hn2
  rw [hPeq] at huniq ⊢
  set P := rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) with hPdef
  have hgeo : P - c (i + 1) t = ((r (i + 1) / r i : ℝ) : ℂ) * (P - c i t) := by
    rw [hcen]
    have hq : ((r (i + 1) / r i : ℝ) : ℂ) = 1 - (((r i - r (i + 1)) / r i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      field_simp
      ring
    rw [hq]
    ring
  rw [hgeo] at huniq ⊢
  have hq2 : ((s (i + 1) / r (i + 1) : ℝ) : ℂ) * ((r (i + 1) / r i : ℝ) : ℂ) =
      ((s (i + 1) / r i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  push_cast at huniq hq2 ⊢
  linear_combination huniq + (-(I * (P - c i t))) * hq2


/-! ## 7. Fourier tools for epicycle sums -/

namespace F

/-- The Fourier series `Σ cos (2π n u) / n² = π² (u² - u + 1/6)` on `[0, 1]`, from Mathlib's
Bernoulli-polynomial series (the term `n = 0` is `0`). -/
theorem cos_series {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * u))
      (Real.pi ^ 2 * (u ^ 2 - u + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hu
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval u =
      u ^ 2 - u + 6⁻¹ := bernoulliFun_two u
  have hc : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((Nat.factorial (2 * 1) : ℕ) : ℝ) =
      Real.pi ^ 2 := by
    have h2 : ((Nat.factorial (2 * 1) : ℕ) : ℝ) = 2 := by
      norm_num [Nat.factorial]
    rw [h2]
    ring
  rw [hc, hb] at h
  exact h

/-- A sum over `1, …, N` equals the sum over `0, …, N` when the term at `0` vanishes. -/
theorem sum_Ico_one {φ : ℕ → ℝ} (h0 : φ 0 = 0) (N : ℕ) :
    ∑ k ∈ Ico 1 (N + 1), φ k = ∑ k ∈ range (N + 1), φ k := by
  rw [← Finset.sum_range_add_sum_Ico φ (Nat.le_add_left 1 N), Finset.sum_range_one, h0, zero_add]

end F

/-- `Σ (1 - cos (2π n u)) / n² = π² (u - u²)` for `u ∈ [0, 1]` (the term `n = 0` is `0`). -/
theorem hasSum_one_sub_cos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u)))
      (Real.pi ^ 2 * (u - u ^ 2)) := by
  have h := hasSum_zeta_two.sub (F.cos_series hu)
  have e1 : (fun n : ℕ => 1 / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u))) =
      fun n : ℕ => 1 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * u) := by
    funext n
    ring
  have e2 : Real.pi ^ 2 * (u - u ^ 2) = Real.pi ^ 2 / 6 - Real.pi ^ 2 * (u ^ 2 - u + 6⁻¹) := by
    ring
  rw [e1, e2]
  exact h

/-- For `C ≥ 0` and `u ∈ [0, 1]`, the tail of `Σ C/k² (1 - cos (2π k u))` after `N` terms is
between `0` and `2C` times the tail of `Σ 1/k²`. -/
theorem tail_bound {C u : ℝ} (hC : 0 ≤ C) (hu : u ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    0 ≤ C * (Real.pi ^ 2 * (u - u ^ 2)) -
        ∑ k ∈ Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * k * u)) ∧
      C * (Real.pi ^ 2 * (u - u ^ 2)) -
          ∑ k ∈ Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * k * u)) ≤
        2 * C * (Real.pi ^ 2 / 6 - ∑ k ∈ Ico 1 (N + 1), 1 / (k : ℝ) ^ 2) := by
  have hg : HasSum (fun n : ℕ => C / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u)))
      (C * (Real.pi ^ 2 * (u - u ^ 2))) := by
    have h := (hasSum_one_sub_cos hu).mul_left C
    have e : (fun n : ℕ => C / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u))) =
        fun n : ℕ => C * (1 / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u))) := by
      funext n
      ring
    rw [e]
    exact h
  have hf : HasSum (fun n : ℕ => 2 * C * (1 / (n : ℝ) ^ 2)) (2 * C * (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.mul_left (2 * C)
  have hd := hf.sub hg
  have g0 : ∀ n : ℕ, 0 ≤ C / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u)) := by
    intro n
    have h1 : 0 ≤ C / (n : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ 1 - Real.cos (2 * Real.pi * n * u) := by
      linarith [Real.cos_le_one (2 * Real.pi * n * u)]
    exact mul_nonneg h1 h2
  have d0 : ∀ n : ℕ, 0 ≤ 2 * C * (1 / (n : ℝ) ^ 2) -
      C / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u)) := by
    intro n
    have h1 : 0 ≤ C / (n : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ 1 + Real.cos (2 * Real.pi * n * u) := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * n * u)]
    have e : 2 * C * (1 / (n : ℝ) ^ 2) - C / (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * n * u)) =
        C / (n : ℝ) ^ 2 * (1 + Real.cos (2 * Real.pi * n * u)) := by
      ring
    rw [e]
    exact mul_nonneg h1 h2
  have s1 := sum_le_hasSum (range (N + 1)) (fun i _ => g0 i) hg
  have s2 := sum_le_hasSum (range (N + 1)) (fun i _ => d0 i) hd
  have s3 : ∑ i ∈ range (N + 1), (2 * C * (1 / (i : ℝ) ^ 2) -
        C / (i : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * i * u))) =
      2 * C * ∑ i ∈ range (N + 1), 1 / (i : ℝ) ^ 2 -
        ∑ i ∈ range (N + 1), C / (i : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * i * u)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have e1 : ∑ k ∈ Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * k * u)) =
      ∑ k ∈ range (N + 1), C / (k : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * k * u)) :=
    F.sum_Ico_one (by simp) N
  have e2 : ∑ k ∈ Ico 1 (N + 1), 1 / (k : ℝ) ^ 2 = ∑ k ∈ range (N + 1), 1 / (k : ℝ) ^ 2 :=
    F.sum_Ico_one (by simp) N
  rw [e1, e2]
  constructor
  · linarith
  · linarith

/-- The tail of `Σ 1/k²` after `N` terms, `π²/6 - Σ_{k=1}^{N} 1/k²`, is below any `η > 0` for
some `N`. -/
theorem tail_small {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, Real.pi ^ 2 / 6 - ∑ k ∈ Ico 1 (N + 1), 1 / (k : ℝ) ^ 2 < η := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have h2 := (tendsto_order.1 h).1 (Real.pi ^ 2 / 6 - η) (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N₀, ?_⟩
  have h3 := hN₀ (N₀ + 1) (Nat.le_succ N₀)
  have e2 : ∑ k ∈ Ico 1 (N₀ + 1), 1 / (k : ℝ) ^ 2 = ∑ k ∈ range (N₀ + 1), 1 / (k : ℝ) ^ 2 :=
    F.sum_Ico_one (by simp) N₀
  rw [e2]
  linarith

/-- A linear function is close to a sum of terms `c (1 − cos (w t))` with `c ≥ 0`: for `m ≥ 0`,
`T ≥ 0` and `η > 0` there are `N`, `C ≥ 0` and `h > 0`, with `C > 0` unless `N = 0`, such that the
finite sum `Σ_{k=1}^{N} C/k² (1 − cos (2π k h t))` is within `η` of `m t` for every `t ∈ [0, T]`. -/
theorem exists_cos_sum_near_linear {m T η : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ (N : ℕ) (C h : ℝ), 0 ≤ C ∧ 0 < h ∧ (0 < C ∨ N = 0) ∧ ∀ t ∈ Set.Icc 0 T,
      |∑ k ∈ Ico 1 (N + 1), C / (k : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * k * (h * t))) - m * t|
        < η := by
  rcases hm.eq_or_lt with hm0 | hmpos
  · refine ⟨0, 0, 1, le_rfl, one_pos, Or.inr rfl, ?_⟩
    intro t _
    simp [← hm0, hη]
  · have hT1 : 0 < T + 1 := by linarith
    have hm1 : 0 < m + 1 := by linarith
    have hh : 0 < min (1 / (T + 1)) (η / (2 * (m + 1) * (T + 1) ^ 2)) :=
      lt_min (by positivity) (by positivity)
    set h := min (1 / (T + 1)) (η / (2 * (m + 1) * (T + 1) ^ 2)) with hhdef
    have hpi : 0 < Real.pi ^ 2 := by positivity
    have hCpos : 0 < m / (Real.pi ^ 2 * h) := by positivity
    set C := m / (Real.pi ^ 2 * h) with hCdef
    have hC : C * (Real.pi ^ 2 * h) = m := by
      rw [hCdef]
      field_simp
    obtain ⟨N, hN⟩ := tail_small (η := η / (4 * C)) (by positivity)
    refine ⟨N, C, h, hCpos.le, hh, Or.inl hCpos, ?_⟩
    intro t ht
    have htT : t ≤ T + 1 := by linarith [ht.2]
    have hh1 : h * (T + 1) ≤ 1 := by
      calc h * (T + 1) ≤ 1 / (T + 1) * (T + 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hT1.le
        _ = 1 := by field_simp
    have hu0 : 0 ≤ h * t := mul_nonneg hh.le ht.1
    have hu1 : h * t ≤ 1 := le_trans (mul_le_mul_of_nonneg_left htT hh.le) hh1
    obtain ⟨E0, E1⟩ := tail_bound hCpos.le ⟨hu0, hu1⟩ N
    have hident : C * (Real.pi ^ 2 * (h * t - (h * t) ^ 2)) = m * t - m * h * t ^ 2 := by
      rw [← hC]
      ring
    rw [hident] at E0 E1
    have htail : 2 * C * (Real.pi ^ 2 / 6 - ∑ k ∈ Ico 1 (N + 1), 1 / (k : ℝ) ^ 2) < η / 2 := by
      calc 2 * C * (Real.pi ^ 2 / 6 - ∑ k ∈ Ico 1 (N + 1), 1 / (k : ℝ) ^ 2)
          < 2 * C * (η / (4 * C)) := mul_lt_mul_of_pos_left hN (by positivity)
        _ = η / 2 := by
          field_simp
          ring
    have hmh : m * h * t ^ 2 ≤ η / 2 := by
      have ht2 : t ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ ht.1 htT 2
      have h2 : h ≤ η / (2 * (m + 1) * (T + 1) ^ 2) := min_le_right _ _
      calc m * h * t ^ 2 ≤ m * h * (T + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left ht2 (mul_nonneg hm hh.le)
        _ ≤ m * (η / (2 * (m + 1) * (T + 1) ^ 2)) * (T + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm) (sq_nonneg _)
        _ = m * η / (2 * (m + 1)) := by
          field_simp
        _ ≤ η / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have e6 : 0 ≤ m * h * t ^ 2 := mul_nonneg (mul_nonneg hm hh.le) (sq_nonneg t)
    rw [abs_lt]
    constructor
    · linarith
    · linarith

/-! ## 8. The drift coordinate `t − δ sin (t / δ)` -/

/-- For `δ > 0` the drift coordinate `t ↦ t - δ sin (t / δ)` (the `x`-coordinate of a cycloid
drawn at unit speed) is monotone. -/
theorem xfun_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (fun t : ℝ => t - δ * Real.sin (t / δ)) := by
  intro a b hab
  have h1 := Real.abs_sin_sub_sin_le (b / δ) (a / δ)
  have h2 : |b / δ - a / δ| = (b - a) / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ, abs_of_nonneg (by linarith)]
  rw [h2] at h1
  have h3 : δ * (Real.sin (b / δ) - Real.sin (a / δ)) ≤ b - a := by
    calc δ * (Real.sin (b / δ) - Real.sin (a / δ)) ≤ δ * ((b - a) / δ) :=
          mul_le_mul_of_nonneg_left (abs_le.1 h1).2 hδ.le
      _ = b - a := by field_simp
  show a - δ * Real.sin (a / δ) ≤ b - δ * Real.sin (b / δ)
  linarith

/-- For `δ, X > 0` the drift coordinate reaches `X`: `T - δ sin (T / δ) = X` for some
`T ∈ [0, X + δ]`. -/
theorem exists_T {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) :
    ∃ T ∈ Set.Icc 0 (X + δ), T - δ * Real.sin (T / δ) = X := by
  have hc : ContinuousOn (fun t : ℝ => t - δ * Real.sin (t / δ)) (Set.Icc 0 (X + δ)) :=
    (continuous_id.sub (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const δ)))).continuousOn
  have hab : (0 : ℝ) ≤ X + δ := by linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one ((X + δ) / δ)) hδ.le
  have hmem : X ∈ Set.Icc ((fun t : ℝ => t - δ * Real.sin (t / δ)) 0)
      ((fun t : ℝ => t - δ * Real.sin (t / δ)) (X + δ)) := by
    simp only [zero_div, Real.sin_zero, mul_zero, sub_zero]
    constructor
    · linarith
    · linarith
  obtain ⟨T, hT, hTX⟩ := intermediate_value_Icc hab hc hmem
  exact ⟨T, hT, hTX⟩

/-! ## 9. Examples -/

/-- One circle draws the cycloid: the chain with no arms (`M = 0`), a single circle of radius `δ`
rolling at speed `v`, has the track `(v t - δ sin (v t / δ)) + (δ - δ cos (v t / δ)) I`. -/
theorem cycloid_track (v δ t : ℝ) :
    track 1 (chainR 0 (fun _ => 0) δ) (chainC 0 v (fun _ => 0) (fun _ => 0) δ)
        (chainA 0 v (fun _ => 0) (fun _ => 0) δ) t =
      ((v * t - δ * Real.sin (v * t / δ) : ℝ) : ℂ) +
        ((δ - δ * Real.cos (v * t / δ) : ℝ) : ℂ) * I := by
  show track (0 + 1) _ _ _ t = _
  rw [chain_track]
  simp only [chainR, chainL, Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, sub_zero]
  have hθ : -(v / δ) * t = -(v * t / δ) := by ring
  rw [hθ]
  have hIre : (I * (δ : ℂ)).re = 0 := by simp
  have hIim : (I * (δ : ℂ)).im = δ := by simp
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, hIre, hIim]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, hIre, hIim]
    ring

/-- A line `x ↦ m x` of negative slope (`m < 0`) through `(0,0)` cannot be approximated by rolling
curves on `[0, X]` for any `X > 0` (`ApproximableOn`): every track stays in the closed upper
half-plane, while the line ends at `(X, m X)`, below the `x`-axis. -/
theorem not_approximableOn_neg_slope {m X : ℝ} (hm : m < 0) (hX : 0 < X) :
    ¬ ApproximableOn (fun x => m * x) X := by
  intro happ
  have hmX : m * X < 0 := mul_neg_of_neg_of_pos hm hX
  have hε : 0 < -(m * X) := by linarith
  obtain ⟨n, r, s, c, A, T, hn, hdec, hrn, hroll, hT, hall, hend⟩ := happ (-(m * X)) hε
  have hmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have h1 : |(track n r c A T).im - m * X| < -(m * X) := by
    have h0 := (hall T hmem).2.2
    rw [hend] at h0
    exact h0
  have him := IsRolling.track_im_nonneg hn ⟨hdec, hrn⟩ hroll T
  have h2 := (abs_lt.mp h1).2
  linarith

end RollingCurves
