/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import PlaneCurves

/-!
# Quickstart

Three small uses of the library, one per file. Build with `lake build`, or check this file alone with
`lake env lean examples/Quickstart.lean`.
-/

open Real

/-! ## Rolling circles: a circle rolling on the `x`-axis draws a cycloid

A single circle of radius `δ` rolling at speed `v` is the chain with no arms (`M = 0`). Its track is the
cycloid `(v t − δ sin(v t/δ), δ − δ cos(v t/δ))`, and it is a genuine rolling motion. -/

example (v δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    RollingCurves.IsRolling 1 (RollingCurves.chainR 0 (fun _ => 0) δ)
        (RollingCurves.chainS 0 v (fun _ => 0) (fun _ => 0) δ)
        (RollingCurves.chainC 0 v (fun _ => 0) (fun _ => 0) δ)
        (RollingCurves.chainA 0 v (fun _ => 0) (fun _ => 0) δ) ∧
      RollingCurves.track 1 (RollingCurves.chainR 0 (fun _ => 0) δ)
          (RollingCurves.chainC 0 v (fun _ => 0) (fun _ => 0) δ)
          (RollingCurves.chainA 0 v (fun _ => 0) (fun _ => 0) δ) t =
        ((v * t - δ * sin (v * t / δ) : ℝ) : ℂ) + ((δ - δ * cos (v * t / δ) : ℝ) : ℂ) * Complex.I :=
  ⟨RollingCurves.chain_isRolling (M := 0) v (fun _ => 0) (by intro j hj hj0; omega) hδ,
    RollingCurves.cycloid_track v δ t⟩

/-- Every rolling curve stays in the closed upper half-plane, so no line of negative slope through
the origin can be approximated by rolling curves. -/
example : ¬ RollingCurves.ApproximableOn (fun x => -2 * x) 1 :=
  RollingCurves.not_approximableOn_neg_slope (by norm_num) (by norm_num)

/-! ## Reflection: mirror images in a line -/

/-- Reflecting twice in the same line gives the vector back. -/
example (w u : Reflection.Plane) (hw : w ≠ 0) :
    Reflection.reflectIn w (Reflection.reflectIn w u) = u :=
  Reflection.reflectIn_reflectIn hw

/-- Reflection in a line keeps lengths. -/
example (w u : Reflection.Plane) (hw : w ≠ 0) : ‖Reflection.reflectIn w u‖ = ‖u‖ :=
  Reflection.norm_reflectIn hw

/-! ## Envelopes: finitely many singular parameters

The envelope theorem `Envelope.isCharPointOf_tangent_iff` needs the parameters where the tangent
direction is stationary to be left out, and a closure argument needs them to be finitely many. For an
analytic function that is not identically zero this is automatic: -/

example : {x ∈ Set.Icc (0 : ℝ) 10 | sin x = 0}.Finite :=
  Envelope.finite_zeros_Icc Real.analyticOnNhd_sin (x₀ := π / 2) (by simp) 0 10

/-! The headline theorems, for browsing: -/

#check @RollingCurves.chain_isRolling
#check @RollingCurves.IsRolling.noSlip
#check @Reflection.string_construction_reflDirOf
#check @Envelope.isCharPointOf_tangent_iff
#check @Envelope.inner_involute_deriv
