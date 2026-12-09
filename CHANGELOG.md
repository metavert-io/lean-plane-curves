# Changelog

Notable changes to lean-plane-curves. Version numbers follow [semantic versioning](https://semver.org/): renaming a
public declaration or changing its statement means a new major version.

## 1.0.0 (2026-12-10)

First public release, for Lean `v4.33.1` and Mathlib `v4.33.1`.

### Added

- `PlaneCurves.Envelope`: characteristic points of a family of lines (`IsCharPointOf`); the tangent lines of a
  curve have the curve as envelope where the tangent direction turns (`isCharPointOf_tangent_iff`,
  `isCharPointOf_tangent_self`); involutes meet the tangent lines at right angles (`inner_involute_deriv`); an
  analytic function that is not identically zero has finitely many zeros on a compact interval
  (`finite_zeros_Icc`), and a closure recovers a curve from all but finitely many parameters
  (`mem_closure_image_Ioo_sdiff`).
- `PlaneCurves.Reflection`: reflection in a line (`reflectIn`) and the reflection law
  (`reflectIn_eq_of_inner_eq`); the reflected ray of a point source (`reflDirOf`); the string construction of a
  mirror with a prescribed catacaustic (`reflect_string`, `string_singular_iff`, `string_construction_reflDirOf`).
- `PlaneCurves.RollingCurves`: circles rolling on a line and inside each other (`IsRolling`, `track`); rolling
  equals sliding (`chain_isRolling`, `chain_track`); determinacy (`IsRolling.unique`); every track stays in the
  closed upper half-plane (`IsRolling.track_im_nonneg`); rolling without slipping (`IsRolling.noSlip_ground`,
  `IsRolling.noSlip`); Fourier tools for epicycle sums (`exists_cos_sum_near_linear`); the cycloid
  (`cycloid_track`); lines of negative slope cannot be approximated by rolling curves
  (`not_approximableOn_neg_slope`).
- Examples: `examples/Quickstart.lean` and `examples/WorkedExamples.lean`.
- Documentation: the README, a usage guide (`docs/usage.md`), a reference for every declaration
  (`docs/reference.md`), the worked examples explained (`docs/examples.md`), and `CONTRIBUTING.md`.
- Checks: `scripts/check_axioms.py` (the axioms of 18 headline theorems) and a CI workflow that builds everything,
  rejects `sorry` and runs the axiom check.
- Citation metadata: `CITATION.cff` and `.zenodo.json`.
