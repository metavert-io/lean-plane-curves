/-
Part of lean-plane-curves (https://github.com/metavert-io/lean-plane-curves).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-plane-curves (2026), https://github.com/metavert-io/lean-plane-curves.
-/
import PlaneCurves.Envelope
import PlaneCurves.Reflection
import PlaneCurves.RollingCurves

/-!
# lean-plane-curves

Envelopes, caustics and rolling curves in Lean 4. Importing `PlaneCurves` imports the whole library:

* `PlaneCurves.Envelope` (namespace `Envelope`): characteristic points of a family of lines, the
  theorem that the tangent lines of a curve have the curve as envelope, involutes, and the tools for
  leaving out finitely many singular parameters.
* `PlaneCurves.Reflection` (namespace `Reflection`): reflection in a line, the reflection law, the
  reflected ray of a point source, and the string construction of a mirror whose catacaustic is a
  prescribed curve.
* `PlaneCurves.RollingCurves` (namespace `RollingCurves`): circles rolling on a line and inside
  each other, rolling equals sliding, determinacy, rolling without slipping, Fourier tools for
  epicycle sums, and the cycloid.

Each module imports only `Mathlib` and can be imported, or copied, on its own. The repository's
`docs/reference.md` lists every declaration.
-/
