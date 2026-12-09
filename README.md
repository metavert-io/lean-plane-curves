# lean-plane-curves

**Envelopes, caustics and rolling curves in Lean 4.** lean-plane-curves is a small Lean 4 library, built on
Mathlib, for the classical geometry of plane curves: the envelope of a family of lines and the involutes of a
curve; reflection in a line and the *string construction* of a mirror whose catacaustic is a prescribed curve; and
circles rolling on a line and inside each other (epicycles, cycloids, hypocycloids), rolling without slipping.
Every proof is checked by the Lean kernel using only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry`, no new axioms, no `native_decide`. Pinned to Lean `v4.33.1` and Mathlib `v4.33.1`;
each file imports only `Mathlib`.

<!-- TODO(release-day): add the Zenodo DOI badge once the DOI exists:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.NNNNNNNN.svg)](https://doi.org/10.5281/zenodo.NNNNNNNN) -->
[![build](https://github.com/metavert-io/lean-plane-curves/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/lean-plane-curves/actions/workflows/build.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

## Contents

- [Why this is useful](#why-this-is-useful)
- [What is inside](#what-is-inside)
- [Install](#install)
- [Quick start](#quick-start)
- [Using the library in your project](#using-the-library-in-your-project)
- [Documentation](#documentation)
- [Repository map](#repository-map)
- [How it works](#how-it-works)
- [Limitations](#limitations)
- [Prior art and credit](#prior-art-and-credit)
- [How to cite](#how-to-cite)
- [Licence](#licence)
- [Contributing](#contributing)

## Why this is useful

Mathlib has calculus, inner product spaces and reflections in subspaces, but nothing yet on envelopes of families
of lines, caustics, involutes of curves or rolling motion. These notions come up whenever a question is about light
reflected by a curved mirror, about the curve traced by a point on a rolling wheel, or about a family of lines and
the curve they touch. The library gives definitions you can state such questions with, and the basic theorems you
need to answer them, so that a proof can start from the geometry instead of from coordinates.

## What is inside

Three files, about 1,500 lines, each in its own namespace:

| File | Lines | Namespace | Headline results |
|---|---:|---|---|
| [PlaneCurves/Envelope.lean](PlaneCurves/Envelope.lean) | 309 | `Envelope` | `IsCharPointOf` (characteristic points), `isCharPointOf_tangent_iff` (the tangent lines of `Γ` envelope `Γ` where the tangent direction moves), `isCharPointOf_tangent_self`, `inner_involute_deriv` (involutes cross the tangent lines at right angles), `finite_zeros_Icc`, `mem_closure_image_Ioo_sdiff` |
| [PlaneCurves/Reflection.lean](PlaneCurves/Reflection.lean) | 386 | `Reflection` | `reflectIn` (mirror image in a line), `reflectIn_eq_of_inner_eq` (the reflection law), `reflDirOf` (the reflected ray of a point source), `reflect_string`, `string_singular_iff`, `string_construction_reflDirOf` (the string construction) |
| [PlaneCurves/RollingCurves.lean](PlaneCurves/RollingCurves.lean) | 787 | `RollingCurves` | `IsRolling`, `track`, `chain_isRolling` and `chain_track` (rolling equals sliding), `IsRolling.unique`, `IsRolling.track_im_nonneg`, `IsRolling.noSlip_ground`, `IsRolling.noSlip`, `exists_cos_sum_near_linear`, `cycloid_track`, `not_approximableOn_neg_slope` |

- **Envelopes** of families of lines: characteristic points, the theorem that the tangent lines of a curve have
  that curve as their envelope, involutes, and the finiteness facts you need to recover a whole envelope by taking
  a closure.
- **Reflection and catacaustics**: mirror images in a line, the law of reflection, and the string construction of
  a mirror whose catacaustic is a prescribed curve.
- **Rolling circles**: circles rolling on a line and inside each other, rolling without slipping, and the theorem
  that every epicycle sum with a drift, plus one last circle of any radius, is drawn by a rolling chain.

Two example files, [examples/Quickstart.lean](examples/Quickstart.lean) (one short use of each file) and
[examples/WorkedExamples.lean](examples/WorkedExamples.lean) (how the files fit together), are built with the
library.

## Install

You need:

- [elan](https://github.com/leanprover/elan), the Lean version manager. Install it by following its README; it is
  the one tool you install yourself. elan installs the pinned Lean version (and its build tool, Lake) by itself the
  first time you run `lake` in this folder.
- git, and Python 3 for the axiom check.
- About 8 GB of disk space for Mathlib and its prebuilt files, and about 3 GB for the Lean toolchain that elan
  installs.

## Quick start

```bash
git clone https://github.com/metavert-io/lean-plane-curves
cd lean-plane-curves
lake exe cache get    # download Mathlib and its prebuilt files (minutes; longer on a slow disk)
lake build            # build the library and the examples (about a minute)
```

`lake build` ends with `Build completed successfully`; the `#check` lines in Quickstart print a few theorem
statements on the way. Now state something of your own. Save this as `Scratch.lean` in the `lean-plane-curves`
folder:

```lean
import PlaneCurves

open Real RollingCurves

/-- A circle of radius `δ` rolling at speed `v` is a rolling motion, and it draws a cycloid. -/
example (v δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    IsRolling 1 (chainR 0 (fun _ => 0) δ) (chainS 0 v (fun _ => 0) (fun _ => 0) δ)
        (chainC 0 v (fun _ => 0) (fun _ => 0) δ) (chainA 0 v (fun _ => 0) (fun _ => 0) δ) ∧
      track 1 (chainR 0 (fun _ => 0) δ) (chainC 0 v (fun _ => 0) (fun _ => 0) δ)
          (chainA 0 v (fun _ => 0) (fun _ => 0) δ) t =
        ((v * t - δ * sin (v * t / δ) : ℝ) : ℂ) + ((δ - δ * cos (v * t / δ) : ℝ) : ℂ) * Complex.I :=
  ⟨chain_isRolling (M := 0) v (fun _ => 0) (by intro j hj hj0; omega) hδ, cycloid_track v δ t⟩

/-- Reflecting twice in the same line gives the vector back. -/
example (w u : Reflection.Plane) (hw : w ≠ 0) :
    Reflection.reflectIn w (Reflection.reflectIn w u) = u :=
  Reflection.reflectIn_reflectIn hw
```

and check it:

```bash
lake env lean Scratch.lean
```

No output means Lean accepted both proofs. (A single circle is the chain with no arms, `M = 0`, so its arm data are
all `fun _ => 0`.) In an editor with the Lean 4 extension, such as VS Code, open the folder and the file to see the
goals as you type. To print and check the axioms of the 18 headline theorems:

```bash
python3 scripts/check_axioms.py
```

## Using the library in your project

Two ways:

1. **Copy a file.** Each file needs only `import Mathlib`. Keep its five-line header, which carries the licence
   and the citation.
2. **Depend on this repository** with Lake, at a tag, and import the modules you need:

   ```toml
   [[require]]
   name = "plane_curves"
   git = "https://github.com/metavert-io/lean-plane-curves"
   rev = "v1.0.0"
   ```

   ```lean
   import PlaneCurves            -- everything
   import PlaneCurves.Envelope   -- or one file
   ```

   Your project then has to use the same Lean and Mathlib versions (`v4.33.1`). Other versions may need small
   fixes. [docs/usage.md](docs/usage.md#3-use-it-in-your-own-project) has a complete minimal project and the
   commands to build it.

## Documentation

- [docs/usage.md](docs/usage.md): installing and building, trying the library out, using it from your own project,
  the conventions the statements follow, checking proofs and axioms, troubleshooting.
- [docs/reference.md](docs/reference.md): every declaration, module by module, with a one-line description, and
  how the modules fit together.
- [docs/examples.md](docs/examples.md): the worked examples, explained.
- Each Lean file starts with a module docstring that lists what it proves and how, and every declaration has a
  docstring.

## Repository map

| Path | What it is |
|---|---|
| [PlaneCurves.lean](PlaneCurves.lean) | The root module: `import PlaneCurves` imports the whole library. |
| [PlaneCurves/Envelope.lean](PlaneCurves/Envelope.lean) | Envelopes of families of lines, involutes, finitely many singular parameters. |
| [PlaneCurves/Reflection.lean](PlaneCurves/Reflection.lean) | Reflection in a line, the reflected ray of a point source, the string construction. |
| [PlaneCurves/RollingCurves.lean](PlaneCurves/RollingCurves.lean) | Rolling circles, epicycle chains, determinacy, no slip, Fourier tools, the cycloid. |
| [examples/](examples/) | `Quickstart.lean` and `WorkedExamples.lean`, built with the library. |
| [docs/](docs/) | The usage guide, the reference and the worked examples. |
| [scripts/check_axioms.py](scripts/check_axioms.py) | Prints the axioms of the 18 headline theorems and fails on anything nonstandard. |
| [scripts/check-public.sh](scripts/check-public.sh) | A check the maintainers run before publishing; not needed to build or use the library. |
| [.github/workflows/build.yml](.github/workflows/build.yml) | CI: builds everything, rejects `sorry`, checks the axioms. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The Lake project, pinned to Lean `v4.33.1` and Mathlib `v4.33.1` (commit `0df444a360eaa60ab8c11dca51a86af692955474`). |
| `CITATION.cff`, `.zenodo.json` | Citation metadata. |
| `LICENSE`, `NOTICE` | The MIT License, which covers everything in the repository; the copyright and licence summary. |
| `CONTRIBUTING.md`, `CHANGELOG.md` | How to contribute; what changed in each version. |

## How it works

- **Envelopes.** A family of lines `s ↦ {m s + α • r s}` has the characteristic point `m t + α • r t` at `t` when
  `m'(t) + α • r'(t)` is parallel to `r t`: the classical condition `F = ∂F/∂s = 0` for
  `F(p, s) = r(s) × (p − m(s))`. For the tangent lines of a curve `Γ` with unit tangent `τ`, the only
  characteristic point at `t` is the point of tangency `Γ t`, as long as `τ'(t) ≠ 0`. Where `τ'(t) = 0` every
  point of the line passes the test, so those parameters have to be left out, and an analytic function that is
  not identically zero has only finitely many zeros on a compact interval, so the closure over the remaining
  parameters gives back the whole curve. The end of a string unwound from `Γ` (an involute) meets every tangent
  line at a right angle.
- **Reflection.** If `Γ` has unit tangent `τ` and arc length `q`, the mirror `m = Γ + μ • τ` with
  `‖m − L‖ = q + μ` is a taut string of fixed length that runs from the light source `L` to `m`, along the
  tangent line of `Γ`, and then along `Γ`. Differentiating its length gives Fermat's principle, so every ray from
  `L` is reflected along a tangent line of `Γ`: `Γ` is the catacaustic of the mirror.
- **Rolling circles.** The plane is `ℂ`. `IsRolling n r s c A` says that `C₁` rolls on the `x`-axis and each
  `Cᵢ₊₁` rolls on the inside of `Cᵢ`, with the contact point at arc length `sᵢ t` on both rims after time `t`.
  Any arms, any drift `v` and any innermost radius come from radii and speeds, and the track is
  `v t + r₁ i − i Σ ρⱼ e^{i ωⱼ t} − i δ e^{i Ω t}`. Radii and speeds determine every position, every track stays
  in the closed upper half-plane, and for differentiable motions the material points at each contact have equal
  velocities (rolling without slipping). Fourier tools show that sums `Σ cₖ (1 − cos wₖ t)` with `cₖ ≥ 0`
  approximate `m t` uniformly on `[0, T]` for every `m ≥ 0`.

## Limitations

- Everything is in the plane: `EuclideanSpace ℝ (Fin 2)` for envelopes and reflection, `ℂ` for rolling circles.
- The envelope and reflection theorems are local: they hold at one parameter `t`, under differentiability
  hypotheses at `t`. Turning them into a statement about a whole curve (closures, finitely many singular
  parameters) is left to the user, with `finite_zeros_Icc` and `mem_closure_image_Ioo_sdiff` as tools. The unit
  tangent direction `τ` must have length 1 at every parameter, not only near `t`.
- `IsRolling` describes circles only (no general convex wheels) rolling at constant speeds, and fixes the start:
  all circles rest on the `x`-axis, tangent to it at the origin, at time `0`.
- `Envelope` and `Reflection` each define the same few coordinate helpers (`Plane`, `mk`, `inner_coords`, …) in
  their own namespaces, so that each file can be copied on its own; opening both namespaces at once makes those
  names ambiguous.
- Tested only with Lean `v4.33.1` and Mathlib `v4.33.1`.
- Nothing here has been proposed to Mathlib yet; names and conventions follow Mathlib's style only loosely.

## Prior art and credit

- **Lean libraries.** We searched Mathlib (`v4.33.1`) and, in December 2026, three larger Lean libraries
  ([TauCeti](https://github.com/TauCetiProject/TauCeti), [LeanPool](https://github.com/LeanPool/lean-pool) and
  Google DeepMind's [formal-papers](https://github.com/google-deepmind/formal-papers)):
  - formal-papers already has envelopes of families of lines: `PaperLib.Dynamics.Billiard.OrientedLineCaustic`
    defines the projective and affine envelope (caustic) of a family of oriented lines, with Wronskian criteria
    for inflections and cusps. It also has the evolute of a plane curve (`PaperLib.Geometry.Euclidean.PlanarCurve`)
    and the cusp of the involute of the circle (`PaperLib.Geometry.WaveFront.LegendreCuspCriteria`). `Envelope`
    here describes the lines by a point and a direction, proves that the tangent lines of a curve envelope it, and
    treats the involutes of any curve.
  - Mathlib's reflections in subspaces (`Submodule.reflection`, `EuclideanGeometry.reflection`) cover the linear
    algebra of a mirror image in general, and TauCeti's billiards (`TauCeti.Dynamics.Billiard`) reflect directions
    in the sides of a table; `reflectIn` here is the concrete planar version with the facts a reflection argument
    needs.
  - We found no formalization of catacaustics of a point source or of the string construction, nor of rolling
    circles, roulettes, epicycles or cycloids. (formal-papers does use the deltoid, a hypocycloid, as a
    parametrized boundary in a theorem about the roots of cubic polynomials,
    `PaperLib.Analysis.Polynomial.ConjReciprocalRoots`, but not as a rolling curve.)

  The search was by keywords, so something may have been missed: please open an issue if you know of earlier work.
- **Mathematics.** All of it is classical. The string construction of a mirror with a given catacaustic goes back
  to Gergonne; we followed N. Hungerbühler, *The inverse caustic problem*, Amer. Math. Monthly 127 (2020)
  387–400, who treats parallel light rays and credits the construction for a point source, the case formalized
  here, to C. Zwikker, *Anticaustics—a cord construction and a general formula*, Philips Res. Rep. 3 (1948)
  466–473. For envelopes, involutes and roulettes see J. W. Bruce and P. J. Giblin, *Curves and Singularities*
  (2nd ed., Cambridge University Press, 1992) and E. H. Lockwood, *A Book of Curves* (Cambridge University Press,
  1961).
- **Questions.** The rolling-circle library was written for [MathOverflow question 75205](https://mathoverflow.net/questions/75205),
  which asks which functions can be approximated by the tracks of rolling circles; the envelope and reflection
  libraries for [MathOverflow question 464148](https://mathoverflow.net/questions/464148), which asks for a curve
  whose catacaustic is the heart curve. The libraries hold the general tools, and a few facts on the way (for
  example, that no line of negative slope through the origin can be approximated by rolling curves), not full
  answers to either question.
- **How it was made.** The Lean code and this documentation were written by an AI agent pipeline (Claude Code)
  under the direction of Jon Radoff. The Lean kernel checks every proof, but not that a definition means what its
  docstring says: read the definitions before relying on them.

## How to cite

If you use these libraries, please cite them. [CITATION.cff](CITATION.cff) has the same data.

<!-- TODO(release-day): once Zenodo has minted the DOI, add publisher = {Zenodo} and doi = {10.5281/zenodo.NNNNNNNN}
below, check that year matches the release, and put the DOI in the citation line of the header of each .lean file. -->
```bibtex
@software{radoff_lean_plane_curves_2026,
  author  = {Radoff, Jon},
  title   = {lean-plane-curves: envelopes, caustics and rolling curves in {Lean} 4},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/metavert-io/lean-plane-curves}
}
```

## Licence

Everything in this repository is licensed under the [MIT License](LICENSE), © 2026 Metavert LLC: the Lean library,
the examples, the scripts, the CI workflow, the Lake files and the documentation (this README,
[CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md) and everything in [docs/](docs/)) alike.

There are no exceptions: the repository contains no third-party code or text, so no file in it is under another
licence. Mathlib and the packages it depends on, which Lake downloads when you build, are separate projects under
their own licences (the Apache License 2.0 for Mathlib); none of their code is included ([NOTICE](NOTICE)). The
MathOverflow questions are linked, not reproduced.

## Contributing

Issues and pull requests are welcome: bug reports, clearer statements, new results, ports to newer Lean and
Mathlib, and pointers to prior work. See [CONTRIBUTING.md](CONTRIBUTING.md) for how to build, test and run the
checks. Contributions are accepted under the MIT License, like everything else here.
