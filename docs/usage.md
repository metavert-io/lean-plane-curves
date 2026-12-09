# Using lean-plane-curves

This guide covers installing and building the library, trying it out, using it from your own Lean project, the
conventions its statements follow, checking proofs and axioms, and what to do when something goes wrong. The
[reference](reference.md) lists every declaration; [examples.md](examples.md) walks through worked examples.

## Contents

1. [Install and build](#1-install-and-build)
2. [Try it out](#2-try-it-out)
3. [Use it in your own project](#3-use-it-in-your-own-project)
4. [Conventions](#4-conventions)
5. [Checking proofs and axioms](#5-checking-proofs-and-axioms)
6. [Troubleshooting](#6-troubleshooting)

## 1. Install and build

You need:

- **elan**, the Lean version manager: follow the instructions in [its README](https://github.com/leanprover/elan).
  It is the one tool you install yourself. elan reads the file `lean-toolchain` and installs the right Lean version
  (`v4.33.1`), with its build tool Lake, the first time you run `lake` in the folder.
- **git**, and **Python 3** for the axiom check (standard library only).
- About **8 GB of free disk space** for Mathlib and its prebuilt files, about 3 GB more for the Lean toolchain
  that elan installs, and a network connection for the first download.

Then:

```bash
git clone https://github.com/metavert-io/lean-plane-curves
cd lean-plane-curves
lake exe cache get
lake build
```

- `lake exe cache get` downloads Mathlib and the eight packages it depends on into `.lake/packages` (the versions
  locked in `lake-manifest.json`), builds Mathlib's small download tool, and downloads and unpacks Mathlib's
  prebuilt `.olean` files. Without them Lake would compile Mathlib itself, which takes hours. It takes a few
  minutes with a fast connection and disk, longer on a slow disk, and prints its progress. The compressed files
  stay in a cache folder in your home directory (usually `~/.cache/mathlib`), so another project on the same
  Mathlib version downloads nothing.
- `lake build` compiles the two default targets of `lakefile.toml`: the library `PlaneCurves` and the examples
  (`Examples`: [examples/Quickstart.lean](../examples/Quickstart.lean) and
  [examples/WorkedExamples.lean](../examples/WorkedExamples.lean)). It takes about a minute and ends with
  `Build completed successfully`. The `#check` lines at the end of Quickstart print five theorem statements on the
  way; they are information, not errors.

You can also build one part at a time:

```bash
lake build PlaneCurves                  # the library only
lake build PlaneCurves.RollingCurves    # one module
```

Each Lean process needs a few gigabytes of memory, and `lake build` runs several at once. On a machine with little
memory, building the modules one at a time keeps the peak down.

## 2. Try it out

**In an editor.** Open the `lean-plane-curves` folder in VS Code with the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) and open
`examples/Quickstart.lean`. Lean checks the file as you type and shows the goal at the cursor.

**On the command line.** `lake env lean FILE` checks one file against the built library:

```bash
lake env lean examples/Quickstart.lean
```

It prints the five `#check` results; any error would be printed with its line and column.

**A file of your own.** Put a file such as `Scratch.lean` in the repository folder, start it with
`import PlaneCurves` (or one module, such as `import PlaneCurves.Reflection`), and check it with
`lake env lean Scratch.lean`. The [README](../README.md#quick-start) has one to start from.

## 3. Use it in your own project

### As a Lake dependency

Your project has to use the same Lean and Mathlib versions as this library: Lean `v4.33.1` and Mathlib `v4.33.1`.
A minimal project has three files. `lean-toolchain`:

```text
leanprover/lean4:v4.33.1
```

`lakefile.toml`:

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "plane_curves"
git = "https://github.com/metavert-io/lean-plane-curves"
rev = "v1.0.0"

[[lean_lib]]
name = "MyProject"
```

and `MyProject.lean`:

```lean
import PlaneCurves.Reflection

/-- Reflecting twice in the same line gives the vector back. -/
example (w u : Reflection.Plane) (hw : w ≠ 0) :
    Reflection.reflectIn w (Reflection.reflectIn w u) = u :=
  Reflection.reflectIn_reflectIn hw
```

Then, in the project folder:

```bash
lake update
lake build
```

`lake update` fetches lean-plane-curves, Mathlib and Mathlib's dependencies at the versions this library pins,
writes your `lake-manifest.json`, and then runs Mathlib's hook that downloads the prebuilt Mathlib files. If it
prints that it is not running `lake exe cache get`, run `lake exe cache get` yourself before `lake build`.
`lake build` then compiles the modules of this library that you import (a minute or less) and your own files.

Mathlib comes in through this library, so you do not need to require it yourself. If you do, pin it to the same
version: `rev = "v4.33.1"`.

### By copying a file

Each file in `PlaneCurves/` needs only `import Mathlib`, and each compiles with `autoImplicit` switched off, so you
can copy one into any project on Lean and Mathlib `v4.33.1`. Keep its five-line header, which carries the licence
and the citation. With other versions of Mathlib a file may need small fixes, since Mathlib renames lemmas from time
to time.

## 4. Conventions

### The plane

- `Envelope` and `Reflection` work in `EuclideanSpace ℝ (Fin 2)`. Each has its own name for it, `Envelope.Plane`
  and `Reflection.Plane`, but both are `abbrev`s for the same type, so points pass freely between the two files.
- A point `p` has coordinates `p 0` and `p 1` (in goals Lean displays them as `p.ofLp 0` and `p.ofLp 1`).
  `mk x y` builds the point `(x, y)`; `inner_coords` and `norm_sq_coords` turn inner products and norms into
  coordinates; `plane_ext` proves an equality of points coordinate by coordinate.
- The library writes the inner product as `⟪p, q⟫`, a notation that needs `open scoped RealInnerProductSpace`.
  Without it, write `inner ℝ p q` (this is also how Lean prints it).
- `RollingCurves` works in `ℂ`: the `x`-coordinate is the real part and the `y`-coordinate the imaginary part.

### Curves, derivatives and hypotheses

- A curve is a function `ℝ → Plane`. Theorems are local: they hold at one parameter `t` and take derivatives at
  `t` as `HasDerivAt` hypotheses.
- A unit tangent-line direction `τ` comes with the hypothesis `hunit : ∀ s, ‖τ s‖ = 1`, for every `s`, not only
  near `t`.
- `Γ' = lam • τ` with a signed speed `lam`, which may change sign or vanish (at a cusp of `Γ`). Arc lengths `σ`
  and `q` are signed too: `σ' = lam`, `q' = lam`.
- `IsCharPointOf` and `reflDirOf` use Mathlib's `deriv m t`, which is `0` where `m` is not differentiable.
  Theorems about them assume differentiability.

### Rolling circles

- Circles are numbered `1, …, n`, from the outer circle `C₁`, which rolls on the `x`-axis, to the innermost
  `Cₙ`. Radii `r`, speeds `s`, centres `c` and turning angles `A` are functions of the index; their values at
  index `0` and above `n` are not used.
- At time `0` every circle rests on the `x`-axis, tangent to it at the origin, and none has turned. Time runs over
  all of `ℝ`.
- Speeds are constant: the contact point moves at arc length `s i * t` along both rims. `IsRolling` describes
  circles only (no other wheel shapes).
- Angles are counterclockwise. `rimPoint c ρ A β` is the material point at body angle `β` from the point that was
  lowest at time `0`.
- `track` follows the material point of `Cₙ` that touched the origin at time `0`.

### Values outside the intended range

Lean functions are total, so some definitions return a conventional value where the geometry has none:
`reflectIn 0 u = -u`, `deriv m t = 0` where `m` is not differentiable, and `‖x‖⁻¹ = 0` when `x = 0` (so
`reflDirOf m L t = 0` when `m t = L`). The theorems carry the hypotheses that rule these cases out (`w ≠ 0`,
`HasDerivAt …`, `hpos`, `hreg` and so on). This is the usual Mathlib convention.

### Names

`Envelope` and `Reflection` both define `Plane`, `mk`, `mk_apply_zero`, `mk_apply_one`, `plane_ext`, `eq_mk`,
`inner_coords`, `norm_sq_coords`, `hasDerivAt_mk`, `contDiffAt_mk`, `inner_deriv_of_unit`, `hasDerivAt_string`
and `charPoint_tangent_family`. If you `open` both namespaces, these names become ambiguous and Lean reports
`Ambiguous term`. Open one of them, or write the namespace (`Reflection.mk`). The two versions agree:
`Envelope.mk x y = Reflection.mk x y` holds by `rfl`.

## 5. Checking proofs and axioms

Lean's kernel checks every proof when the file is built. On top of that:

```bash
python3 scripts/check_axioms.py
python3 scripts/check_axioms.py Envelope
```

The script asks Lean (`#print axioms`) which axioms each of the 18 headline theorems depends on, and fails if any
is not one of the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. A `sorry`, a new `axiom`
or `native_decide` would show up in that list. With an argument, it checks only the theorems whose module name
contains that text. Run it after `lake build`; it takes a minute or two.

For a theorem of your own, add `#print axioms myTheorem` after it.

Continuous integration ([.github/workflows/build.yml](../.github/workflows/build.yml)) runs on every push and pull
request: it downloads the Mathlib cache, runs `lake build`, fails if any declaration uses `sorry`, and runs the
axiom check.

## 6. Troubleshooting

- **`lake exe cache get` fails with a network error.** Run it again; downloads fail now and then (the CI workflow
  retries three times).
- **Lake starts compiling thousands of Mathlib files.** The prebuilt files are missing. Stop it with Ctrl-C and run
  `lake exe cache get`.
- **The wrong Lean version.** In the repository folder, `lean --version` should report `4.33.1`. If it does not,
  check that elan is installed and on your `PATH` and that you are in the folder that contains `lean-toolchain`.
- **Out of memory.** Build one module at a time (section 1).
- **Errors after moving to another Mathlib version.** The library is tested only with Lean and Mathlib `v4.33.1`.
  On other versions, renamed Mathlib lemmas are the usual cause; reports and fixes are welcome
  ([CONTRIBUTING.md](../CONTRIBUTING.md)).
