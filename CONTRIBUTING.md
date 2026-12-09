# Contributing

Issues and pull requests are welcome: bug reports, clearer statements or docstrings, new results about envelopes,
caustics, reflection or rolling curves, ports to newer versions of Lean and Mathlib, and pointers to earlier work
we missed (see "Prior art and credit" in the [README](README.md)). For a larger change, please open an issue first
so that we can agree on the approach.

## Build and test

You need elan, git and Python 3 ([docs/usage.md](docs/usage.md#1-install-and-build)). From the repository folder:

```bash
lake exe cache get
lake build 2>&1 | tee build.log
grep -E "declaration uses .sorry." build.log || echo "ok: no sorry"
python3 scripts/check_axioms.py
```

`lake exe cache get` downloads Mathlib's prebuilt files (once). `lake build` builds the library and the examples;
it must finish with `Build completed successfully` and no warnings in our files. The `grep` line must print
`ok: no sorry`. `check_axioms.py` must report that every target uses only `propext`, `Classical.choice` and
`Quot.sound`. Continuous integration ([.github/workflows/build.yml](.github/workflows/build.yml)) runs the same
checks on every push and pull request.

## What a change should keep

- **No `sorry`, no new `axiom`, no `native_decide`.** If you add a headline theorem, add it to `TARGETS` in
  [scripts/check_axioms.py](scripts/check_axioms.py).
- **One import.** Each file in `PlaneCurves/` imports only `Mathlib`, so that it can be copied on its own, and
  keeps its five-line header with the licence and the citation. If two files need the same helper, each keeps its
  own copy, in its own namespace.
- **Versions.** Lean `v4.33.1` and Mathlib `v4.33.1` (`lean-toolchain`, `lake-manifest.json`). A move to newer
  versions is welcome as a pull request of its own.
- **Docstrings.** Every definition and theorem has a docstring that says in words what it states. Update
  [docs/reference.md](docs/reference.md) when you add or change a public declaration, and add a line to
  [CHANGELOG.md](CHANGELOG.md).
- **Style.** Mathlib's naming conventions and layout as far as practical; please keep new lines to at most 100
  characters. Declare every variable: the library files also compile with auto-bound implicits switched off,
  which you can check for one file with `lake env lean -DautoImplicit=false PlaneCurves/Envelope.lean`.
- **Compatibility.** Renaming a public declaration or changing its statement breaks other people's proofs: say so
  in the pull request, so that it can go into a new major version.

## Licence of contributions

Everything in this repository, code and documentation alike, is under the MIT License ([LICENSE](LICENSE)). By
contributing, you agree that your contributions are licensed under it too.

`scripts/check-public.sh` is a check the maintainers run before publishing; contributors do not need it.
