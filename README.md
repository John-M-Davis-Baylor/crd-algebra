# When is $C^2_{\mathrm{rd}}$ closed under multiplication?

**John M. Davis**  
Department of Mathematics, Baylor University, Waco, TX 76798 USA  
Email: [John_M_Davis@baylor.edu](mailto:John_M_Davis@baylor.edu)

This AFTS Tier 3 submission builds on Definition 1.27 and Theorems 1.16 and 1.20 of Bohner and Peterson. See the [two-page note](paper/note.pdf), [LaTeX source](paper/note.tex) and [prior-work assessment](LITERATURE.md).

For real functions in the TimeScales class `IsCrdDelta2`, the product belongs to that class exactly when the product of the two first derivatives and the original graininess has first-order regularity on the first truncation. The class is an algebra exactly when the coordinate square belongs to it.

## Theorems

All declarations use the namespace `CrdAlgebra`.

- [Note/Main.lean](Note/Main.lean) proves restriction to the first truncation, the pair test, the three multiplier tests and the square, graininess and forward-jump tests for closure. It includes the affine-jump case.
- [Note/Gaps.lean](Note/Gaps.lean) proves the necessary condition at every left-dense, right-scattered point. If every right-scattered point is left-dense it gives an exact product and multiplier criterion. It verifies the example on the union of [0,1] and {2}, including the left limit and the value of the derivative.
- [scripts/audit_axioms.lean](scripts/audit_axioms.lean) checks all 23 theorem declarations.

## Reproduce

The Lake manifest pins [TimeScales 2cf00f4](https://github.com/timescales-lean/TimeScales/tree/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2) and Lean 4.36.0. With dependencies available, run

```sh
lake build
lake env lean scripts/audit_axioms.lean
python3 .lake/packages/TimeScales/scripts/audit_repo.py --paths Note.lean Note scripts
```

On a fresh machine, `lake exe cache get` can populate the mathlib cache first. The axiom audit covers all 23 declarations and reports only `propext`, `Classical.choice`, and `Quot.sound`.

To regenerate the PDF, run the following commands with a LaTeX installation that includes amsart, Latin Modern and microtype.

```sh
cd paper
pdflatex -halt-on-error note.tex
pdflatex -halt-on-error note.tex
```

## Licenses

Copyright © 2026 John M. Davis. The Lean source is licensed under [Apache-2.0](LICENSE). The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
