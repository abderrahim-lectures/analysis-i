# Analysis I — undergraduate rewrite: plan

## Objective
Rewrite Terence Tao's *Analysis I* (4th ed., Springer, 2023) for undergraduates
in the rigor and style of Rotman's *An Introduction to Homological Algebra*.
LaTeX text, with Lean 4 code for each proof and example.

## Source
Affiliation: Mohammed V University in Rabat, Morocco
Source PDF: paper/reference-papers/Analysis I (Tao 2023).pdf

The real book (4th ed., Texts and Readings in Mathematics 37) is the reference.
Its table of contents has eleven chapters and two appendices. Statements and
proofs are checked against the PDF pages.

## Chapter map (Tao, 4th ed.)
| Ch | Tao title | status |
|----|-----------|--------|
| 1 | Introduction | written |
| 2 | Starting at the Beginning: The Natural Numbers | written |
| 3 | Set Theory | written |
| 4 | Integers and Rationals | written |
| 5 | The Real Numbers | written |
| 6 | Limits of Sequences | written |
| 7 | Series | written |
| 8 | Infinite Sets | written |
| 9 | Continuous Functions on R | written |
| 10 | Differentiation of Functions | written |
| 11 | The Riemann Integral | written |
| A | The Basics of Mathematical Logic | written |
| B | The Decimal System | written |

## Style guide (Rotman model)
- B2 US English: short sentences, one idea each (at most 30 words), common words.
- Use modern mathematical terms; no archaic or old-fashioned words.
- Rotman rigor: motivate each definition with a concrete example first.
- State the hypotheses of every result in full; no "clearly".
- Give worked examples of each new notion.
- Put exercises after the section, with selected answers.

## Lean binding
- Every definition, theorem, proposition and example carries `\lean{Name}`.
- The declaration with that name lives in `lean/AnalysisIBook/...`.
- The package `lean/` path-requires the shared `Research` library (one global
  Mathlib v4.36 and TauCeti). `.lake` is a symlink to the shared cache.
- Check with `bash tools/scripts/book/check-book.sh book/analysis-i`
  and `lake build` in `lean/`.

Lean files: significant names
