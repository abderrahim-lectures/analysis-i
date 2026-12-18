# Analysis I — An Undergraduate Rewrite

![Front cover](https://github.com/abderrahim-lectures/analysis-i/raw/main/paper/cover/cover.png)

**An undergraduate rewrite of Terence Tao's *Analysis I* (Texts and Readings in Mathematics 37, Springer, 2023), in the style and rigor of Rotman's *An Introduction to Homological Algebra*, with a Lean 4 companion.**

Author: Abderrahim Adrabi, Faculty of Sciences and Faculty of Educational Sciences, Mohammed V University in Rabat, Morocco.  
Current version: **v0.2**.  
PDF: [`AnalysisI-An-Undergraduate-Rewrite.pdf`](https://github.com/abderrahim-lectures/analysis-i/blob/main/pdf/AnalysisI-An-Undergraduate-Rewrite.pdf)

Supported by [Open Math OS](https://www.openmathmodel.org/).

## The idea of the book

This rewrite keeps the plan, statements, examples and order of the original book and adds the step-by-step explanation of Rotman's textbook: every definition is explained, every proof is written out, and every chapter has exercises with selected answers. The text is in clear B2 US academic English.

Every Lean block is captioned as a Lean definition, example or proof, starts with a comment naming its kind, carries its imports and opens so it compiles on its own, and has line numbers and comments. The Lean companion is split into significantly named topic files per chapter. Results not yet formalized are listed as formalization debt in the research workspace.

## Repository layout

| Path | Content |
|---|---|
| [`paper`](https://github.com/abderrahim-lectures/analysis-i/tree/main/paper) | LaTeX source: [`book.tex`](https://github.com/abderrahim-lectures/analysis-i/blob/main/paper/book.tex), [`chapters`](https://github.com/abderrahim-lectures/analysis-i/tree/main/paper/chapters), [`style/bookstyle.sty`](https://github.com/abderrahim-lectures/analysis-i/blob/main/paper/style/bookstyle.sty), [`cover`](https://github.com/abderrahim-lectures/analysis-i/tree/main/paper/cover), [`build.sh`](https://github.com/abderrahim-lectures/analysis-i/blob/main/paper/build.sh) |
| [`pdf`](https://github.com/abderrahim-lectures/analysis-i/tree/main/pdf) | the [PDF of the current version](https://github.com/abderrahim-lectures/analysis-i/blob/main/pdf/AnalysisI-An-Undergraduate-Rewrite.pdf) |
| [`lean`](https://github.com/abderrahim-lectures/analysis-i/tree/main/lean) | Lean 4 companion package |
| [`CORRECTIONS.md`](https://github.com/abderrahim-lectures/analysis-i/blob/main/CORRECTIONS.md) | corrections to the original text |
| [`CONTRIBUTING.md`](https://github.com/abderrahim-lectures/analysis-i/blob/main/CONTRIBUTING.md) | how to report errors and contribute |
| [`LICENSE`](https://github.com/abderrahim-lectures/analysis-i/blob/main/LICENSE), [`LICENSE-CODE`](https://github.com/abderrahim-lectures/analysis-i/blob/main/LICENSE-CODE) | CC BY-SA 4.0 text, Apache-2.0 code |

## Building

**PDF.** In [`paper`](https://github.com/abderrahim-lectures/analysis-i/tree/main/paper): `git clone https://github.com/abderrahim-lectures/analysis-i.git && cd analysis-i/paper && bash build.sh` (LuaLaTeX, Chrome/Chromium with WebGL, `pdfunite`).

**Lean.** In [`lean`](https://github.com/abderrahim-lectures/analysis-i/tree/main/lean): `lake build` (Lean 4 v4.36.0 with Mathlib v4.36.0; `lake-manifest.json` pins the revisions).

## License

The book text, figures and covers are licensed under CC BY-SA 4.0; see [`LICENSE`](https://github.com/abderrahim-lectures/analysis-i/blob/main/LICENSE). The Lean companion code and scripts are licensed under Apache-2.0; see [`LICENSE-CODE`](https://github.com/abderrahim-lectures/analysis-i/blob/main/LICENSE-CODE). This is an independent rewrite, not affiliated with or endorsed by the publisher; the original book remains under its copyright.

## Change log

- **v0.2** (2026-12-17): all chapters in Rotman style, Lean companion split into significant files, complete notation chapter and Lean symbols tables, front and back covers
