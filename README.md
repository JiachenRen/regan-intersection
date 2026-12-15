# A Cofinal Family for Regan's Intersection

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 15 December 2026

[Read the paper (PDF)](https://zenodo.org/records/25221921/files/oracle-regan-arxiv.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25221921](https://doi.org/10.5281/zenodo.25221921) · [Download v1.0.0](https://github.com/JiachenRen/regan-intersection/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

Does the intersection of the classes $\mathrm{P}^A$ over all oracles satisfying $\mathrm{P}^A = \mathrm{NP}^A$ change if we allow only recursive oracles? **The two intersections coincide.** The proof builds a sequence of recursive collapsing oracles. For each collapsing oracle $A$, a single polynomial-time machine with access to $A$ decides every sufficiently late member of the sequence given its unary index.

> [!IMPORTANT]
> **Citation required.** If you use these results, proofs or software in a publication, presentation or software project, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25221921). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## From the paper to Lean

Start with [`Cofinal.paper`](supplement/outputs/ReganComplete.lean#L1390). It collects the statements below in a clocked model. All declarations in the table belong to the `Cofinal` namespace.

| Paper | Result | Lean entry points |
| --- | --- | --- |
| Theorem 1 | Uniform cofinality and the recursive intersection | [`uniform`](supplement/outputs/ReganComplete.lean#L525) · [`recursive_intersection`](supplement/outputs/ReganComplete.lean#L634) |
| Theorem 2 | Capture by a recursively presentable class closed under finite changes | [`diagonal`](supplement/outputs/ReganComplete.lean#L800) · [`capture`](supplement/outputs/ReganComplete.lean#L822) |
| Theorem 3 | Equality with the polynomial hierarchy exactly when it collapses to a finite level | [`columnPH`](supplement/outputs/ReganComplete.lean#L862) · [`finiteCollapse`](supplement/outputs/ReganComplete.lean#L867) |
| Theorem 4 | A least collapsing degree exists exactly when the sequence of degrees stabilizes | [`leastStable`](supplement/outputs/ReganComplete.lean#L887) · [`minimalLeast`](supplement/outputs/ReganComplete.lean#L912) |
| Theorem 5 | Collapse under a global price bound | [`globalCriterion`](supplement/outputs/ReganComplete.lean#L1051) · [`globalColumn`](supplement/outputs/ReganComplete.lean#L1063) |

[`Cofinal.Tape.Port.multitape_equivalence`](supplement/outputs/TapeClasses.lean#L127) relates the clocked model to oracle multitape machines in both directions. Theorem 3 leaves open whether the hierarchy collapses. For Theorem 5, Lean uses stable deadlines and a global cost bound. The appendix explains the comparison with per-call costs.

## Replay the proofs

Use Git, Python 3.9+ and [elan](https://github.com/leanprover/elan). Run these commands from the repository root. The [toolchain pin](supplement/lean-toolchain) selects Lean 4.12.0. The first run downloads [Mathlib at the matching revision](https://github.com/leanprover-community/mathlib4/tree/809c3fb3b5c8f5d7dace56e200b426187516535a) and its build cache.

```sh
cd supplement
git clone --depth 1 --branch v4.12.0 https://github.com/leanprover-community/mathlib4.git work/m
cd work/m
lake exe cache get
cd ../..
python -B -X utf8 outputs/oracle-publication/verify_regan.py
```

The [driver](supplement/outputs/oracle-publication/verify_regan.py) builds in a temporary directory, checks the reported axioms, and replays the local declarations with the [Lean kernel](supplement/outputs/carry-publication/formal/Replay.lean). The shared replay driver has no dependency on the carry results. The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The final line should match the [archived replay log](supplement/replay.txt).

```text
Kernel replay passed for 1616 theorems from 52 local modules.
```

For an existing Lean and Mathlib installation, see the [environment instructions](supplement/README.md).

## Verify the archived files

The [supplement](supplement/) preserves the paths and bytes of all 57 files in the original ZIP. The [release](https://github.com/JiachenRen/regan-intersection/releases/tag/v1.0.0) includes the original PDF and ZIP. GitHub’s automatically generated source archives contain the entire repository.

From the repository root, run `python -B scripts/verify.py` with Python 3.9 or later. It downloads both files from Zenodo, checks their SHA-256 digests and compares each ZIP member with the checkout without writing any files. For offline verification, put `oracle-regan-arxiv.pdf` and `regan-supplement.zip` together and pass `--from-dir PATH`.

## Credit and licensing

Jiachen Ren (2026). *A Cofinal Family for Regan's Intersection*. Zenodo, preprint and supplementary materials. [https://doi.org/10.5281/zenodo.25221921](https://doi.org/10.5281/zenodo.25221921) · [Citation metadata](CITATION.cff)

Jiachen Ren supplied the main mathematical ideas. AI assisted with proofs, writing, Lean formalization and verification scripts.

| Material | Terms |
| --- | --- |
| Author’s text, figures and data | [CC BY 4.0](LICENSE-CC-BY). Credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25221921) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes when sharing. |
| Author’s Lean sources and other code | [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing. |

The scholarly citation policy leaves both licenses unchanged. Third-party material retains its original terms.
