# Lean formalization of selected extendibility results

This repository accompanies the paper *Topological phases and extendible states* by Isaac H. Kim, Alexei Kitaev and Daniel Ranard.

**This Lean formalization and the [guide connecting it to the paper](lean-paper-guide.pdf) were written by GPT (OpenAI) and have not been fully vetted by the paper's authors.** The last modules of the proof of Theorem 9.16 (among them `SectionNine/MergingNativeLink*.lean`, `SectionNine/MergingNativeSlabUnion*.lean` and `SectionNine/MergingStandardTheorem.lean`) and pages 4 to 7 of the guide were written by Claude (Anthropic), with the same caveat. Third-party libraries retain their original authorship and licenses.

The purpose is to verify selected main results, such as the isomorphism theorem. It is not to prove every intermediate claim made within the paper's arguments. The proofs mainly follow the text, but sometimes reorganize, simplify, or deviate from it. Lean checks the formal implications; the correspondence between the formal statements and the intended mathematics still requires human review.

Start with the eight-page [result guide](lean-paper-guide.pdf). It maps the main results, including nonemptiness of the information convex sets of a bridge (Theorem 9.11), reverse extendibility for scaled standard configurations (Theorem 9.13) and merging for the standard merging configurations (Theorem 9.16), to manuscript labels and exact Lean declarations, and explains the qualifications for regular homotopies, finite domains, general balls and annuli, smooth replacement, and global circuit invariance. For the subsequent proofs of uniqueness on general immersed balls, global circuit invariance with overlapping commuting gates, and the results in Sections 8–11, see the [updated theorem-by-theorem coverage notes](docs/later-sections.md).

![Module dependency graph of the formalization, with the main results of the paper and the classical theorems it uses marked](dependency-graph.png)

The graph shows the modules of the project and of the bundled QICLean library, colored by subject, with the main results of the paper marked. A [PDF version](dependency-graph.pdf) is included.

## Contents

| Path | Contents |
| --- | --- |
| `formalization/` | Main paper development, umbrella module, axiom audits, and diagnostic scripts |
| `cmi/` | Original finite-dimensional conditional-mutual-information exercise from proved strong subadditivity |
| `vendor/QICLean/` | Pinned QICLean source snapshot, including its Apache-2.0 license; generated caches are excluded |
| `lean-paper-guide.pdf` | Main results, their connection to the paper, and limits of the correspondence |
| `dependency-graph.pdf`, `dependency-graph.png` | Module dependency graph with the main results marked |
| `docs/build_results_guide.py` | Editable source for the PDF; requires ReportLab |
| `validation/` | Publication build records and theorem-specific axiom reports |
| `source-manifest.json` | SHA-256 hashes and original relative locations of all included Lean source files |
| `check.py` | Reproducible source-integrity, build, diagnostic, and axiom-report checks |

Main entry points, in `formalization/ExtendibilityPaper/`:

- [`MainBrouwerTransport.lean`](formalization/ExtendibilityPaper/MainBrouwerTransport.lean): tame isomorphism, fixed-boundary and buffered variants, global states, protected subsets, and round-ball uniqueness.
- [`MainBrouwerLargeSmoothRecovery.lean`](formalization/ExtendibilityPaper/MainBrouwerLargeSmoothRecovery.lean): uniform smooth-region recovery and finite recovery domains.
- [`MainBrouwerLargerMicroRecovery.lean`](formalization/ExtendibilityPaper/MainBrouwerLargerMicroRecovery.lean): larger microscopic scales and the final-thickness criterion.
- [`MainBrouwerDefinitions.lean`](formalization/ExtendibilityPaper/MainBrouwerDefinitions.lean): concrete configurations using the constructed integer Brouwer degree.
- [`SectionNine/BridgeManuscriptSectorNonempty.lean`](formalization/ExtendibilityPaper/SectionNine/BridgeManuscriptSectorNonempty.lean): nonemptiness of the information convex sets of a standard tame bridge (Theorem 9.11).
- [`SectionNine/ReverseLineAllDimensions.lean`](formalization/ExtendibilityPaper/SectionNine/ReverseLineAllDimensions.lean): reverse extendibility for scaled standard configurations (Theorem 9.13), in every dimension and with no geometric hypothesis.
- [`SectionNine/MergingStandardTheorem.lean`](formalization/ExtendibilityPaper/SectionNine/MergingStandardTheorem.lean): merging for the standard merging configurations (Theorem 9.16), with no hypothesis beyond the statement.
- [MainLaterSections.lean](formalization/ExtendibilityPaper/MainLaterSections.lean) imports the additions for Sections 7–11 and audits their axiom dependencies. The [coverage notes](docs/later-sections.md) distinguish theorems derived from the manuscript’s hypotheses from implications that still need a geometric construction. They identify the proofs of Lemma 9.4 and Theorem 9.11 for the revised bridge definition and track the physical geometry used in Proposition 9.12 and Theorem 9.16.


## Build

Install [Elan](https://github.com/leanprover/elan). It selects each project's checked-in toolchain. Python 3 is needed only for the convenience checker; proof checking uses Lean and Lake. Initial dependency retrieval requires network access, and compiled dependencies occupy substantial disk space.

From the repository root:

```sh
cd formalization
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The main development and QICLean use `leanprover/lean4:v4.35.0-rc3`. The independent CMI exercise uses `leanprover/lean4:v4.28.0`:

```sh
cd cmi  # from the repository root
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

For all publication checks, including every main library module and the diagnostic scripts, run from the repository root:

```sh
python3 check.py
```

Use `python3 check.py --cache` to fetch the Mathlib caches for both projects first, or `--source-only` to check only source hashes. Check output is written to the ignored `.lake/verification/` directory. The checker does not require the original author's filesystem or a workspace-local Lean installation.

The PDF can be regenerated from the repository root with:

```sh
python3 docs/build_results_guide.py lean-paper-guide.pdf
```

## Verification and scope

On 16 November 2026, the relocated publication package passed the main build targeting all 1,319 library roots/modules, all 20 standalone diagnostics, the main axiom report, the CMI build and axiom report, and the QICLean default build. Existing compiled caches for the pinned dependencies were reused; this was not a cold compilation of every upstream dependency. On 19 November, a frozen 3,388-file snapshot containing the literal statement of Lemma 9.4 passed the full package check, including the transitive axiom audit of 28,246 later-section declarations. Later on 19 November, the 3,510-file snapshot containing the complete proof of Theorem 9.16 passed the same check: 11,963 build jobs for the main development and the axiom audit of 31,232 later-section declarations. On 20 November the check passed again after corrections to the comments of thirteen modules. It passed once more that day after the development was moved to this repository. [Verification record](validation/verification.txt)

The main axiom report prints 763 declaration dependency lists; the CMI report prints four. The audited dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or custom theorem axiom is used by those audited results. Internal guard modules additionally reject unexpected axioms during the build. These are theorem-specific statements; they do not certify every unrelated upstream declaration.

The isomorphism theorem covers paths and endpoint-fixed homotopies within the same tame parameter space. Its identity and composition laws hold on the constrained state sets, with actual CPTP representatives. A regular homotopy that is tame only at its endpoints also gives a channel isomorphism between the endpoint sets, and homotopic ones act equally; the composition law is not stated for such homotopies. The quotient by diffeomorphisms of the source in the categorical remark is not formalized.

## Provenance

- The Section 8–11 additions follow the revised manuscript. They also generalize the earlier circuit-invariance and moving-readout modules so their proofs apply to mixed reverse-extendible states and to selected interior readouts.
- Original snapshot compared: `arxiv/main.tex` at commit `528168cc4fa4b2f4382096c3551b1a7a8a94d738` of the manuscript repository. The mathematical statements are unchanged from the earlier audited `b3126bf` version.
- QICLean: [`a0f5ebc0f241a2b9f403fb90f612999456665108`](https://github.com/LionSR/QICLean/tree/a0f5ebc0f241a2b9f403fb90f612999456665108), Apache-2.0. The source snapshot is unmodified; see [`vendor/QICLean/LICENSE`](vendor/QICLean/LICENSE).
- CMI dependency: [Lean-QuantumInfo](https://github.com/Timeroot/Lean-QuantumInfo/tree/56e83a9288a3c616285038748e273b3c0e1a36bf), revision `56e83a9288a3c616285038748e273b3c0e1a36bf`, MIT; fetched by Lake.
- All transitive revisions are pinned in the included `lake-manifest.json` files.
- The source manifest preserves hashes of every included Lean file. In the original snapshot, a readability pass improved comments and formatting in 17 public-interface files; executable source was verified unchanged after removing comments and whitespace. Trailing whitespace and surplus final blank lines were also normalized in authored sources. Publication preparation also removed two nonexistent exploratory `#check` name queries from `formalization/build/ScheduleCheck.lean`. No theorem statement or proof was changed.

## License

The Lean development in `formalization/` and `cmi/`, the checker and the guide are licensed under the [Apache License 2.0](LICENSE). The QICLean snapshot in `vendor/QICLean/` keeps its own license file.
