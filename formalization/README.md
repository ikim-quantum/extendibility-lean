# Main extendibility development

This formalization was written by GPT (OpenAI) and has not been fully vetted by the paper's authors. It verifies selected main results; its proofs mainly follow the manuscript but sometimes deviate. It does not claim to check every intermediate assertion in the paper.

See the [package README](../README.md), [paper correspondence guide](../lean-paper-guide.pdf), and [verification record](../validation/verification.txt).

From this directory, with Elan installed:

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

For all library modules and the auxiliary diagnostics, run `python3 ../check.py`. The `build/*.lean` files are source diagnostics, not generated binary artifacts. The `ExtendibilityPaper.lean` umbrella includes the main theorem-specific axiom guards. The standalone `AxiomAudit.lean` prints the audited dependency lists.
