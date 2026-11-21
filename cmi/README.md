# Conditional mutual information from strong subadditivity

This exercise proves `Extendibility.conditionalMutualInformation_nonneg` for every finite-dimensional tripartite density matrix, from the proved SSA theorem in the pinned Lean-QuantumInfo dependency. It also identifies the four-entropy expression with the library's conditional mutual information.

The local proof was written by GPT (OpenAI) and has not been fully vetted by the paper's authors. Imported libraries retain their original authorship and licenses.

This independent project uses Lean 4.28.0. With Elan installed:

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`Extendibility/AxiomAudit.lean` rejects transitive axioms other than `propext`, `Classical.choice`, and `Quot.sound`. SSA is a proved imported theorem, not a hypothesis or an additional axiom. No full-rank or commutativity assumption is imposed. See the [main package README](../README.md) for the paper development and verification record.
