import ExtendibilityPaper.Quantum.PatchCircuit
import Lean.Util.CollectAxioms

/-!
# Extension reference lemma

Manuscript: `main.tex`, Lemma
`lem:extension_reference`: for a circuit of extendibility gates
`(BCDE, BE, BC)` transforming `Y` to `Y'`, the composed recovery channel
satisfies `R_{Y → Y'}[σ|_Y] = σ|_{Y'}`.

Correspondence with the project formalism.  A `PatchCircuit.Circuit D Y Y'`
is a chronological list of `Step`s; each step carries a recovery channel
`BE → BC` certified by `RecoveryFor (D.reference patch)` (the purification
recovery test, i.e. extendibility of the reference patch).  The inductive
proof of the manuscript is `Circuit.realizes` / `Circuit.realizes_ancilla`
(induction over the gate list, using `RecoveryFor.on_extension`, the
recovery-with-extension form of `prop:extendible-match`).  Here the
reference state `σ` is any global state consistent with the reference patches
(`D.IsConsistent σ`), and the statements below are the manuscript lemma,
including the version with an arbitrary correlated spectator.
-/

noncomputable section

namespace ExtendibilityPaper.PatchCircuit

open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Y' : Finset Ω} {ι : Type*}
variable {D : LocalConstraints H W ι}

/-- Manuscript `lem:extension_reference`: the composed circuit channel maps the
reference marginal `σ|_Y` to the reference marginal `σ|_{Y'}`. -/
theorem extension_reference (c : Circuit D Y Y')
    (σ : QState (Basis H W)) (hσ : D.IsConsistent σ) :
    c.channel.mapState (restrictState c.source_subset σ) =
      restrictState c.target_subset σ :=
  c.realizes σ hσ

/-- Spectator version: for every state `ρ_{A W}` whose `W`-marginal is the
reference state (any correlated extension), the circuit, with the identity on
`A`, maps the `AY` marginal to the `AY'` marginal of `ρ`. -/
theorem extension_reference_ancilla (c : Circuit D Y Y')
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × Basis H W))
    (hρ : D.IsConsistent ((QChannel.traceLeft A (Basis H W)).mapState ρ)) :
    (c.channel.ancilla A).mapState (((restriction c.source_subset).ancilla A).mapState ρ) =
      ((restriction c.target_subset).ancilla A).mapState ρ :=
  c.realizes_ancilla A ρ hρ

/-- Special case: the spectator extends the actual reference state `σ`. -/
theorem extension_reference_extension (c : Circuit D Y Y')
    (A : Type*) [Fintype A] [DecidableEq A]
    (σ : QState (Basis H W)) (hσ : D.IsConsistent σ)
    (ρ : QState (A × Basis H W))
    (hmargin : (QChannel.traceLeft A (Basis H W)).mapState ρ = σ) :
    (c.channel.ancilla A).mapState (((restriction c.source_subset).ancilla A).mapState ρ) =
      ((restriction c.target_subset).ancilla A).mapState ρ :=
  extension_reference_ancilla c A ρ (hmargin ▸ hσ)

end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.extension_reference,
      ``ExtendibilityPaper.PatchCircuit.extension_reference_ancilla,
      ``ExtendibilityPaper.PatchCircuit.extension_reference_extension] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
