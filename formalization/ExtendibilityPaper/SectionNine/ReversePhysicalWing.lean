import ExtendibilityPaper.Quantum.BoundaryGluing

/-! Move the untouched common bridge coordinates past a cap channel.
The resulting map acts only on the chosen wing and preserves all
correlations with the other wing. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open MarkovTensor FiniteSystem ImmersedConstraints Matrix

variable {C A B U X Y T : Type*}
variable [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

/-- Reorder common material, active signed seam and untouched remainder. -/
def commonToSeam (C A U : Type*) : (C × A × U) ≃ (A × C × U) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual cap map on just the exclusive wing. -/
def wingChannel (split : X≃A×U) (output : B×U≃Y) (cap : QChannel A B) : QChannel X Y :=
  (QChannel.reindex output).comp ((amplifyLeft cap).comp (QChannel.reindex split))

/-- Coordinates of a cap input and output before grouping the common sites. -/
def seamCoordinates (split : X≃A×U) (untouched : T≃C×U) : (C×X) ≃ A×T :=
  ((Equiv.prodCongr (Equiv.refl C) split).trans (commonToSeam C A U)).trans
    (Equiv.prodCongr (Equiv.refl A) untouched.symm)

theorem wingChannel_preserves_common (split : X≃A×U) (output : B×U≃Y)
    (untouched : T≃C×U) (cap : QChannel A B) (ρ : QState (C×X)) :
    relabel (seamCoordinates output.symm untouched)
      (((wingChannel split output cap).ancilla C).mapState ρ) =
    (amplifyLeft cap).mapState (relabel (seamCoordinates split untouched) ρ) := by
  apply QState.ext
  ext ⟨b,t⟩ ⟨b',t'⟩
  let z := output.symm (output (b,(untouched t).2))
  let z' := output.symm (output (b',(untouched t').2))
  change cap.toLinearMap (fun i k => ρ.val ((untouched t).1,split.symm (i,z.2))
    ((untouched t').1,split.symm (k,z'.2))) z.1 z'.1 =
    cap.toLinearMap (fun i k => ρ.val ((untouched t).1,split.symm (i,(untouched t).2))
      ((untouched t').1,split.symm (k,(untouched t').2))) b b'
  simp [z,z']
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.wingChannel_preserves_common do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
