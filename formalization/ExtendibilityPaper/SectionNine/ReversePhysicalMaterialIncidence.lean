import ExtendibilityPaper.SectionNine.ReversePhysicalArmIntersection

/-! The shared material and two exclusive active cuts of a bridge assembled
from B,C,D and the two copies of its end annulus. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Set
variable {M : Type*}
/-- The material incidence conditions refer only to the original bridge.
The attached annuli can meet C along their closed attaching faces. -/
theorem material_arm_incidence (B C D : Set M) (A face S : Bool→Set M)
    (left : S false=A false∪(B∪C)) (right : S true=A true∪(C∪D))
    (apart : Disjoint (A false) (A true)) (separate : B∩D⊆C)
    (glueL : A false∩(B∪C∪D)⊆face false∩B) (glueR : A true∩(B∪C∪D)⊆face true∩D) :
    S false∩S true=C ∧ (∀i,A i⊆S i) ∧
      (∀i,∀x∈A i,x∈S (!i) → x∈face i) ∧ B∪C⊆S false ∧ C∪D⊆S true := by
  have ne (x : M) : x∈A false → x∈A true → False := fun h k => Set.disjoint_left.mp apart h k
  constructor
  · rw [left,right]
    ext x
    have l : x∈A false → (x∈B ∨ x∈C ∨ x∈D) → x∈B := fun ha ht =>
      (glueL ⟨ha,by rcases ht with b|c|d <;> simp_all⟩).2
    have r : x∈A true → (x∈B ∨ x∈C ∨ x∈D) → x∈D := fun ha ht =>
      (glueR ⟨ha,by rcases ht with b|c|d <;> simp_all⟩).2
    have bd : x∈B → x∈D → x∈C := fun b d => separate ⟨b,d⟩
    have dis := ne x
    simp only [mem_inter_iff,mem_union] at *
    tauto
  refine ⟨?_,?_,left ▸ subset_union_right,right ▸ subset_union_right⟩
  · intro i
    cases i <;> simp [left,right]
  · intro i x hx h
    cases i
    · change x∈S true at h
      rw [right] at h
      exact (glueL ⟨hx,by rcases h.resolve_left (ne x hx) with c|d <;> simp_all⟩).1
    · change x∈S false at h
      rw [left] at h
      exact (glueR ⟨hx,Or.inl (h.resolve_left (fun h => ne x h hx))⟩).1
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.material_arm_incidence do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
