import ExtendibilityPaper.SectionEight.GluedExtensionProblem

/-! Interchange the ordered parent patches while keeping the same quotient,
common source, witness region and visible register. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set ImmersedConstraints
namespace BoundaryQuantum
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)

def Placement.swap : Placement sR sL s VR WR VL WL V W r where
  eL := g.eR
  eR := g.eL
  embL := g.embR
  embR := g.embL
  cutL := g.cutR
  cutR := g.cutL
  deepL := g.deepR
  deepR := g.deepL
  intoL := g.intoR
  intoR := g.intoL
  B := g.C
  C := g.B
  split := ⟨by rw [inter_comm,g.split.sites_eq,Finset.union_comm], g.split.disjoint.symm⟩
  visible := (union_comm _ _).trans g.visible
  witness := (union_comm _ _).trans g.witness
  balls U R q := (g.balls U R
    ⟨q.center,q.branch, q.patch_subset.trans_eq (union_comm _ _),q.data_admitted⟩).symm
  B_visible := g.C_visible
  C_visible := g.B_visible

end BoundaryQuantum
end ExtendibilityPaper.SectionEight
