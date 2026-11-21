import ExtendibilityPaper.SectionNine.ReversePhysicalPair
import ExtendibilityPaper.SectionNine.ReversePhysicalCutAssembly

/-! Site coverage of a protected arm from the original occupied material
and the B,C,D,E labels of the configuration. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry Set
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem (Ambient d))
variable {body A K region D : Set (Ambient d)} (S : ReadoutHole body region)
    (p : FiniteLocalAxioms.Configuration H.Site) (hD : Bornology.IsBounded D)

/-- The required sites include every purification-window spin outside BCDE.
Only their original material labels are needed at the two interfaces. -/
theorem arm_sites (hbody : body=K∪A) (ann : A⊆region)
    (sites : ∀i,i∈p.support ↔ H.position i∈K) (sup : p.support⊆H.regionSites D hD)
    {wing : Finset H.Site} (part : wing⊆p.support) (inWing : ∀i∈wing,H.position i∈region) :
    ∀i∈(H.regionSites D hD \ p.support)∪wing,H.position i∈D \ interior S.disk.image := by
  intro i hi
  have outside (x) (hx : x∈region) : x∉interior S.disk.image := by
    rw [S.region_eq] at hx
    exact hx.2
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨hd,hk⟩ := Finset.mem_sdiff.mp h
    refine ⟨(H.mem_regionSites D hD i).mp hd,fun ho => ?_⟩
    have material : H.position i∈body := interior_subset (S.contained (interior_subset ho))
    rw [hbody] at material
    exact outside _ (ann (material.resolve_left (fun h => hk ((sites i).mpr h)))) ho
  · exact ⟨(H.mem_regionSites D hD i).mp (sup (part h)),outside _ (inWing i h)⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.arm_sites do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
