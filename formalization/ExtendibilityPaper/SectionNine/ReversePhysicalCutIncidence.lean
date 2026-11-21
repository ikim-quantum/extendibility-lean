import ExtendibilityPaper.SectionNine.ReversePhysicalCutFactors

/-! The active old occurrence sites lie on the signed Section 8 overlap.
The geometric incidence of the two material arms identifies the shared
physical register and the two exclusive seam supports. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set SectionEight SectionEight.BoundaryQuantum
variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r) (e : SourceEmbedding bs os)
  {K : Set B} (hK : K⊆VB)
local notation "M" => (cutActive g K)

include hK in
/-- The split in Section 8 specifies the seam at the occurrence-set
level, which suffices even when the material regions have site-free edges. -/
theorem active_sites_in_signed :
    os.regionSites (e.map '' M) ⊆ os.regionSites (e.map '' bridgeOverlap g) := by
  intro i hi
  obtain ⟨z,hz⟩ := (e.occurrenceEquiv M).surjective ⟨i,hi⟩
  have h := (bs.mem_regionSites M z.val).mp z.property
  have hc : g.eR.occurrenceMap z.val∈xs.regionSites g.C := (xs.mem_regionSites _ _).mpr h.2
  have hband := g.split.sites_eq.symm ▸ Finset.mem_union_right (xs.regionSites g.B) hc
  have hpt := (xs.mem_regionSites _ _).mp hband
  have hei := congrArg (fun j : os.regionSites (e.map '' M) => j.val) hz
  change e.occurrenceMap z.val = i at hei
  rw [←hei]
  apply (os.mem_regionSites _ _).mpr
  exact ⟨z.val.val.2,⟨g.deepR (hK h.1),hpt.1⟩,rfl⟩

include hK in
/-- The active register is exclusive as soon as the opposite retained
sheet misses this original annulus. -/
theorem active_sites_exclusive {ann other : Set O}
    (hband : e.map '' bridgeOverlap g⊆ann) (hsep : Disjoint ann other) :
    os.regionSites (e.map '' M) ⊆ os.regionSites (e.map '' K) \ os.regionSites other := by
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨os.regionSites_mono (image_mono (inter_subset_left (t:=g.eR.map ⁻¹' g.C))) hi,?_⟩
  intro ho
  have h := os.regionSites_mono hband (active_sites_in_signed g e hK hi)
  exact Set.disjoint_left.mp hsep ((os.mem_regionSites _ i).mp h) ((os.mem_regionSites _ i).mp ho)

/-- Both marked retained regions contain the same material C. -/
theorem shared_regionSites (s : Source H O) {L R C : Set O} (h : Disjoint L R) :
    s.regionSites (L∪C) ∩ s.regionSites (C∪R) = s.regionSites C := by
  ext i
  have hd : i.val.2∈L → i.val.2∉R := fun hl => Set.disjoint_left.mp h hl
  simp only [Finset.mem_inter,Source.mem_regionSites,Set.mem_union]; tauto

/-- Use the central material embedding to name the old overlap in
ordinary physical site coordinates. -/
def sharedPhysicalCoordinates (s : Source H O) {L R C : Set O} (h : Disjoint L R)
    (hc : InjOn s.map C) (hb : Bornology.IsBounded (s.map '' C)) :
    Basis s.localBasis (s.regionSites (L∪C) ∩ s.regionSites (C∪R)) ≃ H.RegionBasis (s.map '' C) hb :=
  (basisCast (shared_regionSites s h)).trans (FiniteEmbeddedWitness.basisEquiv s hc hb)
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.active_sites_exclusive,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.sharedPhysicalCoordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
