import ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Geometry.TamePointReparametrization
import ExtendibilityPaper.Geometry.TameParameterCollar

/-!
# Working collars under smooth changes of source parameters

The original source coordinate is reparameterized while the signed collar
height is unchanged. The boundary compatibility gives an actual homeomorphism
of completions and exact images of visible and selected witness regions.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b) (a : ℝ)

/-- The collar attachment commutes with a smooth source reparameterization. -/
def completionHomeomorph : Completion b' a ≃ₜ Completion b a :=
  (e.source.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).subtype (fun z => by
    change (z.2=0 ∨ z.1∈range b'.inclusion ∧ z.2∈Icc (-a) 0) ↔
      (z.2=0 ∨ e.source z.1∈range b.inclusion ∧ z.2∈Icc (-a) 0)
    constructor
    · rintro (h | ⟨⟨n,hn⟩,ht⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨e.boundary n,(e.commute n).symm.trans (congrArg e.source hn)⟩,ht⟩
    · rintro (h | ⟨⟨n,hn⟩,ht⟩)
      · exact Or.inl h
      · refine Or.inr ⟨⟨e.boundary.symm n,e.source.injective ?_⟩,ht⟩
        change e.source (b'.inclusion (e.boundary.symm n)) = e.source z.1
        rw [e.commute,e.boundary.apply_symm_apply]
        exact hn)

@[simp] theorem completionHomeomorph_apply_val (z : Completion b' a) :
    (completionHomeomorph e a z).val = (e.source z.val.1,z.val.2) := rfl

@[simp] theorem completionHomeomorph_symm_apply_val (z : Completion b a) :
    ((completionHomeomorph e a).symm z).val = (e.source.symm z.val.1,z.val.2) := rfl

/-- Inverting the completion map is the completion of the inverse parameters. -/
theorem completionHomeomorph_symm :
    (completionHomeomorph e a).symm = completionHomeomorph e.symm a := by
  ext z
  rfl

@[simp] theorem completionHomeomorph_original (x : M') :
    completionHomeomorph e a (original b' a x) = original b a (e.source x) := rfl

@[simp] theorem completionHomeomorph_outer (p : N' × Icc (-a) 0) :
    completionHomeomorph e a (outer b' a p) = outer b a (e.boundary p.1,p.2) := by
  apply Subtype.ext
  exact Prod.ext (e.commute p.1) rfl

/-- Arbitrary original-source subsets retain their actual source image. -/
theorem completionHomeomorph_image_original (S : Set M') :
    completionHomeomorph e a '' (original b' a '' S) = original b a '' (e.source '' S) := by
  rw [image_image,image_image]
  congr 1

@[simp] theorem completionHomeomorph_mem_visibleRegion (z : Completion b' a) :
    completionHomeomorph e a z ∈ visibleRegion b a ↔ z ∈ visibleRegion b' a := by
  simp only [mem_visibleRegion,completionHomeomorph_apply_val]

theorem completionHomeomorph_image_visibleRegion :
    completionHomeomorph e a '' visibleRegion b' a = visibleRegion b a := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (completionHomeomorph_mem_visibleRegion e a x).mpr hx
  · intro hz
    refine ⟨(completionHomeomorph e a).symm z,?_,(completionHomeomorph e a).apply_symm_apply z⟩
    simpa only [mem_visibleRegion,completionHomeomorph_symm_apply_val] using hz

@[simp] theorem completionHomeomorph_mem_witnessRegion (w : ℝ) (z : Completion b' a) :
    completionHomeomorph e a z ∈ witnessRegion b a w ↔ z ∈ witnessRegion b' a w := Iff.rfl

theorem completionHomeomorph_image_witnessRegion (w : ℝ) :
    completionHomeomorph e a '' witnessRegion b' a w = witnessRegion b a w := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    exact ⟨(completionHomeomorph e a).symm z,hz,(completionHomeomorph e a).apply_symm_apply z⟩

/-- The fixed labels pull back along the actual boundary diffeomorphism.
No exterior point is added over a fixed label by changing parameters. -/
theorem completionHomeomorph_image_selectedWitnessRegion (K : Set N) (w : ℝ) :
    completionHomeomorph e a '' selectedWitnessRegion b' a (e.boundary ⁻¹' K) w =
      selectedWitnessRegion b a K w := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz | ⟨p,hp,rfl⟩
    · exact Or.inl ((completionHomeomorph_mem_visibleRegion e a z).mpr hz)
    · rw [completionHomeomorph_outer]
      exact Or.inr ⟨(e.boundary p.1,p.2),hp,rfl⟩
  · rintro z (hz | ⟨p,hp,rfl⟩)
    · obtain ⟨x,hx,hxz⟩ := (completionHomeomorph_image_visibleRegion e a).symm ▸ hz
      exact ⟨x,Or.inl hx,hxz⟩
    · refine ⟨outer b' a (e.boundary.symm p.1,p.2),Or.inr ⟨_,?_,rfl⟩,?_⟩
      · simpa only [mem_ofPred_eq,mem_preimage,e.boundary.apply_symm_apply] using hp
      · rw [completionHomeomorph_outer,e.boundary.apply_symm_apply]

@[simp] theorem completionHomeomorph_mem_selectedWitnessRegion
    (K : Set N) (w : ℝ) (z : Completion b' a) :
    completionHomeomorph e a z ∈ selectedWitnessRegion b a K w ↔
      z ∈ selectedWitnessRegion b' a (e.boundary ⁻¹' K) w := by
  rw [← completionHomeomorph_image_selectedWitnessRegion e a K w]
  exact (completionHomeomorph e a).injective.mem_set_image

/-- The homeomorphism preserves the actual completed physical map of the
pulled-back tame point, including the entire exterior collar. -/
theorem completedMap_completionHomeomorph {R : ℝ} (p : TameParameterSpace.Point b R)
    (z : Completion b' a) :
    p.completedMap a (completionHomeomorph e a z) = (e.point p).completedMap a z := by
  obtain ⟨z,rfl⟩ := cover_surjective b' a z
  cases z with
  | inl x =>
      simp only [cover,Sum.elim_inl,completionHomeomorph_original,
        TameParameterSpace.Point.completedMap_original,SmoothBoundaryReparametrization.point_map]
  | inr q =>
      simp only [cover,Sum.elim_inr,completionHomeomorph_outer,
        TameParameterSpace.Point.completedMap_outer,SmoothBoundaryReparametrization.point_map,
        SmoothBoundaryReparametrization.point_normal,e.commute]

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_symm_apply_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_symm,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_image_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_mem_visibleRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_image_visibleRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_mem_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_image_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_image_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completionHomeomorph_mem_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.completedMap_completionHomeomorph] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
