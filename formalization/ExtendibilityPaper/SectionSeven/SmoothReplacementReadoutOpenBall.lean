import ExtendibilityPaper.SectionSeven.SmoothReplacementReadoutTopology
import ExtendibilityPaper.SectionNine.BridgeMaterialFreeFaceIncidenceDomain

/-! The two readout regions with their literal boundary conventions cannot
be open balls, even as abstract topological spaces. The interiors and
closures have the ball homeomorphisms in `SmoothReplacementReadoutTopology`. -/
noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.SectionSeven.ReadoutTopology
open Geometry Geometry.MicroRecipe

/-- An ambient subset homeomorphic to an open set of the same Euclidean
space is open, by invariance of domain. -/
theorem isOpen_of_open_homeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U S : Set E}
    (hU : IsOpen U) (e : U ≃ₜ S) : IsOpen S := by
  classical
  let f (x : E) := if h : x ∈ U then (e ⟨x,h⟩).val else 0
  have onU (x : U) : f x.val = (e x).val := dif_pos x.property
  have cf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (onU x).symm
  have inj : InjOn f U := by
    intro x hx y hy he
    rw [onU ⟨x,hx⟩,onU ⟨y,hy⟩] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have image_eq : f '' U = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [onU ⟨y,hy⟩]
      exact (e ⟨y,hy⟩).property
    · intro hx
      let y := e.symm ⟨x,hx⟩
      exact ⟨y.val,y.property,(onU y).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  rw [← image_eq]
  exact SectionNine.BridgeSpine.FreeFaceIncidence.isOpen_image_of_injOn hU cf inj

/-- The literal `BC` and `CD` readouts in the smooth replacement both
fail to be homeomorphic to the open unit ball. -/
theorem literal_readouts_not_open_balls {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
    (i : Fin d) {R a : ℝ} (htame : F.IsTameBoundary R) (ha : 0 < a) (haR : a < R) :
    ¬ Nonempty (ball (0 : Ambient d) 1 ≃ₜ (F.configuration i a).output) ∧
    ¬ Nonempty (ball (0 : Ambient d) 1 ≃ₜ
      ((F.configuration i a).C ∪ (F.configuration i a).D : Set (Ambient d))) :=
  ⟨fun ⟨e⟩ => output_not_isOpen F i htame ha haR (isOpen_of_open_homeomorph isOpen_ball e),
   fun ⟨e⟩ => CD_not_isOpen F i htame ha haR (isOpen_of_open_homeomorph isOpen_ball e)⟩

end ExtendibilityPaper.SectionSeven.ReadoutTopology
#print axioms ExtendibilityPaper.SectionSeven.ReadoutTopology.literal_readouts_not_open_balls
