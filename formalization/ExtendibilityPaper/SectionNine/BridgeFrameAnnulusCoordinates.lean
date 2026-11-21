import ExtendibilityPaper.SectionNine.BridgeFrameAllClearance

/-! The source identification aligns the actual original annular chart
parametrizations by a diffeomorphism which preserves their outer face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {g : ImmersedRegion d M' N'}

private theorem outer_iff (a : MarkedAnnularEnd f) (x : RoundAnnulus.Source d) :
    a.annulus.map x∈frontier a.outer.image ↔ x.2=1 := by
  rw [←a.outer.boundaryMap_range_eq_frontier,a.outer_face]
  constructor
  · rintro ⟨y,hy⟩
    exact (congrArg Prod.snd (a.embedded hy)).symm
  · intro hx
    exact ⟨x.1,congrArg a.annulus.map (Prod.ext rfl hx.symm)⟩

theorem compare_annular_coordinates (a : MarkedAnnularEnd f) (b : MarkedAnnularEnd g)
    (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) (hm : ∀ x, f.map x=g.map (A x))
    (hmarks : ∀ x, A x∈b.source ↔ x∈a.source) (hfill : a.outer.image=b.outer.image) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞,
      (∀ z, A (a.mark z)=b.mark (E z)) ∧ ∀ z, (E z).2=1 ↔ z.2=1 := by
  have im : A '' a.source=b.source := by
    ext x
    obtain ⟨x,rfl⟩ := A.surjective x
    exact (show Injective (A : M → M') from A.injective).mem_set_image.trans (hmarks x).symm
  have same : range a.annulus.map=range b.annulus.map := by
    rw [←marked_shell_image a,←marked_shell_image b,←im,←image_comp]
    exact EqOn.image_eq (fun x _ => hm x)
  obtain ⟨E,hE,_⟩ := diffeomorph_of_matching_sheets a.annulus b.annulus (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => a.embedded.injOn) (fun _ => b.embedded.injOn) (fun _ _ => by simpa using same)
  refine ⟨E,fun z => ?_,fun z => ?_⟩
  · have h := (hmarks _).2 (mem_range_self z)
    obtain ⟨y,hy⟩ := h
    have e : b.annulus.map y=b.annulus.map (E z) :=
      (b.physical y).symm.trans ((congrArg g.map hy).trans ((hm _).symm.trans ((a.physical z).trans (hE z).symm)))
    exact hy.symm.trans (congrArg b.mark (b.embedded e))
  · rw [←outer_iff b,←outer_iff a,hE,hfill]

theorem MatchedPathPair.annular_coordinates (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd g)
    {δ : ℝ} (K : MatchedPathPair f g a.source b.source c.source e.source a.outer.image b.outer.image
      c.outer.image e.outer.image δ) :
    ∃ E F : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞,
      (∀ z, K.alignment (a.mark z)=c.mark (E z)) ∧ (∀ z, K.alignment (b.mark z)=e.mark (F z)) ∧
      (∀ z, (E z).2=1 ↔ z.2=1) ∧ ∀ z, (F z).2=1 ↔ z.2=1 := by
  obtain ⟨E,hE,he⟩ := compare_annular_coordinates (carryMarkedEnd a (K.left.first 1) (K.left.at_first 1))
    (carryMarkedEnd c (K.right.first 1) (K.right.at_first 1)) K.alignment K.endpoint K.near_mark
    (by simpa only [carryMarkedEnd,SmoothDiskEmbedding.postcompose_image] using K.near_fill)
  obtain ⟨F,hF,hf⟩ := compare_annular_coordinates (carryMarkedEnd b (K.left.last 1) (K.left.at_last 1))
    (carryMarkedEnd e (K.right.last 1) (K.right.at_last 1)) K.alignment K.endpoint K.far_mark
    (by simpa only [carryMarkedEnd,SmoothDiskEmbedding.postcompose_image] using K.far_fill)
  exact ⟨E,F,hE,hF,he,hf⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
