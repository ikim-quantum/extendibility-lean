import ExtendibilityPaper.SectionNine.RoundShellStraighteningMaterial
import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch
import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryClearance
import ExtendibilityPaper.Geometry.RoundAnnulusRegions

/-! A marked endpoint annulus admits ordinary ambient radial coordinates
without changing any of its material points or its original filling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

private def depthFlip : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞ := by
  let e : RoundAnnulus.Source d → RoundAnnulus.Source d := fun z => (z.1,unitInterval.symm z.2)
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨unitInterval.continuous_symm,contMDiff_const.sub contMDiff_subtypeVal_Icc⟩
  have es : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ e := (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
    ((contMDiff_id.prodMap hs).comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)))
  exact ⟨⟨e,e,fun x => Prod.ext rfl (unitInterval.symm_symm _),fun x => Prod.ext rfl (unitInterval.symm_symm _)⟩,es,es⟩

theorem radial_material_end (a : MarkedAnnularEnd f) :
    ∃ (H : Ambient d ≃ₘ[ℝ] Ambient d) (c : Ambient d) (r : ℝ), 0<r ∧
      H '' a.outer.image=closedBall c r ∧
      ∃ (B : MarkedAnnularEnd f) (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞),
        B.outer=a.outer ∧ B.source=a.source ∧ (∀ z, B.mark z=a.mark (E z)) ∧
        (∀ z, B.annulus.map z=H.symm (c+(r-(r/2)*(1-z.2.val)) • z.1.val)) := by
  obtain ⟨A,c,r,hr,_,_,_,_,fill,shell,outer,_⟩ := RoundShellStraightening.exists_confined_material_annulus
    a.annulus a.embedded a.outer a.contained a.outer_face
  let H := A 1
  let Q := RoundAnnulus.immersion d c r (r/2) (half_pos hr) (half_lt_self hr)
  let G := Q.postcompose H.symm
  let T : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨RoundAnnulus.boundary d,G.map.comp ⟨depthFlip,depthFlip.contMDiff⟩,fun z => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (G.map ∘ depthFlip) z)
      rw [mfderiv_comp z (G.map.contMDiff.mdifferentiableAt (by simp)) (depthFlip.contMDiff.mdifferentiableAt (by simp))]
      exact (G.differential_injective _).comp ((depthFlip.mfderivToContinuousLinearEquiv (by simp) _).injective)⟩
  have ht : Injective T.map := H.symm.injective.comp ((RoundAnnulus.physicalMap_injective d c r (r/2)
    (half_pos hr) (half_lt_self hr)).comp depthFlip.injective)
  have same : range T.map=range a.annulus.map := by
    change range ((H.symm ∘ RoundAnnulus.physicalMap d c r (r/2)) ∘ depthFlip)=_
    have sur : Surjective (depthFlip : RoundAnnulus.Source d → RoundAnnulus.Source d) := depthFlip.surjective
    rw [sur.range_comp,range_comp,RoundAnnulus.physicalMap_range d c r (r/2) (half_pos hr) (half_lt_self hr)]
    have occ : RoundAnnulus.shell d c r (r/2)=closedBall c r \ ball c (r/2) := by
      ext x; change (r-r/2≤dist x c ∧ dist x c≤r) ↔ dist x c≤r ∧ ¬dist x c<r/2
      constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
    rw [occ,←shell,range_comp]
    exact H.toEquiv.symm_image_image _
  obtain ⟨E,he,_⟩ := diffeomorph_of_matching_sheets T a.annulus (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => ht.injOn) (fun _ => a.embedded.injOn) (fun _ _ => by simpa using same)
  have face : range (fun n => T.map (n,1))=range a.outer.boundaryMap := by
    have fe : (fun n => T.map (n,1))=H.symm ∘ (RoundAnnulus.physicalMap d c r (r/2) ∘ RoundAnnulus.outerInclusion d) := by
      funext n
      change H.symm (RoundAnnulus.physicalMap d c r (r/2) (n,unitInterval.symm 1))=H.symm (RoundAnnulus.physicalMap d c r (r/2) (n,0))
      rw [unitInterval.symm_one]
    rw [fe,range_comp,RoundAnnulus.physicalMap_outer_range d c r (r/2) (half_pos hr) (half_lt_self hr),
      ←outer,show range (fun n => A 1 (a.annulus.map (n,1)))=A 1 '' range (fun n => a.annulus.map (n,1)) from range_comp ..,
      ←a.outer_face]
    exact H.toEquiv.symm_image_image _
  let B : MarkedAnnularEnd f := ⟨T,ht,a.mark.comp ⟨E,E.continuous⟩,
    fun z => (a.physical _).trans (he z),a.outer,same ▸ a.contained,face.symm⟩
  refine ⟨H,c,r,hr,fill,B,E,rfl,?_,fun _ => rfl,fun _ => rfl⟩
  change range (a.mark ∘ E)=range a.mark
  exact E.surjective.range_comp _

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.radial_material_end
