import ExtendibilityPaper.Geometry.TameRelativeReferenceScale
import ExtendibilityPaper.Quantum.TameSelectedAnchoredChannel
import ExtendibilityPaper.Geometry.TameFamilyAmplification

/-! Pullback of a Section 7 geometric comparison chart under a decrease
of the control radius. Its source-sheet transitions stay literally the same. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameSelectedMacroRecovery
open TameSelectedAnchoredChannel
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r : ℝ}
  (p : Point b R) (hQ : 0<Q) (hQR : Q≤R)
local notation "small" => p.restrictScale hQ hQR

theorem restricted_deep (K : Set N) {k : ℝ} (hk : k≤Q) :
    selectedDeepOriginal (small).collar K k=selectedDeepOriginal p.collar K k := by
  unfold selectedDeepOriginal
  congr 1
  apply Set.image_congr
  rintro ⟨n,t⟩ ht
  rw [←inwardHalf_of_half t]
  exact p.restrictScale_collar_apply hQ hQR n t.property (ht.2.trans_le hk)

theorem restricted_cut {a : ℝ} (ha : 0≤a) (haQ : a<Q) (K : Set N) (t : ℝ) :
    cut (small) a K t=cut p a K t := by
  have place : outwardPlacement (small).collar a a=outwardPlacement p.collar a a := by
    funext x
    let y := outwardToSigned a a x
    apply Subtype.ext
    change (_,min y.2.val 0)=(_,min y.2.val 0)
    refine Prod.ext ?_ rfl
    by_cases pos : 0≤y.2.val
    · exact p.restrictScale_collar_apply hQ hQR y.1 pos (y.2.property.2.trans_lt haQ)
    · change (small).collar.chart (y.1,inwardHalf y.2.val)=p.collar.chart (y.1,inwardHalf y.2.val)
      rw [inwardHalf_eq_zero (le_of_not_ge pos),(small).collar.boundary_eq,p.collar.boundary_eq]
      rfl
  have eq : selectedCut (small).collar a a K t=selectedCut p.collar a a K t := by
    simp only [selectedCut,cutRegion,fixedBand,untouchedCore,place]
    rfl
  exact congrArg (fun X => p.boundary_eq ▸ X) eq

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M]
  {K : Set N} {hr : 0<r} {hw : 8*r<Q}

def pullAnchor (A : Anchor (small) K hr hw) : Anchor p K hr (hw.trans_le hQR) where
  domain := (fun q => q.restrictScale hQ hQR) ⁻¹' A.domain
  relative_open := by
    obtain ⟨O,hO,e⟩ := A.relative_open
    exact ⟨_,hO.preimage (Point.continuous_restrictScale hQ hQR),by rw [e]; rfl⟩
  mem_domain := A.mem_domain
  map x := A.map ⟨x.val.restrictScale hQ hQR,x.property⟩
  continuous_map := A.continuous_map.comp
    (((Point.continuous_restrictScale hQ hQR).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
      (fun z => z.1.property) |>.prodMk continuous_snd)
  closed_map x := A.closed_map ⟨_,x.property⟩
  physical x := A.physical ⟨_,x.property⟩
  base := A.base
  cover x := A.cover ⟨_,x.property⟩
  height x := A.height ⟨_,x.property⟩
  deep_inside x := by
    rw [←restricted_deep x.val hQ hQR K (by linarith : 5*r≤Q),
      ←restricted_deep p hQ hQR K (by linarith : 4*r≤Q)]
    exact A.deep_inside ⟨_,x.property⟩
  deep_cover x := by
    rw [←restricted_deep p hQ hQR K (by linarith : 4*r≤Q),
      ←restricted_deep x.val hQ hQR K (by linarith : 3*r≤Q)]
    exact A.deep_cover ⟨_,x.property⟩
  selected_witness x y := by
    rw [←restricted_cut x.val hQ hQR (by linarith : 0≤8*r) hw]
    exact A.selected_witness ⟨_,x.property⟩ ⟨_,y.property⟩

theorem pullAnchor_embedding (A : Anchor (small) K hr hw) {H : AmbientSpinSystem (Ambient d)}
    (x y : (pullAnchor p hQ hQR A).domain) :
    ((pullAnchor p hQ hQR A).embedding (H:=H) x y).map =
      (A.embedding (H:=H) ⟨_,x.property⟩ ⟨_,y.property⟩).map := rfl

end ExtendibilityPaper.SectionNine.GeometricCollar
