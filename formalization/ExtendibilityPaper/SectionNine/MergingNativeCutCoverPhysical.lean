import ExtendibilityPaper.SectionNine.MergingNativeCutCover
import ExtendibilityPaper.SectionNine.MergingPhysicalOverlap
import ExtendibilityPaper.SectionNine.MergingPhysicalSmoothAtlas

/-! The native cover of the merging bridge at the scale of the physical
recipe. The trench width is `a/8`, the collars across the cuts have width
`a/256`, and the cylinders are cut at height `3·a/1024` for every rounding
parameter `c≤1/128`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
variable {a c ρ r : ℝ}

/-- The cover for any outer and inner disks with the properties supplied
by the cap annuli of the physical recipe, any bridge glued from them, and
any native atlas of that bridge. -/
theorem physical_native_cut_cover (has : a ≤ s/4)
    (H : TubeData F i ν s (a/8) c) (hc : c≤1/128) (hρ : 0<ρ)
    (hρd : ρ*(1+mollifierSecondDerivativeConstant d)≤a/262144)
    (O I : Bool → SmoothDiskEmbedding d)
    (buf : ∀ u, cthickening (a/5) (capImage F i u)⊆(O u).image)
    (apart : ∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image,
      s/2<dist x y)
    (image : ∀ u, (I u).image=faceBody F i u (a/8/2) ρ (half_pos H.hb) hρ)
    (front : ∀ u, frontier (I u).image=
      {z | faceFunction F i u (a/8/2) ρ (half_pos H.hb) hρ z=a/8/2})
    (shellBuf : ∀ u, thickening (a/8) (I u).image⊆(O u).image)
    (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube (a/8) c)
      (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν hs tube j (a/8))
      (⋃ j,faceWindow F i ν hs tube j (a/8))
      (⋃ j,{x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube) (F.boundaryMap '' rim i j) (a/8) c x≤0} ∩
        faceWindow F i ν hs tube j (a/8)) r)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    ∃ (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
      (g : Bool → RoundAnnulus.Source d → Ambient d) (mid : RoundBall.Source d → Q.Bridge)
      (ann : Bool → RoundAnnulus.Source d → Q.Bridge) (R : Bool → ℝ)
      (Φ : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Ambient d)
      (cyl : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Q.Bridge),
      MiddleRounding F i ν hs tube (a/8) c Dm.image ∧
      (∀ j, EndRounding F i ν hs tube j (a/8) c (O j).image (I j).image (D j).image) ∧
      RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann ∧
      (∀ j, 0<R j ∧ ContDiff ℝ ∞ (Φ j) ∧
        CutCollar F i ν hs tube j (a/8) c (a/8/32) (R j) (Φ j) ∧
        Φ j '' (closedBall 0 (R j) ×ˢ {0})=
          attachingDisk F i ν hs tube j (7*(a/8)/8) (11/784)) ∧
      NativeCutCover F i ν hs tube O I Q A (a/8/32) (3*(a/8)/128) R Φ mid ann cyl := by
  have small : ρ≤a/8/2/16384 := by
    have mul := mul_nonneg hρ.le (NNReal.coe_nonneg (mollifierSecondDerivativeConstant d))
    linarith
  have disj : Disjoint (O false).image (O true).image := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have width : 0<a/4 := by linarith [H.hb]
    have far := apart x (self_subset_thickening width _ hx) x (self_subset_thickening width _ hy)
    rw [dist_self] at far
    linarith
  exact exists_native_cut_cover F i ν hs tube H O I Q (by linarith) hc hρ small
    (fun j => (cthickening_mono (by linarith [H.hb] : a/8≤a/5) _).trans (buf j)) shellBuf disj
    image front A

/-- The cap annuli of the physical recipe, the bridge glued from them and
the rounded tube, and its cover by the rounded middle, the two rounded
shells and the two closed cylinders. The bridge has a native atlas, and the
cover exists in every native atlas of the bridge. -/
theorem exists_physical_native_cut_cover (ha : 0<a) (has : a ≤ s/4) (hd : 2≤d)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s)
    (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s≤dist p q)
    (hc0 : 0<c) (hc : c≤1/128)
    (sites : Set (Ambient d)) (hcount : sites.Countable) (hρ : 0<ρ)
    (hρd : ρ*(1+mollifierSecondDerivativeConstant d)≤a/262144) :
    ∃ w₀∈Ioo (a/4) (a/3), ∃ O I : Bool → SmoothDiskEmbedding d,
      (∀ u, (O u).image={x | QuarterNeighborhood.definingFunction (capImage F i u) a ha x≤w₀} ∧
        (O u).IsTameBoundary (a/512) ∧
        Disjoint (frontier (O u).image) sites ∧ HasReach (frontier (O u).image) (a/512) ∧
        cthickening (a/5) (capImage F i u)⊆(O u).image ∧
        thickening (a/4) (O u).image⊆thickening a (capImage F i u)) ∧
      (∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image,
        s/2<dist x y) ∧
      (∀ u, (I u).image=faceBody F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ ∧
        (I u).IsTameBoundary (a/524288) ∧
        frontier (I u).image=
          {z | faceFunction F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ z=a/8/2} ∧
        cthickening (a/32) (capImage F i u)⊆(I u).image ∧
        thickening (a/8) (I u).image⊆(O u).image) ∧
      ∃ Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube (a/8) c)
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν hs tube j (a/8))
        (⋃ j,faceWindow F i ν hs tube j (a/8))
        (⋃ j,{x | reentrantTrench F (F.outwardNormal ν hs tube)
          (F.outwardNormal_normalTube_injOn ν hs tube) (F.boundaryMap '' rim i j) (a/8) c x≤0} ∩
          faceWindow F i ν hs tube j (a/8)) (a/8/1024),
        (∃ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
          A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model}) ∧
        ∀ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
          ∃ (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
            (g : Bool → RoundAnnulus.Source d → Ambient d) (mid : RoundBall.Source d → Q.Bridge)
            (ann : Bool → RoundAnnulus.Source d → Q.Bridge) (R : Bool → ℝ)
            (Φ : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Ambient d)
            (cyl : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Q.Bridge),
            MiddleRounding F i ν hs tube (a/8) c Dm.image ∧
            (∀ j, EndRounding F i ν hs tube j (a/8) c (O j).image (I j).image (D j).image) ∧
            RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann ∧
            (∀ j, 0<R j ∧ ContDiff ℝ ∞ (Φ j) ∧
              CutCollar F i ν hs tube j (a/8) c (a/8/32) (R j) (Φ j) ∧
              Φ j '' (closedBall 0 (R j) ×ˢ {0})=
                attachingDisk F i ν hs tube j (7*(a/8)/8) (11/784)) ∧
            NativeCutCover F i ν hs tube O I Q A (a/8/32) (3*(a/8)/128) R Φ mid ann cyl := by
  have hb : 0<a/8 := by positivity
  have H : TubeData F i ν s (a/8) c := ⟨hd,curv,hb,by linarith,hc0,by linarith,hsep,hΓ⟩
  have small : ρ≤a/8/2/16384 := by
    have mul := mul_nonneg hρ.le (NNReal.coe_nonneg (mollifierSecondDerivativeConstant d))
    linarith
  obtain ⟨w₀,hw₀,O,I,hO,apart,hI⟩ := exists_cap_annulus_face_disks F i ha has ⟨hs,ν,curv,tube⟩
    hΓ hsep sites hcount hρ hρd
  have separated : ∀ x∈(O false).image, ∀ y∈(O true).image, a/8<dist x y := by
    intro x hx y hy
    have width : 0<a/4 := by linarith
    have far := apart x (self_subset_thickening width _ hx) y (self_subset_thickening width _ hy)
    linarith
  have disj : Disjoint (O false).image (O true).image := Set.disjoint_left.mpr fun {x} hx hy =>
    (not_lt_of_ge hb.le) (dist_self x ▸ separated x hx x hy)
  have buffer (j : Bool) := (cthickening_mono (by linarith : a/8≤a/5) _).trans (hO j).2.2.2.2.1
  have Q := two_physical_windows F i ν hs tube H hc hρ small O I disj buffer
    (fun j => (hI j).1) (fun j => (hI j).2.2.1)
  have atlas := physical_overlap_atlas F i ν hs tube H (by linarith : c≤1/64) O I
    (fun j => (hO j).2.1) (fun j => (hI j).2.1) (fun j => (hI j).2.2.2.2) separated Q
  refine ⟨w₀,hw₀,O,I,hO,apart,hI,Q,atlas,fun A => ?_⟩
  exact physical_native_cut_cover F i ν hs tube has H hc hρ hρd O I
    (fun j => (hO j).2.2.2.2.1) apart (fun j => (hI j).1) (fun j => (hI j).2.2.1)
    (fun j => (hI j).2.2.2.2) Q A

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.physical_native_cut_cover
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_physical_native_cut_cover
