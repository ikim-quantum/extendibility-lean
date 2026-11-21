import ExtendibilityPaper.SectionNine.MergingSheetSublevelChart
import ExtendibilityPaper.SectionNine.MergingPhysicalNormalDerivative
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceRegion

/-! The smooth structure of the physical merging quotient. Its intrinsic
boundary is precisely the frontier seen on each sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall MaterialCollar ImmersedHalfSpaceAtlas

variable {d : ℕ} [NeZero d]

private def RegularGerm (D : Set (Ambient d)) (x : Ambient d) (κ : ℝ) : Prop :=
  ∃ (f : Ambient d → ℝ) (U : Set (Ambient d)), IsOpen U ∧ x∈U ∧
    ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x≠0 ∧ f x=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal f) x‖ ≤ 1 ∧ ∀ᶠ z in 𝓝 x, z∈D ↔ f z≤0

omit [NeZero d] in
private theorem RegularGerm.congr {S D : Set (Ambient d)} {x κ} (h : RegularGerm D x κ)
    (eq : ∀ᶠ z in 𝓝 x, z∈S ↔ z∈D) : RegularGerm S x κ := by
  obtain ⟨f,U,op,hx,sf,df,hz,bound,he⟩ := h
  exact ⟨f,U,op,hx,sf,df,hz,bound,eq.mp (he.mono fun _ hb ha => ha.trans hb)⟩

omit [NeZero d] in
private theorem RegularGerm.mono {S : Set (Ambient d)} {x a b} (h : RegularGerm S x b) (le : a ≤ b) : RegularGerm S x a := by
  obtain ⟨f,U,op,hx,sf,df,hz,bound,he⟩ := h
  exact ⟨f,U,op,hx,sf,df,hz,(mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans bound,he⟩

private theorem disk_germs (D : SmoothDiskEmbedding d) {R : ℝ} (tame : D.IsTameBoundary R)
    {x : Ambient d} (hx : x∈frontier D.image) : RegularGerm D.image x (R/2) ∧ RegularGerm (interior D.image)ᶜ x (R/2) := by
  rw [← D.boundaryMap_range_eq_frontier] at hx
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨hr,ν,curv,tube⟩ := tame
  let f := D.outwardSignedDistance ν hr tube
  let U := thickening R (range D.boundaryMap)
  have inU := boundary_mem_tube D hr q
  have sf : ContDiffOn ℝ ∞ f U := fun y hy => (D.contDiffAt_signedNormalHeight _ _
    (D.outwardNormal_curvatureBound ν hr tube curv) hy).contDiffWithinAt
  have df := (hasFDerivAt_outwardSignedDistance_boundary D ν hr tube curv q).fderiv
  have pos : fderiv ℝ f (D.boundaryMap q)≠0 := by
    rw [show f=D.outwardSignedDistance ν hr tube from rfl,df]
    intro h
    have v := DFunLike.congr_fun h ((D.outwardNormal ν hr tube).map q)
    change inner ℝ ((D.outwardNormal ν hr tube).map q) ((D.outwardNormal ν hr tube).map q) = 0 at v
    rw [real_inner_self_eq_norm_sq,(D.outwardNormal ν hr tube).norm_one] at v
    norm_num at v
  have zero := outwardSignedDistance_boundary D ν hr tube q
  have side := signed_normal_derivative D (D.outwardNormal ν hr tube) hr (D.outwardNormal_normalTube_injOn ν hr tube)
    (D.outwardNormal_curvatureBound ν hr tube curv) inU (by change |D.outwardSignedDistance ν hr tube _| ≤ R/2; rw [zero,abs_zero]; positivity) 0
  have bounds {v : ℝ} (h : v≤2/R) : R/2*v≤1 := by
    have := (le_div_iff₀ hr).mp h
    nlinarith
  constructor
  · refine ⟨f,U,isOpen_thickening,inU,sf,pos,zero,?_,?_⟩
    · apply bounds
      simpa only [f,SmoothDiskEmbedding.outwardSignedDistance,sub_zero] using side.1
    · filter_upwards [isOpen_thickening.mem_nhds inU] with z hz using D.mem_image_iff_outwardSignedDistance_nonpos ν hr tube hz
  · refine ⟨fun z => -f z,U,isOpen_thickening,inU,sf.neg,?_,(neg_eq_zero.mpr zero),bounds side.2,?_⟩
    · change fderiv ℝ (-f) (D.boundaryMap q) ≠ 0
      rw [(sf _ inU |>.contDiffAt (isOpen_thickening.mem_nhds inU) |>.differentiableAt (by simp) |>.hasFDerivAt.neg).fderiv]
      exact neg_ne_zero.mpr pos
    · filter_upwards [isOpen_thickening.mem_nhds inU] with z hz
      change (z∉interior D.image ↔ -D.outwardSignedDistance ν hr tube z ≤ 0)
      rw [D.mem_interior_iff_outwardSignedDistance_neg ν hr tube hz]
      simp

private theorem shells_germ {O I : Bool → SmoothDiskEmbedding d} {b R R' : ℝ} (hb : 0 < b)
    (outer : ∀ j,(O j).IsTameBoundary R) (inner : ∀ j,(I j).IsTameBoundary R')
    (buf : ∀ j,thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    {x} (hx : x∈frontier (shells O I)) : RegularGerm (shells O I) x (min (R/2) (R'/2)) := by
  obtain ⟨j,hj⟩ := exists_mem_outer_of_mem_shells ((isCompact_shells O I).isClosed.frontier_subset hx)
  have localEq := shells_eventually_eq (Is:=I) hb sep j hj
  rcases frontier_shell_subset hb (buf j) (MaterialCollar.mem_frontier_congr localEq hx) with ho|hi
  · exact ((disk_germs _ (outer j) ho).1.mono (min_le_left _ _)).congr (localEq.mp ((shell_eventually_outer hb (buf j) ho).mono fun _ hv hz => hz.trans hv.symm))
  · exact ((disk_germs _ (inner j) hi).2.mono (min_le_right _ _)).congr (localEq.mp ((shell_eventually_inner hb (buf j)
      ((I j).isClosed_image.frontier_subset hi)).mono fun _ hv hz => hz.trans hv.symm))

namespace InnerCap
variable (F : SmoothDiskEmbedding d) (i : Fin d) (ν : F.toImmersedRegion.UnitNormal)
    {s b c : ℝ} (hs : 0 < s) (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "Wn" => faceWindow F i ν hs tube
local notation "lvl" => fun j => reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c
local notation "Rgn" => ⋃ j, {z | lvl j z ≤ 0} ∩ Wn j b

private theorem rim_germ (H : TubeData F i ν s b c) (hc : c ≤ 1/64) {x : Ambient d}
    (fr : x∈frontier Rgn) (j : Bool) (hx : x∈Wn j b) : RegularGerm Rgn x (c*b/1000) := by
  let rimSet := F.boundaryMap '' rim i j
  let U := thickening s rimSet
  have patch := window_patch F i ν hs tube H j hx fr
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have rimNE := physical_rim_nonempty F i H.dim j
  have grad := reentrant_trench_gradient F outN outTube (isCompact_rimImage F i j) rimNE
    (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 hc patch
  have inU : x∈U := (mem_thickening_iff_infDist_lt rimNE).mpr (by linarith [patch.2,H.hbs,H.hb])
  have height : ContDiffOn ℝ ∞ (F.signedNormalHeight outN outTube) U := fun z hz =>
    (F.contDiffAt_signedNormalHeight _ _ curv (thickening_subset_of_subset s (image_subset_range _ _) hz)).contDiffWithinAt
  have top : ContDiffOn ℝ ∞ (seamTop F outN outTube b) U := height.sub contDiffOn_const
  have wall : ContDiffOn ℝ ∞ (seamWall F outN outTube rimSet b) U :=
    (contDiffOn_const.sub (contDiffOn_trenchFunction_rim F outN outTube i j curv hs (H.reach j) b)).div_const b
  exact ⟨lvl j,U,isOpen_thickening,inU,(contDiff_smoothMin _).comp_contDiffOn (top.neg.prodMk wall),
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) grad),patch.1,reentrant_normal_derivative F i ν hs tube H hc j patch,window_germ F i ν hs tube H j hx⟩

private theorem tube_germ (H : TubeData F i ν s b c) {x}
    (fr : x∈frontier (roundedTubeBody F i ν hs tube b c)) : RegularGerm (roundedTubeBody F i ν hs tube b c) x (c*b/1000) := by
  obtain ⟨g,sg,hg⟩ := exists_smooth_wholeTrench F i ν hs tube H
  obtain ⟨hz,grad⟩ := wholeTrench_defining_gradient F i ν hs tube H hg fr
  refine ⟨g,univ,isOpen_univ,mem_univ _,sg.contDiffOn,norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) grad),hz,tube_normal_derivative F i ν hs tube H hg fr,?_⟩
  have inT := (show x∈thickening s (range F.boundaryMap) ∧ _ from frontier_roundedTubeBody F i ν hs tube H ▸ fr).1
  filter_upwards [wholeTrench_germ F i ν hs tube hg fr,isOpen_thickening.mem_nhds inT] with z eq h
  rw [eq]
  exact mem_roundedTubeBody_iff_of_tube F i ν hs tube H h

private theorem physical_regular_germ (H : TubeData F i ν s b c) (hc : c ≤ 1/64)
    (O I : Bool → SmoothDiskEmbedding d) {R R' : ℝ} (outer : ∀ j, (O j).IsTameBoundary R)
    (inner : ∀ j, (I j).IsTameBoundary R') (buf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    (Q : Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,Wn j b) Rgn (b/1024)) (p : Q.Bridge)
    (fr : Q.phys p∈frontier (Q.sheet p).model) : RegularGerm (Q.sheet p).model (Q.phys p) (min (min (R/2) (R'/2)) (c*b/1000)) := by
  rcases Q.sheet_model p with ⟨_,eq,hW⟩|⟨_,_,eq⟩|⟨_,_,eq⟩
  · rw [eq] at fr ⊢
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hW (mem_ball_self Q.pos))
    exact (rim_germ F i ν hs tube H hc fr j hj).mono (min_le_right _ _)
  · rw [eq] at fr ⊢
    exact (tube_germ F i ν hs tube H fr).mono (min_le_right _ _)
  · have union_eq : (⋃ j,(O j).image \ interior (I j).image)=shells O I := by
      ext x
      simp only [mem_iUnion,shells,shell,mem_union]
      constructor
      · rintro ⟨j,hj⟩
        cases j <;> first | exact Or.inl hj | exact Or.inr hj
      · rintro (h|h)
        · exact ⟨false,h⟩
        · exact ⟨true,h⟩
    rw [eq.trans union_eq] at fr ⊢
    exact (shells_germ H.hb outer inner buf sep fr).mono (min_le_left _ _)

/-- The physical quotient carries a smooth immersed-region atlas. Its intrinsic
boundary contains exactly the points on the frontier of their physical sheet. -/
theorem physical_overlap_atlas (H : TubeData F i ν s b c) (hc : c ≤ 1/64)
    (O I : Bool → SmoothDiskEmbedding d) {R R' : ℝ} (outer : ∀ j, (O j).IsTameBoundary R)
    (inner : ∀ j, (I j).IsTameBoundary R') (buf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    (Q : Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,Wn j b) Rgn (b/1024)) :
    ∃ A : AtlasData Q.phys, A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model} := by
  have localCharts (p : Q.Bridge) : ∃ C : ChartData Q.phys, p∈C.chart.source ∧
      ((C.chart p).val 0=0 ↔ Q.phys p∈frontier (Q.sheet p).model) := by
    by_cases fr : Q.phys p∈frontier (Q.sheet p).model
    · obtain ⟨f,U,op,hx,sf,df,hz,normalBound,germ⟩ := physical_regular_germ F i ν hs tube H hc O I outer inner buf sep Q p fr
      obtain ⟨C,hit,depth⟩ := (Q.sheet p).chart_at_regular_germ Q.pos Q.continuous_phys f U op hx sf df hz germ
      exact ⟨C,hit,iff_of_true depth fr⟩
    · have hi : Q.phys p∈interior (Q.sheet p).model := by
        by_contra h
        exact fr ⟨subset_closure (Q.phys_mem_sheet_model p),h⟩
      obtain ⟨C,hit,depth⟩ := (Q.sheet p).chart_at_interior Q.pos Q.continuous_phys hi
      exact ⟨C,hit,iff_of_false depth fr⟩
  choose chart hit boundary using localCharts
  let A : AtlasData Q.phys := ⟨chart,hit⟩
  exact ⟨A,Set.ext (fun p => (A.mem_boundary_iff_localChart_zero p p (hit p)).trans (boundary p))⟩

theorem physical_sheet_submersion (H : TubeData F i ν s b c) (hc : c ≤ 1/64)
    (O I : Bool → SmoothDiskEmbedding d) {R R' : ℝ} (outer : ∀ j, (O j).IsTameBoundary R)
    (inner : ∀ j, (I j).IsTameBoundary R') (buf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    (Q : Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,Wn j b) Rgn (b/1024)) (p : Q.Bridge)
    (fr : Q.phys p∈frontier (Q.sheet p).model) :
    ∃ f : Ambient d → ℝ, ContDiff ℝ ∞ f ∧ (∀ y, fderiv ℝ f y≠0) ∧ f (Q.phys p)=0 ∧
      min (min (R/2) (R'/2)) (c*b/1000)*‖fderiv ℝ (SmoothLevel.normal f) (Q.phys p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(Q.sheet p).model ↔ f z≤0 := by
  obtain ⟨f,U,op,hx,sf,df,hz,normalBound,germ⟩ := physical_regular_germ F i ν hs tube H hc O I outer inner buf sep Q p fr
  obtain ⟨G,sG,hG⟩ := BridgeFrame.compact_extension_on_open op (isCompact_singleton (x:=Q.phys p))
    (singleton_subset_iff.mpr hx) sf
  have eg : G=ᶠ[𝓝 (Q.phys p)] f := by simpa using hG
  obtain ⟨g,sg,sub,eq⟩ := submersion_of_regular_germ G (Q.phys p) sG (by rw [eg.fderiv_eq (𝕜:=ℝ)]; exact df)
  have same := eq.trans eg
  refine ⟨g,sg,sub,same.self_of_nhds.trans hz,by rw [SmoothLevel.fderiv_normal_eq_of_eventuallyEq same]; exact normalBound,?_⟩
  filter_upwards [germ,same] with z hz he using he.symm ▸ hz

end InnerCap
end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.physical_overlap_atlas
