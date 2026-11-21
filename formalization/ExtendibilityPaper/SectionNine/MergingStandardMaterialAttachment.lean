import ExtendibilityPaper.SectionNine.MergingMarkedPhysicalFace
import ExtendibilityPaper.SectionNine.MergingInnerCapFacePair
import ExtendibilityPaper.SectionNine.MergingMaterialCollarWindows
import ExtendibilityPaper.SectionNine.BridgeCapMaterialHandleSide
import ExtendibilityPaper.SectionNine.BridgeCapLocalizedRoundSource
import ExtendibilityPaper.SectionNine.BridgeAttachmentFaceFrontier
import ExtendibilityPaper.SectionNine.BridgePhysicalRoundingWindow
import ExtendibilityPaper.SectionNine.MergingPhysicalOuterLabels
import ExtendibilityPaper.SectionNine.MergingBufferedRetainedSheet
import ExtendibilityPaper.SectionNine.MergingAttachingRimClearance
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! Constructing the two material attaching collars of the merging bridge
from the actual inner disks and rounded tube of the physical recipe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open Set Metric Filter Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall BridgeSpine.CapHandle BridgeSpine.TubeImmersion BridgeSpine.TubeFaces
variable {m : ℕ} [NeZero m]
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
    (hs : 0 < s) (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

omit [NeZero m] in
private theorem inside_face_near {b c ρ : ℝ} (H : TubeData F i ν s b c) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384) (j : Bool) {x : V} (hx : x∈attachingDisk F i ν hs tube j b c) :
    ∀ᶠ y in 𝓝 x, y∈roundedTubeBody F i ν hs tube b c →
      y∈faceBody F i j (b/2) ρ (half_pos H.hb) hρ := by
  obtain ⟨q,hq,rfl⟩ := hx
  have wall := seamWall_nonpos_of_mem_attachingBase F i ν hs tube j H.hb H.hc0 hq
  have win := closedBall_subset_faceWindow F i ν hs tube H j hq.1
    (n:=b/2) (by rw [sub_self,abs_zero]; linarith [H.hb]) (wall.trans (by linarith [H.hb]))
  have localWin : faceWindow F i ν hs tube j b ∈ 𝓝 (F.outerBoundaryMap ν hs tube (b/2) q) :=
    mem_of_superset (closedBall_mem_nhds _ (by linarith [H.hb] : 0 < b/512)) win
  have eq := (faceBody_inter_faceWindow F i ν hs tube H.dim j H.hb H.hbs hρ small).1
  filter_upwards [localWin] with y hy inside
  have rounded := (mem_tube_iff_of_faceWindow F i ν hs tube H j hy).mp inside
  have top : seamTop F outN outTube b y ≤ 0 :=
    (le_smoothMax_left (mul_pos H.hc0 H.hb) _ _).trans rounded
  exact ((Set.ext_iff.mp eq y).mpr ⟨top,hy⟩).1

omit [NeZero m] in
private theorem often_inside_disk (D : SmoothDiskEmbedding (m+1)) (G : Set V) (x : RoundBall.Source (m+1))
    (side : ∀ᶠ y in 𝓝 (D.map x), y∈D.image → y∈G) :
    ∃ᶠ y in 𝓝 x, D.map y∈interior G := by
  obtain ⟨U,covered,op,inU⟩ := _root_.mem_nhds_iff.mp side
  have incl : interior D.image ∩ U ⊆ interior G :=
    interior_maximal (fun y hy => covered hy.2 (interior_subset hy.1)) (isOpen_interior.inter op)
  have dense : x∈closure (D.map ⁻¹' interior D.image) := by
    rw [D.isClosedEmbedding_map.isEmbedding.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset (show interior D.image ⊆ range D.map from interior_subset),D.closure_interior_image]
    exact mem_range_self x
  exact ((mem_closure_iff_frequently.mp dense).and_eventually
    (D.map.contMDiff.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds inU))).mono
    (fun y hy => incl hy)

private theorem erased_at_material_rim {a c : ℝ} (ha : 0 < a) (has : a ≤ s/4) (j : Bool)
    (curv : F.toImmersedRegion.CurvatureBound ν s) (reach : HasReach (F.boundaryMap '' rim i j) s)
    (hc : 0 < c) (hc' : c ≤ 1/32) (e : OpenPartialHomeomorph P V)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    (dom : {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ e.source)
    (face : (fun y => e (0,y)) '' closedBall (0:Ambient m) 1 = attachingDisk F i ν hs tube j (a/8) c)
    (x : Ambient m) (hx : x∈sphere 0 1) :
    closedBall (e (0,x)) (7*a/8) ⊆ (configuration F i a).E := by
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨Φ,hΦ,clear⟩ := parametrized_attaching_rim F i ν hs tube ha has j hd curv reach hc hc'
  let base := attachingChart F i ν hs tube j (a/8)
  have sk : ContDiff ℝ ∞ base := contDiff_attachingChart F i ν hs tube j _
  have dk (v) : Injective (fderiv ℝ (base ∘ Φ) v) := by
    rw [fderiv_comp v (sk.differentiable (by simp) _) (Φ.contDiff.differentiable (by simp) _)]
    exact (fderiv_attachingChart_injective F i ν hs tube curv j (by linarith : 0 < a/8) (by linarith) _).comp
      (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective Φ v).1
  have rank : Module.finrank ℝ (normalHyperplane (capAxis i j)) = Module.finrank ℝ (Ambient m) := by
    rw [finrank_normalHyperplane _ (capAxis_norm i j)]
    simp [Ambient]
  obtain ⟨v,hv,eq⟩ := chart_rim_subset_parametrized_rim e se si dom (base ∘ Φ) (sk.comp Φ.contDiff)
    dk rank (face.trans hΦ.symm) (mem_image_of_mem _ hx)
  exact eq ▸ (clear v hv).2

/-- The same filled end disks determine the rim model of the source and
the buffers used to localize the quantum channel inside the cap patches. -/
def HasPhysicalCapPlacement {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (O I : Bool → SmoothDiskEmbedding (m+1)) : Prop :=
  ∀ j, cthickening (a/5) (capImage F i j) ⊆ (O j).image ∧
    thickening (a/4) (O j).image ⊆ thickening a (capImage F i j) ∧
    (I j).image = faceBody F i j (a/8/2) ρ (by positivity) hρ ∧
    frontier (I j).image = {z | faceFunction F i j (a/8/2) ρ (by positivity) hρ z = a/8/2}

/-- The physical merging recipe supplies a standard attachment with the
actual two attaching disks as its zero sections. Its material collars
agree with the rounded tube immersion on the entire marked face germs. -/
theorem physical_standard_attachment_with_caps {a c ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (sep : ∀ x∈capImage F i false,∀ y∈capImage F i true,s ≤ dist x y)
    (reach : ∀ j, HasReach (F.boundaryMap '' rim i j) s) (hc : 0 < c) (hc' : c ≤ 1/32)
    (spin : Set V) (count : spin.Countable) (hρ : 0 < ρ)
    (smoothing : ρ*(1+mollifierSecondDerivativeConstant (m+1)) ≤ a/262144) :
    ∃ O I : Bool → SmoothDiskEmbedding (m+1), HasPhysicalCapPlacement F i ha hρ O I ∧
    ∃ (D : SmoothDiskEmbedding (m+1))
      (patch : Bool → OpenPartialHomeomorph P V) (S : StandardAttachment O I patch),
      S.Round ∧ D.image=roundedTubeBody F i ν hs tube (a/8) c ∧
      (∀ j, Disjoint (frontier (O j).image) spin ∧ (O j).IsTameBoundary (a/512) ∧
        (I j).IsTameBoundary (a/524288) ∧ thickening (a/8) (I j).image ⊆ (O j).image) ∧
      (∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image, s/2 < dist x y) ∧
      (∀ j, (fun y => patch j (0,y)) '' closedBall (0:Ambient m) 1=attachingDisk F i ν hs tube j (a/8) c) ∧
      (c ≤ 1/128 → ∃ Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube (a/8) c)
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν hs tube j (a/8))
        (⋃ j,faceWindow F i ν hs tube j (a/8))
        (⋃ j,{z | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) (a/8) c z ≤ 0} ∩
          faceWindow F i ν hs tube j (a/8)) (a/8/1024),
        HasMaterialCollar Q (min (a/8/65536) (c*(a/8)/400)) ∧
        MaterialCollar.HasSmoothNormalStrips Q (min (a/8/65536) (c*(a/8)/400))
          (min (min (a/8/64/2) (a/8/65536/2)) (c*(a/8)/1000)) ∧
        MaterialCollar.HasTameMarkedAtlas Q
          (min (min (a/8/64/2) (a/8/65536/2)) (c*(a/8)/1000)) ∧
        HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q) ∧
      (∃ R : RimRounding S, ∀ j y, y∈R.zone → y∈S.capPiece j →
        closedBall ((S.annulus j).symm y) (a/2) ⊆ (configuration F i a).E) ∧
      ∃ (A : V ≃ₘ[ℝ] V) (pole : RoundBall.Boundary (m+1)), ∀ j, ∀ y∈(patch j).source,
        ∀ z : RoundBall.Source (m+1), A z.val=(1+y.1) • (stdCap (facePole pole j) (1/2) y.2).val →
          patch j y=D.map z := by
  let b := a/8
  have hb : 0 < b := by dsimp [b]; positivity
  have hs8 : b ≤ s/8 := by dsimp [b]; linarith
  have H : TubeData F i ν s b c := ⟨by have := NeZero.pos m; omega,curv,hb,by linarith,hc,hc',sep,reach⟩
  have small : ρ ≤ b/2/16384 := by
    have mul := mul_nonneg hρ.le (NNReal.coe_nonneg (mollifierSecondDerivativeConstant (m+1)))
    dsimp [b]; linarith
  obtain ⟨_,_,O,I,hO,apart,hI⟩ := exists_cap_annulus_face_disks F i ha has ⟨hs,ν,curv,tube⟩ reach sep spin count hρ smoothing
  obtain ⟨D,im,f,sm,inj,reg,face,disj⟩ := roundedTubeBody_disk_with_marked_faces F i ν hs tube curv hb hs8 hc hc' sep reach
  let pole := RoundBall.boundaryBasepoint (m+1)
  have nested (j) : (I j).image⊆interior (O j).image :=
    (self_subset_thickening hb _).trans (interior_maximal (hI j).2.2.2.2 isOpen_thickening)
  have onFace (j) (x : RoundBall.Source m) : D.boundaryMap (f j x)∈attachingDisk F i ν hs tube j b c :=
    face j ▸ mem_image_of_mem _ (mem_range_self x)
  have front (j) (x : RoundBall.Source m) : D.map (RoundBall.boundaryInclusion _ (f j x))∈frontier (I j).image := by
    rw [(hI j).2.2.1]
    exact attachingDisk_subset_face_level F i ν hs tube H.dim j hb H.hbs hc hρ small (onFace j x)
  have inside (j) : ∃ w∈interior (range (f j)), ∃ᶠ z in 𝓝 (RoundBall.boundaryInclusion (m+1) w), D.map z∈interior (I j).image := by
    obtain ⟨w,hw⟩ := marked_face_interior_nonempty f sm inj reg disj pole j
    obtain ⟨x,hx⟩ := interior_subset hw
    refine ⟨w,hw,often_inside_disk D _ _ ?_⟩
    rw [im,(hI j).1,←hx]
    exact inside_face_near F i ν hs tube H hρ small j (onFace j x)
  obtain ⟨A,φ,patch,_,_,rad,faces,germs,faceSource,patchSmooth,patchInv,_,_,S,hS⟩ := handle_standard_attachment O I nested D.map D.map.contMDiff D.differential_injective
    f sm inj reg disj (by norm_num : (0:ℝ) < 1/2) (by norm_num) (fun j => D.boundaryMap_injective.comp (inj j)) pole front inside
  have marks (j) : (fun y => patch j (0,y)) '' closedBall (0:Ambient m) 1 = attachingDisk F i ν hs tube j b c := by
    rw [←face j]
    have eval (x : Ambient m) (hx : x∈closedBall 0 1) (w : RoundBall.Boundary (m+1))
        (e : φ w=stdCap (facePole pole j) (1/2) x) : patch j (0,x)=D.boundaryMap w := by
      apply germs j (0,x) (faceSource j ⟨rfl,hx⟩) (RoundBall.boundaryInclusion _ w)
      simpa only [RoundBall.boundaryInclusion,one_smul,add_zero,e] using rad w (r:=1) (by norm_num)
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨w,hw,eq⟩ := (faces j).symm ▸ mem_image_of_mem (stdCap (facePole pole j) (1/2)) hx
      exact ⟨w,hw,(eval x hx w eq).symm⟩
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨x,hx,eq⟩ := faces j ▸ mem_image_of_mem φ hw
      exact ⟨x,hx,eval x hx w eq.symm⟩
  refine ⟨O,I,fun j => ⟨(hO j).2.2.2.2.1,(hO j).2.2.2.2.2,(hI j).1,(hI j).2.2.1⟩,
    D,patch,S,hS,im,fun j => ⟨(hO j).2.2.1,(hO j).2.1,(hI j).2.1,(hI j).2.2.2.2⟩,apart,marks,?_,?_,A,pole,germs⟩
  · intro hcSmall
    have separated : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y := by
      intro x hx y hy
      have width : 0 < a/4 := by linarith
      have far := apart x (self_subset_thickening width _ hx) y (self_subset_thickening width _ hy)
      dsimp [b]; linarith
    have disjO : Disjoint (O false).image (O true).image := Set.disjoint_left.mpr fun {x} hx hy =>
      (not_lt_of_ge hb.le) (dist_self x ▸ separated x hx x hy)
    have buffer (j) := (cthickening_mono (by dsimp [b]; linarith : b ≤ a/5) _).trans (hO j).2.2.2.2.1
    let Q := two_physical_windows F i ν hs tube H hcSmall hρ small O I disjO buffer
      (fun j => (hI j).1) (fun j => (hI j).2.2.1)
    have hc64 : c ≤ 1/64 := by linarith
    have outer (j) : (O j).IsTameBoundary (b/64) := by
      simpa only [b,div_div,show (8:ℝ)*64=512 by norm_num] using (hO j).2.1
    have inner (j) : (I j).IsTameBoundary (b/65536) := by
      simpa only [b,div_div,show (8:ℝ)*65536=524288 by norm_num] using (hI j).2.1
    have shellBuf j := (hI j).2.2.2.2
    have collar := physical_overlap_collar F i ν hs tube H hc64 O I outer inner shellBuf separated Q
    obtain ⟨A,edge⟩ := physical_overlap_atlas F i ν hs tube H hc64 O I outer inner shellBuf separated Q
    refine ⟨Q,collar,?_⟩
    obtain ⟨M,eq,_⟩ := collar
    have scale : 0 < min (min (b/64/2) (b/65536/2)) (c*b/1000) := by positivity
    have fit : min (min (b/64/2) (b/65536/2)) (c*b/1000) < min (b/65536) (c*b/400) := by
      apply lt_min
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith : b/65536/2 < b/65536)
      · exact (min_le_right _ _).trans_lt (by linarith [mul_pos hc hb])
    have step : 2*min (b/65536) (c*b/400) ≤ b/1024 := by linarith [min_le_left (b/65536) (c*b/400)]
    have level := physical_sheet_submersion F i ν hs tube H hc64 O I outer inner shellBuf separated Q
    obtain ⟨A',edge',tame⟩ := MaterialCollar.tame_atlas_of_sheets Q A edge M eq step scale fit level
    have win : (⋃ j,faceWindow F i ν hs tube j b) ⊆ ⋃ j,interior (O j).image := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨j,interior_maximal ((thickening_subset_cthickening b _).trans (buffer j))
        isOpen_thickening (faceWindow_subset_thickening F i ν hs tube j hb hj)⟩
    exact ⟨MaterialCollar.smooth_strips_of_sheets Q A edge M eq step scale.le level,
      ⟨A',edge',MaterialCollar.physical_outer_labels Q A' edge' hb shellBuf separated win,
      by
        change min (min (b/64/2) (b/65536/2)) (c*b/1000)/2 ≤ 2*(b/1024)
        linarith only [fit,step,scale],
      fun j => (outer j).mono scale (((min_le_left _ _).trans (min_le_left _ _)).trans
        (by linarith : b/64/2 ≤ b/64)),tame⟩,
      buffered_retained_sheet F i ν hs tube O I H Q (by dsimp [b]; linarith) has hρ small
        (fun j => (hI j).1) win nested disjO⟩
  let U := ⋃ (j : Bool) (x : Ambient m) (_ : x∈sphere 0 1), ball (patch j (0,x)) (a/4)
  have op : IsOpen U := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_iUnion fun _ => isOpen_ball))
  have within (j) (x : Ambient m) (hx : x∈sphere 0 1) : patch j (0,x)∈U :=
    mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_ball_self (by linarith)⟩⟩⟩
  obtain ⟨R,safe⟩ := RimRounding.exists_in_physical_window hS U op within
  refine ⟨R,?_⟩
  intro j y hy cap z hz
  obtain ⟨l,hit⟩ := mem_iUnion.mp (safe j y hy cap)
  obtain ⟨x,inB⟩ := mem_iUnion.mp hit
  obtain ⟨hx,near⟩ := mem_iUnion.mp inB
  apply erased_at_material_rim F i ν hs tube ha has l curv (reach l) hc hc' (patch l)
    (patchSmooth l) (patchInv l) (faceSource l) (marks l) x hx
  have h₁ : dist z ((S.annulus j).symm y) ≤ a/2 := hz
  have h₂ : dist ((S.annulus j).symm y) (patch l (0,x)) < a/4 := near
  change dist z (patch l (0,x)) ≤ 7*a/8
  linarith [dist_triangle z ((S.annulus j).symm y) (patch l (0,x))]

/-- The standard material attachment, with the marked face germs and
the native smooth and metric data of the quotient. -/
theorem physical_standard_attachment {a c ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (sep : ∀ x∈capImage F i false,∀ y∈capImage F i true,s ≤ dist x y)
    (reach : ∀ j, HasReach (F.boundaryMap '' rim i j) s) (hc : 0 < c) (hc' : c ≤ 1/32)
    (spin : Set V) (count : spin.Countable) (hρ : 0 < ρ)
    (smoothing : ρ*(1+mollifierSecondDerivativeConstant (m+1)) ≤ a/262144) :
    ∃ (O I : Bool → SmoothDiskEmbedding (m+1)) (D : SmoothDiskEmbedding (m+1))
      (patch : Bool → OpenPartialHomeomorph P V) (S : StandardAttachment O I patch),
      S.Round ∧ D.image=roundedTubeBody F i ν hs tube (a/8) c ∧
      (∀ j, Disjoint (frontier (O j).image) spin ∧ (O j).IsTameBoundary (a/512) ∧
        (I j).IsTameBoundary (a/524288) ∧ thickening (a/8) (I j).image ⊆ (O j).image) ∧
      (∀ x∈thickening (a/4) (O false).image, ∀ y∈thickening (a/4) (O true).image, s/2 < dist x y) ∧
      (∀ j, (fun y => patch j (0,y)) '' closedBall (0:Ambient m) 1=attachingDisk F i ν hs tube j (a/8) c) ∧
      (c ≤ 1/128 → ∃ Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube (a/8) c)
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν hs tube j (a/8))
        (⋃ j,faceWindow F i ν hs tube j (a/8))
        (⋃ j,{z | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) (a/8) c z ≤ 0} ∩
          faceWindow F i ν hs tube j (a/8)) (a/8/1024),
        HasMaterialCollar Q (min (a/8/65536) (c*(a/8)/400)) ∧
        MaterialCollar.HasSmoothNormalStrips Q (min (a/8/65536) (c*(a/8)/400))
          (min (min (a/8/64/2) (a/8/65536/2)) (c*(a/8)/1000)) ∧
        MaterialCollar.HasTameMarkedAtlas Q
          (min (min (a/8/64/2) (a/8/65536/2)) (c*(a/8)/1000)) ∧
        HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q) ∧
      (∃ R : RimRounding S, ∀ j y, y∈R.zone → y∈S.capPiece j →
        closedBall ((S.annulus j).symm y) (a/2) ⊆ (configuration F i a).E) ∧
      ∃ (A : V ≃ₘ[ℝ] V) (pole : RoundBall.Boundary (m+1)), ∀ j, ∀ y∈(patch j).source,
        ∀ z : RoundBall.Source (m+1), A z.val=(1+y.1) • (stdCap (facePole pole j) (1/2) y.2).val →
          patch j y=D.map z := by
  obtain ⟨O,I,_,attachment⟩ := physical_standard_attachment_with_caps F i ν hs tube ha has
    curv sep reach hc hc' spin count hρ smoothing
  exact ⟨O,I,attachment⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.physical_standard_attachment
