import ExtendibilityPaper.SectionNine.MergingRoundedMaterialParam
import ExtendibilityPaper.SectionNine.MergingFixedCutCollar
import ExtendibilityPaper.SectionNine.MergingCutReassembly

/-! The product collars across the two cuts are lifted to the native
material of the merging bridge on tube occurrences. For a height between
the rounding strip and the collar width, the closed cylinder between the
two slices of that height has its lower face on the rounded middle and its
upper face on the rounded shell of its end, and the rounded middle, the two
rounded shells and the two closed cylinders cover the bridge. A cylinder
overlaps the rounded pieces next to its faces; nothing is trimmed here. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A closed ball times an open interval has unique differentials. -/
theorem uniqueDiffOn_closedBall_prod_Ioo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0<R) (lo hi : ℝ) : UniqueDiffOn ℝ (closedBall (0 : V) R ×ˢ Ioo lo hi) :=
  (uniqueDiffOn_convex (convex_closedBall 0 R)
    (by rw [interior_closedBall _ hR.ne']; exact ⟨0,mem_ball_self hR⟩)).prod isOpen_Ioo.uniqueDiffOn

section Lift
variable {T S K Wn Rg : Set (Ambient d)} {r : ℝ} (Q : MaterialCollar.Overlap T S K Wn Rg r)
    {X : Type*} (Φ : X → Ambient d) (base : ↥T)

open Classical in
/-- The tube occurrence of a physical map with values in the tube. Where
the value is not in the tube the base occurrence is returned. -/
def tubeLift (p : X) : Q.Bridge :=
  if h : Φ p∈T then Q.tubePoint ⟨Φ p,h⟩ else Q.tubePoint base

variable {Q Φ base}

theorem tubeLift_of_mem {p : X} (h : Φ p∈T) : tubeLift Q Φ base p=Q.tubePoint ⟨Φ p,h⟩ := by
  simp only [tubeLift,h,↓reduceDIte]

theorem tubeLift_mem_range (p : X) : tubeLift Q Φ base p∈range Q.tubePoint := by
  unfold tubeLift
  split_ifs with h
  · exact mem_range_self _
  · exact mem_range_self _

theorem phys_tubeLift {p : X} (h : Φ p∈T) : Q.phys (tubeLift Q Φ base p)=Φ p := by
  rw [tubeLift_of_mem h]
  rfl

theorem tubeLift_injOn {D : Set X} (inT : ∀ p∈D, Φ p∈T) (inj : InjOn Φ D) :
    InjOn (tubeLift Q Φ base) D := fun p hp q hq eq =>
  inj hp hq ((phys_tubeLift (inT p hp)).symm.trans
    ((congrArg Q.phys eq).trans (phys_tubeLift (inT q hq))))

theorem tubeLift_continuousOn [TopologicalSpace X] {D : Set X} (inT : ∀ p∈D, Φ p∈T)
    (cont : ContinuousOn Φ D) : ContinuousOn (tubeLift Q Φ base) D := by
  rw [continuousOn_iff_continuous_domRestrict]
  have eq : D.domRestrict (tubeLift Q Φ base)=
      Q.tubePoint ∘ fun p : ↥D => (⟨Φ p.val,inT p.val p.property⟩ : ↥T) := by
    funext p
    exact tubeLift_of_mem (inT p.val p.property)
  rw [eq]
  exact Q.continuous_tubePoint.comp
    ((continuousOn_iff_continuous_domRestrict.mp cont).subtype_mk _)

/-- A physical map that is smooth near a set and has its values in the tube
there lifts to a map that is smooth on that set in every native atlas. -/
theorem tubeLift_contMDiffOn (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ψ : V → Ambient d} {D U : Set V}
    (op : IsOpen U) (sub : D⊆U) (sm : ContDiffOn ℝ ∞ Ψ U) (inT : ∀ p∈D, Ψ p∈T) :
    letI := A.chartedSpace
    ContMDiffOn 𝓘(ℝ,V) (𝓡∂ d) ∞ (tubeLift Q Ψ base) D := by
  let := A.chartedSpace
  intro p hp
  have cont := tubeLift_continuousOn (Q:=Q) (base:=base) inT (sm.continuousOn.mono sub)
  apply A.contMDiffWithinAt_of_physical (cont p hp)
  have amb : ContMDiffWithinAt 𝓘(ℝ,V) (𝓡 d) ∞ Ψ D p :=
    ((sm.contDiffAt (op.mem_nhds (sub hp))).contMDiffAt).contMDiffWithinAt
  exact amb.congr (fun q hq => phys_tubeLift (inT q hq)) (phys_tubeLift (inT p hp))

/-- The lift of a physical immersion has injective differential within any
set of unique differentiability on which it takes values in the tube. -/
theorem tubeLift_mfderivWithin_injective (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ψ : V → Ambient d} {D U : Set V}
    (op : IsOpen U) (sub : D⊆U) (sm : ContDiffOn ℝ ∞ Ψ U) (inT : ∀ p∈D, Ψ p∈T)
    (uniq : UniqueDiffOn ℝ D) {p : V} (hp : p∈D) (reg : Injective (fderiv ℝ Ψ p)) :
    letI := A.chartedSpace
    Injective (mfderivWithin 𝓘(ℝ,V) (𝓡∂ d) (tubeLift Q Ψ base) D p) := by
  let := A.chartedSpace
  let f := tubeLift Q Ψ base
  have fs : MDifferentiableWithinAt 𝓘(ℝ,V) (𝓡∂ d) f D p :=
    (tubeLift_contMDiffOn (base:=base) A op sub sm inT p hp).mdifferentiableWithinAt (by simp)
  have ps : MDifferentiableAt (𝓡∂ d) (𝓡 d) Q.phys (f p) :=
    (A.contMDiff_physical A.continuous_physical).mdifferentiableAt (by simp)
  have um : UniqueMDiffWithinAt 𝓘(ℝ,V) D p := (uniq p hp).uniqueMDiffWithinAt
  have comp := mfderiv_comp_mfderivWithin p ps fs um
  have flat : HasFDerivWithinAt (Q.phys ∘ f) (fderiv ℝ Ψ p) D p :=
    (((sm.contDiffAt (op.mem_nhds (sub hp))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).congr
      (fun q hq => phys_tubeLift (inT q hq)) (phys_tubeLift (inT p hp))
  have amb : HasMFDerivWithinAt 𝓘(ℝ,V) (𝓡 d) (Q.phys ∘ f) D p (fderiv ℝ Ψ p) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr flat
  have key := (amb.mfderivWithin um).symm.trans comp
  intro u w h
  apply reg
  have eu := congrArg (fun L => L u) key
  have ew := congrArg (fun L => L w) key
  exact eu.trans ((congrArg (mfderiv (𝓡∂ d) (𝓡 d) Q.phys (f p)) h).trans ew.symm)

end Lift

variable (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r η δ : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding d)
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "ends" => raisedEndCaps F i ν hs tube b
set_option quotPrecheck false in
local notation "E" => fun j => physicalCutEnd F i ν hs tube j (O j).image (I j).image b c
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b)
      (⋃ j,{x | reentrantTrench F (F.outwardNormal ν hs tube) (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x≤0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "endPiece" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends))
set_option quotPrecheck false in
local notation "midPiece" => (Q.tubePoint '' (Subtype.val ⁻¹' centralCutRegion F i ν hs tube b))

/-- The two native cylinders across the cuts, between the slices of heights
`-δ` and `δ` of collars of width `η`. Every value on the collar is a tube
occurrence over the collar map. The lower face is on the rounded middle and
the upper face on the rounded shell of the same end. The rounded middle,
the rounded shells and the closed cylinders cover the bridge. -/
structure NativeCutCover (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) (η δ : ℝ) (R : Bool → ℝ)
    (Φ : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Ambient d)
    (mid : RoundBall.Source d → Q.Bridge) (ann : Bool → RoundAnnulus.Source d → Q.Bridge)
    (cyl : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Q.Bridge) : Prop where
  /-- On the whole collar the values are tube occurrences over the collar map. -/
  tube_sheet : ∀ j, ∀ p∈closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η,
    cyl j p∈range Q.tubePoint ∧ Q.phys (cyl j p)=Φ j p
  /-- Smoothness on the closed disk times the open interval. -/
  smooth : letI := A.chartedSpace
    ∀ j, ContMDiffOn 𝓘(ℝ,normalHyperplane (capAxis i j) × ℝ) (𝓡∂ d) ∞ (cyl j)
      (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η)
  /-- The differential within the collar is injective. -/
  regular : letI := A.chartedSpace
    ∀ j, ∀ p∈closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η,
      Injective (mfderivWithin 𝓘(ℝ,normalHyperplane (capAxis i j) × ℝ) (𝓡∂ d) (cyl j)
        (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η) p)
  injOn : ∀ j, InjOn (cyl j) (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η)
  /-- The closed cylinder is a closed embedding of the compact product. -/
  embedding : ∀ j, IsClosedEmbedding
    ((closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Icc (-δ) δ).domRestrict (cyl j))
  /-- Below the cut the collar is on the original closed middle. -/
  lower_half : ∀ j, ∀ v∈closedBall (0 : normalHyperplane (capAxis i j)) (R j), ∀ t∈Ioo (-η) η,
    t≤0 → cyl j (v,t)∈midPiece
  /-- Above the cut the collar is on the original closed end. -/
  upper_half : ∀ j, ∀ v∈closedBall (0 : normalHyperplane (capAxis i j)) (R j), ∀ t∈Ioo (-η) η,
    0≤t → cyl j (v,t)∈endPiece ∩ Q.phys ⁻¹' (O j).image
  lower_face : ∀ j, cyl j '' (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ {-δ})⊆
    range mid
  upper_face : ∀ j, cyl j '' (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ {δ})⊆
    range (ann j)
  disjoint : Disjoint
    (cyl false '' (closedBall (0 : normalHyperplane (capAxis i false)) (R false) ×ˢ Icc (-δ) δ))
    (cyl true '' (closedBall (0 : normalHyperplane (capAxis i true)) (R true) ×ˢ Icc (-δ) δ))
  cover : (range mid ∪ ⋃ j, range (ann j)) ∪
    ⋃ j, cyl j '' (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Icc (-δ) δ)=univ

include H in
/-- Collars wider than the height `δ`, which is at least the rounding strip
`2·c·b`, give the two native cylinders and the cover of the bridge by them
and the rounded pieces. Coincidences of physical points on different sheets
are excluded by the gluing formula on the tube sheet and by the embedding
of the original closed ends. -/
theorem nativeCutCover_of_collars (hρ : 0<ρ) (small : ρ≤b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j)⊆(O j).image)
    (shellBuf : ∀ j, thickening b (I j).image⊆(O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    {Dm : SmoothDiskEmbedding d} {D : Bool → SmoothDiskEmbedding d}
    {g : Bool → RoundAnnulus.Source d → Ambient d} {mid : RoundBall.Source d → Q.Bridge}
    {ann : Bool → RoundAnnulus.Source d → Q.Bridge}
    (hm : MiddleRounding F i ν hs tube b c Dm.image)
    (hD : ∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image)
    (P : RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann)
    {R : Bool → ℝ} {Φ : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (hR : ∀ j, 0<R j) (C : ∀ j, CutCollar F i ν hs tube j b c η (R j) (Φ j)) (hη : η≤b/32)
    (strip : 2*(c*b)≤δ) (hδ : δ<η) :
    ∃ cyl : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Q.Bridge,
      NativeCutCover F i ν hs tube O I Q A η δ R Φ mid ann cyl := by
  have hb := H.hb
  have bs := H.hbs
  have he : 0<2*(c*b) := by linarith [mul_pos H.hc0 hb]
  have hδ0 : 0<δ := by linarith
  have hη0 : 0<η := by linarith
  have nested (j : Bool) : (I j).image⊆(O j).image := (self_subset_thickening hb _).trans (shellBuf j)
  have emb := cut_ends_embedded F i ν hs tube O I H hρ small image nested apart Q
  obtain ⟨pieces,_,cover⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  have midDefect := MiddleDefect.of_lost F i ν hs tube hm.lost
  have endDefect (j : Bool) := (hD j).endDefect F i ν hs tube
  have slabEnd (j : Bool) : T ∩ cutEndSlab F i ν hs tube j b⊆E j := fun x hx => Or.inr hx
  -- membership facts on the collars
  have inT (j : Bool) : ∀ p∈closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η,
      Φ j p∈T := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    exact ((C j).over_cap F i ν hs tube hv ht).choose_spec.2.2
  have closedSub (j : Bool) : closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Icc (-δ) δ⊆
      closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η :=
    prod_mono_right (Icc_subset_Ioo (by linarith) hδ)
  have wide (j : Bool) : closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η⊆
      univ ×ˢ Ioo (-η) η := prod_mono_left (subset_univ _)
  have origin (j : Bool) : ((0 : normalHyperplane (capAxis i j)),(0:ℝ))∈
      closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η := by
    exact ⟨mem_closedBall_self (hR j).le,by linarith,hη0⟩
  let base (j : Bool) : ↥T := ⟨Φ j (0,0),inT j _ (origin j)⟩
  let cyl (j : Bool) (p : normalHyperplane (capAxis i j) × ℝ) : Q.Bridge :=
    tubeLift Q (Φ j) (base j) p
  have value (j : Bool) {p : normalHyperplane (capAxis i j) × ℝ}
      (hp : p∈closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η) :
      cyl j p=Q.tubePoint ⟨Φ j p,inT j p hp⟩ := tubeLift_of_mem (inT j p hp)
  -- occurrences on the rounded pieces
  have onMiddle (t : ↥T) (ht : t.val∈Dm.image) : Q.tubePoint t∈range mid := by
    obtain ⟨x,hx⟩ := ht
    obtain ⟨u,_,eq⟩ := P.middle.occurrence x
    have val : u.val=Dm.map x := (congrArg Q.phys eq).trans (P.middle.physical x)
    have same : u=t := Subtype.ext (val.trans hx)
    exact ⟨x,eq.symm.trans (congrArg Q.tubePoint same)⟩
  have onShell (j : Bool) (p : Q.Bridge) (hp : p∈endPiece)
      (kept : Q.phys p∈(O j).image \ interior (D j).image) : p∈range (ann j) := by
    obtain ⟨x,hx⟩ := (P.shell_image j).symm ▸ kept
    have same : (⟨ann j x,((P.shell j).occurrence x).1⟩ : ↥endPiece)=⟨p,hp⟩ :=
      emb.injective (((P.shell j).physical x).trans hx)
    exact ⟨x,congrArg Subtype.val same⟩
  have upperEnd (j : Bool) {v : normalHyperplane (capAxis i j)} (hv : v∈closedBall 0 (R j))
      {t : ℝ} (ht : t∈Ioo (-η) η) (pos : 0≤t) :
      cyl j (v,t)∈endPiece ∧ Φ j (v,t)∈E j := by
    have hT := inT j (v,t) ⟨hv,ht⟩
    have raised := ((C j).ends v hv t ht).mpr pos
    obtain ⟨q,hq,eq,_⟩ := (C j).over_cap F i ν hs tube hv ht
    refine ⟨?_,?_⟩
    · rw [value j (p:=(v,t)) ⟨hv,ht⟩]
      exact Or.inr ⟨⟨Φ j (v,t),hT⟩,raised.2,rfl⟩
    exact slabEnd j ⟨hT,(q,7*b/16+t),⟨hq,⟨by linarith,by linarith [ht.2]⟩⟩,eq⟩
  have faces (j : Bool) := (C j).pushed_faces F i ν hs tube H hη he strip hδ midDefect
    (slabEnd j) (endDefect j)
  have uniq (j : Bool) : UniqueDiffOn ℝ
      (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η) :=
    uniqueDiffOn_closedBall_prod_Ioo (hR j) _ _
  refine ⟨cyl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j p hp
    exact ⟨tubeLift_mem_range p,phys_tubeLift (inT j p hp)⟩
  · intro j
    exact tubeLift_contMDiffOn A (isOpen_univ.prod isOpen_Ioo) (wide j) (C j).smooth (inT j)
  · intro j p hp
    exact tubeLift_mfderivWithin_injective A (isOpen_univ.prod isOpen_Ioo) (wide j) (C j).smooth
      (inT j) (uniq j) hp ((C j).immersion p.1 p.2 hp.2)
  · intro j
    exact tubeLift_injOn (inT j) ((C j).injOn.mono (wide j))
  · intro j
    have compact : CompactSpace ↥(closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ
        Icc (-δ) δ) :=
      isCompact_iff_compactSpace.mp ((isCompact_closedBall 0 (R j)).prod isCompact_Icc)
    have cont : ContinuousOn (cyl j) (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ
        Icc (-δ) δ) :=
      tubeLift_continuousOn (fun p hp => inT j p (closedSub j hp))
        ((C j).smooth.continuousOn.mono ((closedSub j).trans (wide j)))
    exact (continuousOn_iff_continuous_domRestrict.mp cont).isClosedEmbedding
      ((injOn_iff_injective.mp ((tubeLift_injOn (inT j)
        ((C j).injOn.mono (wide j))).mono (closedSub j))))
  · intro j v hv t ht neg
    have central := ((C j).middle v hv t ht).mpr neg
    rw [value j (p:=(v,t)) ⟨hv,ht⟩]
    exact ⟨⟨Φ j (v,t),central.1⟩,central.2,rfl⟩
  · intro j v hv t ht pos
    obtain ⟨occ,phys⟩ := upperEnd j hv ht pos
    refine ⟨occ,?_⟩
    change Q.phys (cyl j (v,t))∈(O j).image
    rw [phys_tubeLift (inT j (v,t) ⟨hv,ht⟩)]
    exact physicalCutEnd_subset_outer F i ν hs tube H O I buf j phys
  · rintro j _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t= -δ := ht
    have hp : (v,-δ)∈closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ Ioo (-η) η :=
      ⟨hv,by linarith,by linarith⟩
    rw [value j (p:=(v,-δ)) hp]
    exact onMiddle _ ((faces j).1 ⟨(v,-δ),⟨hv,rfl⟩,rfl⟩)
  · rintro j _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t=δ := ht
    have tin : t∈Ioo (-η) η := ⟨by linarith,hδ⟩
    apply onShell j _ (upperEnd j hv tin hδ0.le).1
    rw [phys_tubeLift (inT j (v,t) ⟨hv,tin⟩)]
    exact (faces j).2.1 ⟨(v,t),⟨hv,rfl⟩,rfl⟩
  · apply disjoint_left.mpr
    rintro _ ⟨⟨v,t⟩,hp,rfl⟩ ⟨⟨w,u⟩,hq,eq⟩
    have hp' := closedSub false hp
    have hq' := closedSub true hq
    have same : Φ true (w,u)=Φ false (v,t) :=
      (phys_tubeLift (inT true _ hq')).symm.trans
        ((congrArg Q.phys eq).trans (phys_tubeLift (inT false _ hp')))
    obtain ⟨q,hq0,eq0,_⟩ := (C false).over_cap F i ν hs tube hp'.1 hp'.2
    obtain ⟨q',hq1,eq1,_⟩ := (C true).over_cap F i ν hs tube hq'.1 hq'.2
    have inside {n : ℝ} (hn : n∈Ioo (-η) η) : 7*b/16+n∈Ioo (-s) s :=
      ⟨by linarith [hn.1],by linarith [hn.2]⟩
    have pair := outTube (show (q,7*b/16+t)∈(univ : Set (Boundary d)) ×ˢ Ioo (-s) s from
      ⟨trivial,inside hp'.2⟩) (show (q',7*b/16+u)∈(univ : Set (Boundary d)) ×ˢ Ioo (-s) s from
      ⟨trivial,inside hq'.2⟩) (eq0.trans (same.symm.trans eq1.symm))
    have one : q=q' := congrArg Prod.fst pair
    have low : q.val i≤ -(1:ℝ)/2 := hq0
    have high : (1:ℝ)/2≤q.val i := one ▸ hq1
    linarith
  · apply eq_univ_of_forall
    intro p
    have all : p∈midPiece ∪ ((endPiece ∩ Q.phys ⁻¹' (O false).image) ∪
        (endPiece ∩ Q.phys ⁻¹' (O true).image)) := cover ▸ mem_univ p
    have fromEnd (j : Bool) (hp : p∈endPiece ∩ Q.phys ⁻¹' (O j).image) :
        p∈range (ann j) ∨ p∈cyl j '' (closedBall (0 : normalHyperplane (capAxis i j)) (R j) ×ˢ
          Icc (-δ) δ) := by
      by_cases kept : Q.phys p∈(O j).image \ interior (D j).image
      · exact Or.inl (onShell j p hp.1 kept)
      right
      have phys : Q.phys p∈E j := (pieces j).2.1 ▸ mem_image_of_mem Q.phys hp
      obtain ⟨⟨v,t⟩,⟨hv,ht⟩,eq⟩ := (C j).end_defect_subset F i ν hs tube H hη (strip.trans hδ.le)
        (endDefect j) ⟨phys,kept⟩
      have tin : t∈Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have occ := (upperEnd j hv tin ht.1).1
      have same : (⟨cyl j (v,t),occ⟩ : ↥endPiece)=⟨p,hp.1⟩ :=
        emb.injective ((phys_tubeLift (inT j (v,t) ⟨hv,tin⟩)).trans eq)
      exact ⟨(v,t),⟨hv,by linarith [ht.1],by linarith [ht.2]⟩,congrArg Subtype.val same⟩
    rcases all with ⟨t,ht,rfl⟩|hf|ht
    · by_cases kept : t.val∈Dm.image
      · exact Or.inl (Or.inl (onMiddle t kept))
      obtain ⟨k,⟨v,τ⟩,⟨hv,hτ⟩,eq⟩ := mem_iUnion.mp (middle_defect_subset F i ν hs tube C
        (strip.trans hδ.le) midDefect ⟨⟨t.property,ht⟩,kept⟩)
      have τin : τ∈Ioo (-η) η := ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
      refine Or.inr (mem_iUnion.mpr ⟨k,(v,τ),⟨hv,by linarith [hτ.1],by linarith [hτ.2]⟩,?_⟩)
      rw [value k (p:=(v,τ)) ⟨hv,τin⟩]
      exact congrArg Q.tubePoint (Subtype.ext eq)
    · rcases fromEnd false hf with h|h
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨false,h⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨false,h⟩)
    · rcases fromEnd true ht with h|h
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨true,h⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨true,h⟩)

include H in
/-- The cover on the original scale. The collars have the fixed width
`b/32`, the rounding strip `2·c·b` is at most `b/64` for every `c≤1/128`,
and the cylinders are cut at the fixed height `3·b/128` between them. No
smallness of `c` beyond the standing bound is used. -/
theorem exists_native_cut_cover (hb8 : b ≤ s/8) (hc : c≤1/128) (hρ : 0<ρ)
    (small : ρ≤b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j)⊆(O j).image)
    (shellBuf : ∀ j, thickening b (I j).image⊆(O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image={z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z=b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    ∃ (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
      (g : Bool → RoundAnnulus.Source d → Ambient d) (mid : RoundBall.Source d → Q.Bridge)
      (ann : Bool → RoundAnnulus.Source d → Q.Bridge) (R : Bool → ℝ)
      (Φ : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Ambient d)
      (cyl : ∀ j : Bool, normalHyperplane (capAxis i j) × ℝ → Q.Bridge),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann ∧
      (∀ j, 0<R j ∧ ContDiff ℝ ∞ (Φ j) ∧ CutCollar F i ν hs tube j b c (b/32) (R j) (Φ j) ∧
        Φ j '' (closedBall 0 (R j) ×ˢ {0})=attachingDisk F i ν hs tube j (7*b/8) (11/784)) ∧
      NativeCutCover F i ν hs tube O I Q A (b/32) (3*b/128) R Φ mid ann cyl := by
  have hb := H.hb
  have cb : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨Dm,D,g,mid,ann,hm,hD,P⟩ := exists_rounded_material_param F i ν hs tube H O I Q hb8 hc
    hρ small buf shellBuf apart image front A
  have collars (j : Bool) := exists_fixed_cut_collar_disk F i ν hs tube H j
  choose R hR Φ hΦ C disk using collars
  obtain ⟨cyl,cover⟩ := nativeCutCover_of_collars F i ν hs tube H O I Q hρ small buf shellBuf
    apart image A hm hD P hR C le_rfl (by linarith : 2*(c*b)≤3*b/128) (by linarith)
  exact ⟨Dm,D,g,mid,ann,R,Φ,cyl,hm,hD,P,fun j => ⟨hR j,hΦ j,C j,disk j⟩,cover⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tubeLift_contMDiffOn
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tubeLift_mfderivWithin_injective
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_cut_cover
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeCutCover_of_collars
