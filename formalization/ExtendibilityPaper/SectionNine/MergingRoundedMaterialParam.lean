import ExtendibilityPaper.SectionNine.MergingEndRoundingComparison
import ExtendibilityPaper.SectionNine.MergingCentralRounding
import ExtendibilityPaper.SectionNine.MergingCutMaterialPieces
import ExtendibilityPaper.SectionNine.RoundShellStraighteningConfined
import ExtendibilityPaper.Geometry.RoundAnnulusTame
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-! The rounded middle disk and the two rounded end shells are smoothly
embedded in the native material atlas of the merging bridge. The standard
closed disk parametrizes the middle on tube occurrences, and each standard
round annulus parametrizes the shell between an outer disk and its rounded
filling on the occurrences of the corresponding closed end. The rounded
pieces do not cover the bridge. The uncovered material is over two explicit
strips at the cutting rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d]

/-- A smooth closed embedding into the material atlas with a prescribed
physical parametrization, all of whose values are occurrences in `S`. -/
structure MaterialPiece {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    (A : ImmersedHalfSpaceAtlas.AtlasData phys) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] (g : M → Ambient d) (S : Set X) (f : M → X) : Prop where
  smooth : letI := A.chartedSpace; ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ f
  embedding : IsClosedEmbedding f
  physical : ∀ x, phys (f x)=g x
  occurrence : ∀ x, f x∈S
  regular : letI := A.chartedSpace; ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) f x)

theorem MaterialPiece.image_eq {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    {A : ImmersedHalfSpaceAtlas.AtlasData phys} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] {g : M → Ambient d} {S : Set X} {f : M → X}
    (P : MaterialPiece A g S f) (K : Set M) : phys '' (f '' K)=g '' K := by
  rw [image_image]
  exact image_congr fun x _ => P.physical x

theorem MaterialPiece.range_eq {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    {A : ImmersedHalfSpaceAtlas.AtlasData phys} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] {g : M → Ambient d} {S : Set X} {f : M → X}
    (P : MaterialPiece A g S f) : phys '' range f=range g := by
  rw [←image_univ,P.image_eq,image_univ]

/-- A continuous lift of an injective ambient immersion is a smooth closed
embedding in the atlas with injective differential. -/
theorem MaterialPiece.of_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {phys : X → Ambient d} (A : ImmersedHalfSpaceAtlas.AtlasData phys) {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    {g : M → Ambient d} {S : Set X} {f : M → X} (cont : Continuous f)
    (eq : ∀ x, phys (f x)=g x) (occ : ∀ x, f x∈S) (sm : ContMDiff (𝓡∂ d) (𝓡 d) ∞ g)
    (inj : Injective g) (reg : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) g x)) :
    MaterialPiece A g S f := by
  let := A.chartedSpace
  have comp : phys ∘ f=g := funext eq
  have fs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ f := A.contMDiff_of_physical cont (comp ▸ sm)
  have ps : ContMDiff (𝓡∂ d) (𝓡 d) ∞ phys := A.contMDiff_physical A.continuous_physical
  refine ⟨fs,cont.isClosedEmbedding fun x y h =>
    inj ((eq x).symm.trans ((congrArg phys h).trans (eq y))),eq,occ,?_⟩
  intro x u v h
  have deriv := mfderiv_comp x (ps.mdifferentiableAt (x:=f x) (by simp))
    (fs.mdifferentiableAt (x:=x) (by simp))
  apply reg x
  rw [←comp,deriv]
  exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) phys (f x)) h

omit [NeZero d] in
/-- Where the physical map embeds a set of occurrences, every continuous
map into its image has a continuous lift to those occurrences. -/
theorem exists_continuous_lift {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    {S : Set X} (emb : IsEmbedding (fun x : ↥S => phys x.val)) {M : Type*}
    [TopologicalSpace M] {g : M → Ambient d} (cont : Continuous g) (hit : ∀ x, g x∈phys '' S) :
    ∃ f : M → X, Continuous f ∧ (∀ x, phys (f x)=g x) ∧ ∀ x, f x∈S := by
  let e := emb.toHomeomorph
  have mem (x : M) : g x∈range (fun y : ↥S => phys y.val) := by
    obtain ⟨p,hp,eq⟩ := hit x
    exact ⟨⟨p,hp⟩,eq⟩
  refine ⟨fun x => (e.symm ⟨g x,mem x⟩).val,
    continuous_subtype_val.comp (e.symm.continuous.comp (cont.subtype_mk mem)),?_,
    fun x => (e.symm _).property⟩
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g x,mem x⟩)

private theorem physicalMap_level (center : Ambient d) {L w : ℝ} (hw : 0<w) (hwL : w<L)
    (t : Icc (0:ℝ) 1) :
    RoundAnnulus.physicalMap d center L w '' {p | p.2=t}=sphere center (L-w*t.val) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change p.2=t at hp
    rw [mem_sphere,RoundAnnulus.dist_physicalMap d center L w hw.le hwL,←hp]
    rfl
  · intro hx
    rw [mem_sphere] at hx
    have inShell : x∈RoundAnnulus.shell d center L w :=
      ⟨by rw [hx]; nlinarith [t.property.2],by rw [hx]; nlinarith [t.property.1]⟩
    rw [←RoundAnnulus.physicalMap_range d center L w hw hwL] at inShell
    obtain ⟨p,rfl⟩ := inShell
    rw [RoundAnnulus.dist_physicalMap d center L w hw.le hwL] at hx
    change L-w*p.2.val=L-w*t.val at hx
    exact ⟨p,Subtype.ext (mul_left_cancel₀ hw.ne' (by linarith)),rfl⟩

omit [NeZero d] in
private theorem range_outerInclusion :
    range (RoundAnnulus.outerInclusion d)={p : RoundAnnulus.Source d | p.2=0} := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩; rfl
  · intro h; exact ⟨p.1,Prod.ext rfl (Eq.symm h)⟩

omit [NeZero d] in
private theorem range_innerInclusion :
    range (RoundAnnulus.innerInclusion d)={p : RoundAnnulus.Source d | p.2=1} := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩; rfl
  · intro h; exact ⟨p.1,Prod.ext rfl (Eq.symm h)⟩

/-- The closed shell between nested smooth disks is the image of the
standard round annulus under an injective smooth immersion. Its outer and
inner spheres are labelled only by their images, the two frontiers. -/
theorem exists_annulus_parametrization (F G : SmoothDiskEmbedding d)
    (nested : G.image⊆interior F.image) :
    ∃ g : RoundAnnulus.Source d → Ambient d, ContMDiff (𝓡∂ d) (𝓡 d) ∞ g ∧ Injective g ∧
      (∀ p, Injective (mfderiv (𝓡∂ d) (𝓡 d) g p)) ∧
      range g=F.image \ interior G.image ∧
      g '' range (RoundAnnulus.outerInclusion d)=frontier F.image ∧
      g '' range (RoundAnnulus.innerInclusion d)=frontier G.image := by
  obtain ⟨H,c,r,hr,_,_,_,_,hF,hG,hA⟩ :=
    RoundShellStraightening.exists_confined_annulus_motion F G nested
  have hw : 0<r/2 := half_pos hr
  have hwL : r/2<r := half_lt_self hr
  let Φ := H 1
  let pm := RoundAnnulus.physicalMap d c r (r/2)
  have back (K : Set (Ambient d)) : Φ.symm '' (Φ '' K)=K := by
    rw [image_image]
    simp
  have front (K : Set (Ambient d)) {R : ℝ} (hR : 0<R) (img : Φ '' K=closedBall c R) :
      Φ.symm '' sphere c R=frontier K := by
    have fr := Φ.toHomeomorph.image_frontier K
    change Φ '' frontier K=frontier (Φ '' K) at fr
    rw [img,frontier_closedBall _ hR.ne'] at fr
    rw [←fr,back]
  have shellEq : RoundAnnulus.shell d c r (r/2)=closedBall c r \ ball c (r/2) := by
    ext x
    change (r-r/2≤dist x c ∧ dist x c≤r) ↔ (dist x c≤r ∧ ¬dist x c<r/2)
    rw [not_lt]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have level (t : Icc (0:ℝ) 1) := physicalMap_level (d:=d) c hw hwL t
  refine ⟨Φ.symm ∘ pm,Φ.symm.contMDiff.comp (RoundAnnulus.contMDiff_physicalMap_half d c r (r/2)),
    Φ.symm.injective.comp (RoundAnnulus.physicalMap_injective d c r (r/2) hw hwL),?_,?_,?_,?_⟩
  · intro p
    rw [mfderiv_comp p (Φ.symm.contMDiff.mdifferentiableAt (by simp))
      ((RoundAnnulus.contMDiff_physicalMap_half d c r (r/2)).mdifferentiableAt (by simp))]
    exact ((Φ.symm).mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (RoundAnnulus.physicalMap_derivative_injective_half d c r (r/2) hw hwL p)
  · rw [range_comp,RoundAnnulus.physicalMap_range d c r (r/2) hw hwL,shellEq,←hA,back]
  · rw [image_comp,range_outerInclusion,level 0]
    simpa using front F.image hr hF
  · rw [image_comp,range_innerInclusion,level 1]
    have eq : r-r/2*((1:Icc (0:ℝ) 1) : ℝ)=r/2 := by
      change r-r/2*(1:ℝ)=r/2
      ring
    rw [eq]
    exact front G.image hw hG

variable (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- The disk `D` is an inward rounding of the middle of the cut tube. The
lost points are below the cutting disks in strips at their rims, and at
each rim the disk has the rounded profile of the middle quadrant. -/
structure MiddleRounding (b c : ℝ) (D : Set (Ambient d)) : Prop where
  subset : D⊆roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b
  lost : ∀ x∈(roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b) \ D,
    ∃ (q : Boundary d) (n : ℝ) (j : Bool), q∈cap i j ∧ ray (q,n)=x ∧
      7*b/16-2*(c*b)<n ∧ n≤7*b/16 ∧
      -2*(c*b)<seamWall F outN outTube (F.boundaryMap '' rim i j) b x ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x≤0
  germ : ∀ (j : Bool) (q : Boundary d), q∈cap i j →
    seamWall F outN outTube (F.boundaryMap '' rim i j) b (ray (q,7*b/16))=0 →
    ∀ᶠ y in 𝓝 (ray (q,7*b/16)), (y∈D ↔
      smoothMax (c*b) (seamTop F outN outTube b y+b/16)
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b y)≤0)

/-- The strip at the cutting rim of end `j`, over its cap, containing the
material lost by rounding the middle and that end. -/
def cutCornerStrip (j : Bool) (b c : ℝ) : Set (Ambient d) :=
  {x | ∃ q∈cap i j, ∃ n : ℝ, ray (q,n)=x ∧ |n-7*b/16|<2*(c*b) ∧
    -2*(c*b)<seamWall F outN outTube (F.boundaryMap '' rim i j) b x ∧
    seamWall F outN outTube (F.boundaryMap '' rim i j) b x≤0}

variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding d)

include H in
theorem exists_middle_rounding_disk (hb8 : b ≤ s/8) (hc : c≤1/128) :
    ∃ D : SmoothDiskEmbedding d, MiddleRounding F i ν hs tube b c D.image := by
  obtain ⟨D,sub,lost,germ⟩ := exists_middle_rounding F i ν hs tube H hb8 hc
  exact ⟨D,sub,lost,germ⟩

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

/-- The smooth parametrizations of the three rounded pieces in the atlas.
The disk maps to tube occurrences of the original closed middle, and each
annulus to the occurrences of its original closed end. The two boundary
spheres of each annulus are labelled by their images. -/
structure RoundedMaterialParam (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
    (g : Bool → RoundAnnulus.Source d → Ambient d)
    (mid : RoundBall.Source d → Q.Bridge) (ann : Bool → RoundAnnulus.Source d → Q.Bridge) : Prop where
  middle : MaterialPiece A Dm.map midPiece mid
  shell : ∀ j, MaterialPiece A (g j) (endPiece ∩ Q.phys ⁻¹' (O j).image) (ann j)
  shell_image : ∀ j, range (g j)=(O j).image \ interior (D j).image
  outer : ∀ j, g j '' range (RoundAnnulus.outerInclusion d)=frontier (O j).image
  inner : ∀ j, g j '' range (RoundAnnulus.innerInclusion d)=frontier (D j).image
  /-- Every point of the bridge not on a rounded piece is over a corner strip. -/
  gaps : (range mid ∪ ⋃ j, range (ann j))ᶜ⊆Q.phys ⁻¹' ⋃ j, cutCornerStrip F i ν hs tube j b c

include H in
/-- Given any rounded middle disk and rounded fillings of both ends, the
standard disk and two standard annuli are smoothly embedded in the atlas
with the rounded pieces as exact physical images. -/
theorem roundedMaterialParam_of_roundings (hρ : 0<ρ) (small : ρ≤b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j)⊆(O j).image)
    (shellBuf : ∀ j, thickening b (I j).image⊆(O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
    (hm : MiddleRounding F i ν hs tube b c Dm.image)
    (hD : ∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) :
    ∃ (g : Bool → RoundAnnulus.Source d → Ambient d) (mid : RoundBall.Source d → Q.Bridge)
      (ann : Bool → RoundAnnulus.Source d → Q.Bridge),
      RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann := by
  have hb := H.hb
  have he : 0<c*b := mul_pos H.hc0 hb
  have nested (j : Bool) : (I j).image⊆(O j).image := (self_subset_thickening hb _).trans (shellBuf j)
  have deep (j : Bool) : (D j).image⊆interior (O j).image :=
    ((hD j).subset.trans (self_subset_thickening hb _)).trans
      (interior_maximal (shellBuf j) isOpen_thickening)
  have param (j : Bool) := exists_annulus_parametrization (O j) (D j) (deep j)
  choose g gs gi gr gimg gout ginn using param
  have emb := cut_ends_embedded F i ν hs tube O I H hρ small image nested apart Q
  have endsImage := material_cut_ends_image F i ν hs tube H O I buf apart Q
  have three := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  obtain ⟨pieces,_,cover⟩ := three
  -- the middle on tube occurrences
  let mid (x : RoundBall.Source d) : Q.Bridge :=
    Q.tubePoint ⟨Dm.map x,(hm.subset (mem_range_self x)).1⟩
  have midPieceOf : MaterialPiece A Dm.map midPiece mid :=
    MaterialPiece.of_continuous A
      (Q.continuous_tubePoint.comp (Dm.map.contMDiff.continuous.subtype_mk _)) (fun _ => rfl)
      (fun x => ⟨⟨Dm.map x,(hm.subset (mem_range_self x)).1⟩,(hm.subset (mem_range_self x)).2,rfl⟩)
      Dm.map.contMDiff Dm.injective Dm.differential_injective
  -- the two shells on the occurrences of the closed ends
  have lifts (j : Bool) : ∃ f : RoundAnnulus.Source d → Q.Bridge,
      MaterialPiece A (g j) (endPiece ∩ Q.phys ⁻¹' (O j).image) f := by
    have inShell (x : RoundAnnulus.Source d) : g j x∈(O j).image \ interior (D j).image :=
      gimg j ▸ mem_range_self x
    have hit (x : RoundAnnulus.Source d) : g j x∈Q.phys '' endPiece := by
      rw [endsImage]
      exact mem_iUnion.mpr ⟨j,(hD j).inside (inShell x)⟩
    obtain ⟨f,cont,eq,occ⟩ := exists_continuous_lift emb.isEmbedding (gs j).continuous hit
    exact ⟨f,MaterialPiece.of_continuous A cont eq
      (fun x => ⟨occ x,(show Q.phys (f x)∈(O j).image from eq x ▸ (inShell x).1)⟩)
      (gs j) (gi j) (gr j)⟩
  choose ann hann using lifts
  refine ⟨g,mid,ann,midPieceOf,hann,gimg,gout,ginn,?_⟩
  intro p miss
  have notMid : p∉range mid := fun h => miss (Or.inl h)
  have notAnn (j : Bool) : p∉range (ann j) := fun h => miss (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  have fromEnd (j : Bool) (hp : p∈endPiece ∩ Q.phys ⁻¹' (O j).image) :
      Q.phys p∈cutCornerStrip F i ν hs tube j b c := by
    have phys : Q.phys p∈E j := (pieces j).2.1 ▸ mem_image_of_mem Q.phys hp
    have gone : Q.phys p∉(O j).image \ interior (D j).image := by
      intro kept
      obtain ⟨x,hx⟩ := (gimg j).symm ▸ kept
      have same : (⟨ann j x,((hann j).occurrence x).1⟩ : ↥endPiece)=⟨p,hp.1⟩ :=
        emb.injective (((hann j).physical x).trans hx)
      exact notAnn j ⟨x,congrArg Subtype.val same⟩
    obtain ⟨q,hq,n,eq,lo,hi,wl,wh⟩ := (hD j).lost _ phys gone
    exact ⟨q,interior_subset hq,n,eq,abs_lt.mpr ⟨by linarith,by linarith⟩,wl,wh⟩
  have all : p∈midPiece ∪ ((endPiece ∩ Q.phys ⁻¹' (O false).image) ∪
      (endPiece ∩ Q.phys ⁻¹' (O true).image)) := cover ▸ mem_univ p
  rcases all with ⟨t,ht,rfl⟩|hf|ht
  · have gone : t.val∉Dm.image := by
      rintro ⟨x,hx⟩
      exact notMid ⟨x,congrArg Q.tubePoint (Subtype.ext hx)⟩
    obtain ⟨q,n,j,hq,eq,lo,hi,wl,wh⟩ := hm.lost t.val ⟨⟨t.property,ht⟩,gone⟩
    exact mem_iUnion.mpr ⟨j,q,hq,n,eq,abs_lt.mpr ⟨by linarith,by linarith⟩,wl,wh⟩
  · exact mem_iUnion.mpr ⟨false,fromEnd false hf⟩
  · exact mem_iUnion.mpr ⟨true,fromEnd true ht⟩

include H in
/-- The rounded middle and both rounded ends of the physical pieces, with
their smooth parametrizations in any native atlas of the same bridge. -/
theorem exists_rounded_material_param (hb8 : b ≤ s/8) (hc : c≤1/128) (hρ : 0<ρ)
    (small : ρ≤b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j)⊆(O j).image)
    (shellBuf : ∀ j, thickening b (I j).image⊆(O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image={z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z=b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    ∃ (Dm : SmoothDiskEmbedding d) (D : Bool → SmoothDiskEmbedding d)
      (g : Bool → RoundAnnulus.Source d → Ambient d) (mid : RoundBall.Source d → Q.Bridge)
      (ann : Bool → RoundAnnulus.Source d → Q.Bridge),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann := by
  obtain ⟨Dm,hm⟩ := exists_middle_rounding_disk F i ν hs tube H hb8 hc
  obtain ⟨D,hD⟩ := exists_end_rounding_pair F i ν hs tube H hc hρ small O I buf image front
  obtain ⟨g,mid,ann,param⟩ := roundedMaterialParam_of_roundings F i ν hs tube H O I Q hρ small
    buf shellBuf apart image A Dm D hm hD
  exact ⟨Dm,D,g,mid,ann,hm,hD,param⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.MaterialPiece.of_continuous
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_continuous_lift
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_annulus_parametrization
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.roundedMaterialParam_of_roundings
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_rounded_material_param
