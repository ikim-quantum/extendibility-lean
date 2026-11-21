import ExtendibilityPaper.SectionNine.MergingRoundedEndFilling
import ExtendibilityPaper.SectionNine.MergingCutEndPhysical
import ExtendibilityPaper.SectionNine.MergingCentralDiskComparison

/-! The rounded indentation of an inner filling is an inward rounding of the
physical end above its cutting disk. The annular piece left by the rounded
filling is inside the physical end, the possible loss of points is confined
to an explicit strip at the cutting rim, and near that rim the piece is the
reflected smooth maximum of the two faces of the end quadrant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- The rounded end is inside the raw end quadrant with its reentrant
attachment. A lost point is within two smoothing widths of the cutting
plane and of the wall. -/
theorem roundedEnd_planar {ε L u v : ℝ} (he : 0<ε) (wide : 8*ε≤L) :
    (0≤smoothMin ε (u+L) (smoothMax ε u (-v)) → 0≤u+L ∧ 0≤smoothMax ε u (-v)) ∧
    (0≤u+L → 0≤smoothMax ε u (-v) → smoothMin ε (u+L) (smoothMax ε u (-v))<0 →
      u+L<2*ε ∧ -2*ε<v ∧ v≤0) := by
  constructor
  · intro h
    exact ⟨h.trans (smoothMin_le_left he _ _),h.trans (smoothMin_le_right he _ _)⟩
  · intro hu hm lost
    have pos : 0<smoothMax ε (-(u+L)) (-smoothMax ε u (-v)) := by
      unfold smoothMin at lost; linarith
    have nearCut : u+L<2*ε := by
      by_contra! far
      exact (not_lt_of_ge (smoothMax_nonpos_of_far he (by linarith) (by linarith)
        (Or.inl (by linarith)))) pos
    have nearWall : smoothMax ε u (-v)<2*ε := by
      by_contra! far
      exact (not_lt_of_ge (smoothMax_nonpos_of_far he (by linarith) (by linarith)
        (Or.inr (by linarith)))) pos
    have side := (cutEnd_deep_max he (v:=v) (by linarith : u≤ -4*ε)).2.mp hm
    have low : -v≤smoothMax ε u (-v) := le_smoothMax_right he _ _
    exact ⟨nearCut,by linarith,side⟩

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- The filling `D` is an inward rounding of the end `j` cut from the outer
disk `O` and the original filling `I`. The lost points are over the cap in
a strip at the cutting rim, and at that rim the remaining piece has the
rounded profile of the end quadrant in the height and wall coordinates. -/
structure EndRounding (j : Bool) (b c : ℝ) (O I D : Set (Ambient d)) : Prop where
  subset : D⊆I
  inside : O \ interior D⊆physicalCutEnd F i ν hs tube j O I b c
  lost : ∀ x∈physicalCutEnd F i ν hs tube j O I b c, x∉O \ interior D →
    ∃ q∈interior (cap i j), ∃ n : ℝ, ray (q,n)=x ∧ 7*b/16≤n ∧ n<7*b/16+2*(c*b) ∧
      -2*(c*b)<seamWall F outN outTube (F.boundaryMap '' rim i j) b x ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x≤0
  germ : ∀ q∈cap i j, ∀ n : ℝ, |n-7*b/16|<c*b →
    |seamWall F outN outTube (F.boundaryMap '' rim i j) b (ray (q,n))|<c*b →
    ∀ᶠ y in 𝓝 (ray (q,n)), (y∈O \ interior D ↔
      smoothMax (c*b) (-(seamTop F outN outTube b y+b/16))
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b y)≤0)

variable {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool) (hρ : 0<ρ)
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "Φ" => endFillingLevel F i ν hs tube H j hρ
local notation "faceF" => faceFunction F i j (b/2) ρ (half_pos H.hb) hρ
local notation "I₀" => faceBody F i j (b/2) ρ (half_pos H.hb) hρ

include H in
/-- The closed cap strip on which every end selector is one is in the window. -/
theorem mem_cutEndWindow_of_cap {q : Boundary d} (hq : q∈cap i j) {n : ℝ}
    (hn : |n-b/2|≤b/12) (hw : V (ray (q,n))≤b/40) : ray (q,n)∈W := by
  obtain ⟨_,χ,mask⟩ := exists_endSelector F i ν hs tube H j
  by_contra out
  have one := (mask.on_cap q hq n hn hw).self_of_nhds
  have zero := (mask.outside _ out).self_of_nhds
  linarith

include H in
theorem cutEndWindow_subset_cthickening : W⊆cthickening b (capImage F i j) := by
  rintro x ⟨q,hq,n,hn,rfl,_⟩
  have hb := H.hb
  have bs := H.hbs
  have ns : |n|<s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have npos : 0<n := by linarith [(abs_lt.mp hn).1]
  have capDist : infDist (ray (q,n)) (capImage F i j)=n :=
    (infDist_normalTube_capImage F i j outN outTube (interior_subset hq) ns).trans (abs_of_pos npos)
  exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (capImage_nonempty F i j)) hb.le).mpr
    (capDist.trans_le (by linarith [(abs_lt.mp hn).2]))

include H in
theorem interior_faceBody_of_frontier (front : frontier I₀={y | faceF y=b/2}) :
    interior I₀={y | faceF y<b/2} := by
  rw [←self_sdiff_frontier,front]
  ext y
  change (faceF y≤b/2 ∧ ¬faceF y=b/2) ↔ faceF y<b/2
  exact lt_iff_le_and_ne.symm

include H in
/-- The interior of the rounded filling in the two physical coordinates.
Over the window it is the strict sublevel of the endpoint of the planar
shear, and elsewhere it is the interior of the original filling. -/
theorem exists_rounded_end_exact (small : ρ≤b/2/16384) (hc : c≤1/128)
    (I : SmoothDiskEmbedding d) (init : I.image=I₀)
    (inside : interior I₀={y | faceF y<b/2}) :
    ∃ D : SmoothDiskEmbedding d, D.image⊆I.image ∧
      (∀ x∈W, (x∈interior D.image ↔
        smoothMin (c*b) (U x+b/16) (smoothMax (c*b) (U x) (-V x))<0)) ∧
      ∀ x∉W, (x∈interior D.image ↔ x∈interior I₀) := by
  obtain ⟨χ,mask,D,_,sub,int⟩ := exists_rounded_end_filling F i ν hs tube H j hρ small hc I init
  refine ⟨D,sub,fun x hit => ?_,fun x out => ?_⟩
  · have key := endFilling_superlevel_on_window F i ν hs tube H j hρ mask small hc
      (t:=1) ⟨zero_le_one,le_rfl⟩ hit
    rw [int,←cutEndShear_profile]
    change Φ χ 1 x<0 ↔ cutEndLevel F i ν hs tube j b c 1 x<0
    rw [←not_le,←not_le,key]
  · have zero := (mask.outside x out).self_of_nhds
    rw [int,inside]
    change faceF x-b/2+χ x*(cutEndLevel F i ν hs tube j b c 1 x-(faceF x-b/2))<0 ↔ faceF x<b/2
    rw [zero,zero_mul,add_zero,sub_neg]

include H in
/-- The rounded filling of one end. The piece between the outer disk and
the rounded filling is inside the physical end, differs from it only in a
strip of two smoothing widths at the cutting rim, and near that rim is the
smooth maximum of the reflected height and the wall function. -/
theorem exists_end_rounding_comparison (small : ρ≤b/2/16384) (hc : c≤1/128)
    (I : SmoothDiskEmbedding d) (init : I.image=I₀) {O : Set (Ambient d)}
    (buf : cthickening b (capImage F i j)⊆O) (front : frontier I₀={y | faceF y=b/2}) :
    ∃ D : SmoothDiskEmbedding d, EndRounding F i ν hs tube j b c O I.image D.image := by
  have hb := H.hb
  have bs := H.hbs
  have he : 0<c*b := mul_pos H.hc0 hb
  have cb : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have wide : 8*(c*b)≤b/16 := by linarith
  have inside := interior_faceBody_of_frontier F i ν H j hρ front
  have outer : W⊆O := (cutEndWindow_subset_cthickening F i ν hs tube H j).trans buf
  obtain ⟨D,sub,onW,offW⟩ := exists_rounded_end_exact F i ν hs tube H j hρ small hc I init inside
  have rEq (x : Ambient d) := reentrantTrench_eq_neg_smoothMax F outN outTube
    (F.boundaryMap '' rim i j) b c x
  refine ⟨D,?_⟩
  rw [init]
  refine ⟨init ▸ sub,?_,?_,?_⟩
  · rintro x ⟨xO,xD⟩
    by_cases hit : x∈W
    · rw [physicalCutEnd_on_window F i ν hs tube H j hρ buf inside front small hc hit,rEq x]
      have kept := (roundedEnd_planar (u:=U x) (v:=V x) he wide).1
        (not_lt.mp fun h => xD ((onW x hit).mpr h))
      exact ⟨by linarith [kept.1],by linarith [kept.2]⟩
    · exact (physicalCutEnd_of_not_window F i ν hs tube H j hit).mpr
        ⟨xO,fun h => xD ((offW x hit).mpr h)⟩
  · intro x phys gone
    by_cases hit : x∈W
    · obtain ⟨above,mat⟩ := (physicalCutEnd_on_window F i ν hs tube H j hρ buf inside front
        small hc hit).mp phys
      rw [rEq x] at mat
      have filled : x∈interior D.image := by
        by_contra no
        exact gone ⟨outer hit,no⟩
      obtain ⟨nearCut,wallLow,wallHigh⟩ := (roundedEnd_planar (u:=U x) (v:=V x) he wide).2
        (by linarith) (by linarith) ((onW x hit).mp filled)
      obtain ⟨q,hq,n,hn,eq,_⟩ := hit
      have ns : |n|<s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
      have height : U x=n-b/2 := eq ▸ congrArg (fun z : ℝ => z-b/2)
        (F.signedNormalHeight_normalTube outN outTube q n ns)
      exact ⟨q,hq,n,eq,by linarith,by linarith,wallLow,wallHigh⟩
    · have shell := (physicalCutEnd_of_not_window F i ν hs tube H j hit).mp phys
      exact (gone ⟨shell.1,fun h => shell.2 ((offW x hit).mp h)⟩).elim
  · intro q hq n hn hv
    obtain ⟨nlo,nhi⟩ := abs_lt.mp hn
    have ns : |n|<s := abs_lt.mpr ⟨by linarith,by linarith⟩
    have height : U (ray (q,n))=n-b/2 := congrArg (fun z : ℝ => z-b/2)
      (F.signedNormalHeight_normalTube outN outTube q n ns)
    have hit : ray (q,n)∈W := mem_cutEndWindow_of_cap F i ν hs tube H j hq
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith [(abs_lt.mp hv).2])
    have op := (exists_endSelector F i ν hs tube H j).1
    have wd := endWindow_data F i ν hs tube H j hρ hit small
    have con := continuousAt_seam F i ν hs tube H j wd.1
    have hu : |U (ray (q,n))+b/16|<c*b := by
      rw [height]; exact abs_lt.mpr ⟨by linarith,by linarith⟩
    filter_upwards [op.mem_nhds hit,(con.1.add continuousAt_const).abs.eventually (gt_mem_nhds hu),
      con.2.abs.eventually (gt_mem_nhds hv)] with y hy uy vy
    have seam := (cutEndShear_at_seams he wide (u:=U y) (v:=V y) (le_of_lt vy)).2 (le_of_lt uy)
    rw [cutEndShear_profile] at seam
    rw [←seam]
    change (y∈O ∧ ¬y∈interior D.image) ↔ _
    rw [and_iff_right (outer hy),onW y hy,not_lt,neg_nonpos]

/-- Both ends of a pair of original fillings with the physical buffer in
their outer disks are rounded by smooth embedded disks. -/
theorem exists_end_rounding_pair (H : TubeData F i ν s b c) (hc : c≤1/128) (hρ : 0<ρ)
    (small : ρ≤b/2/16384) (O I : Bool → SmoothDiskEmbedding d)
    (buf : ∀ j, cthickening b (capImage F i j)⊆(O j).image)
    (image : ∀ j, (I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image={z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z=b/2}) :
    ∃ D : Bool → SmoothDiskEmbedding d, ∀ j,
      EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image := by
  have each (j : Bool) := exists_end_rounding_comparison F i ν hs tube H j hρ small hc (I j) (image j)
    (buf j) (image j ▸ front j)
  choose D hD using each
  exact ⟨D,hD⟩

/-- The two annuli of the physical construction with rounded fillings.
The outer and inner disks are those of `exists_cap_annulus_face_disks`
at trench width `a/8`, and each `D j` is an inward rounding of the end
cut from them. -/
theorem exists_cap_annulus_rounded_ends {a : ℝ} (ha : 0<a) (has : a≤s/4) (hd : 2≤d)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s)
    (hsep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s≤dist p q)
    (hc0 : 0<c) (hc : c≤1/128)
    (sites : Set (Ambient d)) (hcount : sites.Countable) (hρ : 0<ρ)
    (hρd : ρ*(1+mollifierSecondDerivativeConstant d)≤a/262144) :
    ∃ w₀∈Ioo (a/4) (a/3), ∃ O I D : Bool → SmoothDiskEmbedding d,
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
      ∀ j, EndRounding F i ν hs tube j (a/8) c (O j).image (I j).image (D j).image := by
  have hb : 0<a/8 := by positivity
  have H : TubeData F i ν s (a/8) c := ⟨hd,curv,hb,by linarith,hc0,by linarith,hsep,hΓ⟩
  have small : ρ≤a/8/2/16384 := by
    have mul := mul_nonneg hρ.le (NNReal.coe_nonneg (mollifierSecondDerivativeConstant d))
    linarith
  obtain ⟨w₀,hw₀,O,I,hO,apart,hI⟩ := exists_cap_annulus_face_disks F i ha has ⟨hs,ν,curv,tube⟩
    hΓ hsep sites hcount hρ hρd
  obtain ⟨D,hD⟩ := exists_end_rounding_pair F i ν hs tube H hc hρ small O I
    (fun j => (cthickening_mono (by linarith : a/8≤a/5) _).trans (hO j).2.2.2.2.1)
    (fun j => (hI j).1) (fun j => (hI j).2.2.1)
  exact ⟨w₀,hw₀,O,I,D,hO,apart,hI,hD⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.roundedEnd_planar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_rounded_end_exact
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_end_rounding_comparison
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_end_rounding_pair
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_annulus_rounded_ends
