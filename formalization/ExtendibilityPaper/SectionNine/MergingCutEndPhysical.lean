import ExtendibilityPaper.SectionNine.MergingCutEndPasting

/-! The annular-side material consists of the original shell, its physical
fillet and the cap slab above the cutting disk. In its cap window this is
exactly the intersection of the reentrant material with the upper side of
the cutting plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool)
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "R" => reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

def cutEndSlab (j : Bool) (b : ℝ) : Set (Ambient d) := ray '' (cap i j ×ˢ Icc (7*b/16) (b/2))

def physicalCutEnd (O I : Set (Ambient d)) (b c : ℝ) : Set (Ambient d) :=
  (O \ interior I) ∪ ({x | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c x≤0} ∩ windowCore F i ν hs tube j b) ∪
    (roundedTubeBody F i ν hs tube b c ∩ cutEndSlab F i ν hs tube j b)

include H in
theorem added_end_subset_window :
    ({x | R x≤0} ∩ windowCore F i ν hs tube j b) ∪ (T ∩ cutEndSlab F i ν hs tube j b) ⊆ W := by
  have hb := H.hb
  obtain ⟨_,χ,mask⟩ := exists_endSelector F i ν hs tube H j
  have inner {q n} (capq : q∈cap i j) (hn : |n-b/2|≤b/12) (hw : V (ray (q,n))≤b/40) : ray (q,n)∈W := by
    by_contra out
    have one := (mask.on_cap q capq n hn hw).self_of_nhds
    have zero := (mask.outside _ out).self_of_nhds
    linarith
  rintro x (⟨_,core⟩ | ⟨body,⟨q,n⟩,⟨hq,slab⟩,rfl⟩)
  · obtain ⟨_,q,hq,n,_,eq,height⟩ := faceWindow_foot F i ν hs tube j hb (windowCore_subset_faceWindow F i ν hs tube j hb core)
    have heightBound := core.2.1
    rw [seamTop,height] at heightBound
    exact eq ▸ inner hq (heightBound.trans (by linarith)) (eq ▸ core.2.2.trans (by linarith))
  · exact inner hq (abs_le.mpr ⟨by linarith [slab.1],by linarith [slab.2]⟩)
      (((le_smoothMax_right (mul_pos H.hc0 hb) _ _).trans (body.2 j)).trans (by linarith))

include H in
theorem physicalCutEnd_of_not_window {O I : Set (Ambient d)} {x : Ambient d} (out : x∉W) :
    x∈physicalCutEnd F i ν hs tube j O I b c ↔ x∈O \ interior I := by
  refine ⟨?_,fun h => Or.inl (Or.inl h)⟩
  rintro ((shell|fillet)|slab)
  · exact shell
  · exact (out (added_end_subset_window F i ν hs tube H j (Or.inl fillet))).elim
  · exact (out (added_end_subset_window F i ν hs tube H j (Or.inr slab))).elim

theorem cutEnd_deep_max {ε u v : ℝ} (he : 0<ε) (deep : u≤ -4*ε) :
    (smoothMax ε u v≤0 ↔ v≤0) ∧ (0≤smoothMax ε u (-v) ↔ v≤0) := by
  constructor
  · refine ⟨fun h => (le_smoothMax_right he _ _).trans h,fun hv => ?_⟩
    by_cases vr : u+ε≤v
    · rwa [smoothMax_of_ge he vr]
    by_cases ur : v+ε≤u
    · rw [smoothMax_of_le he ur]; linarith
    exact (smoothMax_le_add he (le_of_not_ge ur)).trans (by linarith)
  · refine ⟨?_,fun h => (neg_nonneg.mpr h).trans (le_smoothMax_right he _ _)⟩
    intro h
    by_contra! bad
    by_cases vr : u+ε≤ -v
    · rw [smoothMax_of_ge he vr] at h; linarith
    by_cases ur : -v+ε≤u
    · rw [smoothMax_of_le he ur] at h; linarith
    linarith [smoothMax_le_add he (le_of_not_ge ur)]

variable (hρ : 0<ρ)
local notation "I₀" => faceBody F i j (b/2) ρ (half_pos H.hb) hρ
local notation "faceF" => faceFunction F i j (b/2) ρ (half_pos H.hb) hρ

include H in
theorem physicalCutEnd_on_window {O : Set (Ambient d)} (buf : cthickening b (capImage F i j)⊆O)
    (inside : interior I₀={y | faceF y<b/2}) (front : frontier I₀={y | faceF y=b/2})
    (small : ρ≤b/2/16384) (hc : c≤1/128) {x : Ambient d} (hit : x∈W) :
    x∈physicalCutEnd F i ν hs tube j O I₀ b c ↔ -b/16≤U x ∧ R x≤0 := by
  have hb := H.hb
  have bs := H.hbs
  have ep := mul_pos H.hc0 hb
  have cb : c*b≤b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have wd := endWindow_data F i ν hs tube H j hρ hit small
  obtain ⟨q,hq,n,hn,eq,wall⟩ := hit
  have capq := interior_subset hq
  have ns : |n|<s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have npos : 0<n := by linarith [(abs_lt.mp hn).1]
  have height : U x=n-b/2 := eq ▸ congrArg (fun z : ℝ => z-b/2) (F.signedNormalHeight_normalTube outN outTube q n ns)
  have capDist : infDist x (capImage F i j)=n := eq ▸ (infDist_normalTube_capImage F i j outN outTube capq ns).trans (abs_of_pos npos)
  have outer : x∈O := buf ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (capImage_nonempty F i j)) hb.le).mpr
    (capDist.trans_le (by linarith [(abs_lt.mp hn).2])))
  have slab : x∈cutEndSlab F i ν hs tube j b ↔ -b/16≤U x ∧ U x≤0 := by
    constructor
    · rintro ⟨⟨p,m⟩,⟨_,gm⟩,e⟩
      have hm : |m|<s := abs_lt.mpr ⟨by linarith [gm.1],by linarith [gm.2]⟩
      have same := outTube ⟨trivial,abs_lt.mp hm⟩ ⟨trivial,abs_lt.mp ns⟩ (e.trans eq.symm)
      have mn : m=n := congrArg Prod.snd same
      constructor <;> linarith [gm.1,gm.2]
    · intro h
      exact ⟨(q,n),⟨capq,by constructor <;> linarith [h.1,h.2]⟩,eq⟩
  have shell : x∈O \ interior I₀ ↔ 0≤U x := by
    rw [inside]
    change (x∈O ∧ ¬faceF x<b/2) ↔ _
    rw [not_lt,and_iff_right outer]
    by_cases narrow : |U x|≤b/32
    · constructor <;> intro h <;> linarith [wd.2.2.2 narrow]
    have err := abs_le.mp wd.2.2.1
    rcases lt_or_ge (U x) 0 with neg|pos
    · rw [abs_of_neg neg] at narrow
      exact iff_of_false (by linarith [err.2]) (not_le.mpr neg)
    · rw [abs_of_nonneg pos] at narrow
      exact iff_of_true (by linarith [err.1]) pos
  have rEq := reentrantTrench_eq_neg_smoothMax F outN outTube (F.boundaryMap '' rim i j) b c x
  constructor
  · rintro ((sh|fillet)|⟨body,above⟩)
    · have pos := shell.mp sh
      exact ⟨by linarith,reentrantTrench_nonpos_of_unrounded F outN outTube hb H.hc0 (Or.inl pos)⟩
    · exact ⟨by linarith [(abs_le.mp fillet.2.2.1).1],fillet.1⟩
    · exact ⟨(slab.mp above).1,reentrantTrench_nonpos_of_roundedTrench_nonpos F outN outTube hb H.hc0 (body.2 j)⟩
  · rintro ⟨above,mat⟩
    by_cases up : 0≤U x
    · exact Or.inl (Or.inl (shell.mpr up))
    have slabbed := slab.mpr ⟨above,le_of_not_ge up⟩
    by_cases deep : U x≤ -(b/32)
    · have branches := cutEnd_deep_max ep (v:=V x) (by linarith : U x≤ -4*(c*b))
      have vv := branches.2.mp (show 0≤smoothMax (c*b) (U x) (-V x) by linarith)
      have thisWall : roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x≤0 := branches.1.mpr vv
      have other : 5*b/8≤ infDist x (F.boundaryMap '' rim i (!j)) := by
        apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
        intro y hy
        have oy := rimImage_subset_capImage F i (!j) hy
        have apart : s≤dist (F.boundaryMap q) y := by
          cases j
          · exact H.sep _ ⟨q,capq,rfl⟩ _ oy
          · exact dist_comm y _ ▸ H.sep _ oy _ ⟨q,capq,rfl⟩
        have tri := dist_triangle (F.boundaryMap q) x y
        have proj : dist x (F.boundaryMap q)=n := eq ▸ (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos npos)
        rw [dist_comm _ x,proj] at tri
        linarith
      apply Or.inr
      refine ⟨?_,slabbed⟩
      rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H wd.1,wholeTrench_le_zero_iff]
      intro k
      by_cases same : k=j
      · exact same ▸ thisWall
      · have oth : k= !j := by cases k <;> cases j <;> simp_all
        rw [oth,roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 other]; exact le_of_not_ge up
    · have narrow : |n-b/2|<b/32 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have rimBound := rim_distance_of_seamWall_le F i outN outTube hs j (physical_rim_nonempty F i H.dim j)
        hb bs q narrow.le (eq ▸ wall.le)
      have margin := margin_of_rim F i outN outTube j (half_pos hb) hs (by linarith) capq
        (by linarith : 5*(b/2)/16≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)) (n:=n)
        (by rw [abs_of_pos npos]; linarith [(abs_lt.mp narrow).2])
      rw [eq] at margin
      have fw : x∈faceWindow F i ν hs tube j b := ⟨by linarith, height ▸ narrow,wall⟩
      rcases reentrant_cover_of_faceWindow F i ν hs tube H hc j hρ small buf front fw mat with sh|body|core
      · exact Or.inl (Or.inl sh)
      · exact Or.inr ⟨body,slabbed⟩
      · exact Or.inl (Or.inr ⟨mat,core⟩)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.physicalCutEnd_on_window
