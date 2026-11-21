import ExtendibilityPaper.SectionNine.MergingCutCapSelection
import ExtendibilityPaper.SectionNine.MergingCutEndRegular

/-! A cutoff localizes each end deformation to its own cap. Its entire
support is on the cap side, a positive distance from the latitude rim. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "V" => fun j => seamWall F outN outTube (F.boundaryMap '' rim i j)
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b : ℝ}

/-- The cap-side window where the end level can be substituted for the
original defining function of the excised disk. -/
def cutEndWindow (j : Bool) (b : ℝ) : Set (Ambient d) :=
  {x | ∃ q∈interior (cap i j), ∃ n : ℝ, |n-b/2|<b/10 ∧ ray (q,n)=x ∧ V j b x<b/32}

theorem exists_cutEnd_window_selector (j : Bool) (hb : 0<b) (bs : b≤s/4) :
    IsOpen (cutEndWindow F i ν hs tube j b) ∧ ∃ χ : Ambient d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x,χ x∈Icc 0 1) ∧
      (∀ q∈cap i j, ∀ n : ℝ, |n-b/2|≤b/12 → V j b (ray (q,n))≤b/40 →
        ∀ᶠ y in 𝓝 (ray (q,n)), χ y=1) ∧
      (∀ x∉cutEndWindow F i ν hs tube j b, ∀ᶠ y in 𝓝 x, χ y=0) := by
  let phys := ray
  let wall (z : Boundary d × ℝ) := (b^2/16-infDist (phys z) (F.boundaryMap '' rim i j)^2+b*z.2-b^2/4)/b
  let u (z : Boundary d × ℝ) := z.2-b/2
  have ct : Continuous phys := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have cw : Continuous wall := by dsimp [wall]; fun_prop
  have cu : Continuous u := continuous_snd.sub continuous_const
  have strip {n : ℝ} (hn : |n-b/2|≤b/10) : |n|<s := by
    obtain ⟨lo,hi⟩ := abs_le.mp hn
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have exactWall (q : Boundary d) (n : ℝ) (hn : |n-b/2|≤b/10) :
      V j b (phys (q,n))=wall (q,n) := by
    change seamWall F outN outTube _ b (ray (q,n))=_
    rw [seamWall,trenchFunction,F.signedNormalHeight_normalTube outN outTube q n (strip hn)]
    dsimp [wall,phys]
    ring
  let S := (cap i j ×ˢ Icc (5*b/12) (7*b/12)) ∩ {z | wall z≤b/40}
  let O := (Prod.fst ⁻¹' interior (cap i j)) ∩ {z | |u z|<b/10} ∩ {z | wall z<b/32}
  have closedCap : IsClosed (cap i j) := by
    cases j
    · exact isClosed_le (continuous_boundary_coordinate i) continuous_const
    · exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  have cS : IsCompact S := (closedCap.isCompact.prod isCompact_Icc).inter_right (isClosed_le cw continuous_const)
  have oO : IsOpen O := ((isOpen_interior.preimage continuous_fst).inter
    (isOpen_lt cu.abs continuous_const)).inter (isOpen_lt cw continuous_const)
  have openImage : IsOpen (phys '' O) := by
    let e := F.toImmersedRegion.normalTubeHomeomorph outN outTube hs
    let A := (univ : Set (Boundary d)) ×ˢ Ioo (-s) s
    let f : ↥A → Ambient d := Subtype.val ∘ e
    have fo : IsOpenMap f := isOpen_thickening.isOpenEmbedding_subtypeVal.isOpenMap.comp e.isOpenMap
    convert fo (Subtype.val ⁻¹' O) (oO.preimage continuous_subtype_val) using 1
    ext x
    constructor
    · rintro ⟨⟨q,n⟩,hit,rfl⟩
      exact ⟨⟨(q,n),trivial,abs_lt.mp (strip (le_of_lt hit.1.2))⟩,hit,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
  have subset : S⊆O := by
    rintro ⟨q,n⟩ ⟨⟨capq,hn⟩,hw⟩
    have hn' : |n-b/2|<b/10 := abs_lt.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩
    have noRim (rq : q∈rim i j) : False := by
      have nonneg : 0≤n := by linarith [hn.1]
      have near : dist (phys (q,n)) (F.boundaryMap q)=n := (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_nonneg nonneg)
      have sq := mul_self_le_mul_self infDist_nonneg ((infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap rq)).trans_eq near)
      change (b^2/16-infDist (phys (q,n)) (F.boundaryMap '' rim i j)^2+b*n-b^2/4)/b≤b/40 at hw
      rw [div_le_iff₀ hb] at hw
      nlinarith [mul_nonneg (sub_nonneg.mpr hn.1) (sub_nonneg.mpr hn.2),sq_pos_of_pos hb]
    refine ⟨⟨?_,hn'⟩,lt_of_le_of_lt (show wall (q,n)≤b/40 from hw) (by change b/40<b/32; linarith)⟩
    cases j
    · exact interior_maximal (fun _ h => (show _ < _ from h).le)
        (isOpen_lt (continuous_boundary_coordinate i) (continuous_const (y:= -(1:ℝ)/2)))
        (lt_of_le_of_ne capq noRim)
    · exact interior_maximal (fun _ h => (show _ < _ from h).le)
        (isOpen_lt (continuous_const (y:= (1:ℝ)/2)) (continuous_boundary_coordinate i))
        (lt_of_le_of_ne capq (fun eq => noRim eq.symm))
  have imageEq : phys '' O=cutEndWindow F i ν hs tube j b := by
    ext x
    constructor
    · rintro ⟨⟨q,n⟩,hit,rfl⟩
      exact ⟨q,hit.1.1,n,hit.1.2,rfl,(exactWall q n (le_of_lt hit.1.2)) ▸ hit.2⟩
    · rintro ⟨q,hq,n,hn,rfl,hw⟩
      exact ⟨(q,n),⟨⟨hq,hn⟩,(show wall (q,n)<b/32 from (exactWall q n hn.le) ▸ hw)⟩,rfl⟩
  refine ⟨imageEq ▸ openImage,?_⟩
  have disj : Disjoint (phys '' S) (phys '' O)ᶜ := disjoint_left.mpr fun _ hx no => no (image_mono subset hx)
  obtain ⟨χ,sc,bound,one,zero⟩ := exists_cut_separator (cS.image ct) openImage.isClosed_compl disj
  refine ⟨χ,sc,bound,?_,?_⟩
  · intro q hq n hn hw
    obtain ⟨nlo,nhi⟩ := abs_le.mp hn
    rw [exactWall q n (hn.trans (by linarith))] at hw
    exact one _ ⟨(q,n),⟨⟨hq,by constructor <;> linarith⟩,hw⟩,rfl⟩
  · intro x hx
    apply zero
    rintro ⟨⟨q,n⟩,hit,rfl⟩
    exact hx ⟨q,hit.1.1,n,hit.1.2,rfl,(exactWall q n (le_of_lt hit.1.2)) ▸ hit.2⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cutEnd_window_selector
