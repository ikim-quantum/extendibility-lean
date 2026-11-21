import ExtendibilityPaper.SectionNine.MergingCompactLevelFamily
import ExtendibilityPaper.SectionNine.MergingCapLowering

/-! Lowering the two cap faces preserves the smooth disk type of the tube. -/
noncomputable section
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "Ω" => thickening s (range F.boundaryMap)
local notation "K[" b "]" => cthickening (3*(b)/4) (range F.boundaryMap)
local notation "φ" => loweredTop F i ν hs tube

def loweredBody (b c : ℝ) (χ : Ambient d → ℝ) (t : ℝ) : Set (Ambient d) :=
  {x | x∈cthickening (b/2) F.image ∧ φ b c (fun y => t*χ y) x≤0}

variable {b c : ℝ} (H : TubeData F i ν s b c)

theorem loweredBody_zero (χ : Ambient d → ℝ) :
    loweredBody F i ν hs tube b c χ 0=roundedTubeBody F i ν hs tube b c := by
  ext x
  simp only [loweredBody,roundedTubeBody,mem_ofPred_eq,zero_mul,loweredTop_zero,wholeTrench_le_zero_iff]

include H in
theorem mem_loweredBody_iff_of_tube {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    {t : ℝ} (ht : t∈Icc 0 (b/16)) {x : Ambient d} (hx : x∈Ω) :
    x∈loweredBody F i ν hs tube b c χ t ↔ φ b c (fun y => t*χ y) x≤0 := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have top := (le_smoothMax_left (mul_pos H.hc0 H.hb) _ _).trans ((le_max_left _ _).trans h)
  change F.signedNormalHeight outN outTube x-b/2+t*χ x≤0 at top
  have dst := F.infDist_image_eq_max_outwardSignedDistance ν hs tube hx
  have ld : infDist x F.image≤b/2 := by
    rw [dst]
    apply max_le (by linarith [H.hb]); change F.signedNormalHeight outN outTube x≤b/2; linarith [mul_nonneg ht.1 (bound x).1]
  exact (ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) (by linarith [H.hb])).mpr ld

include H in
private theorem lowered_off_collar {χ : Ambient d → ℝ} (bound : ∀ y,χ y∈Icc 0 1)
    {t : ℝ} (ht : t∈Icc 0 (b/16)) {x : Ambient d} (outside : x∉K[b]) :
    x∈loweredBody F i ν hs tube b c χ t ↔ x∈F.image := by
  have hb := H.hb
  have near : x∉thickening (3*b/4) (range F.boundaryMap) := fun hx => outside (thickening_subset_cthickening _ _ hx)
  constructor
  · intro hit
    have big := cthickening_subset_thickening' (by positivity : 0<3*b/4) (by linarith : b/2<3*b/4) F.image hit.1
    rw [thickening_eq_interior_union_frontier F.isCompact_image (by positivity),←F.boundaryMap_range_eq_frontier] at big
    exact interior_subset (big.resolve_right near)
  · intro inside
    have pos := mul_nonneg ht.1 (bound x).1
    have base := signedHeight_le_on_parallel_ball F ν hs tube (le_refl 0) (self_subset_cthickening F.image inside)
    refine ⟨self_subset_cthickening _ inside,?_⟩
    rw [loweredTop_eq_of_far F i ν hs tube H (by linarith : -(b/32)≤t*χ x)]
    · unfold seamTop
      linarith [mul_le_mul_of_nonneg_left (bound x).2 ht.1,ht.2]
    · intro j
      have rn := physical_rim_nonempty F i H.dim j
      have h := mt (mem_thickening_iff_infDist_lt (rn.mono (image_subset_range _ _))).mpr near
      linarith [infDist_le_infDist_of_subset (x:=x) (image_subset_range _ _) rn,le_of_not_gt h]

include H in
/-- Ambient equivalence throughout the physical cap lowering, including
the time at which the moving plane reaches the two material cutting disks. -/
theorem loweredBody_diffeomorph {χ : Ambient d → ℝ} (sc : ContDiff ℝ ∞ χ)
    (bound : ∀ y,χ y∈Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ) (hc : c≤1/128) :
    ∃ D : Ambient d ≃ₘ[ℝ] Ambient d,
      D '' roundedTubeBody F i ν hs tube b c=loweredBody F i ν hs tube b c χ (b/16) := by
  let T := loweredBody F i ν hs tube b c χ
  let f := fun t : ℝ => φ b c (fun y => t*χ y)
  let I := Icc 0 (b/16)
  let J := Ioi (-(b/32))
  have hb := H.hb
  have bs := H.hbs
  have times : I⊆J := fun _ ht => by change -(b/32)<_; linarith [ht.1]
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ Ω) :=
    fun z hz => (lowering_smooth F i ν hs tube H χ sc bound hz.1 hz.2).contDiffWithinAt
  have spatial {t x} (ht : t∈I) (hx : x∈Ω) : ContDiffAt ℝ ∞ (f t) x :=
    (lowering_smooth F i ν hs tube H χ sc bound (times ht) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have reg {t} (ht : t∈I) := fun x hx => lowering_regular F i ν hs tube H sc bound sel hc ht (x:=x) hx
  have room : K[b]⊆Ω := cthickening_subset_thickening' hs (by linarith) _
  have interior_out {t} (ht : t∈I) (x) (hx : x∈closure (T t)) (far : x∉Ω) : x∈interior (T t) := by
    have outer : x∈cthickening (b/2) F.image := closure_minimal (fun _ h => h.1) isClosed_cthickening hx
    have big := cthickening_subset_thickening' hs (by linarith : b/2<s) F.image outer
    rw [thickening_eq_interior_union_frontier F.isCompact_image hs,←F.boundaryMap_range_eq_frontier] at big
    refine mem_interior.mpr ⟨interior F.image ∩ (K[b])ᶜ,?_,isOpen_interior.inter isClosed_cthickening.isOpen_compl,
      big.resolve_right far,fun h => far (room h)⟩
    intro y hy
    exact (lowered_off_collar F i ν hs tube H bound ht hy.2).mpr (interior_subset hy.1)
  have mem (t) (ht : t∈I) (x) (hx : x∈Ω) : x∈T t ↔ f t x≤0 :=
    mem_loweredBody_iff_of_tube F i ν hs tube H bound ht hx
  have regular {t} (ht : t∈I) (x) (hx : x∈Ω) (hz : f t x=0) :=
    And.intro ((spatial ht hx).differentiableAt (by simp)).hasFDerivAt (reg ht x hx hz)
  have cont {t} (ht : t∈I) : ContinuousOn (f t) Ω := fun x hx => (spatial ht hx).continuousAt.continuousWithinAt
  have closed (t) (ht : t∈I) : IsClosed (T t) := isClosed_of_regular_sublevel isOpen_thickening
    (cont ht) (mem t ht) (interior_out ht) (fun x hx hz => ⟨_,regular ht x hx hz⟩)
  have edge (t) (ht : t∈I) := frontier_of_regular_sublevel isOpen_thickening (cont ht)
    (mem t ht) (interior_out ht) (fun x hx hz => ⟨_,regular ht x hx hz⟩)
  have compact (t) (ht : t∈I) : IsCompact (T t) :=
    F.isCompact_image.cthickening.of_isClosed_subset (closed t ht) (fun _ h => h.1)
  have kcomp : IsCompact (K[b]) := (isCompact_range F.boundaryMap.contMDiff.continuous).cthickening
  obtain ⟨D,map,_⟩ := exists_diffeomorph_of_local_steps (𝒯:=T) ∅ (by linarith : 0≤b/16) (by
    intro t ht
    obtain ⟨δ,hd,localStep⟩ := compact_level_family_step isOpen_thickening isOpen_Ioi smooth times compact mem
      edge (fun _ ht => reg ht) kcomp room (fun _ ht _ hu _ far =>
        (lowered_off_collar F i ν hs tube H bound hu far).trans (lowered_off_collar F i ν hs tube H bound ht far).symm) t ht
    refine ⟨δ,hd,fun u hu diff => ?_⟩
    obtain ⟨D,map⟩ := localStep u hu diff
    exact ⟨D,map,fun _ h => h.elim⟩)
  exact ⟨D,(loweredBody_zero F i ν hs tube χ) ▸ map⟩

include H in
theorem loweredBody_smooth_disk (hb8 : b≤s/8) (hc : c≤1/128) :
    ∃ χ : Ambient d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y,χ y∈Icc 0 1) ∧
      SelectsCutCaps F i ν hs tube b χ ∧
      ∃ D : SmoothDiskEmbedding d, D.image=loweredBody F i ν hs tube b c χ (b/16) := by
  obtain ⟨χ,sc,bound,sel⟩ := exists_cut_cap_selector F i ν hs tube H.hb H.hbs
  obtain ⟨Ψ,map⟩ := loweredBody_diffeomorph F i ν hs tube H sc bound sel hc
  obtain ⟨_,_,_,D,image,_⟩ := roundedTubeBody_smooth_disk F i ν hs tube H.dim H.curv H.hb hb8 H.hc0 H.hc1 H.sep H.reach
  exact ⟨χ,sc,bound,sel,D.postcompose Ψ,by rw [SmoothDiskEmbedding.postcompose_image,image,map]⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.loweredBody_smooth_disk
