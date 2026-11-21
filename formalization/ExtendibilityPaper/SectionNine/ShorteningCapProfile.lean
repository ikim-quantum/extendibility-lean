import ExtendibilityPaper.SectionNine.ShorteningPhysicalCap
import ExtendibilityPaper.SectionNine.ShorteningNormalSweep

/-! Place a genuine smooth filled disk on the physical hairpin with precisely
the local forward radius profile required by Lemma 9.9. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Set Real Metric
open scoped Manifold ContDiff RealInnerProductSpace
variable {d : ℕ}

private def placed (d : ℕ) (L r : ℝ) (y : Hairpin.Ambient d) :=
  Hairpin.plane d L 0+r • physicalCapMap d y

private theorem placed_eq (L r : ℝ) (y : Hairpin.Ambient d) :
    placed d L r y = Hairpin.core d L r (2*y 0) +
      (2*r) • Hairpin.normalFrame (2*y 0) (Hairpin.transverse d y) := by
  change Hairpin.plane d L 0+r • (Hairpin.core d 0 1 (2*y 0) +
    Hairpin.normalFrame (2*y 0) (Hairpin.transverse d ((2:ℝ) • y))) = _
  rw [Hairpin.core_rescale d L r,smul_add,add_assoc]
  have h : Hairpin.transverse d ((2:ℝ) • y) = (2:ℝ) • Hairpin.transverse d y := by
    simp [Hairpin.transverse,Hairpin.plane,smul_sub,smul_smul]
  rw [h,Hairpin.normalFrame_smul,smul_smul,mul_comm r]

def capMaterialRadius (r w p c L t : ℝ) := sweepRadius r w p c L (2*t)/(2*r)

private theorem input_smooth (r w p c L : ℝ) : ContDiff ℝ ∞ (capMaterialRadius r w p c L) := by
  unfold capMaterialRadius sweepRadius
  exact ((smooth _ _ _ _).comp (f:=fun t : ℝ => L+r*(2-(2*t)^2)) (by fun_prop)).div_const _

private theorem cap_subset_sweep {r w p c L : ℝ} (hr : 0 < r)
    (hR : ContDiff ℝ ∞ (capMaterialRadius r w p c L)) (hpos : ∀ t, 0 < capMaterialRadius r w p c L t) :
    placed d L r '' (materialCap (by norm_num : (0:ℝ)<7/8) (by norm_num) hR hpos).image ⊆
      normalSweep d r w p c L := by
  rintro _ ⟨y,hy,rfl⟩
  let v := 2*y 0
  let n := (2*r) • Hairpin.normalFrame v (Hairpin.transverse d y)
  refine ⟨v,n,?_,?_,placed_eq _ _ _⟩
  · rw [show ‖n‖ = (2*r)*‖Hairpin.transverse d y‖ by
      simp [n,norm_smul,Real.norm_eq_abs,abs_of_pos hr,Hairpin.normalFrame_norm]]
    have hh := (materialCap_enclosed (by norm_num) (by norm_num) hR hpos hy).2
    exact (le_div_iff₀' (by positivity : 0 < 2*r)).mp hh
  · simp [n,real_inner_smul_left,Hairpin.normalFrame_coordinates,Hairpin.transverse]

private theorem sweep_supported_parameters {r w L : ℝ} (hw : 16 ≤ w) (hr : w ≤ r)
    (v : ℝ) (n x : Hairpin.Ambient d) (hn : ⟪n,deriv (Hairpin.core d 0 1) v⟫=0)
    (he : x = Hairpin.core d L r v+n) (hx : stripStart w L-2 ≤ x 0) :
    |v/2| ≤ 7/8 := by
  by_cases hv : |v| ≤ 1
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · have hne : v ≠ 0 := by rintro rfl; norm_num at hv
    rw [Hairpin.straight_tangent d (lt_of_not_ge hv),real_inner_smul_right,EuclideanSpace.inner_single_right] at hn
    have hn0 : n 0 = 0 := by simpa [hne] using hn
    rw [he] at hx
    change stripStart w L-2 ≤ Hairpin.core d L r v 0+n 0 at hx
    simp only [Hairpin.core,Hairpin.plane_zero,hn0,add_zero,stripStart] at hx
    have hsq : v^2 ≤ 3 := by
      by_contra! h
      nlinarith [mul_pos (by linarith : 0<r) (sub_pos.mpr h)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v+7/4),sq_nonneg (v-7/4)]

private theorem forward_sweep_in_cap {r w p c L : ℝ} (hw : 16 ≤ w) (hr : w ≤ r)
    (hR : ContDiff ℝ ∞ (capMaterialRadius r w p c L)) (hpos : ∀ t, 0 < capMaterialRadius r w p c L t)
    {x : Hairpin.Ambient d} (hx : stripStart w L-2 ≤ x 0) (hs : x ∈ normalSweep d r w p c L) :
    x ∈ placed d L r '' (materialCap (by norm_num : (0:ℝ)<7/8) (by norm_num) hR hpos).image := by
  obtain ⟨v,n,hn,hper,he⟩ := hs
  have hv := sweep_supported_parameters hw hr v n x hper he hx
  have hr' : 0 < 2*r := by linarith
  let t := v/2
  have ht : 2*t=v := by dsimp [t]; ring
  let n' := (2*r)⁻¹ • n
  have hmem : n' ∈ {u : Hairpin.Ambient d | ‖u‖ ≤ capMaterialRadius r w p c L t ∧
      ⟪u,deriv (Hairpin.core d 0 1) v⟫=0} := by
    constructor
    · unfold n' capMaterialRadius
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr',ht,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hr').le
    · simp [n',real_inner_smul_left,hper]
  rw [←Hairpin.normalFrame_disk d 0 zero_lt_one v (capMaterialRadius r w p c L t)] at hmem
  obtain ⟨z,⟨hz,hlen⟩,heq⟩ := hmem
  let y := Hairpin.plane d t 0+z
  have ha : y 0=t := by simp [y,hz]
  have htr : Hairpin.transverse d y=z := by simp [Hairpin.transverse,ha,y]
  refine ⟨y,(materialCap_section (by norm_num) (by norm_num) hR hpos y (ha ▸ hv)).mpr ?_,?_⟩
  · simpa [ha,htr] using hlen
  · rw [placed_eq,ha,ht,htr,heq,he]
    simp only [n',smul_smul,mul_inv_cancel₀ hr'.ne',one_smul]

/-- Read the exact physical profile from any disk carrying the marked normal
parametrization, so that a smooth family can be retained for reach estimates. -/
theorem forward_profile_of_marked_cap {r w p c L : ℝ} (hw : 16 ≤ w) (hr : w ≤ r)
    (hc : 0 ≤ c) (hp : 8 ≤ p) (hL : 3*w ≤ L)
    {P : ℝ → ℝ} (hR : ContDiff ℝ ∞ P) (hpos : ∀ t, 0<P t)
    (hP : P = capMaterialRadius r w p c L)
    (D : SmoothDiskEmbedding (d+2))
    (hD : ∀ x, D.map x = physicalCapMap d ((materialCap (by norm_num : (0:ℝ)<7/8) (by norm_num) hR hpos).map x)) :
    ∀ x, stripStart w L-2 ≤ x 0 →
      (x ∈ (fun y => Hairpin.plane d L 0+r • y) '' D.image ↔ x ∈ tube d r w p c L) := by
  subst P
  let C : SmoothDiskEmbedding (d+2) := materialCap (by norm_num : (0:ℝ)<7/8) (by norm_num) hR hpos
  have he : D.image=physicalCapMap d '' C.image :=
    (congrArg range (funext hD)).trans (range_comp (physicalCapMap d) C.map)
  intro x hx
  rw [he,image_image,←normalSweep_iff_tube (by linarith) hr hc hp hL x (by unfold stripStart at hx; linarith)]
  exact ⟨fun hy => cap_subset_sweep (by linarith) hR hpos hy,
    fun hy => forward_sweep_in_cap hw hr hR hpos hx hy⟩

/-- For sufficiently large bend-to-width ratio there is a smooth filled
disk agreeing with the *literal* physical tube above the circuit cutoff.
The remaining quantitative requirement on this disk is its boundary reach. -/
theorem exists_capped_forward_profile (d : ℕ) :
    ∃ K > 0, ∀ {r w p c L : ℝ}, 16 ≤ w → 0 ≤ c → 2*c < w → 8 ≤ p →
      3*w ≤ L → K*w ≤ r → ∃ F : SmoothDiskEmbedding (d+2),
        ∀ x, stripStart w L-2 ≤ x 0 → (x ∈ F.image ↔ x ∈ tube d r w p c L) := by
  obtain ⟨δ,hδ,hcap⟩ := exists_physicalCap d
  let K := max 1 δ⁻¹
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro r w p c L hw hc hc' hp hL hr
  have hw' : 0 < w := by linarith
  have hrw : w ≤ r := (by simpa using (mul_le_mul_of_nonneg_right (le_max_left 1 δ⁻¹) hw'.le) : w ≤ K*w).trans hr
  have hr' := hw'.trans_le hrw
  let R := capMaterialRadius r w p c L
  have hpos (t : ℝ) : 0 < R t := by
    have hb := (bounds (w:=w) (p:=p) (c:=c) (len:=L) (x:=L+r*(2-(2*t)^2)) hc).1
    exact div_pos (by unfold sweepRadius; linarith) (by linarith)
  have hsmall (t : ℝ) : R t ≤ δ := by
    have hb := (bounds (w:=w) (p:=p) (c:=c) (len:=L) (x:=L+r*(2-(2*t)^2)) hc).2
    have hkw : δ⁻¹*w ≤ r := (mul_le_mul_of_nonneg_right (le_max_right 1 δ⁻¹) hw'.le).trans hr
    have hδw : w ≤ δ*r := (inv_mul_le_iff₀ hδ).mp hkw
    apply (div_le_iff₀ (by linarith : 0<2*r)).mpr
    change arm w p c L (L+r*(2-(2*t)^2)) ≤ _
    nlinarith
  have hs := input_smooth r w p c L
  obtain ⟨D,hD⟩ := hcap (by norm_num : (0:ℝ)<7/8) (by norm_num) hs hpos hsmall
  obtain ⟨F,hF⟩ := cap_affine_image D L hr'
  have himage : F.image = placed d L r '' (materialCap (by norm_num : (0:ℝ)<7/8) (by norm_num) hs hpos).image := by
    rw [hF,hD,image_image]
    rfl
  refine ⟨F,fun x hx => ?_⟩
  rw [himage,←normalSweep_iff_tube hw' hrw hc hp hL x (by unfold stripStart at hx; linarith)]
  exact ⟨fun hy => cap_subset_sweep hr' hs hpos hy,fun hy => forward_sweep_in_cap hw hrw hs hpos hx hy⟩

end ExtendibilityPaper.SectionNine.Retraction
