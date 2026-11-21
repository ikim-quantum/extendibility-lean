import ExtendibilityPaper.SectionNine.ShorteningMaterialCap
import ExtendibilityPaper.Geometry.RoundedLensVerticalStretch
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! A capped finger can be lengthened by translating its distal cap and
inserting a literal Euclidean cylinder, while fixing the proximal cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin
variable {d : ℕ}

def axis (d : ℕ) : Hairpin.Ambient d := EuclideanSpace.single 0 1
private theorem axis_norm (d : ℕ) : ‖axis d‖=1 := by simp [axis]
private theorem inner_axis (x : Hairpin.Ambient d) : inner ℝ (axis d) x = x 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

def shift (L x : ℝ) := L/2 + L/2 * verticalStretchSign (1/2) x

theorem shift_neg {x : ℝ} (h : x≤ -1/4) (L : ℝ) : shift L x=0 := by
  rw [shift,verticalStretchSign_neg_one (by norm_num) (by linarith : x≤ -(1/2:ℝ)/2)]
  ring

theorem shift_pos {x : ℝ} (h : 1/4≤x) (L : ℝ) : shift L x=L := by
  rw [shift,verticalStretchSign_one (by norm_num) (by linarith : (1/2:ℝ)/2≤x)]
  ring

theorem smooth_shift : ContDiff ℝ ∞ (fun z : ℝ×ℝ => shift z.1 z.2) := by
  unfold shift
  exact (contDiff_fst.div_const _).add ((contDiff_fst.div_const _).mul
    ((verticalStretchSign_contDiff _).comp contDiff_snd))

/-- An explicit global diffeomorphism. Its axial derivative is at least one. -/
def stretch (d : ℕ) {L : ℝ} (hL : 0≤L) :
    Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d :=
  let F := normalFrame (axis d) (axis_norm d)
  F.symm.toDiffeomorph.trans ((verticalStretchDiffeomorph (E:=normalHyperplane (axis d))
    (b:=1/2) (by norm_num) (mid:=fun _ => L/2) (amplitude:=fun _ => L/2)
    contDiff_const contDiff_const (fun _ => (by linarith : 0≤L/2))).trans F.toDiffeomorph)

theorem stretch_apply {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d) :
    stretch d hL x=x+shift L (x 0) • axis d := by
  let F := normalFrame (axis d) (axis_norm d)
  have hx := F.apply_symm_apply x
  change ((F.symm x).1 : Hairpin.Ambient d)+(L/2+(F.symm x).2+L/2*verticalStretchSign (1/2) (F.symm x).2) • axis d=_
  have hfst : ((F.symm x).1 : Hairpin.Ambient d)+(F.symm x).2 • axis d=x := hx
  have hs : (F.symm x).2=x 0 := inner_axis x
  rw [hs] at hfst ⊢
  rw [show L/2+x 0+L/2*verticalStretchSign (1/2) (x 0)=x 0+shift L (x 0) by unfold shift; ring,add_smul,←add_assoc,hfst]

theorem stretch_axial {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d) :
    stretch d hL x 0=x 0+shift L (x 0) := by simp [stretch_apply,axis]

theorem stretch_transverse {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d) :
    transverse d (stretch d hL x)=transverse d x := by
  unfold transverse
  rw [stretch_axial,stretch_apply]
  simp [plane,axis,add_smul]

theorem axial_strict {L : ℝ} (hL : 0≤L) : StrictMono (fun s => s+shift L s) := by
  intro s t h
  have h' := mul_le_mul_of_nonneg_left ((verticalStretchSign_monotone (b:=1/2) (by norm_num)) h.le) ((by linarith : 0≤L/2))
  unfold shift
  linarith

def short (d : ℕ) : SmoothDiskEmbedding (d+2) :=
  Retraction.materialCap (a:=1/2) (by norm_num) (by norm_num)
    (R:=fun _ => (1/2:ℝ)) contDiff_const (fun _ => by norm_num)

def finger (d : ℕ) {L : ℝ} (hL : 0≤L) := (short d).postcompose (stretch d hL)

theorem finger_map {L : ℝ} (hL : 0≤L) (x : RoundBall.Source (d+2)) :
    (finger d hL).map x=(short d).map x+shift L ((short d).map x 0) • axis d :=
  stretch_apply _ _

/-- Both the radius and caps are independent of the inserted axial length. -/
theorem finger_cylinder {L : ℝ} (hL : 0≤L) (x : Hairpin.Ambient d)
    (hl : -(1/2)≤x 0) (hr : x 0≤L+1/2) :
    x∈(finger d hL).image ↔ ‖transverse d x‖≤1/2 := by
  let y := (stretch d hL).symm x
  have he : stretch d hL y=x := (stretch d hL).apply_symm_apply x
  have hx : x 0=y 0+shift L (y 0) := by rw [←stretch_axial hL y,he]
  have hy : |y 0|≤1/2 := by
    apply abs_le.mpr
    constructor
    · apply (axial_strict hL).le_iff_le.mp
      simp only [shift_neg (by norm_num : -(1/2:ℝ)≤ -1/4),add_zero,←hx]
      exact hl
    · apply (axial_strict hL).le_iff_le.mp
      simp only [shift_pos (by norm_num : 1/4≤(1/2:ℝ)),←hx]
      linarith
  have htr : transverse d x=transverse d y := he ▸ stretch_transverse hL y
  have hmem : x∈(finger d hL).image ↔ y∈(short d).image := by
    rw [finger,SmoothDiskEmbedding.postcompose_image]
    exact (stretch d hL).toEquiv.image_eq_preimage_symm _ ▸ Iff.rfl
  rw [hmem,htr]
  exact Retraction.materialCap_section (by norm_num) (by norm_num)
    (R:=fun _ => (1/2:ℝ)) contDiff_const (fun _ => by norm_num) y hy

theorem finger_bounds {L : ℝ} (hL : 0≤L) {x : Hairpin.Ambient d}
    (hx : x∈(finger d hL).image) :
    -1≤x 0 ∧ x 0≤L+1 ∧ ‖transverse d x‖≤1/2 := by
  rw [finger,SmoothDiskEmbedding.postcompose_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have h := Retraction.materialCap_enclosed (a:=1/2) (by norm_num) (by norm_num)
    (R:=fun _ => (1/2:ℝ)) contDiff_const (fun _ => by norm_num) hy
  rw [stretch_axial,stretch_transverse]
  have hb := verticalStretchSign_bounds (1/2) (y 0)
  have hl := mul_le_mul_of_nonneg_left hb.1 ((by linarith : 0≤L/2))
  have hr := mul_le_mul_of_nonneg_left hb.2 ((by linarith : 0≤L/2))
  exact ⟨by dsimp [shift]; linarith [(abs_le.mp h.1).1],by dsimp [shift]; linarith [(abs_le.mp h.1).2],h.2⟩

/-- The full material family is jointly smooth at the cap junctions. -/
theorem smooth_finger {L : ℝ → ℝ} (hs : ContDiff ℝ ∞ L) (hL : ∀ t,0≤L t) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundBall.Source (d+2) => (finger d (hL z.1)).map z.2) := by
  have hmap : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞ (fun z : ℝ×RoundBall.Source (d+2) => (short d).map z.2) := (short d).map.contMDiff.comp contMDiff_snd
  have hax := ((PiLp.proj 2 (fun _ : Fin (d+2) => ℝ) 0).contDiff.contMDiff.comp hmap)
  simp only [finger_map]
  exact hmap.add ((smooth_shift.contMDiff.comp ((hs.contMDiff.comp contMDiff_fst).prodMk_space hax)).smul contMDiff_const)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
