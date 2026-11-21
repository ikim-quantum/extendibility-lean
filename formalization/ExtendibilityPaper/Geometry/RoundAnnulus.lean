import ExtendibilityPaper.Geometry.RoundBallTameSphere
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Homeomorph.Lemmas

/-! The actual compact radial source of a round annulus.
The source is a unit sphere times a closed unit interval. Its physical map
and its two endpoint spheres are explicit. This module uses the genuine
product manifold model; it does not assume a half-space atlas or tameness. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus

abbrev Source (d : ℕ) := RoundBall.Boundary d × Icc (0 : ℝ) 1
abbrev Boundary (d : ℕ) := RoundBall.Boundary d ⊕ RoundBall.Boundary d

variable (d : ℕ) [NeZero d]

/-- Physical closed shell, with both bounding spheres included. -/
def shell (center : Ambient d) (L w : ℝ) : Set (Ambient d) :=
  {x | L-w ≤ dist x center ∧ dist x center ≤ L}

def radius (L w : ℝ) (p : Source d) : ℝ := L-w*p.2.val

def physicalMap (center : Ambient d) (L w : ℝ) (p : Source d) : Ambient d :=
  center + radius d L w p • (p.1 : Ambient d)

omit [NeZero d] in
theorem radius_bounds (L w : ℝ) (hw : 0 ≤ w) (p : Source d) :
    L-w ≤ radius d L w p ∧ radius d L w p ≤ L := by
  have hp := p.2.property
  dsimp only [radius]
  constructor <;> nlinarith [hp.1,hp.2]

omit [NeZero d] in
theorem radius_pos (L w : ℝ) (hw : 0 ≤ w) (hwL : w < L) (p : Source d) :
    0 < radius d L w p := (sub_pos.mpr hwL).trans_le (radius_bounds d L w hw p).1

omit [NeZero d] in
theorem continuous_physicalMap (center : Ambient d) (L w : ℝ) :
    Continuous (physicalMap d center L w) := by
  unfold physicalMap radius
  exact continuous_const.add ((continuous_const.sub
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
      (continuous_subtype_val.comp continuous_fst))

/-- Smoothness in the actual sphere-times-interval atlas. -/
theorem contMDiff_physicalMap (center : Ambient d) (L w : ℝ) :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞ (physicalMap d center L w) := by
  unfold physicalMap radius
  exact contMDiff_const.add ((contMDiff_const.sub
    (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).smul
      ((RoundBall.contMDiff_boundary_coe d).comp contMDiff_fst))

theorem dist_physicalMap (center : Ambient d) (L w : ℝ) (hw : 0 ≤ w)
    (hwL : w < L) (p : Source d) :
    dist (physicalMap d center L w p) center = radius d L w p := by
  rw [dist_eq_norm,physicalMap,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (radius_pos d L w hw hwL p),RoundBall.RadialCollar.norm_sphere,mul_one]

theorem physicalMap_injective (center : Ambient d) (L w : ℝ) (hw : 0 < w)
    (hwL : w < L) : Function.Injective (physicalMap d center L w) := by
  intro p q he
  have hr := congrArg (fun x => dist x center) he
  rw [dist_physicalMap d center L w hw.le hwL,
    dist_physicalMap d center L w hw.le hwL] at hr
  have ht : p.2 = q.2 := by
    apply Subtype.ext
    dsimp only [radius] at hr
    nlinarith
  have hn : p.1 = q.1 := by
    apply Subtype.ext
    change center + radius d L w p • (p.1 : Ambient d) =
      center + radius d L w q • (q.1 : Ambient d) at he
    rw [hr] at he
    exact smul_right_injective (Ambient d) (radius_pos d L w hw.le hwL q).ne'
      (add_left_cancel he)
  exact Prod.ext hn ht

theorem physicalMap_range (center : Ambient d) (L w : ℝ) (hw : 0 < w)
    (hwL : w < L) : range (physicalMap d center L w) = shell d center L w := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change L-w ≤ dist (physicalMap d center L w p) center ∧
      dist (physicalMap d center L w p) center ≤ L
    rw [dist_physicalMap d center L w hw.le hwL]
    exact radius_bounds d L w hw.le p
  · rintro ⟨hl,hu⟩
    have hd : 0 < dist x center := (sub_pos.mpr hwL).trans_le hl
    have hx : x-center ≠ 0 := norm_ne_zero_iff.mp (by
      simpa only [dist_eq_norm] using hd.ne')
    let n : RoundBall.Boundary d :=
      ⟨‖x-center‖⁻¹ • (x-center),by
        rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    let t : Icc (0:ℝ) 1 := ⟨(L-dist x center)/w,
      div_nonneg (sub_nonneg.mpr hu) hw.le,
      (div_le_one hw).mpr (by linarith)⟩
    refine ⟨(n,t),?_⟩
    have hr : radius d L w (n,t) = dist x center := by
      dsimp only [radius,t]
      field_simp
      ring
    rw [physicalMap,hr]
    change center + dist x center • (‖x-center‖⁻¹ • (x-center)) = x
    rw [dist_eq_norm,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    abel

theorem isEmbedding_physicalMap (center : Ambient d) (L w : ℝ) (hw : 0 < w)
    (hwL : w < L) : Topology.IsEmbedding (physicalMap d center L w) :=
  ((continuous_physicalMap d center L w).isClosedEmbedding
    (physicalMap_injective d center L w hw hwL)).isEmbedding

/-- The literal physical shell, including both spherical boundary components. -/
def physicalHomeomorph (center : Ambient d) (L w : ℝ) (hw : 0 < w)
    (hwL : w < L) : Source d ≃ₜ shell d center L w :=
  (isEmbedding_physicalMap d center L w hw hwL).toHomeomorph.trans
    (Homeomorph.setCongr (physicalMap_range d center L w hw hwL))

@[simp] theorem physicalHomeomorph_apply (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (p : Source d) :
    (physicalHomeomorph d center L w hw hwL p).val = physicalMap d center L w p := rfl

def outerInclusion (n : RoundBall.Boundary d) : Source d := (n,0)
def innerInclusion (n : RoundBall.Boundary d) : Source d := (n,1)

def boundaryInclusion : Boundary d → Source d := Sum.elim (outerInclusion d) (innerInclusion d)

omit [NeZero d] in
@[simp] theorem physicalMap_outer (center : Ambient d) (L w : ℝ) (n : RoundBall.Boundary d) :
    physicalMap d center L w (outerInclusion d n) = center + L • (n : Ambient d) := by
  simp [physicalMap,radius,outerInclusion]

omit [NeZero d] in
@[simp] theorem physicalMap_inner (center : Ambient d) (L w : ℝ) (n : RoundBall.Boundary d) :
    physicalMap d center L w (innerInclusion d n) = center + (L-w) • (n : Ambient d) := by
  simp [physicalMap,radius,innerInclusion]

theorem contMDiff_outerInclusion :
    ContMDiff (𝓡 (d-1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ (outerInclusion d) :=
  contMDiff_id.prodMk contMDiff_const

theorem contMDiff_innerInclusion :
    ContMDiff (𝓡 (d-1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ (innerInclusion d) :=
  contMDiff_id.prodMk contMDiff_const

theorem contMDiff_boundaryInclusion :
    ContMDiff (𝓡 (d-1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ (boundaryInclusion d) :=
  (contMDiff_outerInclusion d).sumElim (contMDiff_innerInclusion d)

theorem boundaryInclusion_injective : Function.Injective (boundaryInclusion d) := by
  intro n m he
  cases n with
  | inl n =>
    cases m with
    | inl m => exact congrArg Sum.inl (congrArg Prod.fst he)
    | inr m =>
      have ht := congrArg (fun p : Source d => p.2.val) he
      norm_num [boundaryInclusion,outerInclusion,innerInclusion] at ht
  | inr n =>
    cases m with
    | inl m =>
      have ht := congrArg (fun p : Source d => p.2.val) he
      norm_num [boundaryInclusion,outerInclusion,innerInclusion] at ht
    | inr m => exact congrArg Sum.inr (congrArg Prod.fst he)

theorem isEmbedding_boundaryInclusion : Topology.IsEmbedding (boundaryInclusion d) :=
  ((contMDiff_boundaryInclusion d).continuous.isClosedEmbedding
    (boundaryInclusion_injective d)).isEmbedding

theorem boundaryInclusion_range :
    range (boundaryInclusion d) =
      ((𝓡 (d-1)).prod (𝓡∂ 1)).boundary (Source d) := by
  rw [boundary_product]
  ext p
  constructor
  · rintro ⟨n,rfl⟩
    cases n
    · exact ⟨mem_univ _,Or.inl rfl⟩
    · exact ⟨mem_univ _,Or.inr rfl⟩
  · rintro ⟨_,ht⟩
    rcases ht with ht | ht
    · exact ⟨Sum.inl p.1,Prod.ext rfl ht.symm⟩
    · exact ⟨Sum.inr p.1,Prod.ext rfl ht.symm⟩

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contMDiff_physicalMap,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isEmbedding_boundaryInclusion,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.boundaryInclusion_range] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
