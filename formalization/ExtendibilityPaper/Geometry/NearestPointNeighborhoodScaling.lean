import ExtendibilityPaper.Geometry.NearestPointLevelTube
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Scaling genuine metric neighborhoods along their nearest-point rays

The same actual nearest point is preserved while its normal displacement
is scaled. Full normal-ray prolongation, proved from uniqueness of nearest
points, supplies the distance equation. Continuity holds also on the
original compact set, which is fixed pointwise. No distortion bound or
smoothness of the nearest-point projection is claimed.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
  (hreach : ∀ x ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist x p=infDist x S)
  {a b : ℝ} (ha : 0<a) (hb : 0<b) (haR : a<R) (hbR : b<R)

/-- The literal ambient nearest-point radial scaling formula. -/
def neighborhoodScale (a b : ℝ) (x : E) : E :=
  extension hS R x + (b/a) • (x-extension hS R x)

omit [InnerProductSpace ℝ E] [ProperSpace E] in
include ha in
private theorem infDist_le_of_mem_cthickening {x : E} (hx : x ∈ cthickening a S) :
    infDist x S ≤ a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
  simpa only [infDist,ENNReal.toReal_ofReal ha.le] using hh

omit [InnerProductSpace ℝ E] [ProperSpace E] in
include hne ha in
private theorem mem_cthickening_of_infDist_le {x : E} (hx : infDist x S ≤ a) :
    x ∈ cthickening a S :=
  (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) ha.le).mpr hx

include hreach ha hb haR hbR hne in
/-- Exact distance scaling and preservation of the actual nearest point,
including points of S itself. -/
theorem neighborhoodScale_spec {x : E} (hx : x ∈ cthickening a S) :
    infDist (neighborhoodScale hS R a b x) S = (b/a)*infDist x S ∧
    extension hS R (neighborhoodScale hS R a b x) = extension hS R x ∧
    neighborhoodScale hS R a b x ∈ cthickening b S := by
  have hda : infDist x S ≤ a := infDist_le_of_mem_cthickening ha hx
  have hdR : infDist x S < R := hda.trans_lt haR
  have hxR : x ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr hdR
  have hPdist : ‖x-extension hS R x‖ = infDist x S := by
    rw [extension_of_mem hS hxR]
    exact (dist_eq_norm _ _).symm.trans (map_dist hS R ⟨x,hxR⟩)
  have hc : 0<b/a := div_pos hb ha
  have hscaled : (b/a)*infDist x S ≤ b := by
    calc
      _ ≤ (b/a)*a := mul_le_mul_of_nonneg_left hda hc.le
      _ = b := div_mul_cancel₀ _ ha.ne'
  by_cases hd0 : infDist x S=0
  · have hP : extension hS R x=x := (sub_eq_zero.mp (norm_eq_zero.mp (hPdist.trans hd0))).symm
    have hscale : neighborhoodScale hS R a b x=x := by simp [neighborhoodScale,hP]
    refine ⟨by simp only [hscale,hd0,mul_zero],by rw [hscale],?_⟩
    rw [hscale]
    exact mem_cthickening_of_infDist_le hne hb (by rw [hd0]; exact hb.le)
  · have hd : 0 < infDist x S := lt_of_le_of_ne infDist_nonneg (Ne.symm hd0)
    let t := (b/a)*infDist x S-infDist x S
    have ht : t ∈ Ioo (-(infDist x S)) (R-infDist x S) := by
      have hp := mul_pos hc hd
      have hu := hscaled.trans_lt hbR
      dsimp only [t]
      constructor <;> linarith
    have heq : x+t • levelNormal hS R (infDist x S) x = neighborhoodScale hS R a b x := by
      have hcoef : t*(infDist x S)⁻¹=b/a-1 := by
        dsimp only [t]
        field_simp
      rw [levelNormal,smul_smul,hcoef,sub_smul,one_smul]
      dsimp only [neighborhoodScale]
      abel
    have hh := level_offset_spec hS R hreach hd hdR rfl ht
    rw [heq] at hh
    have hedist : infDist (neighborhoodScale hS R a b x) S=(b/a)*infDist x S := by
      rw [hh.1]
      dsimp only [t]
      ring
    exact ⟨hedist,hh.2.1,mem_cthickening_of_infDist_le hne hb (hedist.le.trans hscaled)⟩

include hreach hne ha hb haR hbR in
/-- Reversing the two radii is an actual inverse on the whole closed neighborhood. -/
theorem neighborhoodScale_inverse {x : E} (hx : x ∈ cthickening a S) :
    neighborhoodScale hS R b a (neighborhoodScale hS R a b x)=x := by
  have hproj := (neighborhoodScale_spec hS hne R hreach ha hb haR hbR hx).2.1
  change extension hS R (neighborhoodScale hS R a b x) +
    (a/b) • (neighborhoodScale hS R a b x-extension hS R (neighborhoodScale hS R a b x))=x
  rw [hproj]
  dsimp only [neighborhoodScale]
  rw [add_sub_cancel_left,smul_smul,show (a/b)*(b/a)=1 by field_simp,one_smul]
  abel

omit [ProperSpace E] in
include hreach ha haR in
/-- Continuity uses the already proved continuous metric projection;
there is no singularity along the original set. -/
theorem continuousOn_neighborhoodScale :
    ContinuousOn (neighborhoodScale hS R a b) (cthickening a S) := by
  have hP := (continuousOn_extension hS R hreach).mono
    (cthickening_subset_thickening' (ha.trans haR) haR S)
  exact hP.add ((continuousOn_id.sub hP).const_smul (b/a))

/-- The actual closed metric neighborhoods below reach are homeomorphic by
nearest-point ray scaling, with the opposite scaling as inverse. -/
def neighborhoodScalingHomeomorph : cthickening a S ≃ₜ cthickening b S where
  toFun x := ⟨neighborhoodScale hS R a b x.val,
    (neighborhoodScale_spec hS hne R hreach ha hb haR hbR x.property).2.2⟩
  invFun x := ⟨neighborhoodScale hS R b a x.val,
    (neighborhoodScale_spec hS hne R hreach hb ha hbR haR x.property).2.2⟩
  left_inv x := Subtype.ext (neighborhoodScale_inverse hS hne R hreach ha hb haR hbR x.property)
  right_inv x := Subtype.ext (neighborhoodScale_inverse hS hne R hreach hb ha hbR haR x.property)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_neighborhoodScale hS R hreach ha haR)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_neighborhoodScale hS R hreach hb hbR)).subtype_mk _

@[simp] theorem neighborhoodScalingHomeomorph_apply (x : cthickening a S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR x).val =
      extension hS R x.val+(b/a) • (x.val-extension hS R x.val) := rfl

@[simp] theorem neighborhoodScalingHomeomorph_symm_apply (x : cthickening b S) :
    ((neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR).symm x).val =
      extension hS R x.val+(a/b) • (x.val-extension hS R x.val) := rfl

/-- The homeomorphism fixes every original point of the compact set. -/
theorem neighborhoodScalingHomeomorph_fixed {x : E} (hx : x ∈ S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR
      ⟨x,self_subset_cthickening (δ := a) S hx⟩).val=x := by
  have hxR := self_subset_thickening (ha.trans haR) S hx
  have he : extension hS R x=x := by
    rw [extension_of_mem hS hxR]
    exact map_eq_self hS (ha.trans haR) x hx
  simp only [neighborhoodScalingHomeomorph_apply,he,sub_self,smul_zero,add_zero]

/-- Strict metric interiors correspond exactly, not merely by inclusion. -/
theorem neighborhoodScalingHomeomorph_mem_thickening_iff (x : cthickening a S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR x).val ∈ thickening b S ↔
      x.val ∈ thickening a S := by
  rw [mem_thickening_iff_infDist_lt hne,mem_thickening_iff_infDist_lt hne]
  change infDist (neighborhoodScale hS R a b x.val) S<b ↔ _
  rw [(neighborhoodScale_spec hS hne R hreach ha hb haR hbR x.property).1]
  have he : (b/a)*a=b := div_mul_cancel₀ _ ha.ne'
  conv_lhs => rhs; rw [← he]
  exact mul_lt_mul_iff_right₀ (div_pos hb ha)

/-- The positive distance boundaries are carried to their corresponding
boundaries, including every point at the closed outer endpoint. -/
theorem neighborhoodScalingHomeomorph_mem_frontier_iff (x : cthickening a S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR x).val ∈ frontier (thickening b S) ↔
      x.val ∈ frontier (thickening a S) := by
  rw [frontier_thickening_eq_infDist_level S hb,frontier_thickening_eq_infDist_level S ha]
  change infDist (neighborhoodScale hS R a b x.val) S=b ↔ infDist x.val S=a
  rw [(neighborhoodScale_spec hS hne R hreach ha hb haR hbR x.property).1]
  have he : (b/a)*a=b := div_mul_cancel₀ _ ha.ne'
  conv_lhs => rhs; rw [← he]
  exact mul_right_inj' (div_pos hb ha).ne'

omit [ProperSpace E] in
include hS hreach hne ha haR in
/-- Below reach, a distance-level point cannot be an interior point of the
closed tube: it would make the nonzero distance derivative vanish. -/
theorem interior_cthickening_eq_thickening :
    interior (cthickening a S)=thickening a S := by
  apply subset_antisymm
  · intro x hx
    apply (mem_thickening_iff_infDist_lt hne).mpr
    have hda := infDist_le_of_mem_cthickening ha (interior_subset hx)
    by_contra hnot
    have he : infDist x S=a := le_antisymm hda (le_of_not_gt hnot)
    have hxR : x ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr (he.trans_lt haR)
    have hm : IsLocalMax (fun y : E => infDist y S) x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      rw [he]
      exact infDist_le_of_mem_cthickening ha hy
    have hn := norm_fderiv_infDist hS R hreach hxR (ha.trans_eq he.symm)
    rw [hm.fderiv_eq_zero,norm_zero] at hn
    norm_num at hn
  · exact interior_maximal (thickening_subset_cthickening a S) isOpen_thickening

omit [ProperSpace E] in
include hS hreach hne ha haR in
theorem frontier_cthickening_eq_infDist_level :
    frontier (cthickening a S)={x : E | infDist x S=a} := by
  rw [isClosed_cthickening.frontier_eq,
    interior_cthickening_eq_thickening hS hne R hreach ha haR,
    ← closure_thickening ha S,← isOpen_thickening.frontier_eq]
  exact frontier_thickening_eq_infDist_level S ha

/-- The actual topological interiors of the two closed neighborhoods correspond. -/
theorem neighborhoodScalingHomeomorph_mem_interior_iff (x : cthickening a S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR x).val ∈ interior (cthickening b S) ↔
      x.val ∈ interior (cthickening a S) := by
  rw [interior_cthickening_eq_thickening hS hne R hreach hb hbR,
    interior_cthickening_eq_thickening hS hne R hreach ha haR]
  exact neighborhoodScalingHomeomorph_mem_thickening_iff hS hne R hreach ha hb haR hbR x

/-- The actual frontiers of the closed neighborhoods correspond as well. -/
theorem neighborhoodScalingHomeomorph_mem_closed_frontier_iff (x : cthickening a S) :
    (neighborhoodScalingHomeomorph hS hne R hreach ha hb haR hbR x).val ∈ frontier (cthickening b S) ↔
      x.val ∈ frontier (cthickening a S) := by
  rw [frontier_cthickening_eq_infDist_level hS hne R hreach hb hbR,
    frontier_cthickening_eq_infDist_level hS hne R hreach ha haR,
    ← frontier_thickening_eq_infDist_level S hb,← frontier_thickening_eq_infDist_level S ha]
  exact neighborhoodScalingHomeomorph_mem_frontier_iff hS hne R hreach ha hb haR hbR x

open Lean Elab Command in
run_cmd do
  for decl in #[``neighborhoodScale_spec, ``neighborhoodScale_inverse,
      ``continuousOn_neighborhoodScale, ``neighborhoodScalingHomeomorph,
      ``neighborhoodScalingHomeomorph_apply, ``neighborhoodScalingHomeomorph_symm_apply,
      ``neighborhoodScalingHomeomorph_fixed,
      ``neighborhoodScalingHomeomorph_mem_thickening_iff,
      ``neighborhoodScalingHomeomorph_mem_frontier_iff,
      ``interior_cthickening_eq_thickening, ``frontier_cthickening_eq_infDist_level,
      ``neighborhoodScalingHomeomorph_mem_interior_iff,
      ``neighborhoodScalingHomeomorph_mem_closed_frontier_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.NearestPoint
