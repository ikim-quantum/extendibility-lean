import ExtendibilityPaper.Geometry.RoundSphereTents
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Actual radial coordinates on a sphere of radius S

The source points lie on the radius-S sphere itself. Their normal offset
is injective above the center and takes closed coordinate bands to exact
closed radial shells. Adjoining the unchanged inner core gives the whole
closed ball at the requested outer height.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S : ℝ}

/-- The actual outward normal offset of the radius-S sphere. -/
def sourceOffset (hS : 0 < S) (p : Sphere d S × ℝ) : Ambient d :=
  p.1.val + p.2 • unitNormal hS p.1

/-- The finite signed radial band, based on the actual radius-S sphere. -/
def offsetBand (b a : ℝ) : Set (Sphere d S × ℝ) :=
  Set.univ ×ˢ Icc (-b) a

theorem sourceOffset_eq_smul_unitNormal (hS : 0 < S) (p : Sphere d S × ℝ) :
    sourceOffset hS p = (S+p.2) • unitNormal hS p.1 := by
  rw [sourceOffset, add_smul, radius_smul_unitNormal]

theorem sourceOffset_norm (hS : 0 < S) (p : Sphere d S × ℝ) :
    ‖sourceOffset hS p‖ = |S+p.2| := by
  rw [sourceOffset_eq_smul_unitNormal, norm_smul, Real.norm_eq_abs, norm_unitNormal, mul_one]

theorem sourceOffset_norm_of_nonneg (hS : 0 < S) (p : Sphere d S × ℝ)
    (hp : 0 ≤ S+p.2) : ‖sourceOffset hS p‖ = S+p.2 := by
  rw [sourceOffset_norm, abs_of_nonneg hp]

theorem continuous_sourceOffset (hS : 0 < S) : Continuous (sourceOffset (d := d) hS) := by
  unfold sourceOffset unitNormal
  fun_prop

/-- Positive radial distance distinguishes both the sphere point and the
normal height. -/
theorem sourceOffset_injOn_positive (hS : 0 < S) :
    Set.InjOn (sourceOffset (d := d) hS) {p | -S < p.2} := by
  intro p hp q hq heq
  have hp' : 0 < S+p.2 := by change -S < p.2 at hp; linarith
  have hq' : 0 < S+q.2 := by change -S < q.2 at hq; linarith
  have ht : p.2 = q.2 := by
    have hn := congrArg norm heq
    rw [sourceOffset_norm_of_nonneg hS p hp'.le,
      sourceOffset_norm_of_nonneg hS q hq'.le] at hn
    linarith
  apply Prod.ext _ ht
  apply Subtype.ext
  have hn : unitNormal hS p.1 = unitNormal hS q.1 := by
    apply smul_right_injective (M := Ambient d) hp'.ne'
    simpa only [sourceOffset_eq_smul_unitNormal, ← ht] using heq
  rw [← radius_smul_unitNormal hS p.1, ← radius_smul_unitNormal hS q.1, hn]

/-- Every band with positive inner radius is mapped injectively. -/
theorem sourceOffset_injOn_band (hS : 0 < S) {b a : ℝ} (hbS : b < S) :
    Set.InjOn (sourceOffset (d := d) hS) (offsetBand b a) := by
  apply (sourceOffset_injOn_positive hS).mono
  intro p hp
  have hlow := hp.2.1
  change -S < p.2
  linarith

/-- The part of the actual sphere's band below height s is exactly the
closed shell of radii S-b and S+s. -/
theorem sourceOffset_image_band_subgraph (hS : 0 < S) {b a s : ℝ}
    (hbS : b < S) (_hs : -b ≤ s) (hsa : s ≤ a) :
    sourceOffset (d := d) hS '' (offsetBand b a ∩ {p | p.2 ≤ s}) =
      {x | S-b ≤ ‖x‖ ∧ ‖x‖ ≤ S+s} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hband,hheight⟩,rfl⟩
    have hlow := hband.2.1
    change p.2 ≤ s at hheight
    change S-b ≤ ‖sourceOffset hS p‖ ∧ ‖sourceOffset hS p‖ ≤ S+s
    rw [sourceOffset_norm_of_nonneg hS p (by linarith)]
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hlow,hhigh⟩
    have hx : x ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
    let y : Sphere d S := ⟨S • NormedSpace.normalize x, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS, NormedSpace.norm_normalize hx, mul_one]⟩
    have hy : unitNormal hS y = NormedSpace.normalize x := by
      change S⁻¹ • (S • NormedSpace.normalize x) = _
      rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    refine ⟨(y,‖x‖-S),⟨?_,?_⟩,?_⟩
    · exact ⟨Set.mem_univ _,by dsimp; constructor <;> linarith⟩
    · dsimp
      linarith
    · rw [sourceOffset_eq_smul_unitNormal]
      change (S+(‖x‖-S)) • unitNormal hS y = x
      rw [hy, add_sub_cancel, NormedSpace.norm_smul_normalize]

theorem sourceOffset_image_band (hS : 0 < S) {b a : ℝ}
    (hbS : b < S) (hba : -b ≤ a) :
    sourceOffset (d := d) hS '' offsetBand b a =
      {x | S-b ≤ ‖x‖ ∧ ‖x‖ ≤ S+a} := by
  rw [← sourceOffset_image_band_subgraph hS hbS hba le_rfl]
  congr 1
  exact (Set.inter_eq_left.mpr (fun _ hp => hp.2.2)).symm

/-- Adjoining the fixed inner ball fills the shell exactly, including both
closed radial boundaries. -/
theorem closedBall_union_sourceOffset_image_band_subgraph (hS : 0 < S)
    {b a s : ℝ} (hbS : b < S) (hs : -b ≤ s) (hsa : s ≤ a) :
    closedBall (0 : Ambient d) (S-b) ∪
      sourceOffset hS '' (offsetBand b a ∩ {p | p.2 ≤ s}) =
        closedBall 0 (S+s) := by
  rw [sourceOffset_image_band_subgraph hS hbS hs hsa]
  ext x
  simp only [Set.mem_union, mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  constructor
  · rintro (hcore | ⟨_,hupper⟩)
    · linarith
    · exact hupper
  · intro hupper
    by_cases hcore : ‖x‖ ≤ S-b
    · exact Or.inl hcore
    · exact Or.inr ⟨(not_le.mp hcore).le,hupper⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceOffset_norm,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceOffset_injOn_positive,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceOffset_injOn_band,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceOffset_image_band_subgraph,
      ``ExtendibilityPaper.Geometry.RoundSphere.closedBall_union_sourceOffset_image_band_subgraph] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
