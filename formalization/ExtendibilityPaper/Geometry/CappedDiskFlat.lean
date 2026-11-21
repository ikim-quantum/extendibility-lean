import ExtendibilityPaper.Geometry.CappedDiskMap
import ExtendibilityPaper.Geometry.FlatDiskNeighborhood
import ExtendibilityPaper.Geometry.ClosedBallNearestCone
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame

/-!
# The capped source is the actual rounded flat-disk neighborhood

The explicit flat map sends `(v,t,s)` to `v+t*n+s*v`. Its image is exactly
the closed metric neighborhood of the flat disk. Its inverse is unique,
and compactness upgrades the continuous bijection to a homeomorphism.
Composing with the convex-body ball homeomorphism gives the topology of
the capped source itself, without any product-neighborhood assumption.
-/

noncomputable section
open Set Metric Topology
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.CappedDisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (n : E) (hn : ‖n‖=1) {a : ℝ}

/-- The literal capped model map into the physical flat normal coordinates. -/
def flatMap (p : Source (normalHyperplane n) a) : E :=
  (p.val.1:E)+p.val.2.1 • n+p.val.2.2 • (p.val.1:E)

theorem continuous_flatMap (a : ℝ) :
    Continuous (flatMap n : Source (normalHyperplane n) a → E) :=
  continuous_physicalMap (fun v : normalHyperplane n => (v:E)) (fun _ => n)
    (fun v : normalHyperplane n => (v:E)) continuous_subtype_val continuous_const
    (fun _ _ => continuous_subtype_val.continuousAt) a

include hn

theorem flatMap_eq_frame (p : Source (normalHyperplane n) a) :
    flatMap n p=normalFrame n hn ((1+p.val.2.2) • p.val.1,p.val.2.1) := by
  simp only [flatMap,normalFrame_apply,add_smul,one_smul,Submodule.coe_add,Submodule.coe_smul]
  abel

theorem flatMap_height (p : Source (normalHyperplane n) a) :
    ⟪n,flatMap n p⟫_ℝ=p.val.2.1 := by
  rw [flatMap_eq_frame n hn,inner_normalFrame]

theorem flatMap_projection (p : Source (normalHyperplane n) a) :
    projectionToHyperplane n hn (flatMap n p)=(1+p.val.2.2) • p.val.1 := by
  rw [flatMap_eq_frame n hn,projectionToHyperplane_normalFrame]

/-- The outward coefficient is recovered from the horizontal radius. -/
theorem flatMap_conormal (p : Source (normalHyperplane n) a) :
    max (‖projectionToHyperplane n hn (flatMap n p)‖-1) 0=p.val.2.2 := by
  rw [flatMap_projection,norm_smul,Real.norm_of_nonneg (by linarith [p.property.2.1])]
  rcases rim_or_zero p.property with hv | hs
  · rw [hv,mul_one]
    simpa only [add_sub_cancel_left] using max_eq_left p.property.2.1
  · rw [hs,add_zero,one_mul]
    exact max_eq_right (sub_nonpos.mpr p.property.1)

theorem flatMap_injective : Function.Injective (flatMap n : Source (normalHyperplane n) a → E) := by
  intro p q hpq
  have ht : p.val.2.1=q.val.2.1 := by
    simpa only [flatMap_height n hn] using congrArg (fun z => ⟪n,z⟫_ℝ) hpq
  have hs : p.val.2.2=q.val.2.2 := by
    simpa only [flatMap_conormal n hn] using
      congrArg (fun z => max (‖projectionToHyperplane n hn z‖-1) 0) hpq
  have hv : p.val.1=q.val.1 := by
    have hh := congrArg (projectionToHyperplane n hn) hpq
    rw [flatMap_projection,flatMap_projection,← hs] at hh
    exact (smul_right_injective (normalHyperplane n)
      (by linarith [p.property.2.1] : (1+p.val.2.2)≠0)) hh
  exact Subtype.ext (Prod.ext hv (Prod.ext ht hs))

/-- Orthogonality and complementary slackness give the exact flat length. -/
theorem norm_flat_displacement_sq {v : normalHyperplane n} {t s : ℝ}
    (hcomp : s*(1-‖v‖)=0) : ‖t • n+s • (v:E)‖^2=t^2+s^2 := by
  have horth : ⟪n,(v:E)⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [norm_add_sq_real,norm_smul,norm_smul,hn,real_inner_smul_left,
    real_inner_smul_right,horth]
  simp only [mul_zero,add_zero,mul_one,Real.norm_eq_abs,Submodule.norm_coe,mul_pow,sq_abs]
  rcases mul_eq_zero.mp hcomp with hs | hv
  · simp [hs]
  · have hvone : ‖v‖=1 := by linarith
    simp [hvone]

theorem flatMap_dist_sq (p : Source (normalHyperplane n) a) :
    dist (flatMap n p) (p.val.1:E)^2=p.val.2.1^2+p.val.2.2^2 := by
  rw [dist_eq_norm]
  have he : flatMap n p-(p.val.1:E)=p.val.2.1 • n+p.val.2.2 • (p.val.1:E) := by
    dsimp [flatMap]
    abel
  rw [he]
  exact norm_flat_displacement_sq n hn p.property.2.2.1

theorem flatMap_mem_neighborhood (ha : 0≤a) (p : Source (normalHyperplane n) a) :
    flatMap n p∈cthickening a (FlatDisk.disk n) := by
  apply mem_cthickening_of_dist_le _ (p.val.1:E) _ _
  · exact ⟨p.val.1.property,mem_closedBall_zero_iff.mpr p.property.1⟩
  · apply (sq_le_sq₀ dist_nonneg ha).mp
    rw [flatMap_dist_sq n hn]
    exact p.property.2.2.2

variable [ProperSpace E]

/-- Every point of the genuine flat-disk neighborhood has capped coordinates,
obtained from an actual nearest disk point and the proved ball polar. -/
theorem flatMap_surjective_neighborhood (ha : 0≤a)
    {z : E} (hz : z∈cthickening a (FlatDisk.disk n)) :
    ∃ p : Source (normalHyperplane n) a, flatMap n p=z := by
  obtain ⟨q,hq,hqdist⟩ := (FlatDisk.isCompact_disk n).exists_infDist_eq_dist
    ⟨0,FlatDisk.zero_mem_disk n⟩ z
  let v : normalHyperplane n := ⟨q,hq.1⟩
  have hv : v∈closedBall (0:normalHyperplane n) 1 := by
    rw [mem_closedBall_zero_iff]
    change ‖q‖≤1
    exact mem_closedBall_zero_iff.mp hq.2
  have hmin : ∀ u∈closedBall (0:normalHyperplane n) 1, dist z (v:E)≤dist z (u:E) := by
    intro u hu
    rw [show (v:E)=q from rfl,← hqdist]
    exact infDist_le_dist_of_mem ⟨u.property,by
      simpa only [mem_closedBall,dist_zero_right,Submodule.norm_coe] using hu⟩
  obtain ⟨s,hs,hpull,hcomp⟩ := nearest_closedBall_adjoint_cone hv
    (normalHyperplane n).subtypeL.hasFDerivAt.hasFDerivWithinAt hmin
  have hproj : projectionToHyperplane n hn (z-q)=s • v := by
    rw [← hpull]
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪horizontalProjection n (z-q),(u:E)⟫_ℝ=⟪z-q,(u:E)⟫_ℝ
    have hu : ⟪n,(u:E)⟫_ℝ=0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
    simp [horizontalProjection_apply,inner_sub_left,real_inner_smul_left,hu]
  let t := ⟪n,z-q⟫_ℝ
  have hres : z-q=t • n+s • (v:E) := by
    have hh := (normalFrame n hn).apply_symm_apply (z-q)
    rw [normalFrame_symm_apply,normalFrame_apply,hproj,Submodule.coe_smul] at hh
    exact hh.symm.trans (add_comm _ _)
  have hda : dist z q≤a := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hz)
    have hi : infDist z (FlatDisk.disk n)≤a := by
      simpa only [infDist,ENNReal.toReal_ofReal ha] using hh
    rwa [hqdist] at hi
  have hsq : t^2+s^2≤a^2 := by
    rw [← norm_flat_displacement_sq n hn hcomp,← hres,← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg ha).mpr hda
  let p : Source (normalHyperplane n) a :=
    ⟨(v,t,s),mem_closedBall_zero_iff.mp hv,hs,hcomp,hsq⟩
  refine ⟨p,?_⟩
  change q+t • n+s • (v:E)=z
  rw [add_assoc,← hres]
  abel

/-- The explicit capped model is homeomorphic to the actual closed flat
metric neighborhood. The inverse comes from a proved bijection. -/
def flatNeighborhoodHomeomorph (ha : 0≤a) :
    Source (normalHyperplane n) a ≃ₜ cthickening a (FlatDisk.disk n) := by
  let f : Source (normalHyperplane n) a → cthickening a (FlatDisk.disk n) :=
    fun p => ⟨flatMap n p,flatMap_mem_neighborhood n hn ha p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact flatMap_injective n hn (congrArg Subtype.val hpq)
    · intro z
      obtain ⟨p,hp⟩ := flatMap_surjective_neighborhood n hn ha z.property
      exact ⟨p,Subtype.ext hp⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hf) ((continuous_flatMap n a).subtype_mk _)

@[simp] theorem flatNeighborhoodHomeomorph_apply (ha : 0≤a)
    (p : Source (normalHyperplane n) a) :
    (flatNeighborhoodHomeomorph n hn ha p).val=flatMap n p := rfl

/-- The actual capped source is a closed ball of the ambient dimension. -/
def ballHomeomorph (ha : 0<a) :
    Source (normalHyperplane n) a ≃ₜ closedBall (0:E) 1 :=
  (flatNeighborhoodHomeomorph n hn ha.le).trans (FlatDisk.neighborhoodBallHomeomorph n ha)

end ExtendibilityPaper.Geometry.CappedDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap,
      ``ExtendibilityPaper.Geometry.CappedDisk.continuous_flatMap,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_eq_frame,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_height,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_projection,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_conormal,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_injective,
      ``ExtendibilityPaper.Geometry.CappedDisk.norm_flat_displacement_sq,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_dist_sq,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_mem_neighborhood,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatMap_surjective_neighborhood,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatNeighborhoodHomeomorph,
      ``ExtendibilityPaper.Geometry.CappedDisk.flatNeighborhoodHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.CappedDisk.ballHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
