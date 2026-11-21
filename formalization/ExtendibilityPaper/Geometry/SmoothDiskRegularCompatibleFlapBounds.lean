import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHost

/-!
# Filled-flap bounds in the original disk coordinates

Each actual native flap avoids the opposite closed hemisphere. Its portion
on the wrong side of the coordinate hyperplane therefore lies in a strictly
smaller concentric ball. These compact bounds supply an interior-supported
vertical compression of the filled flaps, including their deep interior.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a)

/-- The entire left filled flap, in the original closed-disk coordinates. -/
def regularCompatibleLeftFlap : Set (RoundBall.Source d) :=
  {x | F.map x∉interior (F.regularCompatibleUpperHole i (a/4) (by positivity))}

/-- The entire right filled flap, in the original closed-disk coordinates. -/
def regularCompatibleRightFlap : Set (RoundBall.Source d) :=
  {x | F.map x∉interior (F.regularCompatibleLowerHole i (a/4) (by positivity))}

theorem isCompact_regularCompatibleLeftFlap : IsCompact (F.regularCompatibleLeftFlap i ha) :=
  ((isClosed_compl_iff.mpr isOpen_interior).preimage F.map.contMDiff.continuous).isCompact

theorem isCompact_regularCompatibleRightFlap : IsCompact (F.regularCompatibleRightFlap i ha) :=
  ((isClosed_compl_iff.mpr isOpen_interior).preimage F.map.contMDiff.continuous).isCompact

/-- A left flap point on the original sphere belongs strictly to the lower hemisphere. -/
theorem regularCompatibleLeftFlap_boundary_negative (x : RoundBall.Source d)
    (hx : x∈F.regularCompatibleLeftFlap i ha) (hboundary : ‖x.val‖=1) : x.val i<0 := by
  by_contra hn
  have hp : F.map x∈F.upperPatch i := by
    let n : RoundBall.Boundary d := ⟨x.val,by simpa only [mem_sphere,dist_zero_right] using hboundary⟩
    refine ⟨n,le_of_not_gt hn,?_⟩
    exact congrArg F.map (Subtype.ext rfl)
  exact hx (F.eighth_neighborhood_subset_interior_regularCompatibleUpperHole i ha
    (self_subset_cthickening _ hp))

/-- A right flap point on the original sphere belongs strictly to the upper hemisphere. -/
theorem regularCompatibleRightFlap_boundary_positive (x : RoundBall.Source d)
    (hx : x∈F.regularCompatibleRightFlap i ha) (hboundary : ‖x.val‖=1) : 0<x.val i := by
  by_contra hn
  have hp : F.map x∈F.lowerPatch i := by
    let n : RoundBall.Boundary d := ⟨x.val,by simpa only [mem_sphere,dist_zero_right] using hboundary⟩
    refine ⟨n,le_of_not_gt hn,?_⟩
    exact congrArg F.map (Subtype.ext rfl)
  exact hx (F.eighth_neighborhood_subset_interior_regularCompatibleLowerHole i ha
    (self_subset_cthickening _ hp))

/-- The wrong-side part of the actual left flap fits inside one smaller ball. -/
theorem regularCompatibleLeftFlap_exists_innerRadius :
    ∃ r∈Ioo (0:ℝ) 1, ∀ x∈F.regularCompatibleLeftFlap i ha,
      0≤x.val i → ‖x.val‖<r := by
  let S := F.regularCompatibleLeftFlap i ha ∩ {x : RoundBall.Source d | 0≤x.val i}
  have hS : IsCompact S := (F.isCompact_regularCompatibleLeftFlap i ha).inter_right
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val))
  have hball : Subtype.val '' S⊆ball (0 : Ambient d) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hle : ‖x.val‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
    apply mem_ball_zero_iff.mpr
    exact lt_of_le_of_ne hle (fun he =>
      (not_lt_of_ge hx.2) (F.regularCompatibleLeftFlap_boundary_negative i ha x hx.1 he))
  obtain ⟨r,hr,hsmall⟩ := exists_pos_lt_subset_ball (by norm_num : (0:ℝ)<1)
    (hS.image continuous_subtype_val).isClosed hball
  exact ⟨r,hr,fun x hx hi => mem_ball_zero_iff.mp (hsmall ⟨x,⟨hx,hi⟩,rfl⟩)⟩

/-- The wrong-side part of the actual right flap fits inside one smaller ball. -/
theorem regularCompatibleRightFlap_exists_innerRadius :
    ∃ r∈Ioo (0:ℝ) 1, ∀ x∈F.regularCompatibleRightFlap i ha,
      x.val i≤0 → ‖x.val‖<r := by
  let S := F.regularCompatibleRightFlap i ha ∩ {x : RoundBall.Source d | x.val i≤0}
  have hS : IsCompact S := (F.isCompact_regularCompatibleRightFlap i ha).inter_right
    (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val) continuous_const)
  have hball : Subtype.val '' S⊆ball (0 : Ambient d) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hle : ‖x.val‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
    apply mem_ball_zero_iff.mpr
    exact lt_of_le_of_ne hle (fun he =>
      (not_lt_of_ge hx.2) (F.regularCompatibleRightFlap_boundary_positive i ha x hx.1 he))
  obtain ⟨r,hr,hsmall⟩ := exists_pos_lt_subset_ball (by norm_num : (0:ℝ)<1)
    (hS.image continuous_subtype_val).isClosed hball
  exact ⟨r,hr,fun x hx hi => mem_ball_zero_iff.mp (hsmall ⟨x,⟨hx,hi⟩,rfl⟩)⟩

/-- One reference radius works for both actual filled flaps. -/
theorem regularCompatibleFlaps_exists_innerRadius :
    ∃ r∈Ioo (0:ℝ) 1,
      (∀ x∈F.regularCompatibleLeftFlap i ha, 0≤x.val i → ‖x.val‖<r) ∧
      (∀ x∈F.regularCompatibleRightFlap i ha, x.val i≤0 → ‖x.val‖<r) := by
  obtain ⟨r,hr,hleft⟩ := F.regularCompatibleLeftFlap_exists_innerRadius i ha
  obtain ⟨s,hs,hright⟩ := F.regularCompatibleRightFlap_exists_innerRadius i ha
  exact ⟨max r s,⟨hr.1.trans_le (le_max_left _ _),max_lt hr.2 hs.2⟩,
    fun x hx hi => (hleft x hx hi).trans_le (le_max_left _ _),
    fun x hx hi => (hright x hx hi).trans_le (le_max_right _ _)⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftFlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightFlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleLeftFlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleRightFlap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftFlap_boundary_negative,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightFlap_boundary_positive,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftFlap_exists_innerRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightFlap_exists_innerRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleFlaps_exists_innerRadius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
