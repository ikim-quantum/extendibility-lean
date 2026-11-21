import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostClamp
import ExtendibilityPaper.Geometry.DoubledCompactSourceDescend

/-! The actual global carrier clamp, descended from its two native copies.
The gluing proof preserves actual shared membership and therefore retains
unshared duplicate source occurrences. Auxiliary heights are recomputed in
the target carrier; no literal subtype inclusion is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a L T : ℝ} (ha : 0 < a) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter L)

include hL hcover in
/-- The clamp preserves genuine shared membership, including the seam. -/
theorem regularCompatibleClamp_mem_shared {x : Ambient d}
    (hx : x ∈ F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha) :
    radialBallClamp F.outerBallCenter L x ∈
      F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha := by
  by_cases hi : dist x F.outerBallCenter ≤ L
  · rw [radialBallClamp_eq_self F.outerBallCenter hL hi]
    exact ⟨⟨⟨hi,hx.1.1.2⟩,⟨hi,hx.1.2.2⟩⟩,hx.2⟩
  · exact F.sphere_subset_regularCompatibleSharedRegion i ha hcover
      (radialBallClamp_mem_sphere F.outerBallCenter hL (le_of_not_ge hi))

include hL hcover in
private theorem clamp_shared_nonempty (hLT : L ≤ T) :
    (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha).Nonempty := by
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := F.outerBallCenter) |>.mpr (hL.le.trans hLT)
  exact ⟨x,F.sphere_subset_regularCompatibleSharedRegion i ha
    (hcover.trans (ball_subset_ball hLT)) hx⟩

/-- Equal native source points have equal clamped native target points. -/
theorem regularCompatibleClamp_copy_compatibility (hLT : L ≤ T)
    (x : F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter T) a ha)
    (y : F.regularCompatibleRightPiece i (closedBall F.outerBallCenter T) a ha)
    (hxy : DoubledCompactSource.left _ _
      (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha) x =
      DoubledCompactSource.right _ _ _ y) :
    DoubledCompactSource.left _ _
      (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha)
      (F.regularCompatibleClampLeft i ha hL hcover x) =
      DoubledCompactSource.right _ _ _ (F.regularCompatibleClampRight i ha hL hcover y) := by
  obtain ⟨he,hs⟩ := (DoubledCompactSource.left_eq_right_iff
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.clamp_shared_nonempty i ha hL hcover hLT) x y).mp hxy
  exact DoubledCompactSource.left_eq_right_of_mem_shared _ _
    (congrArg (radialBallClamp F.outerBallCenter L) he)
    (F.regularCompatibleClamp_mem_shared i ha hL hcover hs)

/-- The full carrier clamp is chosen from the original two-copy cover.
Its exact identities and continuity follow from the compatibility above. -/
def regularCompatibleHostClampLift :
    F.RegularCompatibleHost i (closedBall F.outerBallCenter T) a ha →
      F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha :=
  DoubledCompactSource.descend
    (fun x => DoubledCompactSource.left _ _ _ (F.regularCompatibleClampLeft i ha hL hcover x))
    (fun x => DoubledCompactSource.right _ _ _ (F.regularCompatibleClampRight i ha hL hcover x))

@[simp] theorem regularCompatibleHostClampLift_left (hLT : L ≤ T)
    (x : F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter T) a ha) :
    F.regularCompatibleHostClampLift i ha hL hcover (DoubledCompactSource.left _ _ _ x) =
      DoubledCompactSource.left _ _ _ (F.regularCompatibleClampLeft i ha hL hcover x) :=
  DoubledCompactSource.descend_left _ _ (F.regularCompatibleClamp_copy_compatibility i ha hL hcover hLT) x

@[simp] theorem regularCompatibleHostClampLift_right (hLT : L ≤ T)
    (x : F.regularCompatibleRightPiece i (closedBall F.outerBallCenter T) a ha) :
    F.regularCompatibleHostClampLift i ha hL hcover (DoubledCompactSource.right _ _ _ x) =
      DoubledCompactSource.right _ _ _ (F.regularCompatibleClampRight i ha hL hcover x) :=
  DoubledCompactSource.descend_right _ _ (F.regularCompatibleClamp_copy_compatibility i ha hL hcover hLT) x

/-- The physical formula is the literal radial clamp on every occurrence. -/
@[simp] theorem regularCompatibleHostClampLift_physical (hLT : L ≤ T)
    (z : F.RegularCompatibleHost i (closedBall F.outerBallCenter T) a ha) :
    F.regularCompatibleHostPhysical i _ a ha (F.regularCompatibleHostClampLift i ha hL hcover z) =
      radialBallClamp F.outerBallCenter L (F.regularCompatibleHostPhysical i _ a ha z) := by
  rcases DoubledCompactSource.exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [F.regularCompatibleHostClampLift_left i ha hL hcover hLT]
    rfl
  · rw [F.regularCompatibleHostClampLift_right i ha hL hcover hLT]
    rfl

theorem continuous_regularCompatibleHostClampLift (hLT : L ≤ T) :
    Continuous (F.regularCompatibleHostClampLift i (T := T) ha hL hcover) := by
  apply DoubledCompactSource.continuous_descend
    ((isCompact_closedBall _ _).diff isOpen_interior)
    ((isCompact_closedBall _ _).diff isOpen_interior)
    ((DoubledCompactSource.continuous_left _ _ _).comp
      (F.continuous_regularCompatibleClampLeft i ha hL hcover))
    ((DoubledCompactSource.continuous_right _ _ _).comp
      (F.continuous_regularCompatibleClampRight i ha hL hcover))
    (F.regularCompatibleClamp_copy_compatibility i ha hL hcover hLT)

/-- Outside the original radius, the same global clamp lands in the actual
canonical shared outer boundary occurrence. -/
theorem regularCompatibleHostClampLift_eq_outerOccurrence (hLT : L ≤ T)
    (z : F.RegularCompatibleHost i (closedBall F.outerBallCenter T) a ha)
    (hz : L ≤ dist (F.regularCompatibleHostPhysical i _ a ha z) F.outerBallCenter) :
    F.regularCompatibleHostClampLift i ha hL hcover z =
      F.regularCompatibleOuterOccurrence i ha hcover
        ⟨radialBallClamp F.outerBallCenter L (F.regularCompatibleHostPhysical i _ a ha z),
          radialBallClamp_mem_sphere F.outerBallCenter hL hz⟩ := by
  rcases DoubledCompactSource.exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [F.regularCompatibleHostClampLift_left i ha hL hcover hLT]
    exact F.regularCompatibleClampLeft_eq_outerOccurrence i ha hL hcover x hz
  · rw [F.regularCompatibleHostClampLift_right i ha hL hcover hLT]
    exact F.regularCompatibleClampRight_eq_outerOccurrence i ha hL hcover x hz

include hL hcover in
/-- Sharedness of a clamped point reflects actual sharedness of its original
physical point. Outside the old sphere, the cover proves it is away from all
holes and from the original disk. -/
theorem regularCompatible_shared_of_clamp_shared {x : Ambient d}
    (hx : x ∈ closedBall F.outerBallCenter T)
    (hs : radialBallClamp F.outerBallCenter L x ∈
      F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha) :
    x ∈ F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha := by
  by_cases hi : dist x F.outerBallCenter ≤ L
  · rw [radialBallClamp_eq_self F.outerBallCenter hL hi] at hs
    exact ⟨⟨⟨hx,hs.1.1.2⟩,⟨hx,hs.1.2.2⟩⟩,hs.2⟩
  · apply F.shell_subset_compatibleHostSharedRegion i
      (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
      (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha)
      (by positivity : 0 < 2*a) (by linarith : 3*a/8 ≤ 2*a)
    exact ⟨hx,fun ht => hi (hcover ht).le⟩

private theorem clamp_left_right_fiber (hLT : L ≤ T)
    (x : F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter T) a ha)
    (y : F.regularCompatibleRightPiece i (closedBall F.outerBallCenter T) a ha)
    (he : x.val = y.val)
    (hc : F.regularCompatibleHostClampLift i ha hL hcover (DoubledCompactSource.left _ _ _ x) =
      F.regularCompatibleHostClampLift i ha hL hcover (DoubledCompactSource.right _ _ _ y)) :
    DoubledCompactSource.left _ _
      (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha) x =
      DoubledCompactSource.right _ _ _ y := by
  rw [F.regularCompatibleHostClampLift_left i ha hL hcover hLT,
    F.regularCompatibleHostClampLift_right i ha hL hcover hLT] at hc
  have hs := ((DoubledCompactSource.left_eq_right_iff
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.clamp_shared_nonempty i ha hL hcover le_rfl) _ _).mp hc).2
  exact DoubledCompactSource.left_eq_right_of_mem_shared x y he
    (F.regularCompatible_shared_of_clamp_shared i ha hL hcover x.property.1 hs)

/-- The global clamp never identifies two distinct occurrences over the
same physical point. This does not assert global physical injectivity. -/
theorem regularCompatibleHostClampLift_injective_on_physical_fibers (hLT : L ≤ T)
    {x y : F.RegularCompatibleHost i (closedBall F.outerBallCenter T) a ha}
    (hphys : F.regularCompatibleHostPhysical i _ a ha x =
      F.regularCompatibleHostPhysical i _ a ha y)
    (hclamp : F.regularCompatibleHostClampLift i ha hL hcover x =
      F.regularCompatibleHostClampLift i ha hL hcover y) : x = y := by
  rcases DoubledCompactSource.exists_copy x with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
    rcases DoubledCompactSource.exists_copy y with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact congrArg (DoubledCompactSource.left _ _ _) (Subtype.ext hphys)
  · exact F.clamp_left_right_fiber i ha hL hcover hLT p q hphys hclamp
  · exact (F.clamp_left_right_fiber i ha hL hcover hLT q p hphys.symm hclamp.symm).symm
  · exact congrArg (DoubledCompactSource.right _ _ _) (Subtype.ext hphys)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClamp_mem_shared,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleClamp_copy_compatibility,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift_left,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift_right,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift_physical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostClampLift,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift_eq_outerOccurrence,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_shared_of_clamp_shared,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostClampLift_injective_on_physical_fibers] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
