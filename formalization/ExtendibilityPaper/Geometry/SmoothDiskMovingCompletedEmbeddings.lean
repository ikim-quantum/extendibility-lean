import ExtendibilityPaper.Geometry.SmoothDiskMovingCompletedContainment
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCompletedReadouts
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotionCompletion

/-! # Actual moving completed readouts in the host completion

Inverse ambient coordinates are placed in their literal native copy and
then clamped into the original host's genuine outer completion. The maps
preserve source occurrences throughout the construction. The carrier
membership premise is the conclusion of the uniform completed-containment
theorem, rather than a proposed embedding or physical-lift certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a L b : ℝ} (ha : 0<a)
variable {Z : Type*}
local notation "X" => closedBall F.outerBallCenter (L+b)
local notation "A" => compatibleHostPiece X (F.regularCompatibleUpperHole i (a/4) (by positivity))
local notation "B" => compatibleHostPiece X (F.regularCompatibleLowerHole i (a/4) (by positivity))
local notation "G" => F.regularCompatibleSharedRegion i X a ha
local notation "Host" => F.RegularCompatibleHost i X a ha

/-- Literal positive native occurrence of the inverse moving coordinate. -/
def movingUpperCompletedIntoCarrier (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d)
    (hmem : ∀z,e.symm (physical z)∈A) : Z→Host :=
  fun z=>DoubledCompactSource.left _ _ _ ⟨e.symm (physical z),hmem z⟩

/-- Literal negative native occurrence of the inverse moving coordinate. -/
def movingLowerCompletedIntoCarrier (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d)
    (hmem : ∀z,e.symm (physical z)∈B) : Z→Host :=
  fun z=>DoubledCompactSource.right _ _ _ ⟨e.symm (physical z),hmem z⟩

@[simp] theorem movingUpperCompletedIntoCarrier_physical
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A) (z) :
    F.regularCompatibleHostPhysical i X a ha
      (F.movingUpperCompletedIntoCarrier i ha e physical hmem z)=e.symm (physical z) := rfl

@[simp] theorem movingLowerCompletedIntoCarrier_physical
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B) (z) :
    F.regularCompatibleHostPhysical i X a ha
      (F.movingLowerCompletedIntoCarrier i ha e physical hmem z)=e.symm (physical z) := rfl

section Continuity
variable [TopologicalSpace Z]
theorem continuous_movingUpperCompletedIntoCarrier
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A)
    (hphysical : Continuous physical) : Continuous (F.movingUpperCompletedIntoCarrier i ha e physical hmem) :=
  (DoubledCompactSource.continuous_left _ _ _).comp
    ((e.symm.continuous.comp hphysical).subtype_mk _)

theorem continuous_movingLowerCompletedIntoCarrier
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B)
    (hphysical : Continuous physical) : Continuous (F.movingLowerCompletedIntoCarrier i ha e physical hmem) :=
  (DoubledCompactSource.continuous_right _ _ _).comp
    ((e.symm.continuous.comp hphysical).subtype_mk _)

omit [TopologicalSpace Z] in
theorem movingUpperCompletedIntoCarrier_injective
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A)
    (hphysical : Function.Injective physical) : Function.Injective (F.movingUpperCompletedIntoCarrier i ha e physical hmem) := by
  intro x y h
  apply hphysical
  apply e.symm.injective
  exact congrArg (F.regularCompatibleHostPhysical i X a ha) h

omit [TopologicalSpace Z] in
theorem movingLowerCompletedIntoCarrier_injective
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B)
    (hphysical : Function.Injective physical) : Function.Injective (F.movingLowerCompletedIntoCarrier i ha e physical hmem) := by
  intro x y h
  apply hphysical
  apply e.symm.injective
  exact congrArg (F.regularCompatibleHostPhysical i X a ha) h

variable [CompactSpace Z]
theorem movingUpperCompletedIntoCarrier_isClosedEmbedding
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A)
    (hphysical : IsEmbedding physical) : IsClosedEmbedding (F.movingUpperCompletedIntoCarrier i ha e physical hmem) :=
  (F.continuous_movingUpperCompletedIntoCarrier i ha e physical hmem hphysical.continuous).isClosedEmbedding
    (F.movingUpperCompletedIntoCarrier_injective i ha e physical hmem hphysical.injective)

theorem movingLowerCompletedIntoCarrier_isClosedEmbedding
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B)
    (hphysical : IsEmbedding physical) : IsClosedEmbedding (F.movingLowerCompletedIntoCarrier i ha e physical hmem) :=
  (F.continuous_movingLowerCompletedIntoCarrier i ha e physical hmem hphysical.continuous).isClosedEmbedding
    (F.movingLowerCompletedIntoCarrier_injective i ha e physical hmem hphysical.injective)
end Continuity

section JointContinuity
variable {P : Type*} [TopologicalSpace P] [TopologicalSpace Z]
theorem continuous_movingUpperCompletedIntoCarrier_joint
    (e : P→Ambient d≃ₘ[ℝ] Ambient d) (physical : P×Z→Ambient d)
    (hmem : ∀p z,(e p).symm (physical (p,z))∈A)
    (he : Continuous (fun pz:P×Ambient d=>(e pz.1).symm pz.2))
    (hphysical : Continuous physical) :
    Continuous (fun pz:P×Z=>F.movingUpperCompletedIntoCarrier i ha (e pz.1)
      (fun z=>physical (pz.1,z)) (hmem pz.1) pz.2) :=
  (DoubledCompactSource.continuous_left _ _ _).comp
    ((he.comp (continuous_fst.prodMk hphysical)).subtype_mk _)

theorem continuous_movingLowerCompletedIntoCarrier_joint
    (e : P→Ambient d≃ₘ[ℝ] Ambient d) (physical : P×Z→Ambient d)
    (hmem : ∀p z,(e p).symm (physical (p,z))∈B)
    (he : Continuous (fun pz:P×Ambient d=>(e pz.1).symm pz.2))
    (hphysical : Continuous physical) :
    Continuous (fun pz:P×Z=>F.movingLowerCompletedIntoCarrier i ha (e pz.1)
      (fun z=>physical (pz.1,z)) (hmem pz.1) pz.2) :=
  (DoubledCompactSource.continuous_right _ _ _).comp
    ((he.comp (continuous_fst.prodMk hphysical)).subtype_mk _)
end JointContinuity

variable {R depth : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (haR : a≤R/4) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
include ha haR in
private theorem movingEmbeddings_half_bound : a≤R/2 := by linarith
local notation "ha₂" => movingEmbeddings_half_bound ha haR
local notation "f" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl

/-- Actual map into the original host completion, retaining the upper occurrence. -/
def movingUpperCompletedIntoHostCompletion
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    Z→WorkingCollar.Completion (f).boundary b :=
  F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb ∘
    F.movingUpperCompletedIntoCarrier i ha e physical hmem

/-- Actual map into the original host completion, retaining the lower occurrence. -/
def movingLowerCompletedIntoHostCompletion
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    Z→WorkingCollar.Completion (f).boundary b :=
  F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb ∘
    F.movingLowerCompletedIntoCarrier i ha e physical hmem

section CompletedEmbedding
variable [TopologicalSpace Z] [CompactSpace Z]
theorem movingUpperCompletedIntoHostCompletion_isClosedEmbedding
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A)
    (hphysical : IsEmbedding physical) :
    IsClosedEmbedding (F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb e physical hmem) :=
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).comp
    (F.movingUpperCompletedIntoCarrier_isClosedEmbedding i ha e physical hmem hphysical)

theorem movingLowerCompletedIntoHostCompletion_isClosedEmbedding
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B)
    (hphysical : IsEmbedding physical) :
    IsClosedEmbedding (F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb e physical hmem) :=
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).comp
    (F.movingLowerCompletedIntoCarrier_isClosedEmbedding i ha e physical hmem hphysical)

omit [CompactSpace Z] in
theorem continuous_movingUpperCompletedIntoHostCompletion_joint
    {P : Type*} [TopologicalSpace P]
    (e : P→Ambient d≃ₘ[ℝ] Ambient d) (physical : P×Z→Ambient d)
    (hmem : ∀p z,(e p).symm (physical (p,z))∈A)
    (he : Continuous (fun pz:P×Ambient d=>(e pz.1).symm pz.2))
    (hphysical : Continuous physical) :
    Continuous (fun pz:P×Z=>F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
      (e pz.1) (fun z=>physical (pz.1,z)) (hmem pz.1) pz.2) :=
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).continuous.comp
    (F.continuous_movingUpperCompletedIntoCarrier_joint i ha e physical hmem he hphysical)

omit [CompactSpace Z] in
theorem continuous_movingLowerCompletedIntoHostCompletion_joint
    {P : Type*} [TopologicalSpace P]
    (e : P→Ambient d≃ₘ[ℝ] Ambient d) (physical : P×Z→Ambient d)
    (hmem : ∀p z,(e p).symm (physical (p,z))∈B)
    (he : Continuous (fun pz:P×Ambient d=>(e pz.1).symm pz.2))
    (hphysical : Continuous physical) :
    Continuous (fun pz:P×Z=>F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
      (e pz.1) (fun z=>physical (pz.1,z)) (hmem pz.1) pz.2) :=
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).continuous.comp
    (F.continuous_movingLowerCompletedIntoCarrier_joint i ha e physical hmem he hphysical)
end CompletedEmbedding


set_option maxHeartbeats 1200000 in
/-- On an original point the upper completion map is the literal original
native occurrence, not merely a physically coincident source point. -/
theorem movingUpperCompletedIntoHostCompletion_original
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈A)
    (z : Z) (x : compatibleHostPiece (closedBall F.outerBallCenter (L+0))
      (F.regularCompatibleUpperHole i (a/4) (by positivity)))
    (hx : physical z=e x.val) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb e physical hmem z=
      WorkingCollar.original (f).boundary b (DoubledCompactSource.left _ _ _ x) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  have hxball : dist x.val F.outerBallCenter≤L+0 := x.property.1
  let x' : compatibleHostPiece (closedBall F.outerBallCenter (L+0+b))
      (F.regularCompatibleUpperHole i (a/4) (by positivity)) :=
    ⟨x.val,⟨by change dist x.val F.outerBallCenter≤L+0+b; linarith,x.property.2⟩⟩
  have hraw : F.regularCompatibleHostIntoCompletion i htame hΓ ha ha₂ hL hcover hmargin
      (b:=0) le_rfl hb (DoubledCompactSource.left _ _ _ x')=
      WorkingCollar.original (f).boundary b (DoubledCompactSource.left _ _ _ x) := by
    apply Subtype.ext
    change (F.regularCompatibleHostClampLift i ha (by linarith : 0<L+0)
      (hcover.trans (ball_subset_ball (by linarith))) (DoubledCompactSource.left _ _ _ x'),
      radialBallDepth F.outerBallCenter (L+0) x.val)=(DoubledCompactSource.left _ _ _ x,0)
    rw [F.regularCompatibleHostClampLift_left i ha (by linarith) _ (by linarith)]
    apply Prod.ext
    · apply congrArg (DoubledCompactSource.left _ _ _)
      apply Subtype.ext
      exact radialBallClamp_eq_self F.outerBallCenter (by linarith) x.property.1
    · exact min_eq_left (by linarith [hxball])
  have hpull : e.symm (physical z)=x.val := by rw [hx,e.symm_apply_apply]
  simpa only [movingUpperCompletedIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion,movingUpperCompletedIntoCarrier,
    hpull,x',DoubledCompactSource.left,DoubledCompactSource.right,
    DoubledCompactSource.upper,DoubledCompactSource.lower,add_zero] using hraw

set_option maxHeartbeats 1200000 in
/-- On an original point the lower completion map is the literal original
native occurrence, not merely a physically coincident source point. -/
theorem movingLowerCompletedIntoHostCompletion_original
    (e : Ambient d≃ₘ[ℝ] Ambient d) (physical : Z→Ambient d) (hmem : ∀z,e.symm (physical z)∈B)
    (z : Z) (x : compatibleHostPiece (closedBall F.outerBallCenter (L+0))
      (F.regularCompatibleLowerHole i (a/4) (by positivity)))
    (hx : physical z=e x.val) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb e physical hmem z=
      WorkingCollar.original (f).boundary b (DoubledCompactSource.right _ _ _ x) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  have hxball : dist x.val F.outerBallCenter≤L+0 := x.property.1
  let x' : compatibleHostPiece (closedBall F.outerBallCenter (L+0+b))
      (F.regularCompatibleLowerHole i (a/4) (by positivity)) :=
    ⟨x.val,⟨by change dist x.val F.outerBallCenter≤L+0+b; linarith,x.property.2⟩⟩
  have hraw : F.regularCompatibleHostIntoCompletion i htame hΓ ha ha₂ hL hcover hmargin
      (b:=0) le_rfl hb (DoubledCompactSource.right _ _ _ x')=
      WorkingCollar.original (f).boundary b (DoubledCompactSource.right _ _ _ x) := by
    apply Subtype.ext
    change (F.regularCompatibleHostClampLift i ha (by linarith : 0<L+0)
      (hcover.trans (ball_subset_ball (by linarith))) (DoubledCompactSource.right _ _ _ x'),
      radialBallDepth F.outerBallCenter (L+0) x.val)=(DoubledCompactSource.right _ _ _ x,0)
    rw [F.regularCompatibleHostClampLift_right i ha (by linarith) _ (by linarith)]
    apply Prod.ext
    · apply congrArg (DoubledCompactSource.right _ _ _)
      apply Subtype.ext
      exact radialBallClamp_eq_self F.outerBallCenter (by linarith) x.property.1
    · exact min_eq_left (by linarith [hxball])
  have hpull : e.symm (physical z)=x.val := by rw [hx,e.symm_apply_apply]
  simpa only [movingLowerCompletedIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion,movingLowerCompletedIntoCarrier,
    hpull,x',DoubledCompactSource.left,DoubledCompactSource.right,
    DoubledCompactSource.upper,DoubledCompactSource.lower,add_zero] using hraw


/-- Physical evaluation uses the actual moved host normal field. Its outer
normal agrees automatically with the fixed outer sphere. -/
theorem movingUpperCompletedIntoHostCompletion_physical {ρ : ℝ}
    (p q : ℝ→Ambient d≃ₘ[ℝ] Ambient d)
    (hp : ∀t x,x∉F.image→p t x=x) (hq : ∀t x,x∉F.image→q t x=x)
    (t : ℝ) (physical : Z→Ambient d) (hmem : ∀z,(p t).symm (physical z)∈A) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    ∀v:TameParameterSpace.Point (f).boundary ρ,
      (∀y,v.f.map y=F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+0)) p q t y)→
      ∀z,v.completedMap b
        (F.movingUpperCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
          (p t) physical hmem z)=physical z := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  intro v hmap z
  let x : compatibleHostPiece (closedBall F.outerBallCenter (L+0+b))
      (F.regularCompatibleUpperHole i (a/4) (by positivity)) :=
    ⟨(p t).symm (physical z),by simpa only [add_zero] using hmem z⟩
  have hne : (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+0+b)) a ha).Nonempty := by
    simpa only [add_zero] using F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  have hraw := F.regularCompatibleHostMotionIntoCompletion_physical i ha htame hΓ ha₂ hL hcover hmargin
    (b:=0) le_rfl hb p q hp hq t (DoubledCompactSource.left _ _ _ x) v hmap
  rw [F.regularCompatibleHostMotion_left i ha _ isClosed_closedBall hne p q hp hq t x] at hraw
  change _=p t ((p t).symm (physical z)) at hraw
  rw [(p t).apply_symm_apply] at hraw
  simpa only [movingUpperCompletedIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion,movingUpperCompletedIntoCarrier,x,DoubledCompactSource.left,DoubledCompactSource.right,
    DoubledCompactSource.upper,DoubledCompactSource.lower,add_zero] using hraw


/-- Physical evaluation uses the actual moved host normal field. Its outer
normal agrees automatically with the fixed outer sphere. -/
theorem movingLowerCompletedIntoHostCompletion_physical {ρ : ℝ}
    (p q : ℝ→Ambient d≃ₘ[ℝ] Ambient d)
    (hp : ∀t x,x∉F.image→p t x=x) (hq : ∀t x,x∉F.image→q t x=x)
    (t : ℝ) (physical : Z→Ambient d) (hmem : ∀z,(q t).symm (physical z)∈B) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    ∀v:TameParameterSpace.Point (f).boundary ρ,
      (∀y,v.f.map y=F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+0)) p q t y)→
      ∀z,v.completedMap b
        (F.movingLowerCompletedIntoHostCompletion i ha htame hΓ haR hL hcover hmargin hb
          (q t) physical hmem z)=physical z := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  intro v hmap z
  let x : compatibleHostPiece (closedBall F.outerBallCenter (L+0+b))
      (F.regularCompatibleLowerHole i (a/4) (by positivity)) :=
    ⟨(q t).symm (physical z),by simpa only [add_zero] using hmem z⟩
  have hne : (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+0+b)) a ha).Nonempty := by
    simpa only [add_zero] using F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  have hraw := F.regularCompatibleHostMotionIntoCompletion_physical i ha htame hΓ ha₂ hL hcover hmargin
    (b:=0) le_rfl hb p q hp hq t (DoubledCompactSource.right _ _ _ x) v hmap
  rw [F.regularCompatibleHostMotion_right i ha _ isClosed_closedBall hne p q hp hq t x] at hraw
  change _=q t ((q t).symm (physical z)) at hraw
  rw [(q t).apply_symm_apply] at hraw
  simpa only [movingLowerCompletedIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion,movingLowerCompletedIntoCarrier,x,DoubledCompactSource.left,DoubledCompactSource.right,
    DoubledCompactSource.upper,DoubledCompactSource.lower,add_zero] using hraw

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoHostCompletion_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoHostCompletion_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoCarrier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoCarrier_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingUpperCompletedIntoCarrier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoCarrier_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoCarrier_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingUpperCompletedIntoCarrier_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoHostCompletion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoHostCompletion_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingUpperCompletedIntoHostCompletion_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingUpperCompletedIntoHostCompletion_original,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoCarrier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoCarrier_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingLowerCompletedIntoCarrier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoCarrier_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoCarrier_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingLowerCompletedIntoCarrier_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoHostCompletion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoHostCompletion_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_movingLowerCompletedIntoHostCompletion_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.movingLowerCompletedIntoHostCompletion_original] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
