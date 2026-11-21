import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniform
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportSeparated
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTracks
import ExtendibilityPaper.Geometry.TamePointSimilarityWitness

/-! Two physical copies of the fixed-shoulder annulus. Their common
curvature and embedded readout scales are independent of the arm length. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace WorkingCollar MovingAnnuli
variable {d : ℕ} {R ε r s ell K : ℝ}

theorem exists_template_bound (d : ℕ) :
    ∃ K : ℝ, 1≤K ∧ ∀ x : RoundAnnulus.Source (d+2), ‖(template d).map x‖≤K := by
  obtain ⟨A,hA⟩ := (isCompact_range (template d).map.contMDiff.continuous).isBounded.subset_closedBall (0:Hairpin.Ambient d)
  refine ⟨max 1 A,le_max_left _ _,fun x => ?_⟩
  have h := hA (mem_range_self x)
  rw [mem_closedBall,dist_zero_right] at h
  exact h.trans (le_max_right _ _)

def placedMap (d : ℕ) (s K r : ℝ) (i : Bool) (x : Hairpin.Ambient d) :=
  plane d (-s*(K+1)) (ordinate r i)+s • x

section Pair
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
variable [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
variable [IsManifold (𝓡∂ (d+2)) ∞ M] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (d+2) M N}

def pairPoint (hs : 0<s) (K r : ℝ) (p : Point b R) : Point (MaterialSum.boundary b) (s*R) :=
  MaterialSum.point (fun i => p.similarity (plane d (-s*(K+1)) (ordinate r i)) s hs (LinearIsometryEquiv.refl ℝ _))

theorem pairPoint_map (hs : 0<s) (K r : ℝ) (p : Point b R) (i : Bool) (x : M) :
    (pairPoint hs K r p).f.map (MaterialSum.tag i x)=placedMap d s K r i (p.f.map x) :=
  by cases i <;> rfl

theorem continuous_pairPoint (hs : 0<s) (K r : ℝ) :
    Continuous (pairPoint hs K r : Point b R→Point _ (s*R)) :=
  MaterialSum.continuous_point _ (fun _ => Point.continuous_similarity _ _ hs _)

private theorem scaled_injective (p : Point b R) (c : Hairpin.Ambient d) (hs : 0<s) {a : ℝ}
    (h : Function.Injective (p.completedMap a)) :
    Function.Injective ((p.similarity c s hs (LinearIsometryEquiv.refl ℝ _)).completedMap (s*a)) := by
  let e := scaleHomeomorph b s hs a
  intro x y hh
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  have hx := p.similarity_completedMap c s hs (LinearIsometryEquiv.refl ℝ _) a x
  have hy := p.similarity_completedMap c s hs (LinearIsometryEquiv.refl ℝ _) a y
  have hxy := hx.symm.trans (hh.trans hy)
  apply congrArg e
  apply h
  exact (ambientSimilarity c s hs (LinearIsometryEquiv.refl ℝ _)).injective hxy

/-- True injectivity of the two-copy completion at a physical scale. The
hypotheses use only the transverse extent and the one-copy completion,
which will be controlled uniformly in the terminal length. -/
theorem pair_injective (p : Point b R) (hs : 0<s) (hsep : s*(K+2)<r)
    (hb : ∀ x,|p.f.map x 1|≤K) {a : ℝ} (ha : 0≤a) (ha' : a≤1) (hi : Function.Injective (p.completedMap a)) :
    Function.Injective ((pairPoint hs K r p).completedMap (s*a)) := by
  apply MaterialSum.embedded_separated_union _ (mul_nonneg hs.le ha) (fun i => scaled_injective p _ hs hi)
  intro x y
  let X := placedMap d s K r false (p.f.map x)
  let Y := placedMap d s K r true (p.f.map y)
  have hx : X 1=r+s*(p.f.map x 1) := by simp [X,placedMap,ordinate]
  have hy : Y 1= -r+s*(p.f.map y 1) := by simp [Y,placedMap,ordinate]
  have hd : X 1-Y 1≤dist X Y := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X-Y) 1)
  change 2*(s*a)<dist X Y
  rw [hx,hy] at hd
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (hb x)).1 hs.le,
    mul_le_mul_of_nonneg_left (abs_le.mp (hb y)).2 hs.le,mul_le_mul_of_nonneg_left ha' hs.le]

end Pair

namespace UniformFinger
variable {he : 0≤ell} (F : UniformFinger d R ε ell he) (hs : 0<s) (K r : ℝ)

def pairHost (t : unitInterval) := pairPoint hs K r (F.host t)
def pairArm (t : unitInterval) := pairPoint hs K r (F.arm t)
def pairRing := pairPoint hs K r F.ring

theorem pairHost_cont : Continuous (F.pairHost hs K r) := (continuous_pairPoint hs K r).comp F.host_cont
theorem pairArm_cont : Continuous (F.pairArm hs K r) := (continuous_pairPoint hs K r).comp F.arm_cont

theorem pair_arm_occurrence (t : unitInterval) (x : RoundBall.Source (d+2) ⊕ RoundBall.Source (d+2)) :
    (F.pairHost hs K r t).f.map (pairOccurrence (coreOccurrence d) (t,x))=(F.pairArm hs K r t).f.map x := by
  obtain ⟨i,y,rfl⟩ := MaterialSum.tag_surj x
  have e : pairOccurrence (coreOccurrence d) (t,MaterialSum.tag i y)=MaterialSum.tag i (coreOccurrence d y) := by cases i <;> rfl
  rw [e,pairHost,pairArm,pairPoint_map,pairPoint_map,F.host_arm]

theorem pair_ring_occurrence (t : unitInterval) (x : RoundAnnulus.Source (d+2) ⊕ RoundAnnulus.Source (d+2)) :
    (F.pairHost hs K r t).f.map (pairOccurrence (ringOccurrence d) (t,x))=(F.pairRing hs K r).f.map x := by
  obtain ⟨i,y,rfl⟩ := MaterialSum.tag_surj x
  have e : pairOccurrence (ringOccurrence d) (t,MaterialSum.tag i y)=MaterialSum.tag i (ringOccurrence d y) := by cases i <;> rfl
  rw [e,pairHost,pairRing,pairPoint_map,pairPoint_map,F.host_ring]

variable (hb : ∀ x : RoundAnnulus.Source (d+2), ‖(template d).map x‖≤K)

include hb

private theorem bound₁ (x : RoundAnnulus.Source (d+2)) : |(template d).map x 1|≤K :=
  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((template d).map x) 1 :
    |(template d).map x 1|≤‖(template d).map x‖).trans (hb x)

theorem pair_embedded (hsep : s*(K+2)<r) {a : ℝ} (ha : 0≤a) (haε : a≤ε) (ha1 : a≤1) :
    Function.Injective ((F.pairHost hs K r 0).completedMap (s*a)) ∧
    Function.Injective ((F.pairRing hs K r).completedMap (s*a)) ∧
    ∀ t,Function.Injective ((F.pairArm hs K r t).completedMap (s*a)) := by
  have hinit (x : RoundAnnulus.Source (d+2)) : |(F.host 0).f.map x 1|≤K := by rw [F.initial]; exact bound₁ K hb x
  refine ⟨pair_injective _ hs hsep hinit ha ha1 (F.host_initial_embedded _ ha haε),?_,?_⟩
  · apply pair_injective _ hs hsep _ ha ha1 (F.ring_embedded _ ha haε)
    intro x; rw [←F.host_ring 0]; exact hinit _
  · intro t
    apply pair_injective _ hs hsep _ ha ha1 (F.arm_embedded t _ ha haε)
    intro x
    have h : (F.arm t).f.map x 1=(F.arm 0).f.map x 1 := by
      rw [F.arm_phys,F.arm_phys]
      change stretch d _ ((coreDisk d).map x) 1=stretch d _ ((coreDisk d).map x) 1
      simp [stretch_apply,axis]
    rw [h,←F.host_arm 0]; exact hinit _

theorem ring_behind (p : RoundAnnulus.Source (d+2)⊕RoundAnnulus.Source (d+2)) : (F.pairRing hs K r).f.map p 0≤ -s := by
  obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj p
  rw [pairRing,pairPoint_map,←F.host_ring 0,F.initial]
  have h := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((template d).map (ringOccurrence d x)) 0 :
    |(template d).map (ringOccurrence d x) 0|≤‖(template d).map (ringOccurrence d x)‖)
  simp only [placedMap,PiLp.add_apply,plane_zero,PiLp.smul_apply,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (hb _)) hs.le]

end UniformFinger
end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.pair_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.pair_arm_occurrence,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.ring_behind] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
