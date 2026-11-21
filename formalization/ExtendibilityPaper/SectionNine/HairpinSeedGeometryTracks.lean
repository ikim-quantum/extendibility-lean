import ExtendibilityPaper.SectionNine.HairpinSeedGeometryPlacement
import ExtendibilityPaper.SectionNine.HairpinSeed

/-! The smooth physical placements give a single tame family of two unjoined
hosts with two different marked subsystems, the paired annuli and paired arms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry TameParameterSpace WorkingCollar MovingAnnuli
variable {d : ℕ} {W len R : ℝ}

private theorem tame_pair {d : ℕ} [NeZero d]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
    [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
    {f : ImmersedRegion d M N} {ν : f.UnitNormal} {Q : ℝ} (u : f.InnerNormalCollar ν Q) (hQ : 0<Q)
    (g : Bool → ℝ → ImmersedRegion d M N) (hb : ∀ i t,f.boundary=(g i t).boundary)
    (hs : ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ×M => (g i z.1).map z.2)) :
    ∃ e : ℝ, 0<e ∧ ∃ p : Bool→unitInterval→Point f.boundary e,
      (∀ i,Continuous (p i)) ∧ ∀ i t,(p i t).f=g i t.val := by
  choose e he p hp hgeom using fun i => u.exists_uniform_tame_unitInterval hQ (g i) (hb i) (hs i)
  have hr := lt_min (he false) (he true)
  have hle (i : Bool) : min (e false) (e true)≤e i := by cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
  exact ⟨_,hr,fun i t => (p i t).restrictScale hr (hle i),
    fun i => (Point.continuous_restrictScale hr (hle i)).comp (hp i),hgeom⟩

/-- Common tame scale for the actual two hosts, two arm occurrences, and
two protected rings. The fields identify each physical immersion exactly. -/
structure Tracks (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (R : ℝ) where
  hosts : Bool→unitInterval→Point (RoundAnnulus.boundary (d+2)) R
  rings : Bool→unitInterval→Point (RoundAnnulus.boundary (d+2)) R
  arms : Bool→unitInterval→Point (RoundBall.boundary (d+2)) R
  cont_host : ∀ i,Continuous (hosts i)
  cont_ring : ∀ i,Continuous (rings i)
  cont_arm : ∀ i,Continuous (arms i)
  host_eq : ∀ i t,(hosts i t).f=physicalHost d r hW hl i t.val
  ring_eq : ∀ i t,(rings i t).f=physicalRing d W r hW i
  arm_eq : ∀ i t,(arms i t).f=(physicalArm d r hW hl i t.val).toImmersedRegion

theorem exists_tracks (d : ℕ) (r : ℝ) (hW : 0<W) (hl : 0≤len) :
    ∃ R : ℝ, 0<R ∧ Nonempty (Tracks d r hW hl R) := by
  let u := RoundAnnulus.collar (d+2) (shellCenter d) 9 5 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e,he,H,hH,FH⟩ := tame_pair u zero_lt_one (physicalHost d r hW hl)
    (fun _ _ => rfl) (smooth_physical_host d r hW hl)
  obtain ⟨v,hv,V,hV,FV⟩ := tame_pair u zero_lt_one (fun i _ => physicalRing d W r hW i)
    (fun _ _ => rfl) (fun i => (physicalRing d W r hW i).map.contMDiff.comp contMDiff_snd)
  let b := RoundBall.collar (d+2) 0 1 zero_lt_one
  obtain ⟨s,hs,S,hS,FS⟩ := tame_pair b zero_lt_one (fun i t => (physicalArm d r hW hl i t).toImmersedRegion)
    (fun _ _ => rfl) (smooth_physical_arm d r hW hl)
  let R := min e (min v s)
  have hR : 0<R := lt_min he (lt_min hv hs)
  have h₁ : R≤e := min_le_left _ _
  have h₂ : R≤v := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : R≤s := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨R,hR,⟨⟨fun i t => (H i t).restrictScale hR h₁, fun i t => (V i t).restrictScale hR h₂,
    fun i t => (S i t).restrictScale hR h₃, fun i => (Point.continuous_restrictScale hR h₁).comp (hH i),
    fun i => (Point.continuous_restrictScale hR h₂).comp (hV i),fun i => (Point.continuous_restrictScale hR h₃).comp (hS i),
    FH,FV,FS⟩⟩⟩

def pairOccurrence {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    (j : C(M,H)) : C(unitInterval × (M⊕M),H⊕H) :=
  ⟨fun z => Sum.map j j z.2,(j.continuous.sumMap j.continuous).comp continuous_snd⟩

private theorem pair_tag {M H : Type*} [TopologicalSpace M] [TopologicalSpace H] (j : C(M,H))
    (t : unitInterval) (i : Bool) (x : M) :
    pairOccurrence j (t,MaterialSum.tag i x)=MaterialSum.tag i (j x) := by cases i <;> rfl

namespace Tracks
variable {r : ℝ} {hW : 0<W} {hl : 0≤len} (F : Tracks d r hW hl R)

def jointHost (t : unitInterval) := MaterialSum.point (fun i => F.hosts i t)
def jointArm (t : unitInterval) := MaterialSum.point (fun i => F.arms i t)
def jointRing (t : unitInterval) := MaterialSum.point (fun i => F.rings i t)

theorem jointHost_continuous : Continuous F.jointHost := MaterialSum.continuous_point _ F.cont_host
theorem jointRing_continuous : Continuous F.jointRing := MaterialSum.continuous_point _ F.cont_ring
theorem jointArm_continuous : Continuous F.jointArm := MaterialSum.continuous_point _ F.cont_arm

private theorem physical_tag {d : ℕ} [NeZero d]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
    [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
    {b : SmoothBoundary d M N} (p : Bool → Point b R) (i : Bool) (x : M) :
    (MaterialSum.point p).f.map (MaterialSum.tag i x)=(p i).f.map x :=
  MaterialSum.merge_tag (fun i => (p i).f.map) i x

theorem joint_ring_occurrence (t : unitInterval) (x : RoundAnnulus.Source (d+2) ⊕ RoundAnnulus.Source (d+2)) :
    (F.jointHost t).f.map (pairOccurrence (ringOccurrence d) (t,x))=(F.jointRing t).f.map x := by
  obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj x
  rw [pair_tag,jointHost,jointRing,physical_tag,physical_tag,F.host_eq,F.ring_eq]
  exact physical_ring_occurrence _ _ _ _ _ _

theorem joint_arm_occurrence (t : unitInterval) (x : RoundBall.Source (d+2) ⊕ RoundBall.Source (d+2)) :
    (F.jointHost t).f.map (pairOccurrence (armOccurrence d) (t,x))=(F.jointArm t).f.map x := by
  obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj x
  rw [pair_tag,jointHost,jointArm,physical_tag,physical_tag,F.host_eq,F.arm_eq]
  exact physical_arm_occurrence _ _ _ _ _ _

private theorem injective_pair {M E : Type*} [MetricSpace E] (p : Bool → M → E)
    (h : ∀ i,Function.Injective (p i)) (hsep : ∀ x y,0<dist (p false x) (p true y)) :
    Function.Injective (MaterialSum.merge p) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (h false he)
  · exact ((dist_pos.mp (hsep x y)) he).elim
  · exact ((dist_pos.mp (hsep y x)) he.symm).elim
  · exact congrArg Sum.inr (h true he)

theorem embedded_initial (hsep : 9*W<r) : Function.Injective (F.jointHost 0).f.map := by
  apply injective_pair (fun i => (F.hosts i 0).f.map)
  · intro i; rw [F.host_eq]; exact physical_initial_injective _ _ _ i
  · intro x y; rw [F.host_eq,F.host_eq]; exact (by linarith : 0<2*r-18*W).trans_le (initial_gap _ _ _ x y)

theorem embedded_rings (hsep : 9*W<r) (t : unitInterval) : Function.Injective (F.jointRing t).f.map := by
  apply injective_pair (fun i => (F.rings i t).f.map)
  · intro i; rw [F.ring_eq]; exact physical_ring_injective _ _ i
  · intro x y; rw [F.ring_eq,F.ring_eq]; exact (by linarith : 0<2*r-18*W).trans_le (ring_gap _ _ x y)

theorem embedded_arms (hsep : 9*W<r) (t : unitInterval) : Function.Injective (F.jointArm t).f.map := by
  apply injective_pair (fun i => (F.arms i t).f.map)
  · intro i; rw [F.arm_eq]; exact (physicalArm d r hW hl i t.val).injective
  · intro x y; rw [F.arm_eq,F.arm_eq]; exact (by linarith : 0<2*r-W).trans_le (physical_arm_gap r hW hl t.val x y)

end Tracks
end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
