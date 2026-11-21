import ExtendibilityPaper.SectionNine.BridgeFrameCapTransport
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Clearance of two finite-radius filled ends through transverse lead
insertion followed by unrestricted contraction of the complete frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Quantitative center gap from the actual pointwise ball separation.
At zero requested clearance only disjoint interiors are needed. -/
theorem center_gap (q c : E) {R S δ : ℝ} (hR : 0<R) (hS : 0<S) (hd : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c S))
    (hs : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y) : δ+R+S≤dist q c := by
  rcases eq_or_lt_of_le hd with h|h
  · simpa [←h] using (disjoint_ball_ball_iff hR hS).mp hdis
  apply (disjoint_ball_closedBall_iff (add_pos h hR) hS.le).mp
  apply disjoint_left.mpr
  intro y hy hz
  have hy' : dist q y<δ+R := (dist_comm _ _).trans_lt hy
  obtain ⟨x,hx,hxy⟩ := exists_dist_le_lt hR.le h hy'
  exact (not_lt_of_ge (hs x (by simpa [dist_comm] using hx) y hz)) hxy

/-- Time spent growing the transverse shear and time spent contracting the
frame. The latter begins only after the full lead is in place. -/
def leadClock (t : ℝ) := Real.smoothTransition (2*t)
def frameClock (t : ℝ) := Real.smoothTransition (2*t-1)

theorem smooth_leadClock : ContDiff ℝ ∞ leadClock := by unfold leadClock; fun_prop
theorem smooth_frameClock : ContDiff ℝ ∞ frameClock := by unfold frameClock; fun_prop
theorem frameClock_mem (t : ℝ) : frameClock t∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
@[simp] theorem leadClock_zero : leadClock 0=0 := by simp [leadClock]
@[simp] theorem leadClock_one : leadClock 1=1 := by norm_num [leadClock,Real.smoothTransition.one_of_one_le]
@[simp] theorem frameClock_zero : frameClock 0=0 := by norm_num [frameClock,Real.smoothTransition.zero_of_nonpos]
@[simp] theorem frameClock_one : frameClock 1=1 := by norm_num [frameClock]

/-- An explicit finite lead threshold works for any signed transverse direction
which moves the near center away from the far center. -/
theorem cap_motion_threshold {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (A B : (ℝ × V) ≃L[ℝ] E) (hB : materialFrame g 1=B.toContinuousLinearMap)
    (q c : E) {R S δ : ℝ} (hR : 0<R) (hS : 0<S) (hd : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c S))
    (hsep : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y) :
    ∃ (K : ℝ) (J : ℝ → E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) ∧ (∀ x, J 0 x=x) ∧
      (∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (B.symm (x-g (1,0)))) ∧
      ∀ (v : V) (T : ℝ), 0≤T → (∀ a : ℝ, 0≤a → dist q c≤dist (q+a • A (0,v)) c) →
      K≤dist (q+T • A (0,v)) (g (0,0)) → ∀ t, ∀ x∈closedBall q R, ∀ y∈closedBall c S,
        δ≤dist (x+(leadClock t*T) • A (0,v)) (J (frameClock t) y) := by
  obtain ⟨J,hJ,hJ₀,hJeq⟩ := exists_cap_transport hg hreg B hB
  obtain ⟨C,_,hclear⟩ := uniform_cap_clearance (materialFrame g) (g (0,0)) (smooth_materialFrame hg).continuous
  obtain ⟨r,_,hball⟩ := ((isCompact_closedBall c S).image
    (B.symm.continuous.comp (continuous_id.sub (continuous_const (y:=g (1,0)))))).isBounded.subset_ball_lt 0 0
  refine ⟨δ+R+C+C*r,J,hJ,hJ₀,hJeq,?_⟩
  intro v T hT hmove hfar t x hx y hy
  let w := A (0,v)
  by_cases ht : t≤1/2
  · have hclock : frameClock t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hclock,hJ₀]
    let a := leadClock t*T
    have ha : 0≤a := mul_nonneg (Real.smoothTransition.nonneg _) hT
    have h := dist_triangle (q+a • w) (x+a • w) c
    have h' := dist_triangle (x+a • w) y c
    rw [dist_add_right,dist_comm q x] at h
    have hm := hmove a ha
    change dist q c≤dist (q+a • w) c at hm
    change δ≤dist (x+a • w) y
    have hc := center_gap q c hR hS hd hdis hsep
    change dist x q≤R at hx
    change dist y c≤S at hy
    linarith
  · have hclock : leadClock t=1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hclock,one_mul,hJeq]
    apply hclear R r δ (q+T • w) (x+T • w) (by simpa using hx) hfar
    have hh := hball (mem_image_of_mem (B.symm ∘ (id - fun _ => g (1,0))) hy)
    exact (mem_ball_zero_iff.mp hh).le

/-- Given only the original tube and two round occupied outer balls, choose
a transverse lead and ambient distal motion preserving the prescribed gap. -/
theorem safe_cap_motion [Nontrivial V] {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (A B : (ℝ × V) ≃L[ℝ] E) (hB : materialFrame g 1=B.toContinuousLinearMap)
    (q c : E) {R S δ : ℝ} (hR : 0<R) (hS : 0<S) (hd : 0≤δ)
    (hdis : Disjoint (ball q R) (ball c S))
    (hsep : ∀ x∈closedBall q R, ∀ y∈closedBall c S, δ≤dist x y) :
    ∃ (v : V) (T : ℝ) (J : ℝ → E ≃ₘ[ℝ] E), 0≤T ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) ∧ (∀ x, J 0 x=x) ∧
      (∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (B.symm (x-g (1,0)))) ∧
      ∀ t, ∀ x∈closedBall q R, ∀ y∈closedBall c S,
        δ≤dist (x+(leadClock t*T) • A (0,v)) (J (frameClock t) y) := by
  obtain ⟨K,J,hJ,hJ₀,hj,hclear⟩ := cap_motion_threshold hg hreg A B hB q c hR hS hd hdis hsep
  obtain ⟨v,T,hT,hmove,hfar⟩ := exists_transverse_lead A.toContinuousLinearMap A.injective q c (g (0,0)) K
  exact ⟨v,T,J,hT,hJ,hJ₀,hj,hclear v T hT hmove hfar⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
