import ExtendibilityPaper.SectionNine.ArmChainBridge

/-! # The moving bend observations in the Euclidean hairpin construction -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.FiniteSystem
open ExtendibilityPaper.ExistenceSmallCMI ExtendibilityPaper.ImmersedConstraints
open Set Metric Real
open scoped RealInnerProductSpace

theorem height_abs_le (v : ℝ) : |height v| ≤ 1 := by
  have hp {u : ℝ} (hu : 0 ≤ u) : 0 ≤ height u ∧ height u ≤ 1 := by
    have h0 : height 0 = 0 := height_eq_zero_iff.mpr rfl
    have h1 : height 1 = 1 := height_upper le_rfl
    refine ⟨by simpa [h0] using height_mono_pos (a := 0) le_rfl hu,?_⟩
    rcases le_total u 1 with h | h
    · simpa [h1] using height_mono_pos hu h
    · rw [height_upper h]
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg (hp h).1]; exact (hp h).2
  · obtain ⟨h₁,h₂⟩ := hp (u := -v) (by linarith)
    rw [height_neg] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The curved part and both straight leads up to their attachment disks.
Reflecting the core puts the annular ends in the positive axial direction. -/
def bend (d : ℕ) (W r : ℝ) : Set (Ambient d) :=
  (fun q : ℝ × Ambient d => -(core d 0 r q.1+q.2)) ''
    normalDisk d 0 r (-(sqrt 2)) (sqrt 2) (W/2)

theorem bend_bounds (d : ℕ) {W r : ℝ} (hw : 0 < W) (hr : W < r) {z : Ambient d}
    (hz : z ∈ bend d W r) : z 0 ≤ 0 ∧ ‖z‖ ≤ 4*r := by
  obtain ⟨⟨v,n⟩,⟨hv,hnw,hn⟩,rfl⟩ := hz
  change ‖n‖ ≤ W/2 at hnw
  change ⟪n,deriv (core d 0 r) v⟫ = 0 at hn
  have hr' := hw.trans hr
  have hsv : v^2 ≤ 2 := by
    have h := sq_le_sq' hv.1 hv.2
    simpa using h
  have hx0 : 0 ≤ r*(2-v^2) := mul_nonneg hr'.le (by linarith)
  have hx2 : r*(2-v^2) ≤ 2*r := by nlinarith [mul_nonneg hr'.le (sq_nonneg v)]
  have hcore : ‖core d 0 r v‖ ≤ 3*r := by
    have htri := norm_add_le ((r*(2-v^2)) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ))
      ((r*height v) • EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ))
    simp only [norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one] at htri
    change ‖(0+r*(2-v^2)) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) +
      (r*height v) • EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ)‖ ≤ 3*r
    rw [zero_add]
    apply htri.trans
    rw [abs_of_nonneg hx0,abs_mul,abs_of_pos hr']
    nlinarith [mul_nonneg hr'.le (sub_nonneg.mpr (height_abs_le v))]
  constructor
  · by_cases hvc : |v| ≤ 1
    · have hax := bend_clearance d 0 hr'.le hvc
      have hcoord := PiLp.norm_apply_le n 0
      rw [Real.norm_eq_abs] at hcoord
      have hneg := (abs_le.mp (hcoord.trans hnw)).1
      simp; linarith
    · have ht := straight_tangent d (lt_of_not_ge hvc)
      have ceq : core d 0 r = fun t => r • core d 0 1 t := by
        funext t
        simpa [plane] using core_rescale d 0 r t
      have hd : deriv (core d 0 r) v = r • deriv (core d 0 1) v := by
        rw [ceq]
        exact (((core_smooth d 0 1).differentiable (by norm_num) v).hasDerivAt.const_smul r).deriv
      have hnz : v ≠ 0 := by rintro rfl; norm_num at hvc
      rw [hd,ht,real_inner_smul_right,real_inner_smul_right,EuclideanSpace.inner_single_right] at hn
      have hn0 : n 0 = 0 := by simpa [hr'.ne',hnz] using hn
      simp [core,hn0,hx0]
  · change ‖-(core d 0 r v+n)‖ ≤ 4*r
    rw [norm_neg]
    linarith [norm_add_le (core d 0 r v) n]

def bendCenter (d : ℕ) (W : ℝ) (i : ℕ) := plane d (firstCenter W i-W/2) 0
def movingBend (d : ℕ) (W r : ℝ) (i : ℕ) := place d (firstCenter W i-W/2) (bend d W r)

theorem movingBend_bounds (d : ℕ) {W r : ℝ} (hw : 0 < W) (hr : W < r) (i : ℕ)
    {p : Ambient d} (hp : p ∈ movingBend d W r i) :
    p 0 ≤ firstCenter W i-W/2 ∧ p ∈ closedBall (bendCenter d W i) (4*r) := by
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨hx,hn⟩ := bend_bounds d hw hr hz
  exact ⟨by simp [hx],by simpa [bendCenter,mem_closedBall] using hn⟩

theorem movingBend_bounded (d : ℕ) {W r : ℝ} (hw : 0 < W) (hr : W < r) (i : ℕ) :
    Bornology.IsBounded (movingBend d W r i) :=
  isBounded_closedBall.subset (fun p hp => (movingBend_bounds d hw hr i hp).2)

universe u
variable {d : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient d)} {P : Type*} [TopologicalSpace P] [CompactSpace P]

def bendSites (H : AmbientSpinSystem.{0,u} (Ambient d)) {W r : ℝ} (hw : 0 < W) (hr : W < r) (i : ℕ) :=
  H.regionSites _ (movingBend_bounded d hw hr i)

theorem bendSites_behind {W r : ℝ} (hw : 0 < W) (hr : W < r) :
    ∀ i x, x ∈ bendSites H hw hr i → H.position x 0 ≤ firstCenter W i-W/2 := by
  intro i x hx
  exact (movingBend_bounds d hw hr i ((H.mem_regionSites _ _ _).mp hx)).1

/-- Physically specified all the way through the elongated marginal: the links
are the raw pairs of blocks and the observation is the actual normal-disk
bend. The remaining assumptions are the transported seed and shortening
readouts for the final information-convex target. -/
theorem bridge_nonempty_of_concrete_bends (s : Source H P) {U : Set (Ambient d)} {R : ℝ}
    (data : BallDataOn H U R) {V Vx A12 : Set P} (hV : V ⊆ Vx) (hr₁ : 1 ≤ R)
    (hA : A12 ⊆ V) (σg : s.State) (g : GlobalState H.siteBasis)
    {W r micro : ℝ} (hg : MicroExtendible H g micro 1) (hw : 0 < W)
    (hW : 65536 ≤ advance d*W) (hs : 10 ≤ stride d W) (hsep : W < r) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (D : ℕ) (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (Z : ℕ → ℕ → Type*) [∀ i j, Fintype (Z i j)] [∀ i j, DecidableEq (Z i j)]
    (seedState : ∀ i j, QState ((Z i j × Basis H.siteBasis (outputSites H W r i j)) ×
      Prefix (fun k => Basis H.siteBasis (linkSites H W r i k)) j))
    (geometry : ∀ i j, j < i+1 → HairpinReadouts s data hV hr₁ hA σg
      (physicalElongated (r := r) g hw.le (bendSites H hw hsep) (bendSites_behind hw hsep) i j)
      (seedState i j)) :
    (Sigma11 s data V Vx A12 hA hV σg 1 hr₁).Nonempty := by
  apply bridge_nonempty_of_arm_chains s data hV hr₁ hA σg g hg hw hW hs hsep hμ hμ' D bound
    (4*r) (bendCenter d W) (bendSites H hw hsep) _ (bendSites_behind hw hsep) Z seedState geometry
  intro i x hx
  exact (movingBend_bounds d hw hsep i ((H.mem_regionSites _ _ _).mp hx)).2

end ExtendibilityPaper.SectionNine.Hairpin
