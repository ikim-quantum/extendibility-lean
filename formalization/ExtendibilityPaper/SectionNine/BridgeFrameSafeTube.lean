import ExtendibilityPaper.SectionNine.BridgeFrameAffinePorts
import ExtendibilityPaper.SectionNine.BridgeFrameSafeCaps

/-! The lead and the frame contraction form a single jointly smooth
material tube homotopy. The far filled end follows its complete affine
frame and the near end translates without losing the prescribed clearance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {g : ℝ × V → E} (P : AffinePorts g)

/-- Grow a transverse lead within the near collar, then contract the
original complete frame while carrying the distal end. -/
def neckMotion (v : V) (T t : ℝ) (x : ℝ × V) :=
  lead (straightenMaterial g (frameClock t)) (P.first (0,v))
    (P.width/3) (2*P.width/3) (leadClock t*T) x

theorem smooth_neckMotion (hg : ContDiff ℝ ∞ g) (v : V) (T : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (neckMotion P v T)) := by
  have hs := (smooth_straightenMaterial hg).comp ((smooth_frameClock.comp contDiff_fst).prodMk
    (contDiff_snd (E:=ℝ) (F:=ℝ × V)))
  unfold neckMotion lead weight Function.uncurry
  apply hs.add
  unfold leadClock
  fun_prop

theorem neckMotion_start (hg : ContDiff ℝ ∞ g) (v : V) (T : ℝ) (x : ℝ × V) :
    neckMotion P v T 0 x=g x := by simp [neckMotion,lead,straightenMaterial_start hg]

theorem neckMotion_end (v : V) (T : ℝ) (x : ℝ × V) :
    neckMotion P v T 1 x=g 0+P.first x+
      (weight (P.width/3) (2*P.width/3) x.1*T) • P.first (0,v) := by
  simp only [neckMotion,lead,leadClock_one,frameClock_one,one_mul,straightenMaterial_end]
  have hf : fderiv ℝ g (0,0)=P.first.toContinuousLinearMap := P.first_frame 0 ⟨le_rfl,P.width_pos.le⟩
  rw [hf]
  rfl

theorem neckMotion_left (hg : ContDiff ℝ ∞ g) (v : V) (T t s : ℝ)
    (hs : s∈Icc (0:ℝ) (P.width/3)) (y : V) (hy : ‖y‖<P.radius) :
    neckMotion P v T t (s,y)=g (s,y)+(leadClock t*T) • P.first (0,v) := by
  have h : s∈Icc (0:ℝ) P.width := ⟨hs.1,by linarith [hs.2,P.width_pos]⟩
  rw [neckMotion,lead_near _ _ (by linarith [P.width_pos]) _ _ hs.2,P.near_motion hg _ _ h _ hy]
  rw [←P.near_motion hg 0 _ h _ hy,straightenMaterial_start hg]

theorem neckMotion_right (hg : ContDiff ℝ ∞ g) (v : V) (T t s : ℝ)
    (hs : s∈Icc (1-P.width) 1) (y : V) (hy : ‖y‖<P.radius) :
    neckMotion P v T t (s,y)=integratedCore (materialFrame g) (g (0,0)) (frameClock t) 1+
      materialFrame g (endTime (frameClock t)) (P.last.symm (g (s,y)-g (1,0))) := by
  rw [neckMotion,lead_far _ _ (by linarith [P.width_pos]) _ _ (by change 2*P.width/3≤s; linarith [hs.1,P.width_small])]
  exact P.far_motion hg _ _ hs _ hy

set_option maxHeartbeats 350000 in
/-- One positive width works for every lead length and all times. -/
theorem regular_neckMotion [FiniteDimensional ℝ V] (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, Injective (materialFrame g s)) :
    ∃ r>0, r<P.radius ∧ ∀ v T t s, s∈Icc (0:ℝ) 1 → ∀ y : V, ‖y‖≤r →
      Injective (fderiv ℝ (neckMotion P v T t) (s,y)) := by
  obtain ⟨r,hr,hreg'⟩ := regular_straightenMaterial hg hreg
  refine ⟨min r (P.radius/2),lt_min hr (half_pos P.positive),
    (min_le_right _ _).trans_lt (half_lt_self P.positive),?_⟩
  intro v T t s hs y hy
  have hsmooth := (smooth_straightenMaterial hg).comp
    ((contDiff_const (c:=frameClock t)).prodMk (contDiff_id (E:=ℝ × V)))
  change ContDiff ℝ ∞ (straightenMaterial g (frameClock t)) at hsmooth
  change Injective (fderiv ℝ (lead (straightenMaterial g (frameClock t)) (P.first (0,v))
    (P.width/3) (2*P.width/3) (leadClock t*T)) (s,y))
  refine lead_regular (g := straightenMaterial g (frameClock t)) (a:=P.width/3) (b:=2*P.width/3)
    hsmooth (by linarith [P.width_pos]) (g 0) P.first.toContinuousLinearMap P.first.injective v
    (leadClock t*T) (s,y) (hreg' _ (frameClock_mem t) s hs y (hy.trans (min_le_left _ _))) ?_
  intro hband
  have ha : s∈Ioo (0:ℝ) P.width := ⟨by linarith [hband.1,P.width_pos],by linarith [hband.2,P.width_pos]⟩
  have hylt : y∈ball 0 P.radius := mem_ball_zero_iff.mpr
    ((hy.trans (min_le_right _ _)).trans_lt (half_lt_self P.positive))
  have hn := (isOpen_Ioo.prod isOpen_ball).mem_nhds (show (s,y)∈Ioo (0:ℝ) P.width ×ˢ ball 0 P.radius from ⟨ha,hylt⟩)
  filter_upwards [hn] with z hz
  exact P.near_motion hg _ _ ⟨hz.1.1.le,hz.1.2.le⟩ _ (mem_ball_zero_iff.mp hz.2)

end ExtendibilityPaper.SectionNine.BridgeFrame
