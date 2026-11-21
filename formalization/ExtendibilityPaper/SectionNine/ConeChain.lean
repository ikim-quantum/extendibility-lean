import ExtendibilityPaper.SectionNine.AmbientCap
import ExtendibilityPaper.Geometry.RoundBallIteration
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Successive cap passes from a half-ball -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth ExtendibilityPaper.Geometry.MicroRecipe Set Metric Real

theorem restrict_run {X : Type*} {C : Circuit X} {S T : Set X}
    (h : C.Transforms S T) (V : Set X) (hs : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ V) :
    C.Transforms (S ∩ V) (T ∩ V) := by
  induction h with
  | nil => exact .nil _
  | @cons L C A B T hL hC ih =>
    apply Circuit.Transforms.cons _ (ih (fun K hK => hs K (List.mem_cons_of_mem _ hK)))
    have hsub : L.combined.support ⊆ V := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hs L (by simp) j hj
    exact ⟨fun _ hx => ⟨hL.1 hx,hsub (L.combined.input_subset hx)⟩,
      fun _ hx => hL.2.1 ⟨hx.1.1,hx.2⟩, fun _ hx =>
        ⟨⟨(hL.2.2 ⟨hx.1.1,hx.2⟩).1,hx.1.2⟩,hx.2⟩⟩

def cone (d : ℕ) (W : ℝ) (m : ℕ) : Set (Ambient d) := {x | ‖x‖*sin (8*m/W) ≤ x 0}
def sector (d : ℕ) (W u : ℝ) (m : ℕ) : Set (Ambient d) :=
  closedBall 0 (u+advance d*m) ∩ cone d W m

@[simp] theorem sector_zero (d : ℕ) (W u : ℝ) :
    sector d W u 0 = closedBall 0 u ∩ {x | 0 ≤ x 0} := by simp [sector,cone]

theorem sector_succ_subset (d : ℕ) {W u : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    {m : ℕ} (hm : m < ⌊advance d*W/2048⌋₊) (Y : Set (Ambient d))
    (hadd : ∀ n ∈ directions d W m, ∀ t : ℝ, -(u+advance d*m) ≤ t → t ≤ advance d →
      (u+advance d*m+t) • n.val ∈ Y) :
    sector d W u (m+1) ⊆ Y ∩ cone d W m := by
  have ha := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos ha.1.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hw.le]
  have hmW : (m:ℝ) ≤ advance d*W/2048 := (Nat.cast_le.mpr hm.le).trans (Nat.floor_le (by positivity [ha.1]))
  rintro x ⟨hx,hxc⟩
  have hsin : sin (8*m/W) ≤ sin (8*((m:ℝ)+1)/W) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [show 0 ≤ 8*(m:ℝ)/W by positivity,Real.pi_pos]
    · have hb : 8*((m:ℝ)+1)/W ≤ 1 := (div_le_iff₀ hw).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hw.le])
      linarith [Real.pi_gt_three]
    · gcongr; linarith
  simp only [cone,mem_ofPred_eq,Nat.cast_add,Nat.cast_one] at hxc
  refine ⟨?_,(mul_le_mul_of_nonneg_left hsin (norm_nonneg x)).trans hxc⟩
  let R := u+advance d*m
  have hrad : ‖x‖ ≤ R+advance d := by
    rw [mem_closedBall,dist_zero_right] at hx
    dsimp [R]; push_cast at hx; linarith
  by_cases hzero : x=0
  · subst x
    let n : RoundBall.Boundary (d+2) := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
    have hn : n ∈ directions d W m := by simpa [directions,n] using sin_le_one (8*((m:ℝ)+1)/W)
    have h := hadd n hn (-R) le_rfl (by linarith [show 0 ≤ ‖(0 : Ambient d)‖ by positivity])
    simpa [R] using h
  have hnorm := norm_pos_iff.mpr hzero
  let n : RoundBall.Boundary (d+2) := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hnorm.ne']⟩
  have hn : n ∈ directions d W m := by
    change sin _ ≤ (‖x‖⁻¹ • x) 0
    simpa [div_eq_inv_mul] using (le_div_iff₀ hnorm).mpr (by linarith : sin (8*(m+1)/W)*‖x‖ ≤ x 0)
  have h := hadd n hn (‖x‖-R) (by linarith) (by linarith)
  simpa [R,n,smul_smul,hnorm.ne'] using h

/-- One pass starts on the actual sector left available by the preceding pass.
Every gate support is in that sector's angular cone. -/
theorem sector_pass (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {m : ℕ} (hm : m < ⌊advance d*W/2048⌋₊) :
    ∃ C : Circuit (Ambient d), C.length = depth d ∧ C.Transforms (sector d W u m) (sector d W u (m+1)) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ u+advance d*m+2 ∧ cfg.support ⊆ cone d W m := by
  obtain ⟨C,Y,hlen,htr,hadd,_,_,hg⟩ := ambient_cap_pass d hu hW hμ hμ' m
  have hp : 0 < depth d := one_le_packingBound_thirtyTwo (d+2)
  have hne : C ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hgate : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ cone d W m := by
    intro L hL j
    obtain ⟨cfg,_,h,z,_,_,_,hh⟩ := hg L hL j
    rw [h]
    exact hh hm
  have hrun := restrict_run htr _ hgate
  have hinter := sector_succ_subset d hu hW hm Y hadd
  refine ⟨C,hlen,hrun.mono_target hne hinter,?_⟩
  intro L hL j
  obtain ⟨cfg,hcfg,he,z,hz,hh,hb,hs⟩ := hg L hL j
  exact ⟨cfg,hcfg,he,z,hz,hh,hb,hs hm⟩

/-- In particular, there is a sequence of realized cap passes from a
half-ball to the filled terminal sector. The depth is exactly the number of
passes times the single-pass depth. -/
theorem sector_chain (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (k : ℕ) (hk : k ≤ ⌊advance d*W/2048⌋₊) :
    ∃ C : Circuit (Ambient d), C.length = k*depth d ∧
      C.Transforms (sector d W u 0) (sector d W u k) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧ ‖z‖ ≤ u+advance d*k+2 := by
  induction k with
  | zero => exact ⟨[],by simp,.nil _,by simp⟩
  | succ k ih =>
    obtain ⟨A,ha,hA,hAg⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨B,hb,hB,hBg⟩ := sector_pass d hu hW hμ hμ' (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    refine ⟨A++B,by simp [ha,hb,Nat.succ_mul],hA.append hB,?_⟩
    intro L hL j
    have hnew : u+advance d*k+2 ≤ u+advance d*(k+1:ℕ)+2 := by
      push_cast; linarith [(advance_bounds d).1]
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨cfg,hcfg,he,z,hz,hs,hz'⟩ := hAg L hL j
      exact ⟨cfg,hcfg,he,z,hz,hs,hz'.trans hnew⟩
    · obtain ⟨cfg,hcfg,he,z,hz,hs,hz',_⟩ := hBg L hL j
      exact ⟨cfg,hcfg,he,z,hz,hs,hz'.trans hnew⟩

end ExtendibilityPaper.SectionNine.Hairpin
