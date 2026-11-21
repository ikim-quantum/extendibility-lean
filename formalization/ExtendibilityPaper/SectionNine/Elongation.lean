import ExtendibilityPaper.SectionNine.CapsuleChain

/-! # The geometric elongation step for arbitrary starting regions -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.MicroRecipe Set Metric

def capsule (d : ℕ) (W : ℝ) : Set (Ambient d) :=
  {p | 0 ≤ p 0 ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ (advance d)^2*W/4096 ∧
    dist p (plane d a 0) ≤ W/2+advance d/2}

def window (d : ℕ) (W : ℝ) : Set (Ambient d) := {p | 0 ≤ p 0 ∧ ‖p‖ ≤ W}

def baseErasure (d : ℕ) (W u : ℝ) : Set (Ambient d) :=
  {p | p ∈ window d W ∧ p 0 < 10 ∧ u-advance d/2 < ‖transverse d p‖}

theorem cap_in_window (d : ℕ) {W : ℝ} (hW : 65536 ≤ advance d*W) :
    capsule d W ⊆ window d W := by
  intro p hp
  obtain ⟨hx,⟨a,ha,ham,hap⟩⟩ := hp
  have hc := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hw.le]
  have hsq := mul_nonneg (show 0 ≤ 1-(advance d)^2 by nlinarith [mul_nonneg hc.1.le (sub_nonneg.mpr hc.2)]) hw.le
  have h := dist_triangle p (plane d a 0) 0
  have ha0 : ‖plane d a 0‖ = a := by simp [plane,norm_smul,Real.norm_of_nonneg ha]
  simp only [dist_zero_right,ha0] at h
  exact ⟨hx,by linarith⟩

/-- Lemma 9.8, in units of the local reference radius. Every ambient standard
gate remains inside the positive half of the width-`W` window. Its input can
therefore be replaced by any region with the prescribed half-ball there. -/
theorem elongation_step (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u)
    (hu' : u ≤ W/2+advance d/2) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (M : Set (Ambient d)) (hM : M ∩ window d W = closedBall 0 u ∩ {x | 0 ≤ x 0}) :
    let k := ⌊advance d*W/2048⌋₊
    ∃ C : Circuit (Ambient d), C.length = k*depth d ∧
      C.Transforms M ((M ∪ capsule d W) \ baseErasure d W u) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          cfg.support ⊆ window d W := by
  obtain ⟨C,hlen,htr,hgate⟩ := half_ball_elongation d hu hW hμ hμ'
  let c := advance d
  let k := ⌊c*W/2048⌋₊
  have hc := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hw.le]
  have hmax : u+c*k+3 ≤ W := by
    have hcf : (k:ℝ) ≤ c*W/2048 := Nat.floor_le (by positivity [hc.1])
    have hsq : c^2 ≤ 1 := by dsimp [c]; nlinarith [mul_nonneg hc.1.le (sub_nonneg.mpr hc.2)]
    have hcp : 0 ≤ c := hc.1.le
    change u ≤ W/2+c/2 at hu'
    nlinarith [mul_nonneg hcp (sub_nonneg.mpr hcf),mul_nonneg (sub_nonneg.mpr hsq) hw.le,(show c ≤ 1 from hc.2)]
  have gates : ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
      L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧ cfg.support ⊆ window d W := by
    intro L hL j
    obtain ⟨cfg,hcfg,he,z,hz,hs,hb,hside⟩ := hgate L hL j
    refine ⟨cfg,hcfg,he,z,hz,hs,?_⟩
    intro p hp
    have hdist := dist_triangle p z 0
    simp only [dist_zero_right] at hdist
    have hnear := mem_ball.mp (hs hp)
    change ‖z‖ ≤ u+c*k+2 at hb
    exact ⟨hside p hp,by linarith⟩
  have hfar : ∀ L ∈ C, ∀ j, Disjoint (M \ window d W) (L.gate j).support := by
    intro L hL j
    obtain ⟨cfg,_,he,z,_,_,hs⟩ := gates L hL j
    rw [he]
    exact disjoint_left.mpr (fun _ hM hp => hM.2 (hs hp))
  have hrun := htr.union_untouched hfar
  have hinput : (closedBall 0 u ∩ {x : Ambient d | 0 ≤ x 0}) ∪ (M \ window d W) = M := by
    rw [← hM,inter_union_sdiff]
  have houtput : retainedCapsule d W u ∪ (M \ window d W) = (M ∪ capsule d W) \ baseErasure d W u := by
    ext p
    constructor
    · rintro (⟨hp,ha,hkeep⟩ | ⟨hp,hout⟩)
      · exact ⟨Or.inr ⟨hp,ha⟩,fun h => hkeep.elim (not_le.mpr h.2.1) (not_le.mpr h.2.2)⟩
      · exact ⟨Or.inl hp,fun h => hout h.1⟩
    · rintro ⟨hm,hkeep⟩
      by_cases hwnd : p ∈ window d W
      · have hcap : p ∈ capsule d W := by
          rcases hm with hm | hm
          · have hp : p ∈ M ∩ window d W := ⟨hm,hwnd⟩
            rw [hM] at hp
            refine ⟨hp.2,0,le_rfl,by positivity,?_⟩
            simpa [plane] using (mem_closedBall.mp hp.1).trans hu'
          · exact hm
        refine Or.inl ⟨hcap.1,hcap.2,?_⟩
        by_contra! hh
        exact hkeep ⟨hwnd,hh.1,hh.2⟩
      · exact Or.inr ⟨hm.resolve_right (fun h => hwnd (cap_in_window d hW h)),hwnd⟩
  rw [hinput,houtput] at hrun
  exact ⟨C,hlen,hrun,gates⟩

end ExtendibilityPaper.SectionNine.Hairpin
