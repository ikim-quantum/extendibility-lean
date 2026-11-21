import ExtendibilityPaper.SectionNine.Elongation
import ExtendibilityPaper.Quantum.RoundBallCircuit

/-! # Quantum realization of the complete elongation step -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.ImmersedConstraints ExtendibilityPaper.FiniteSystem Set Metric

universe u

/-- The full cap sequence of Lemma 9.8 yields a quantum channel from the old
region to exactly the elongated region outside the allowed erasure. The
common round host is constructed from boundedness. Every finite spectator is
preserved for every compatible host witness. -/
theorem elongation_recovery (d : ℕ) (H : AmbientSpinSystem.{0,u} (Ambient d))
    {W u micro dataR : ℝ} (hu : W/2 ≤ u) (hu' : u ≤ W/2+advance d/2) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (M : Set (Ambient d)) (hcompact : IsCompact M)
    (hM : M ∩ window d W = closedBall 0 u ∩ {x | 0 ≤ x 0})
    (data : BallDataOn H Set.univ dataR) (hr : 1 ≤ dataR)
    (hext : Admission.IsReferenceExtendible data (standardScheduledConfigurations (d+2) micro 1)) :
    let Z := (M ∪ capsule d W) \ baseErasure d W u
    ∃ (D : ℝ) (hD : 0 < D) (hX : M ⊆ closedBall 0 D) (hZ : Z ⊆ closedBall 0 D),
      let s := RoundBallSource.completedSource H (0 : Ambient d) D hD 0
      ∃ Φ : QChannel (s.RegionBasis (s.map ⁻¹' M)) (s.RegionBasis (s.map ⁻¹' Z)),
        ∀ (A : Type*) [Fintype A] [DecidableEq A],
          Realizes ((constraints s data (s.map ⁻¹' closedBall 0 D) 1 hr).witnessStatesWithAncilla A)
            ((s.restriction (preimage_mono hX)).ancilla A)
            ((s.restriction (preimage_mono hZ)).ancilla A) (Φ.ancilla A) := by
  obtain ⟨C,_,htr,hgate⟩ := elongation_step d hu hu' hW hμ hμ' M hM
  obtain ⟨D,hD,hhost⟩ := hcompact.isBounded.subset_ball_lt (max 0 (W+1)) (0 : Ambient d)
  have hD0 := (le_max_left 0 (W+1)).trans_lt hD
  have hWD := (le_max_right 0 (W+1)).trans_lt hD
  have hX := hhost.trans ball_subset_closedBall
  have hZ : (M ∪ capsule d W) \ baseErasure d W u ⊆ closedBall 0 D := by
    intro x hx
    rcases hx.1 with hx | hx
    · exact hX hx
    · have h := (cap_in_window d hW hx).2
      simpa [mem_closedBall] using (show ‖x‖ ≤ D by linarith)
  refine ⟨D,hD0,hX,hZ,?_⟩
  apply RoundBallSource.exists_channel_of_physicalCircuit H 0 D hD0 0 le_rfl data
    (by simp) htr _ hX hZ hr hext
  intro L hL j
  obtain ⟨cfg,hcfg,hg,z,hz,hs,hwindow⟩ := hgate L hL j
  refine ⟨cfg,hcfg,hg.symm,z,hs,?_,subset_univ _⟩
  intro q hq
  have hh := dist_triangle q z 0
  rw [mem_ball] at hq
  simp only [dist_zero_right] at hh
  have hbound := (hwindow hz).2
  simpa [mem_closedBall] using (show ‖q‖ ≤ D by linarith)

end ExtendibilityPaper.SectionNine.Hairpin
