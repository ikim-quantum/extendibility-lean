import ExtendibilityPaper.SectionNine.AmbientCap
import ExtendibilityPaper.Quantum.RoundBallCircuit

/-! # A cap pass as a microscopic quantum recovery channel -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.ImmersedConstraints ExtendibilityPaper.FiniteSystem
open Set Metric

universe u

/-- Each individual elongation shell has a recovery channel for the actual
finite sites of its round reference input. It preserves every compatible
host marginal with arbitrary spectators. The output contains the cap shell. -/
theorem cap_recovery (d : ℕ) (H : AmbientSpinSystem.{0,u} (Ambient d))
    {W u micro dataR : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (m : ℕ) (data : BallDataOn H Set.univ dataR) (hr : 1 ≤ dataR)
    (hext : Admission.IsReferenceExtendible data (standardScheduledConfigurations (d+2) micro 1)) :
    let R := u+advance d*m
    ∃ (hR : 0 < R) (Y : Set (Ambient d))
      (hX : closedBall (0 : Ambient d) R ⊆ closedBall 0 (R+4))
      (hY : Y ⊆ closedBall 0 (R+4)),
      (∀ n ∈ directions d W m, ∀ t : ℝ, 0 ≤ t → t ≤ advance d → (R+t) • n.val ∈ Y) ∧
      let s := RoundBallSource.completedSource H (0 : Ambient d) R hR 4
      ∃ Φ : QChannel (s.RegionBasis (s.map ⁻¹' closedBall 0 R)) (s.RegionBasis (s.map ⁻¹' Y)),
        ∀ (A : Type*) [Fintype A] [DecidableEq A],
          Realizes ((constraints s data (s.map ⁻¹' closedBall 0 (R+4)) 1 hr).witnessStatesWithAncilla A)
            ((s.restriction (preimage_mono hX)).ancilla A)
            ((s.restriction (preimage_mono hY)).ancilla A) (Φ.ancilla A) := by
  let R := u+advance d*m
  obtain ⟨C,Y,_,htrans,hcap,hY,_,hgate⟩ := ambient_cap_pass d hu hW hμ hμ' m
  have ha := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos ha.1.le hn]
  have hR : 0 < R := by dsimp [R]; positivity [show 0 < u by linarith,ha.1]
  have hX : closedBall (0 : Ambient d) R ⊆ closedBall 0 (R+4) := closedBall_subset_closedBall (by linarith)
  have hY' : Y ⊆ closedBall 0 (R+4) := hY.trans (closedBall_subset_closedBall (by dsimp [R]; linarith))
  refine ⟨hR,Y,hX,hY',fun n hn t ht => hcap n hn t (by linarith),?_⟩
  apply RoundBallSource.exists_channel_of_physicalCircuit H 0 R hR 4 (by norm_num) data
    (Subset.rfl) htrans _ hX hY' hr hext
  intro L hL j
  obtain ⟨cfg,hcfg,hg,z,_,hz,hbound,_⟩ := hgate L hL j
  refine ⟨cfg,hcfg,hg.symm,z,hz,?_,subset_univ _⟩
  intro q hq
  have hh := dist_triangle q z 0
  rw [mem_ball] at hq
  rw [mem_closedBall, dist_zero_right]
  simp only [dist_zero_right] at hh
  change ‖z‖ ≤ R+2 at hbound
  linarith

end ExtendibilityPaper.SectionNine.Hairpin
