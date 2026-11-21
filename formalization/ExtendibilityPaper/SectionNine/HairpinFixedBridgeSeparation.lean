import ExtendibilityPaper.SectionNine.HairpinFixedBridgeMaterial
import ExtendibilityPaper.SectionNine.RoundShellStraighteningNesting

/-! Separation of the two filled ends in the fixed hairpin model. The
only location information needed about either disk is the location of
its outer sphere inside its own placed annulus. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
variable {d : ℕ} (S : BridgeShape d)

/-- Both entire end balls of the model have clearance greater than twice
the dilation scale, uniformly over all choices of their marked spheres
in the two prescribed annuli. -/
theorem physical_filling_gap (s : ℝ) (hs : 0<s) (F : Bool → SmoothDiskEmbedding (d+2))
    (faces : ∀ i, frontier (F i).image ⊆ range (fun y : RoundAnnulus.Source (d+2) =>
      placedMap d s S.K (s*S.q) i ((markedRing d).map y))) :
    ∀ x∈(F false).image, ∀ y∈(F true).image, 2*s<dist x y := by
  let center (i : Bool) := plane d (-s*(S.K+1)) (ordinate (s*S.q) i)
  have pos : 0<s*(S.K+1) := mul_pos hs (by linarith [S.bound])
  have cover (i : Bool) : (F i).image ⊆ ball (center i) (s*(S.K+1)) := by
    apply RoundShellStraightening.compact_inside_ball (F i).isCompact_image
      ((F i).interior_image_nonempty.mono interior_subset) pos
    intro z hz
    obtain ⟨w,rfl⟩ := faces i hz
    rw [mem_ball,dist_eq_norm]
    change ‖center i+s • (markedRing d).map w-center i‖ < _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_lt_mul_of_pos_left (by linarith [S.markedRing_norm w]) hs
  have axis := PiLp.norm_apply_le (center false-center true) (1 : Fin (d+2))
  have centers : 2*(s*S.q) ≤ dist (center false) (center true) := by
    rw [dist_eq_norm]
    simp only [PiLp.sub_apply,center,plane_one,ordinate,Bool.false_eq_true,ite_false,ite_true,
      sub_neg_eq_add,Real.norm_eq_abs] at axis
    rw [two_mul]
    exact (le_abs_self _).trans axis
  intro x hx y hy
  have h₀ := mem_ball.mp (cover false hx)
  have h₁ := mem_ball.mp (cover true hy)
  rw [dist_comm x (center false)] at h₀
  have tri := dist_triangle (center false) x (center true)
  have tri' := dist_triangle x y (center true)
  nlinarith [mul_pos hs (sub_pos.mpr S.separated)]

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
