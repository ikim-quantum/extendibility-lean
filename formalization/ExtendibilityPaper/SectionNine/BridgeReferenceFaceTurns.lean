import ExtendibilityPaper.SectionNine.BridgeReferenceQuotient
import ExtendibilityPaper.SectionNine.BridgeCapRigidCoordinates

/-! A change of face labels by an orthogonal map is a single ordinary
ambient linear isometry on both physically placed sheets of either cut.
This includes the center of the attaching face and points past its rim. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)
local notation "E" => Ambient m

private theorem chart_center (q : S) : ((chartAt E q).symm (0:E)).val = q.val := by
  let : Fact (Module.finrank ℝ V = m+1) := ⟨by simp [Ambient]⟩
  change ((stereographic' m (-q)).symm 0).val = q.val
  rw [stereographic'_symm_apply]
  norm_num [smul_smul]

theorem reference_face_turn (O : E ≃ₗᵢ[ℝ] E) :
    ∃ R : V ≃ₗᵢ[ℝ] V, R (refPole m).val=(refPole m).val ∧
      (∀ x, R (backChart m x).val=(backChart m (O x)).val) ∧
      (∀ x∈nearDomain m, R (nearChart m x).val=(nearChart m (O x)).val) := by
  obtain ⟨R,rule⟩ := match_cap_frames (-refPole m) (-refPole m) O
  have fixed := rule 0
  rw [map_zero,chart_center] at fixed
  have hp : R (refPole m).val = (refPole m).val := by simpa using fixed
  have back (x : E) : R (backChart m x).val=(backChart m (O x)).val := by
    simpa only [backChart,stdCap,map_smul] using rule (capRadius 0 • x)
  refine ⟨R,hp,back,?_⟩
  intro x hx
  have ox : O x ∈ nearDomain m := by
    change ⟪(refPole m).val,(backChart m (O x)).val⟫_ℝ < 4/5
    rw [←back,←hp,R.inner_map_map]
    exact hx
  rw [nearChart_val hx,nearChart_val ox,←back,transition_isometry R hp]

theorem physical_reference_collar_turn (O : E ≃ₗᵢ[ℝ] E) :
    ∃ R : V ≃ₗᵢ[ℝ] V, R (refPole m).val=(refPole m).val ∧
      ∀ i (q : ℝ × E), q.2∈nearDomain m →
        (-1 ≤ q.1 → q.1 ≤ 0 →
          packMid (refPole m).val (innerCollar (refMiddleChart m i) (seamTurn O q)) =
            R (packMid (refPole m).val (innerCollar (refMiddleChart m i) q))) ∧
        (0 ≤ q.1 → q.1 ≤ 1 →
          refEndPack m i (outerCollar (refEndChart m i) (seamTurn O q)) =
            R (refEndPack m i (outerCollar (refEndChart m i) q))) := by
  obtain ⟨R,hp,back,near⟩ := reference_face_turn O
  refine ⟨R,hp,?_⟩
  intro i q hq
  have middle : R (refMiddleChart m i q.2).val=(refMiddleChart m i (O q.2)).val := by
    cases i
    · exact near _ hq
    · exact back _
  constructor
  · intro lo hi
    have h : innerCollar (refMiddleChart m i) q ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_innerCollar _ lo]
      linarith
    have moved : innerCollar (refMiddleChart m i) (seamTurn O q)=R (innerCollar (refMiddleChart m i) q) := by
      simp only [innerCollar,seamTurn,map_smul,middle]
    rw [moved,packMid_isometry norm_refPole R hp h]
  · intro lo hi
    have h : outerCollar (refEndChart m i) q ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,norm_outerCollar _ hi]
      linarith
    have moved : outerCollar (refEndChart m i) (seamTurn O q)=R (outerCollar (refEndChart m i) q) := by
      simp only [outerCollar,seamTurn,map_smul,refEndChart,back]
    rw [moved]
    cases i
    · exact packEnd0_isometry norm_refPole R hp h
    · exact packEnd1_isometry norm_refPole R hp h

variable [NeZero m]

/-- For arbitrary prescribed attaching charts the comparison to the round
ball is a single linear isometry in reference collar coordinates at each
face. Both sides have that formula on a window past the entire closed face. -/
theorem attachment_ball_rigid_at_seams (F H : Bool → E → S)
    (cF : ∀ i, ∃ U, OpenFaceChartOn (F i) U) (cH : ∀ i, ∃ U, OpenFaceChartOn (H i) U)
    (apart : Disjoint (F false '' closedBall (0:E) 1) (F true '' closedBall (0:E) 1)) :
    ∃ (Φ : Attachment (fun i (x : RoundBall.Source m) => F i x.val)
        (fun i (x : RoundBall.Source m) => H i x.val) ≃ₜ RoundBall.Source (m+1))
      (R : Bool → V ≃ₗᵢ[ℝ] V) (ε : ℝ), 0 < ε ∧
      (∀ i, R i (refPole m).val = (refPole m).val) ∧
      ∀ i (q : ℝ × E), q.2 ∈ closedBall (0:E) (1+ε) →
        (-1/4 ≤ q.1 → q.1 ≤ 0 →
          (Φ (Attachment.middle _ _ (innerCollar (F i) q)) : V) =
            R i (packMid (refPole m).val (innerCollar (refMiddleChart m i) q))) ∧
        (0 ≤ q.1 → q.1 ≤ 1/4 →
          (Φ (Attachment.tip _ _ i (outerCollar (H i) q)) : V) =
            R i (refEndPack m i (outerCollar (refEndChart m i) q))) := by
  obtain ⟨ε,M,Φ,hε,_,_,_,seams⟩ := attachment_homeomorph_ball_of_open_charts F H cF cH apart
  obtain ⟨δ,hδ,dom⟩ := exists_closedBall_subset_of_isOpen (isOpen_nearDomain (m:=m)) closedBall_subset_nearDomain
  choose R fix compatible using fun i => physical_reference_collar_turn (M.O i)
  refine ⟨Φ,R,min ε δ,lt_min hε hδ,fix,?_⟩
  intro i q hq
  have w := seams i q (closedBall_subset_closedBall (add_le_add_right (min_le_left ε δ) 1) hq)
  have t := compatible i i q (dom (closedBall_subset_closedBall (add_le_add_right (min_le_right ε δ) 1) hq))
  exact ⟨fun lo hi => (w.1 lo hi).trans (t.1 (by linarith) hi),
    fun lo hi => (w.2 lo hi).trans (t.2 lo (by linarith))⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.reference_face_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.physical_reference_collar_turn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_ball_rigid_at_seams] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
