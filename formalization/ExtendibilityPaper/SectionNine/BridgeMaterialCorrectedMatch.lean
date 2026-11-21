import ExtendibilityPaper.SectionNine.BridgeMaterialReferenceReadouts
import ExtendibilityPaper.SectionNine.BridgeCorrectedReferencePlacement

/-! Apply the corrected rim coordinates to diagrams with arbitrary attachment
maps. The correction changes only the middle matching, hence preserves the
original choices of hole maps on the two ends. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ThreeDiskReference MaterialReference
variable {m : ℕ} {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
local notation "V" => Ambient (m+1)

def NearCorrection.correctMatch (K : NearCorrection m) (A : BallMatch f (refMiddle m) h (refEnd m)) :
    BallMatch f (refMiddle m) h (refEnd m) where
  A := A.A.trans K.J
  C := A.C
  O := A.O
  ballA := by
    change (K.J ∘ A.A) '' closedBall (0:V) 1 = _
    rw [image_comp,A.ballA,K.ball]
  ballC := A.ballC
  placeA i x := by
    change K.J (A.A (f i x).val) = _
    rw [A.placeA]
    exact K.sphere _ (mem_sphere_zero_iff_norm.mp (refMiddle m i _).property)
  placeC := A.placeC

theorem NearCorrection.correctMatch_point (K : NearCorrection m) (A : BallMatch f (refMiddle m) h (refEnd m))
    (q : Attachment f h) : (K.correctMatch A).ballPoint q = K.point (A.homeomorph q) := by
  have cover := A.ballPoint_mem q
  rw [←pieces_cover (p:=(refPole m).val)] at cover
  have rep : ∃ i v, v ∈ closedBall (0:V) 1 ∧ includeDisk f h i v = q := by
    have choose (i : Option Bool) (hi : A.ballPoint q ∈ body (refPole m).val i) :
        ∃ i v, v ∈ closedBall (0:V) 1 ∧ includeDisk f h i v = q := by
      obtain ⟨hv,eq⟩ := recover_representative A i q hi
      exact ⟨i,_,hv,eq⟩
    rcases cover with (e|c)|e
    · exact choose (some false) e
    · exact choose none c
    · exact choose (some true) e
  obtain ⟨i,v,hv,rfl⟩ := rep
  cases i with
  | none =>
    change (K.correctMatch A).ballPoint (Attachment.middle f h v) = K.point (A.homeomorph (Attachment.middle f h v))
    rw [BallMatch.ballPoint_middle _ hv,A.homeomorph_middle hv,K.point_middle (A.mapsA _ hv)]
    rfl
  | some i =>
    change (K.correctMatch A).ballPoint (Attachment.tip f h i v) = K.point (A.homeomorph (Attachment.tip f h i v))
    rw [BallMatch.ballPoint_tip _ i hv,A.homeomorph_tip i hv,K.point_tip i (A.mapsC i _ hv)]
    rfl

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.NearCorrection.correctMatch_point do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
