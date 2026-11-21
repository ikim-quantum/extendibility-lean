import ExtendibilityPaper.SectionNine.HairpinJoinedComparison
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryProximal

/-! The actual left-to-long comparison preserves membership in the
marked arms, including at physical crossings. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
open Set
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin WorkingCollar MovingAnnuli HairpinJoin
variable {d m n : ℕ} {W K R ε r : ℝ} (hW : 0<W) (hK : 1≤K)
private theorem tag_arm (i : Bool) (z : RoundAnnulus.Source (d+2)) :
    MaterialSum.tag i z∈armMarks d ↔ z∈range (coreOccurrence d) := by
  constructor
  · rintro ⟨v,he⟩
    rcases v with v|v <;> cases i
    · exact ⟨v,Sum.inl.inj he⟩
    · exact False.elim (Sum.inl_ne_inr he)
    · exact False.elim (Sum.inr_ne_inl he)
    · exact ⟨v,Sum.inr.inj he⟩
  · rintro ⟨v,rfl⟩
    exact ⟨MaterialSum.tag i v,by cases i <;> rfl⟩

theorem pairProxHomeomorph_marks (x : PairProx d hW hK m) :
    pairProxLabel hW hK (pairProxHomeomorph hW hK m n x)∈armMarks d ↔ pairProxLabel hW hK x∈armMarks d := by
  obtain ⟨i,u,rfl⟩ := MaterialSum.tag_surj x
  have b : rawCut K≤min (terminalLength (4*W) K (((m:ℝ)+2)*W)) (terminalLength (4*W) K (((n:ℝ)+2)*W))+1 := by
    have hl (j : ℕ) : rawCut K≤terminalLength (4*W) K (((j:ℝ)+2)*W)+1 := by
      unfold rawCut terminalLength
      linarith [div_nonneg (show 0≤((j:ℝ)+2)*W by positivity) (show 0≤4*W by positivity)]
    rw [←min_add_add_right]; exact le_min (hl _) (hl _)
  let v := proximalHomeomorph (chainLength_nonneg hW hK m) (chainLength_nonneg hW hK n) b u
  have eq : pairProxLabel hW hK (pairProxHomeomorph hW hK m n (MaterialSum.tag i u))=MaterialSum.tag i v.val := by cases i <;> rfl
  have eq' : pairProxLabel hW hK (MaterialSum.tag i u)=MaterialSum.tag i u.val := by cases i <;> rfl
  rw [eq,eq',tag_arm,tag_arm]
  exact proximalHomeomorph_core_iff _ _ b u

variable (F : ChainFinger d R ε hW hK m)
theorem longOccurrence_arm (r : ℝ) (x : retained (show 0<4*W by positivity) hK
    (show 0≤((m:ℝ)+2)*W by positivity) F r) :
    longOccurrence (n:=n) hW hK F r x∈armMarks d ↔ x.val∈armMarks d := by
  unfold longOccurrence
  rw [pairProxHomeomorph_marks]
  have eq := congrArg Subtype.val ((retainedChart hW hK F r).apply_symm_apply x)
  exact eq ▸ Iff.rfl

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.longOccurrence_arm do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
