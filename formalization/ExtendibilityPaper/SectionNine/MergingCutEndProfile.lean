import ExtendibilityPaper.SectionNine.MergingCutCornerChart

/-! An end has the reentrant attachment near the old top and a convex
corner at the new cut. Both roundings admit one explicit planar shear.
The sum of the height and wall coordinates is preserved, so the inverse
has the same formula with the time parameter negated. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-- Displacement of the inner filling face in the coordinate transverse to
the diagonal direction (1,-1). -/
def cutEndIndent (ε L w : ℝ) := smoothMin ε L (smoothMax ε 0 (-w))

def cutEndShear (ε L t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1+t*cutEndIndent ε L (z.1+z.2), z.2-t*cutEndIndent ε L (z.1+z.2))

theorem cutEndShear_smooth (ε L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => cutEndShear ε L z.1 z.2) := by
  have h : ContDiff ℝ ∞ (cutEndIndent ε L) :=
    (contDiff_smoothMin ε).comp (contDiff_const.prodMk
      ((contDiff_smoothMax ε).comp (contDiff_const.prodMk contDiff_id.neg)))
  have f : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => z.2.1) := contDiff_fst.comp contDiff_snd
  have g : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => z.2.2) := contDiff_snd.comp contDiff_snd
  have a := contDiff_fst.mul (h.comp (f.add g))
  exact (f.add a).prodMk (g.sub a)

theorem cutEndShear_add (ε L t u : ℝ) (z : ℝ × ℝ) :
    cutEndShear ε L u (cutEndShear ε L t z)=cutEndShear ε L (t+u) z := by
  have eq : (cutEndShear ε L t z).1+(cutEndShear ε L t z).2=z.1+z.2 := by dsimp [cutEndShear]; ring
  unfold cutEndShear at eq ⊢
  dsimp only at eq ⊢
  rw [eq]
  ext <;> dsimp <;> ring

theorem cutEndShear_zero (ε L : ℝ) (z : ℝ × ℝ) : cutEndShear ε L 0 z=z := by simp [cutEndShear]

/-- The profile is a global diffeomorphism of the entire coordinate plane
for every real time. -/
def cutEndShearDiffeomorph (ε L t : ℝ) : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun := cutEndShear ε L t
  invFun := cutEndShear ε L (-t)
  left_inv z := by rw [cutEndShear_add]; simpa using cutEndShear_zero ε L z
  right_inv z := by rw [cutEndShear_add]; simpa using cutEndShear_zero ε L z
  contMDiff_toFun := ((cutEndShear_smooth ε L).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((cutEndShear_smooth ε L).comp (contDiff_const.prodMk contDiff_id)).contMDiff

private theorem max_shift (ε u v h : ℝ) : smoothMax ε (u+h) (v+h)=smoothMax ε u v+h := by
  simp only [smoothMax,add_sub_add_right_eq_sub]
  ring

private theorem min_shift (ε u v h : ℝ) : smoothMin ε (u+h) (v+h)=smoothMin ε u v+h := by
  simp only [smoothMin,neg_add_rev]
  rw [add_comm (-h) (-u),add_comm (-h) (-v),max_shift]; ring

theorem cutEndShear_profile (ε L u v : ℝ) :
    (cutEndShear ε L 1 (u,v)).1=smoothMin ε (u+L) (smoothMax ε u (-v)) := by
  have mx := max_shift ε 0 (-(u+v)) u
  have mn := min_shift ε L (smoothMax ε 0 (-(u+v))) u
  rw [zero_add,show -(u+v)+u= -v by ring] at mx
  rw [←mx] at mn
  simpa [cutEndShear,cutEndIndent,add_comm] using mn.symm

/-- Toward the land outside the attachment the face is fixed. On the
attached cap, sufficiently far from the wall, the face descends by L. -/
theorem cutEndIndent_plateaus {ε L : ℝ} (he : 0<ε) (width : ε≤L) (w : ℝ) :
    (ε≤w → cutEndIndent ε L w=0) ∧ (w≤ -L-ε → cutEndIndent ε L w=L) := by
  constructor <;> intro h
  · rw [cutEndIndent,smoothMax_of_le he (by linarith),smoothMin_of_ge he (by linarith)]
  · rw [cutEndIndent,smoothMax_of_ge he (by linarith),smoothMin_of_le he (by linarith)]

/-- Near the old attachment the end has its original reentrant profile.
Near the cutting plane it has exactly the reflected smooth maximum of the
two faces of the retained end quadrant. -/
theorem cutEndShear_at_seams {ε L : ℝ} (he : 0<ε) (width : 8*ε≤L) {u v : ℝ}
    (wall : |v|≤ε) :
    (|u|≤ε → -(cutEndShear ε L 1 (u,v)).1=smoothMin ε (-u) v) ∧
    (|u+L|≤ε → -(cutEndShear ε L 1 (u,v)).1=smoothMax ε (-(u+L)) v) := by
  rw [cutEndShear_profile]
  obtain ⟨vlo,vhi⟩ := abs_le.mp wall
  constructor
  · intro h
    obtain ⟨ulo,uhi⟩ := abs_le.mp h
    have mx : smoothMax ε u (-v)≤2*ε := by
      by_cases gap : -v+ε≤u
      · rw [smoothMax_of_le he gap]; linarith
      · exact (smoothMax_le_add he (le_of_not_ge gap)).trans (by linarith)
    rw [smoothMin_of_ge he (by linarith),smoothMin,neg_neg]
  · intro h
    obtain ⟨ulo,uhi⟩ := abs_le.mp h
    rw [smoothMax_of_ge he (by linarith),smoothMin,neg_neg,neg_neg]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutEndShear_at_seams
