import ExtendibilityPaper.Geometry.NearestPointLevelTube

/-!
# Actual normal coordinates on the positive-distance annulus

The positive part of a compact set's reach neighborhood is homeomorphic to
any one of its positive distance levels times the corresponding signed
height interval. The inverse is the explicit radial rescaling about the
actual nearest point. Both continuity directions are proved here.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private theorem mem_tube_of_pos_distance {R : ℝ} {x : E}
    (hx : 0 < infDist x S) (hxR : infDist x S < R) : x ∈ thickening R S := by
  rcases S.eq_empty_or_nonempty with he | hne
  · simp only [he, infDist_empty] at hx
    exact (lt_irrefl 0 hx).elim
  · exact (mem_thickening_iff_infDist_lt hne).mpr hxR

/-- Radial projection to a fixed distance level about the actual nearest
point. Outside the positive-distance tube this is just a totalized formula. -/
def levelProjection (hS : IsCompact S) (R w : ℝ) (z : E) : E :=
  extension hS R z + (w / infDist z S) • (z - extension hS R z)

/-- Radial rescaling reaches the prescribed level and preserves the actual
nearest point, by normal-ray prolongation within reach. -/
theorem levelProjection_spec (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {z : E}
    (hz : 0 < infDist z S) (hzR : z ∈ thickening R S) :
    infDist (levelProjection hS R w z) S = w ∧
      extension hS R (levelProjection hS R w z) = extension hS R z ∧
      levelProjection hS R w z ∈ thickening R S := by
  have hne : S.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_thickening_iff.mp hzR
    exact ⟨p,hp⟩
  have hdR : infDist z S < R := (mem_thickening_iff_infDist_lt hne).mp hzR
  have ht : w - infDist z S ∈ Ioo (-infDist z S) (R - infDist z S) :=
    ⟨by linarith, by linarith⟩
  have heq : z + (w - infDist z S) • levelNormal hS R (infDist z S) z =
      levelProjection hS R w z := by
    have hc : (w - infDist z S) * (infDist z S)⁻¹ = w / infDist z S - 1 := by
      field_simp
    rw [levelNormal, levelProjection, smul_smul, hc, sub_smul, one_smul]
    abel
  have hspec := level_offset_spec hS R hreach hz hdR rfl ht
  rw [heq, add_sub_cancel] at hspec
  exact hspec

/-- Applying the signed normal height to the radial level projection gives
back the original ambient point, with no arbitrary inverse choice. -/
theorem levelProjection_offset (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {z : E}
    (hz : 0 < infDist z S) (hzR : z ∈ thickening R S) :
    levelProjection hS R w z + (infDist z S - w) •
      levelNormal hS R w (levelProjection hS R w z) = z := by
  have hproj := (levelProjection_spec hS R hreach hw hwR hz hzR).2.1
  have hc : w / infDist z S + (infDist z S - w) * (w⁻¹ * (w / infDist z S)) = 1 := by
    field_simp
    ring
  rw [levelNormal, hproj, levelProjection]
  simp only [add_sub_cancel_left, smul_smul]
  rw [add_assoc, ← add_smul, hc, one_smul]
  abel

omit [ProperSpace E] in
/-- Continuity of the actual normal restricted to the whole positive
distance level; no half-radius restriction is needed for continuity. -/
theorem continuous_levelNormal_on_level (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) :
    Continuous (fun x : {x : E // infDist x S = w} => levelNormal hS R w x.val) := by
  have hp : Continuous (fun x : {x : E // infDist x S = w} => extension hS R x.val) :=
    (continuousOn_extension hS R hreach).comp_continuous continuous_subtype_val
      (fun x => mem_tube_of_pos_distance (hw.trans_eq x.property.symm)
        (x.property.trans_lt hwR))
  exact continuous_const.smul (continuous_subtype_val.sub hp)

omit [ProperSpace E] in
/-- The explicit inverse level coordinate is continuous throughout the
positive-distance reach tube. The denominator is positive on its domain. -/
theorem continuous_levelProjection_on_positiveTube (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S) (w : ℝ) :
    Continuous (fun z : {z : E // 0 < infDist z S ∧ z ∈ thickening R S} =>
      levelProjection hS R w z.val) := by
  have hp : Continuous (fun z : {z : E // 0 < infDist z S ∧ z ∈ thickening R S} =>
      extension hS R z.val) :=
    (continuousOn_extension hS R hreach).comp_continuous continuous_subtype_val
      (fun z => z.property.2)
  have hd : Continuous (fun z : {z : E // 0 < infDist z S ∧ z ∈ thickening R S} =>
      infDist z.val S) := (continuous_infDist_pt S).comp continuous_subtype_val
  exact hp.add ((continuous_const.div hd (fun z => z.property.1.ne')).smul
    (continuous_subtype_val.sub hp))

/-- The actual normal-offset homeomorphism from a distance level and its
signed height interval onto the entire positive-distance reach annulus. -/
def levelTubeHomeomorph (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) :
    ({x : E // infDist x S = w} × Ioo (-w) (R - w)) ≃ₜ
      {z : E // 0 < infDist z S ∧ z ∈ thickening R S} where
  toFun p := ⟨p.1.val + p.2.val • levelNormal hS R w p.1.val, by
    have hs := level_offset_spec hS R hreach hw hwR p.1.property p.2.property
    exact ⟨by rw [hs.1]; linarith [p.2.property.1], hs.2.2⟩⟩
  invFun z := (⟨levelProjection hS R w z.val,
      (levelProjection_spec hS R hreach hw hwR z.property.1 z.property.2).1⟩,
    ⟨infDist z.val S - w, by
      obtain ⟨p,hp,_⟩ := mem_thickening_iff.mp z.property.2
      have hdR := (mem_thickening_iff_infDist_lt ⟨p,hp⟩).mp z.property.2
      exact ⟨by linarith [z.property.1], by linarith⟩⟩)
  left_inv p := by
    have hs := level_offset_spec hS R hreach hw hwR p.1.property p.2.property
    apply Prod.ext
    · apply Subtype.ext
      change levelProjection hS R w (p.1.val + p.2.val • levelNormal hS R w p.1.val) = p.1.val
      rw [levelProjection, hs.1]
      exact (level_offset_reconstruction hS R hreach hw hwR p.1.property p.2.property).symm
    · apply Subtype.ext
      change infDist (p.1.val + p.2.val • levelNormal hS R w p.1.val) S - w = p.2.val
      rw [hs.1]
      ring
  right_inv z := by
    apply Subtype.ext
    exact levelProjection_offset hS R hreach hw hwR z.property.1 z.property.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul
        ((continuous_levelNormal_on_level hS R hreach hw hwR).comp continuous_fst))
  continuous_invFun := by
    exact ((continuous_levelProjection_on_positiveTube hS R hreach w).subtype_mk _).prodMk
      ((((continuous_infDist_pt S).comp continuous_subtype_val).sub continuous_const).subtype_mk _)

@[simp]
theorem levelTubeHomeomorph_apply (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R)
    (p : {x : E // infDist x S = w} × Ioo (-w) (R - w)) :
    (levelTubeHomeomorph hS R hreach hw hwR p).val =
      p.1.val + p.2.val • levelNormal hS R w p.1.val := rfl

@[simp]
theorem levelTubeHomeomorph_symm_level (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R)
    (z : {z : E // 0 < infDist z S ∧ z ∈ thickening R S}) :
    ((levelTubeHomeomorph hS R hreach hw hwR).symm z).1.val =
      extension hS R z.val + (w / infDist z.val S) • (z.val - extension hS R z.val) := rfl

@[simp]
theorem levelTubeHomeomorph_symm_height (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R)
    (z : {z : E // 0 < infDist z S ∧ z ∈ thickening R S}) :
    ((levelTubeHomeomorph hS R hreach hw hwR).symm z).2.val = infDist z.val S - w := rfl

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.levelProjection,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelProjection_spec,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelProjection_offset,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_levelNormal_on_level,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_levelProjection_on_positiveTube,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelTubeHomeomorph,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelTubeHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelTubeHomeomorph_symm_level,
      ``ExtendibilityPaper.Geometry.NearestPoint.levelTubeHomeomorph_symm_height] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
