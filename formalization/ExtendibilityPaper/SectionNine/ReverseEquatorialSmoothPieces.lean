import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothDisk

/-! # The capped pieces as smooth domains with a transverse corner

The body is the sublevel of its smooth defining function, and the cut is
the zero set of the smooth wall function, the height above the cut. The two
capped pieces are the parts of the body where the wall function is
nonnegative or nonpositive. The defining function is regular on the
boundary, the wall function is a submersion everywhere, and along the rim,
where both vanish, their differentials are linearly independent. Thus each
piece is a smooth domain with a transverse corner along the equator. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The height above the graph of a function. -/
def wall (m : E → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ := p.snd - m p.fst

theorem contDiff_wall {m : E → ℝ} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (wall m) :=
  (sndL E).contDiff.sub (hm.comp (fstL E).contDiff)

theorem hasFDerivAt_wall {m : E → ℝ} (hm : ContDiff ℝ ∞ m) (p : WithLp 2 (E × ℝ)) :
    HasFDerivAt (wall m) (sndL E - (fderiv ℝ m p.fst).comp (fstL E)) p :=
  (sndL E).hasFDerivAt.sub
    ((show HasFDerivAt m (fderiv ℝ m p.fst) ((fstL E) p) from
      (hm.differentiable (by simp) p.fst).hasFDerivAt).comp p (fstL E).hasFDerivAt)

theorem fderiv_wall_apply {m : E → ℝ} (hm : ContDiff ℝ ∞ m) (p u : WithLp 2 (E × ℝ)) :
    fderiv ℝ (wall m) p u = u.snd - fderiv ℝ m p.fst u.fst := by
  rw [(hasFDerivAt_wall hm p).fderiv]
  rfl

/-- The wall function is a submersion: the vertical direction is not in
the kernel of its differential. -/
theorem fderiv_wall_vertical {m : E → ℝ} (hm : ContDiff ℝ ∞ m) (p : WithLp 2 (E × ℝ)) :
    fderiv ℝ (wall m) p (WithLp.toLp 2 ((0:E), (1:ℝ))) = 1 := by
  rw [fderiv_wall_apply hm]
  simp

theorem exists_ne_of_norm_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : F →L[ℝ] ℝ} (h : 0 < ‖L‖) : ∃ u, L u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : L = 0 := ContinuousLinearMap.ext hcon
  rw [h0, norm_zero] at h
  exact lt_irrefl _ h

end General

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable {η b w : ℝ} {m : Ambient d → ℝ}

local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "σ" => smoothedLensSide d ρ hρ f hf
local notation "S" => baseRim d ρ f
local notation "Φ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "K" => smoothedRoundedLens d ρ hρ f g hf hg η b

theorem mem_gupper_iff (p : WithLp 2 (Ambient d × ℝ)) :
    p ∈ gupper d ρ hρ f g hf hg η b m ↔ Φ p ≤ 0 ∧ 0 ≤ wall m p := by
  change (Φ p ≤ 0 ∧ m p.fst ≤ p.snd) ↔ _
  rw [wall, sub_nonneg]

theorem mem_glower_iff (p : WithLp 2 (Ambient d × ℝ)) :
    p ∈ glower d ρ hρ f g hf hg η b m ↔ Φ p ≤ 0 ∧ wall m p ≤ 0 := by
  change (Φ p ≤ 0 ∧ p.snd ≤ m p.fst) ↔ _
  rw [wall, sub_nonpos]

section Corner
variable (hm : IsCutHeight d ρ hρ f g hf hg w m) (hη : 0 < η) (hw : 0 < w)
  (hwb : 2*w + 2*η ≤ b)
include hm hη hw hwb

/-- At a rim point the differential of the defining function of the body
is the differential of the side function of the base. -/
theorem fderiv_lens_rim {p : WithLp 2 (Ambient d × ℝ)} (hΦ : Φ p = 0) (hwall : wall m p = 0) :
    p.fst ∈ S ∧ fderiv ℝ Φ p = (fderiv ℝ σ p.fst).comp (fstL (Ambient d)) := by
  have hsnd : p.snd = m p.fst := sub_eq_zero.mp hwall
  have hgp : graphPoint m p.fst = p := by
    change WithLp.toLp 2 (p.fst, m p.fst) = p
    rw [← hsnd]
    rfl
  have hz : p.fst ∈ S := (graph_boundary d ρ hρ f g hf hg hm hη hw hwb p.fst).mp (by
    rw [hgp]
    exact hΦ)
  have hσ0 := (side_zero_iff d ρ hρ f hf p.fst).mpr hz
  have hcf : Continuous (fun q : WithLp 2 (Ambient d × ℝ) => q.fst) := (fstL (Ambient d)).continuous
  have hcs : Continuous (fun q : WithLp 2 (Ambient d × ℝ) => q.snd) := (sndL (Ambient d)).continuous
  have hlo := (smoothedSheetHeight_spec d hρ f hf).1.continuous
  have hup := (smoothedSheetHeight_spec d hρ g hg).1.continuous
  have hσc := (smoothedLensSide_contDiff d ρ hρ f hf).continuous
  have hU : IsOpen {q : WithLp 2 (Ambient d × ℝ) | lo q.fst - b + 2*η < q.snd ∧
      q.snd < up q.fst + b - 2*η ∧ -(η/2) < σ q.fst} :=
    (isOpen_lt (((hlo.comp hcf).sub continuous_const).add continuous_const) hcs).inter
      ((isOpen_lt hcs (((hup.comp hcf).add continuous_const).sub continuous_const)).inter
        (isOpen_lt continuous_const (hσc.comp hcf)))
  have hpU : p ∈ {q : WithLp 2 (Ambient d × ℝ) | lo q.fst - b + 2*η < q.snd ∧
      q.snd < up q.fst + b - 2*η ∧ -(η/2) < σ q.fst} := by
    have h1 := hm.lower p.fst
    have h2 := hm.upper p.fst
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hσ0]
    linarith
  have heq : Φ =ᶠ[𝓝 p] fun q => σ q.fst := by
    filter_upwards [hU.mem_nhds hpU] with q hq
    exact lens_eq_side_of_slab (z := q.fst) (y := q.snd) (c := 2*η) hη (by linarith [hq.1])
      (by linarith [hq.2.1]) (by linarith [hq.2.2])
  refine ⟨hz, ?_⟩
  rw [heq.fderiv_eq]
  exact ((show HasFDerivAt σ (fderiv ℝ σ p.fst) ((fstL (Ambient d)) p) from
    ((smoothedLensSide_contDiff d ρ hρ f hf).differentiable (by simp) p.fst).hasFDerivAt).comp p
      (fstL (Ambient d)).hasFDerivAt).fderiv

/-- Along the rim the differentials of the defining function of the body
and of the wall function are linearly independent: each has a direction on
which it does not vanish while the other does. -/
theorem corner_independent (hmd : ContDiff ℝ ∞ m) {p : WithLp 2 (Ambient d × ℝ)}
    (hΦ : Φ p = 0) (hwall : wall m p = 0) :
    ∃ u v : WithLp 2 (Ambient d × ℝ), fderiv ℝ Φ p u ≠ 0 ∧ fderiv ℝ (wall m) p u = 0 ∧
      fderiv ℝ (wall m) p v ≠ 0 ∧ fderiv ℝ Φ p v = 0 := by
  obtain ⟨hz, hD⟩ := fderiv_lens_rim d ρ hρ f g hf hg hm hη hw hwb hΦ hwall
  obtain ⟨ξ, hξ⟩ := exists_ne_of_norm_pos (side_regular d ρ hρ f hf hz)
  refine ⟨WithLp.toLp 2 (ξ, fderiv ℝ m p.fst ξ), WithLp.toLp 2 ((0:Ambient d), (1:ℝ)), ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact hξ
  · rw [fderiv_wall_apply hmd]
    simp
  · rw [fderiv_wall_vertical hmd]
    exact one_ne_zero
  · rw [hD]
    simp

end Corner

/-- The defining function of the body is regular on the boundary. -/
theorem body_regular (hfg : EqOn f g (sphere (0:Ambient d) 1))
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
    (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b) {p : WithLp 2 (Ambient d × ℝ)}
    (hΦ : Φ p = 0) : ∃ u, fderiv ℝ Φ p u ≠ 0 :=
  exists_ne_of_norm_pos (lt_of_lt_of_le (by norm_num)
    (smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb p hΦ))

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.fderiv_wall_vertical,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.fderiv_lens_rim,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.corner_independent,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.body_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
