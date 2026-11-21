import ExtendibilityPaper.Geometry.ConfinedDilation

/-! Exact local affine behavior and fixed exterior regions of the confined
dilation. These statements supply physical geometric inputs, without an
assumption that arbitrary smooth changes preserve a tame radius. -/
noncomputable section
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.ConfinedDilation
open CompactFiberShrinkIsotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (c : E) {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)

theorem one_le_expansion (hs : 1 ≤ s) (u : ℝ) : 1 ≤ expansion s u := by
  have hpos : 0<s := zero_lt_one.trans_le hs
  have hi : s⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hs
  exact (one_le_inv₀ (factor_pos (inv_pos.mpr hpos) hi u)).mpr (factor_le_one hi u)

theorem expansion_le (hs : 1 ≤ s) (u : ℝ) : expansion s u ≤ s := by
  have hpos : 0<s := zero_lt_one.trans_le hs
  have hi : s⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hs
  have hh := inv_le_inv₀ (factor_pos (inv_pos.mpr hpos) hi u) (inv_pos.mpr hpos)
  simpa only [expansion,inv_inv] using hh.mpr (le_factor hi u)

theorem eventuallyEq_core (u : ℝ) {x : E} (hx : dist x c < R) :
    (isotopy c hR hs u : E → E) =ᶠ[𝓝 x]
      (fun y => (c-expansion s u • c)+expansion s u • y) := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [isotopy_core c hR hs u (le_of_lt hy),smul_sub]
  abel

theorem eventuallyEq_exterior (u : ℝ) {x : E} (hx : 2*(s*R) < dist x c) :
    (isotopy c hR hs u : E → E) =ᶠ[𝓝 x] id := by
  have hnb : {y : E | 2*(s*R) < dist y c} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx
  filter_upwards [hnb] with y hy
  exact isotopy_exterior c hR hs u hy.le

/-- Every open outer ball containing the fixed support is preserved exactly. -/
theorem isotopy_image_ball {L : ℝ} (hL : 2*(s*R) ≤ L) (u : ℝ) :
    isotopy c hR hs u '' ball c L = ball c L := by
  let H := isotopy c hR hs u
  have hfix (x : E) (hx : x ∉ ball c L) : H x=x :=
    isotopy_exterior c hR hs u (hL.trans (le_of_not_gt hx))
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hy
    have he : H x=x := H.injective (hfix (H x) hy)
    exact hy (he.symm ▸ hx)
  · intro y hy
    refine ⟨H.symm y,?_,H.apply_symm_apply y⟩
    by_contra hx
    have he := hfix (H.symm y) hx
    rw [H.apply_symm_apply] at he
    exact hx (he ▸ hy)

/-- The entire closed outside collar is fixed once its closest point lies
beyond the support radius. The set can be any actual physical readout. -/
theorem isotopy_eqOn_outside {S : Set E}
    (hS : ∀ x∈S, 2*(s*R) ≤ dist x c) (u : ℝ) :
    EqOn (isotopy c hR hs u) id S := fun x hx => isotopy_exterior c hR hs u (hS x hx)

end ExtendibilityPaper.Geometry.ConfinedDilation

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ConfinedDilation.one_le_expansion,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.expansion_le,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.eventuallyEq_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.eventuallyEq_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_eqOn_outside] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
