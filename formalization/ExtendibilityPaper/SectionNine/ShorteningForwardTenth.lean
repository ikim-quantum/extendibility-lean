import ExtendibilityPaper.SectionNine.ShorteningForwardTenthBoundary
import ExtendibilityPaper.SectionNine.ShorteningForwardTenthCurvature
import ExtendibilityPaper.SectionNine.ShorteningForwardTenthStep

/-! # The `w/10` collar of the forward boundary of `T_λ`, and the single step

The manuscript's explanation of Lemma 9.9 uses that the lateral boundary of
the tube `T_λ` has an embedded normal collar of depth `w/10` on both sides,
with principal curvatures at most `10/w`. This file assembles that statement
for the actual physical tube `tube d r w p c L` of the formalization, for
every real arm length `L ≥ 3w`, every bend-to-width ratio beyond a
dimensional constant and every sufficiently large width, from local data on
the actual boundary only: no auxiliary capped disk is involved.

It then combines the collar with the single retraction step at every real
length and with the manuscript step divisor. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Hairpin Set Metric Real Geometry Geometry.TameGrowth Geometry.MicroRecipe
open scoped RealInnerProductSpace ContDiff Topology

namespace ForwardTenth
variable {d : ℕ}

/-- The manuscript's collar statement for the physical tube `T_L`. -/
structure TenthCollar (d : ℕ) (r w p c L : ℝ) : Prop where
  /-- Beyond `x₁ = w` the frontier of the tube is exactly the parametrized lateral surface. -/
  boundary : ∀ x : Hairpin.Ambient d, w ≤ x 0 →
    (x ∈ frontier (tube d r w p c L) ↔
      ∃ (v : ℝ) (u : Hairpin.Ambient d), u ∈ Direction d ∧ w/10 ≤ L+r*(2-v^2) ∧
        x = surface d r w p c L v u)
  /-- The explicit normal has unit length. -/
  unit : ∀ (v : ℝ) (u : Hairpin.Ambient d), u ∈ Direction d → ‖normal d r w p c L v u‖ = 1
  /-- It is orthogonal to the surface, and turns at rate at most `10/w`. -/
  curvature : ∀ (v : ℝ → ℝ) (u : ℝ → Hairpin.Ambient d) (t v' : ℝ) (u' : Hairpin.Ambient d),
    HasDerivAt v v' t → HasDerivAt u u' t → (∀ τ, u τ ∈ Direction d) →
    ∃ σ' ν' : Hairpin.Ambient d,
      HasDerivAt (fun τ => surface d r w p c L (v τ) (u τ)) σ' t ∧
      HasDerivAt (fun τ => normal d r w p c L (v τ) (u τ)) ν' t ∧
      ⟪σ',normal d r w p c L (v t) (u t)⟫ = 0 ∧ w/10*‖ν'‖ ≤ ‖σ'‖
  /-- Normal displacement is injective up to depth `w/10` on both sides. -/
  embedded : ∀ (v₁ v₂ s₁ s₂ : ℝ) (u₁ u₂ : Hairpin.Ambient d), u₁ ∈ Direction d → u₂ ∈ Direction d →
    |s₁| ≤ w/10 → |s₂| ≤ w/10 →
    collar d r w p c L v₁ u₁ s₁ = collar d r w p c L v₂ u₂ s₂ → v₁ = v₂ ∧ u₁ = u₂ ∧ s₁ = s₂
  /-- Positive displacement leaves the tube, negative displacement stays inside. -/
  sides : ∀ (v s : ℝ) (u : Hairpin.Ambient d), u ∈ Direction d → |s| ≤ w/10 →
    w/10 ≤ L+r*(2-v^2) → (collar d r w p c L v u s ∈ tube d r w p c L ↔ s ≤ 0)
  /-- The displacement parameter is the distance to the foot. -/
  depth : ∀ (v s : ℝ) (u : Hairpin.Ambient d), u ∈ Direction d →
    dist (collar d r w p c L v u s) (surface d r w p c L v u) = |s|

theorem tenthCollar_of_scale {r w p c L : ℝ} (h : Scale d r w p c) (hreg : Regular d r w)
    (hL : 3*w ≤ L) : TenthCollar d r w p c L where
  boundary x hx := by
    have hw := h.wpos
    constructor
    · intro hf
      obtain ⟨v,u,hu,hxe,hfoot⟩ := frontier_subset_surface h hreg hL hf (by linarith)
      exact ⟨v,u,hu,by linarith,hxe⟩
    · rintro ⟨v,u,hu,hfoot,rfl⟩
      exact surface_mem_frontier h hL hfoot hu
  unit v u hu := normal_norm h hL v hu
  curvature _ _ _ _ _ hv hu hdir := normal_along_curve h hL hv hu hdir
  embedded _ _ _ _ _ _ hu₁ hu₂ hs₁ hs₂ he := collar_injective h hL hu₁ hu₂ hs₁ hs₂ he
  sides _ _ _ hu hs hv := collar_mem_tube_iff h hL hv hu hs
  depth v s _ hu := dist_collar_surface h hL v hu s

/-- **The manuscript's `w/10` collar holds for the actual tube.** There is a
dimensional constant `K₀` such that for every profile divisor `p ≥ 8` and
growth constant `c > 0`, every sufficiently large width `w`, every bend
radius `r ≥ K₀ w` and every real arm length `L ≥ 3w`, the lateral boundary
of `T_L` has the embedded two-sided normal collar of depth `w/10` with normal
turning rate at most `10/w`. -/
theorem exists_forward_tenth_collar (d : ℕ) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ p c : ℝ, 8 ≤ p → 0 < c →
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → ∀ r : ℝ, K₀*w ≤ r → ∀ L : ℝ, 3*w ≤ L →
      TenthCollar d r w p c L := by
  obtain ⟨K₀,hK₀,hscale⟩ := exists_scale d
  obtain ⟨K₁,hK₁,hregular⟩ := exists_regular d
  refine ⟨max K₀ K₁,lt_max_of_lt_left hK₀,?_⟩
  intro p c hp hc
  obtain ⟨w₀,hw₀⟩ := hscale p c hp hc
  refine ⟨max w₀ 1,?_⟩
  intro w hw r hr L hL
  have hw0 : 0 < w := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hw)
  have hr₀ : K₀*w ≤ r := (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le).trans hr
  have hr₁ : K₁*w ≤ r := (mul_le_mul_of_nonneg_right (le_max_right _ _) hw0.le).trans hr
  exact tenthCollar_of_scale (hw₀ w ((le_max_left _ _).trans hw) r hr₀) (hregular w r hw0 hr₁) hL

end ForwardTenth

open ForwardTenth in
/-- **Lemma 9.9 with its collar, in the manuscript's generality.** One bend
ratio `K`, one integer divisor `p` with `256 ≤ p·c ≤ 512` (`c = advance d`)
and one width threshold serve, for every larger width `w`:

* for every real arm length `L ≥ 3w`, the `w/10` collar of the actual
  lateral boundary of `T_L`;
* for every real arm length `len ≥ 3w + w/p`, the single retraction step
  `T_len → T_{len - w/p}` by standard gates supported in unit balls inside
  `{x₁ ≥ len - w/2}`. -/
theorem exists_retraction_step_with_tenth_collar (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w → 64*(p:ℝ) ≤ w ∧
        (∀ L : ℝ, 3*w ≤ L → TenthCollar d (K*w) w p (advance d) L) ∧
        ∀ micro : ℝ, 0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
          ∀ len : ℝ, 3*w+w/p ≤ len →
            ∃ C : Circuit (Hairpin.Ambient d), C.length = layerCount w p (advance d)*depth d ∧
              C.Transforms (tube d (K*w) w p (advance d) len)
                (tube d (K*w) w p (advance d) (len-w/p)) ∧
              LocalGates d micro (len-w/2) C := by
  obtain ⟨K₀,hK₀,hcollar⟩ := exists_forward_tenth_collar d
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,hstep⟩ := exists_shortening_step_every_length d K₀
  have hc := advance_bounds d
  have hp₀ : (0:ℝ) < p := lt_of_not_ge fun hn => by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hc.1.le]
  have hp8 : (8:ℝ) ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc.2)]
  obtain ⟨w₀,hw₀⟩ := hcollar p (advance d) hp8 hc.1
  refine ⟨K,p,hK,hp,hp',max W₀ w₀,?_⟩
  intro w hw
  obtain ⟨hw',hs⟩ := hstep w ((le_max_left _ _).trans hw)
  have hw0 : 0 < w := by nlinarith
  refine ⟨hw',?_,hs⟩
  intro L hL
  exact hw₀ w ((le_max_right _ _).trans hw) (K*w) (mul_le_mul_of_nonneg_right hlower hw0.le) L hL

end ExtendibilityPaper.SectionNine.Retraction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.exists_forward_tenth_collar,
      ``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.tenthCollar_of_scale,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_retraction_step_with_tenth_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
