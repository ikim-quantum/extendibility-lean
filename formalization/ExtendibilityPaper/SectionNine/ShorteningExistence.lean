import ExtendibilityPaper.SectionNine.ShorteningTameCap
import ExtendibilityPaper.SectionNine.ShorteningDistal

/-! One choice of physical dimensions gives shortening channels at every arm
length. The cap, its reach, and the entire elementary circuit are constructed. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.MicroRecipe Geometry.TameGrowth Hairpin Set FiniteSystem GeometricCircuitRecovery

/-- Choose the width before the microscopic length and the number of links. -/
theorem exists_unit_shortening_above (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
      ∀ W : ℝ, ∃ w : ℝ, W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ ∀ micro : ℝ,
        0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
        UnitShortening d (K*w) w p micro := by
  obtain ⟨K,p,hlower,hK,hp,hcap⟩ := exists_tame_forward_cap_above d lower
  refine ⟨K,p,hlower,hK,hp,?_⟩
  intro W
  obtain ⟨w,R,F,ν,hw,hw',hR,hreach,hcurv,hinj,complete⟩ := hcap W
  refine ⟨w,hw,hw',?_⟩
  intro micro hμ hμ'
  exact shortening_step_at_scale F ν (by linarith) hinj hcurv hR hreach hp hw'
    (by linarith : 3*w ≤ 3*w+w/p-w/p) hμ hμ' complete

theorem exists_unit_shortening (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
      ∀ W : ℝ, ∃ w : ℝ, W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ ∀ micro : ℝ,
        0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
        UnitShortening d (K*w) w p micro := by
  obtain ⟨K,p,_,hK,h⟩ := exists_unit_shortening_above d 2
  exact ⟨K,p,hK,h⟩

/-- A common target for all lengths, with the identity on all proximal inputs. -/
theorem exists_shortening_channels (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
      ∀ W : ℝ, ∃ w : ℝ, W ≤ w ∧ 64*(p:ℝ) ≤ w ∧
      ∀ (H : AmbientSpinSystem (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
        (micro : ℝ), MicroExtendible H g micro 1 → 0 < micro →
        micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) → ∀ n : ℕ, 2 ≤ n →
        let S := tube d (K*w) w p (advance d) (((n:ℝ)+1)*w)
        let Z := finalTube d (K*w) w (advance d)
        let D := Z ∩ {x | x 0 ≤ 5*w/4}
        ∃ (hS : Bornology.IsBounded S) (hZ : Bornology.IsBounded Z) (hD : Bornology.IsBounded D)
          (hi : D ⊆ S) (ho : D ⊆ Z) (Φ : QChannel (H.RegionBasis S hS) (H.RegionBasis Z hZ)),
          Φ.mapState (g.state (H.regionSites S hS)) = g.state (H.regionSites Z hZ) ∧
          ∀ ρ, (H.restriction hD hZ ho).mapState (Φ.mapState ρ) =
            (H.restriction hD hS hi).mapState ρ := by
  obtain ⟨K,p,hK,hp,h⟩ := exists_unit_shortening d
  refine ⟨K,p,hK,hp,?_⟩
  intro W
  obtain ⟨w,hw,hw',hstep⟩ := h W
  refine ⟨w,hw,hw',?_⟩
  intro H g micro hg hμ hμ' n hn
  exact shortening_channel_of_step g hn hg hp hw' (hstep micro hμ hμ')

end ExtendibilityPaper.SectionNine.Retraction

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.Retraction.exists_shortening_channels do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
