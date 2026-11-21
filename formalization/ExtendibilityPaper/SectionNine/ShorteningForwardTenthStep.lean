import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCap
import ExtendibilityPaper.SectionNine.ShorteningRecovery

/-! # Lemma 9.9 as a single step, for every real arm length

The manuscript states the retraction step for every `λ` with
`3w + τ ≤ λ`. Here that single step is formalized for every real length,
with the manuscript step divisor `256/c ≤ p ≤ 512/c`, as an explicit circuit
of standard gates supported in `{x₁ ≥ λ - w/2}`, and as a single quantum
channel acting on the distal sites with arbitrary spectators. Nothing is
iterated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin FiniteSystem
  GeometricCircuitRecovery

/-- **Lemma 9.9, single step, all real lengths.** One choice of the bend
ratio `K`, of the integer divisor `p` in the manuscript interval and of the
width threshold serves every arm length `len ≥ 3w + w/p`: the tube `T_len`
is transformed into `T_{len - w/p}` by `layerCount · depth` layers of
standard scheduled gates, each supported in a unit ball inside
`{x₁ ≥ len - w/2}`. -/
theorem exists_shortening_step_every_length (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w → 64*(p:ℝ) ≤ w ∧ ∀ micro : ℝ,
        0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
        ∀ len : ℝ, 3*w+w/p ≤ len →
          ∃ C : Circuit (Hairpin.Ambient d), C.length = layerCount w p (advance d)*depth d ∧
            C.Transforms (tube d (K*w) w p (advance d) len)
              (tube d (K*w) w p (advance d) (len-w/p)) ∧
            LocalGates d micro (len-w/2) C := by
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,h⟩ := exists_unit_shortening_interval d lower
  refine ⟨K,p,hlower,hK,hp,hp',W₀,?_⟩
  intro w hw
  obtain ⟨hw',hstep⟩ := h w hw
  refine ⟨hw',?_⟩
  intro micro hμ hμ' len hlen
  obtain ⟨D,hDlen,hD,hDg⟩ := hstep micro hμ hμ'
  have hc := advance_bounds d
  have hp₀ : (0:ℝ) < p := lt_of_not_ge fun hn => by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hc.1.le]
  have hp256 : (256:ℝ) ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc.2)]
  have hw₀ : 0 < w := by linarith
  have hτ : 0 < w/p := div_pos hw₀ hp₀
  have hkp := (layer_separation hc.1 hc.2 hp (by linarith : 1024 ≤ w) 0).1
  have hk : 0 < layerCount w p (advance d) := by
    by_contra! hle
    have he : layerCount w p (advance d) = 0 := by omega
    rw [he] at hkp
    simp at hkp
    linarith
  have hDne : D ≠ [] := fun he =>
    (Nat.ne_of_gt (Nat.mul_pos hk (one_le_packingBound_thirtyTwo (d+2))))
      (by simpa [he] using hDlen.symm)
  obtain ⟨B,hb,hB,hBg⟩ := translate_step hw₀ (by linarith : (2:ℝ) ≤ p) hc.1.le
    (sub_nonneg.mpr hlen) (by linarith : 3*w ≤ 3*w+w/p) hDne hD hDg
  have he : 3*w+w/p+(len-(3*w+w/p)) = len := by ring
  rw [he] at hB hBg
  exact ⟨B,hb.trans hDlen,hB,hBg⟩

/-- **Lemma 9.9, single step, as a quantum channel.** For every real arm
length the step is one channel on the distal sites, sending the reference
state of `T_len` to the reference state of `T_{len - w/p}` jointly with every
finite family of spectator sites away from the distal window; in particular
jointly with the whole proximal part of the bridge. -/
theorem exists_shortening_step_channel_every_length (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w → 64*(p:ℝ) ≤ w ∧
      ∀ (H : AmbientSpinSystem (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
        (micro : ℝ), MicroExtendible H g micro 1 → 0 < micro →
        micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) → ∀ len : ℝ, 3*w+w/p ≤ len →
        let S := tube d (K*w) w p (advance d) len
        let Z := tube d (K*w) w p (advance d) (len-w/p)
        ∃ (V : Set (Hairpin.Ambient d)) (hb : Bornology.IsBounded V),
          (∀ x ∈ V, len-w < x 0) ∧ S ∩ {x | len-w < x 0} ⊆ V ∧ Z ∩ {x | len-w < x 0} ⊆ V ∧
          ∃ T : QChannel (Basis H.siteBasis (sites (H := H) hb S))
              (Basis H.siteBasis (sites (H := H) hb Z)),
            ∀ D : Finset H.Site, ∀ hD : Disjoint D (H.regionSites V hb),
              (T.ancilla (Basis H.siteBasis D)).mapState
                  (jointState g (hD.mono_right (sites_subset hb S))) =
                jointState g (hD.mono_right (sites_subset hb Z)) := by
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,h⟩ := exists_shortening_step_every_length d lower
  refine ⟨K,p,hlower,hK,hp,hp',W₀,?_⟩
  intro w hw
  obtain ⟨hw',hstep⟩ := h w hw
  refine ⟨hw',?_⟩
  intro H g micro hg hμ hμ' len hlen
  obtain ⟨C,_,hC,hCg⟩ := hstep micro hμ hμ' len hlen
  have hc := advance_bounds d
  have hp₀ : (0:ℝ) < p := lt_of_not_ge fun hn => by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hc.1.le]
  have hw₀ : 0 < w := by nlinarith
  exact distal_recovery g hg (tube_bounded hc.1.le) (tube_bounded hc.1.le) (subset_refl _)
    hC hCg (by linarith : len-w < len-w/2)

end ExtendibilityPaper.SectionNine.Retraction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.exists_shortening_step_every_length,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_shortening_step_channel_every_length] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
