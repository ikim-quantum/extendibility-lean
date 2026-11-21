import ExtendibilityPaper.SectionTen.ManuscriptCompletionRadial
import ExtendibilityPaper.SectionTen.AbstractCompletionPreparation
import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowPreparation

/-! Quantitative form of the preparation statements after Lemma 10.17.

* **Size of the windows.** For a scheduled gate `λ(r₀, f)` and the stronger
  `λ(a, f)` with `a + ℓ ≤ r₀`, the windows `B̃ = B^{+ℓ}` and `B̂ = B̃ ∪ C` of
  Eq. `eq:supps_assumption_v2` lie in one ball of the reference radius
  `r = r₁`, which is fixed before the target radius.
* **Depth.** The step of the round schedule is `r/(12288 m)`, so the number
  of parallel layers is at most `12288 m² · target/r`.
* **Prepared state.** A zero-energy state on the host restricts to a ground
  state on the seed ball, so the circuit outputs a ground state on the target
  ball with no further input. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open Geometry.MicroRecipe (HalfLipschitzPair standardScheduledConfigurations)

variable {n : ℕ}

/-- The comparison windows of a scheduled gate lie in a ball of the
reference radius. -/
theorem weak_windows_in_reference_ball {r r₀ a ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hsize : a + ℓ ≤ r₀)
    (f : HalfLipschitzPair n r)
    (hf : f.configuration r₀ ∈ standardScheduledConfigurations (n+1) r₀ r) :
    ∃ c : Ambient (n+1),
      thickening ℓ (f.configuration a).B ∪ ((f.configuration a).B ∪ (f.configuration a).C) ⊆
        ball c r := by
  obtain ⟨c, _, hsub⟩ := MicroRecipe.standardScheduledConfigurations_support_bounded hf
  have hstr := f.configuration_stronger (show a ≤ r₀ by linarith)
  refine ⟨c, fun x hx => hsub ?_⟩
  rcases hx with h | h | h
  · exact (f.configuration r₀).input_subset_support
      (f.thickening_thin_input_subset hsize
        (thickening_subset_of_subset ℓ (fun _ hy => Or.inl hy) h))
  · exact hstr.support_subset ((f.configuration a).B_subset_support h)
  · exact hstr.support_subset ((f.configuration a).C_subset_support h)

/-- The number of parallel layers of the round schedule is linear in the
target radius, with slope fixed by the dimension and the reference radius. -/
theorem preparation_depth_le {r target : ℝ} (hr : 0 < r) (hT : r ≤ target) :
    (((⌈(target-r)/scheduleGrowth (packingBound (n+1) 32) (macroNetScale r)⌉₊+1)*
      packingBound (n+1) 32 : ℕ) : ℝ) ≤ 12288*(packingBound (n+1) 32 : ℝ)^2*(target/r) := by
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  have hs : scheduleGrowth (packingBound (n+1) 32) (macroNetScale r) =
      r/(12288*(packingBound (n+1) 32 : ℝ)) := by
    unfold scheduleGrowth macroNetScale
    field_simp
    ring
  have hspos : 0 < r/(12288*(packingBound (n+1) 32 : ℝ)) := by positivity
  have hx : (target-r)/(r/(12288*(packingBound (n+1) 32 : ℝ))) =
      12288*(packingBound (n+1) 32 : ℝ)*(target/r) - 12288*(packingBound (n+1) 32 : ℝ) := by
    field_simp
  have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hT) hspos.le)
  rw [hs]
  push_cast
  rw [hx] at hceil
  have h1 : (⌈(target-r)/(r/(12288*(packingBound (n+1) 32 : ℝ)))⌉₊ : ℝ) + 1 ≤
      12288*(packingBound (n+1) 32 : ℝ)*(target/r) := by
    rw [hx]
    linarith
  calc ((⌈(target-r)/(r/(12288*(packingBound (n+1) 32 : ℝ)))⌉₊ : ℝ) + 1) *
        (packingBound (n+1) 32 : ℝ)
      ≤ 12288*(packingBound (n+1) 32 : ℝ)*(target/r)*(packingBound (n+1) 32 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 12288*(packingBound (n+1) 32 : ℝ)^2*(target/r) := by ring

variable {ι : Type*}

/-- **Quantitative preparation.** Any of the preparation theorems, together
with one zero-energy state on the host, gives a circuit of at most
`12288 m² · target/r` parallel layers, touching each site in at most `9m`
of them, whose output on the target ball is a ground state. -/
theorem sequential_preparation_quantitative (center : Ambient (n+1))
    (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian S.siteBasis ι)
    {r target : ℝ} (hr : 0 < r) (hT : r ≤ target)
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    (w : QState (Basis S.siteBasis (S.regionSites (ball center (target+2*r)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (h : SequentialGroundPreparation center S K (r:=r) (target:=target)) :
    ∃ plan : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).GrowthSequence
        (S.regionSites (ball center (target+2*r)) isBounded_ball)
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r))
          (closedBall center
            (r - scheduleGrowth (packingBound (n+1) 32) (macroNetScale r))))
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center target)),
      (plan.geometric.length : ℝ) ≤ 12288*(packingBound (n+1) 32 : ℝ)^2*(target/r) ∧
      (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*packingBound (n+1) 32) ∧
      K.ZeroEnergy (plan.channel.mapState (restrictState (H:=S.siteBasis)
        (GeometricCircuitRecovery.sites_subset _ _) w)) := by
  unfold SequentialGroundPreparation at h
  obtain ⟨_, _, plan, hlen, hact, _, _, hzero⟩ := h
  refine ⟨plan, ?_, hact, hzero _ (LocalHamiltonian.ZeroEnergy.restrict K hw _)⟩
  rw [hlen]
  exact preparation_depth_le hr hT

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.weak_windows_in_reference_ball,
      ``ExtendibilityPaper.SectionTen.preparation_depth_le,
      ``ExtendibilityPaper.SectionTen.sequential_preparation_quantitative,
      -- consolidated evidence for Theorem 10.16 and the statements after 10.17
      ``ExtendibilityPaper.SectionTen.manuscript_theorem_10_16,
      ``ExtendibilityPaper.SectionTen.manuscript_theorem_10_16_replacement,
      ``ExtendibilityPaper.SectionTen.radial_upgrade_completion,
      ``ExtendibilityPaper.SectionTen.radial_corollary_commuting_case,
      ``ExtendibilityPaper.SectionTen.radial_corollary_consolidated,
      ``ExtendibilityPaper.SectionTen.radial_windows_extendible,
      ``ExtendibilityPaper.SectionTen.standard_pair_extendible,
      ``ExtendibilityPaper.SectionTen.replacement_pair_extendible_abstract,
      ``ExtendibilityPaper.SectionTen.ground_window_preparation,
      ``ExtendibilityPaper.SectionTen.ground_weak_support_preparation,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_upper,
      ``ExtendibilityPaper.SectionTen.density_preparation_of_replacement_ltqo] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
