import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowSwap
import ExtendibilityPaper.SectionTen.GroundPreparationReplacement

/-! Sequential ground-state preparation from LTQO on the windows of
Theorem 10.16.

The hypothesis is `(D̃Ẽ, ℓ)`-LTQO for `D̃Ẽ = Ba_a(f̃(S_+))`, the region of
Eq. `eq:translation_btwn_lengths` taken on a smooth replacement, for every
standard pair hosted in the witness ball. The gate `λ(r₀, f)` of the round
schedule uses a replacement `g̃` of the exchanged pair: Lemma 10.17 acts with
`B = D̃` of `λ(a, g̃)`, recreates `C̃`, and compares the windows
`B̃ = (D̃Ẽ)^{+ℓ}` and `B̂ = B̃ ∪ C̃`.

Prerequisites, all stated as hypotheses and nothing else:
commutation on the host, one zero-energy state on the host, nonidentity
terms of diameter `≤ rH < a`, finitely many terms in the host,
`a + ℓ ≤ c_sm r₀`, `r₀ ≤ r/(294912 m²)`, `r ≤ target`. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open LocalHamiltonian Set Metric
open Geometry.MicroRecipe (Configuration HalfLipschitzPair)

variable {n : ℕ} {ι : Type*} (center : Ambient (n+1))
variable (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian S.siteBasis ι)
variable {r target : ℝ}

local notation "hostV" => (isBounded_ball (x:=center) (r:=target+2*r))
local notation "hostW" => S.regionSites (ball center (target+2*r)) isBounded_ball
local notation "hostK" => LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
  (S.regionSites (ball center (target+2*r)) isBounded_ball)

variable {S} in
/-- `(D̃Ẽ, ℓ)`-LTQO of Definition `definition:ltqo` for the thickened upper
hemisphere `D̃Ẽ = Ba_a(f̃(S_+))` of a smooth disk. -/
def UpperReplacementLTQO (F : SmoothDiskEmbedding (n+1)) (a ℓ : ℝ) (hℓ : 0 < ℓ) : Prop :=
  K.LTQO (base_subset_radial S (F.discardedSide_isBounded (Fin.last n) a) hℓ)

variable [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]

/-- The data of Lemma 10.17 for the gate `λ(r₀, f)` from a replacement `g̃` of
the exchanged pair with LTQO on its upper collar. -/
def exchangedReplacementThinning {r₀ a ℓ rH : ℝ} (ha0 : 0 < a) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (f : HalfLipschitzPair n r) (hf : (f.configuration r₀).support ⊆ ball center (target+2*r))
    (G : SmoothDiskEmbedding (n+1)) (hG : IsSmoothReplacement G f.swap r₀)
    (hLT : UpperReplacementLTQO K G a ℓ hℓ) :
    WindowThinning (H:=S) hostV (hostK) rH (f.configuration r₀).toGate where
  p := (G.configuration (Fin.last n) a).exchange
  q := f.configuration r₀
  stronger := hG.exchange_stronger ha0 (by linarith)
  gate_eq := rfl
  window := thickening ℓ (G.configuration (Fin.last n) a).discardedSide
  kept_window := fun _ hx => self_subset_thickening hℓ _ (Or.inl hx)
  window_input := hG.upper_collar_subset_input ha0 hℓ hsize
  gap := fun x hx y hxy => exchange_configuration_gap G ha0 hx (hxy.trans_lt ha)
  support := by
    have hB : sites (H:=S) hostV (G.configuration (Fin.last n) a).exchange.B ⊆
        S.regionSites (G.configuration (Fin.last n) a).discardedSide
          (G.discardedSide_isBounded _ a) :=
      fun x hx => (S.mem_regionSites _ _ x).mpr
        (Or.inl ((GeometricCircuitRecovery.mem_sites hostV _ x).mp hx).2)
    have hW : radialSites S (G.configuration (Fin.last n) a).discardedSide
        (G.discardedSide_isBounded _ a) ℓ ⊆
        sites (H:=S) hostV (thickening ℓ (G.configuration (Fin.last n) a).discardedSide) := by
      intro x hx
      have hx' := (S.mem_regionSites _ _ x).mp hx
      exact (GeometricCircuitRecovery.mem_sites hostV _ x).mpr
        ⟨hf ((f.configuration r₀).input_subset_support
          (hG.upper_collar_subset_input ha0 hℓ hsize hx')), hx'⟩
    exact supportCondition_of_ltqo _ (LTQO.mono _
      (K.ltqo_nontrivialOn (hW.trans (GeometricCircuitRecovery.sites_subset hostV _)) hLT)
      hB hW) Finset.subset_union_left

/-- **Ground-state preparation from the LTQO windows of Theorem 10.16.**
Assume that every hosted standard pair has a smooth replacement `f̃` with
`(D̃Ẽ, ℓ)`-LTQO for `D̃Ẽ = Ba_a(f̃(S_+))`. If `rH < a` and `a + ℓ ≤ c_sm r₀`, the
round schedule prepares ground states in linear depth. Each gate uses the
replacement of the exchanged pair, so only upper collars are tested. -/
theorem ground_replacement_preparation_upper {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ ∧
        UpperReplacementLTQO K F a ℓ hℓ) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  have hf : (f.configuration r₀).support ⊆ ball center (target+2*r) := hball.trans hhost
  obtain ⟨G, hG, hLTG⟩ := hLT f.swap (by rw [f.swap_support r₀]; exact hf)
  rw [he]
  exact ⟨exchangedReplacementThinning center S K ha0 ha hℓ hsize f hf G hG hLTG⟩

/-- The same with the buffers fixed in causal order: dimension, `rH`,
`a > rH`, `ℓ > 0`, `r₀ = (a+ℓ)/c_sm`, `r = 294912 m² r₀`, target last. -/
theorem ground_replacement_preparation_upper_fixed_buffers {r₀ a ℓ rH : ℝ}
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hr₀ : r₀ = (a+ℓ)/rawRecipeReplacementConstant n)
    (hr : r = 294912*(packingBound (n+1) 32 : ℝ)^2*r₀) (hT : r ≤ target)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ ∧
        UpperReplacementLTQO K F a ℓ hℓ) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have hcpos := rawRecipeReplacementConstant_pos n
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  have hr₀pos : 0 < r₀ := by
    rw [hr₀]
    exact div_pos (by linarith) hcpos
  have hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀ := by
    rw [hr₀, mul_div_cancel₀ _ hcpos.ne']
  have hrpos : 0 < r := by
    rw [hr]
    positivity
  have hr₀' : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2) := by
    rw [hr, mul_div_cancel_left₀ _ (by positivity)]
  exact ground_replacement_preparation_upper center S K hrpos hT hr₀pos hr₀' hrH ha hℓ hsize
    hc w hw hdiam hLT

/-- The hypothesis is never empty for lack of a replacement: every standard
pair has one at every thickness admitted by the schedule. -/
theorem scheduled_replacement_exists {r₀ : ℝ} (hr : 0 < r) (hr₀pos : 0 < r₀)
    (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2)) (f : HalfLipschitzPair n r) :
    ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ := by
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  refine exists_isSmoothReplacement f hr₀pos (hr₀.trans ?_)
  rw [div_le_div_iff_of_pos_left hr (by positivity) (by norm_num)]
  nlinarith

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.exchangedReplacementThinning,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_upper,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_upper_fixed_buffers,
      ``ExtendibilityPaper.SectionTen.scheduled_replacement_exists] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
