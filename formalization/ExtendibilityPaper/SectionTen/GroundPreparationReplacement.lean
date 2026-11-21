import ExtendibilityPaper.SectionTen.GroundPreparationReplacementGate
import ExtendibilityPaper.SectionTen.GroundPreparationReplacementDisk
import ExtendibilityPaper.SectionTen.GroundPreparationWindow

/-! Ground-state preparation with the smooth replacement and with the exact
weak-support witness.

Every gate `λ(r₀, f)` of the round schedule is realized by Lemma 10.17 for
a stronger configuration `p` and a comparison window `B̃`:

* **Smooth replacement, LTQO.** `p = (B̃, C̃, D̃, Ẽ) = λ(a, f̃)` for a smooth
  replacement `f̃` of `f`, the configuration of Theorem 10.16. The channel
  acts on `B̃ → B̃C̃`. The hypothesis is `(B̃Ẽ, ℓ)`-LTQO for the topological
  ball `B̃Ẽ = Ba_a(f̃(S_-))`, with `a + ℓ ≤ c_sm r₀`; the window is its collar.
* **Exact weak support.** `p = λ(a, f)` or `λ(a, f̃)`, with the window
  `B̃ = B^{+ℓ}` of Lemma 10.17 and `B̂ = B̃ ∪ C`. Eq. `eq:supps_assumption_v2`
  is assumed for these two windows themselves.

The Hamiltonian may have any index type with finitely many terms in the
host, and only nonidentity terms are restricted by the interaction range. -/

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

/-- The conclusion of all preparation theorems of this file: the compiled
circuit of Lemma 10.17 gates has `(1+⌈(target-r)/step⌉)·m` parallel layers,
touches each site in at most `9m` of them, and maps every ground state on
the seed ball to a ground state on the target ball. -/
def SequentialGroundPreparation
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}] :
    Prop :=
  let m := packingBound (n+1) 32
  let step := scheduleGrowth m (macroNetScale r)
  0 < step ∧ step < r ∧
  ∃ plan : (hostK).GrowthSequence hostW
      (sites (H:=S) hostV (closedBall center (r-step)))
      (sites (H:=S) hostV (closedBall center target)),
    plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
    (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*m) ∧
    sites (H:=S) hostV (closedBall center (r-step)) =
      S.regionSites (closedBall center (r-step)) isBounded_closedBall ∧
    sites (H:=S) hostV (closedBall center target) =
      S.regionSites (closedBall center target) isBounded_closedBall ∧
    ∀ ρ : QState (Basis S.siteBasis (sites (H:=S) hostV (closedBall center (r-step)))),
      K.ZeroEnergy ρ → K.ZeroEnergy (plan.channel.mapState ρ)

variable [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]

/-- **Compilation for arbitrary windows.** If every standard gate hosted in
the witness ball carries the data of Lemma 10.17 for some stronger
configuration and some comparison window, the round schedule prepares
ground states in linear depth. -/
theorem ground_preparation_of_window_thinnings {r₀ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hthin : ∀ gate : Gate (Ambient (n+1)), StandardGateInCenteredBall center r₀ r target gate →
      Nonempty (WindowThinning (H:=S) hostV (hostK) rH gate)) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  unfold SequentialGroundPreparation
  intro m step
  obtain ⟨hs, hs', C, hlen, hC, hgates, hact⟩ :=
    round_preparation_sequential_circuit center hr hT hr₀pos hr₀
  have hw' : (hostK).ZeroEnergy w := fun i hi => hw i.val hi
  have hdiam' : ∀ i : K.NontrivialTerm hostW, (hostK).support i ⊆ hostW →
      ∀ x ∈ (hostK).support i, ∀ y ∈ (hostK).support i,
        dist (S.position x) (S.position y) ≤ rH :=
    fun i hi => hdiam i.val i.property.2 hi
  obtain ⟨plan, hp⟩ := exists_windowSequence (H:=S) hostV hdiam' w hw' hC
    (fun L hL i => hthin _ (hgates L hL i))
  have hsubZ : closedBall center target ⊆ ball center (target+2*r) :=
    closedBall_subset_ball (by linarith)
  have eqsites (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
      (h : U ⊆ ball center (target+2*r)) : sites (H:=S) hostV U = S.regionSites U hU := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites, S.mem_regionSites]
    exact ⟨And.right, fun hi => ⟨h hi, hi⟩⟩
  refine ⟨hs, hs', plan, by simpa [hp, Circuit.pullback] using hlen, fun i => ?_,
    eqsites _ _ ((closedBall_subset_closedBall (by linarith)).trans hsubZ), eqsites _ _ hsubZ, ?_⟩
  · rw [hp, siteActivity_pullback]
    exact hact _
  · intro ρ hρ
    have h := plan.channel_zeroEnergy
      (fun U hU => LocalHamiltonian.CommutingOn.restrict _ (K.commuting_nontrivialOn hc) hU w)
      ρ (fun i hi => hρ i.val hi)
    intro i hi
    by_cases hq : K.Q i = 1
    · rw [hq, one_mul]
    · exact h ⟨i, hi.trans (GeometricCircuitRecovery.sites_subset _ _), hq⟩ hi

/-- **Exact weak-support form on the standard pairs.** For every hosted
standard pair `f` and `B` the retained part of `λ(a, f)`, assume Eq.
`eq:supps_assumption_v2` with `B̃ = B^{+ℓ}` and `B̂ = B̃ ∪ C`, where `C` is the
recreated part of `λ(a, f)`. With `rH < a` and `a + ℓ ≤ r₀` the window `B̃`
lies in the current region of every scheduled gate, and the schedule
prepares ground states. -/
theorem ground_weak_support_preparation {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ) (hsize : a + ℓ ≤ r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hweak : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      WindowSupportCondition (H:=S) hostV (hostK) (f.configuration a)
        (thickening ℓ (f.configuration a).B) (self_subset_thickening hℓ _)) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  refine ground_preparation_of_window_thinnings center S K hr hT (by linarith) hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  exact ⟨{
    p := f.configuration a
    q := f.configuration r₀
    stronger := f.configuration_stronger (by linarith)
    gate_eq := he
    window := thickening ℓ (f.configuration a).B
    kept_window := self_subset_thickening hℓ _
    window_input := (thickening_subset_of_subset ℓ fun _ hx => Or.inl hx).trans
      (f.thickening_thin_input_subset hsize)
    gap := fun x hx y hxy => f.configuration_gap ha0 hx (hxy.trans_lt ha)
    support := hweak f (hball.trans hhost) }⟩

variable {S} in
/-- `(B̃Ẽ, ℓ)`-LTQO of Definition `definition:ltqo` for the thickened lower
hemisphere `B̃Ẽ = Ba_a(f̃(S_-))` of a smooth disk. -/
def ReplacementLTQO (F : SmoothDiskEmbedding (n+1)) (a ℓ : ℝ) (hℓ : 0 < ℓ) : Prop :=
  K.LTQO (base_subset_radial S (F.input_isBounded (Fin.last n) a) hℓ)

/-- The data of Lemma 10.17 for the gate `λ(r₀, f)` from its smooth
replacement: `p = λ(a, f̃)` and the collar of `B̃Ẽ` as comparison window. -/
def replacementThinning {r₀ a ℓ rH : ℝ} (ha0 : 0 < a) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (f : HalfLipschitzPair n r) (hf : (f.configuration r₀).support ⊆ ball center (target+2*r))
    (F : SmoothDiskEmbedding (n+1)) (hF : IsSmoothReplacement F f r₀)
    (hLT : ReplacementLTQO K F a ℓ hℓ) :
    WindowThinning (H:=S) hostV (hostK) rH (f.configuration r₀).toGate where
  p := F.configuration (Fin.last n) a
  q := f.configuration r₀
  stronger := hF.stronger a ha0 (by linarith)
  gate_eq := rfl
  window := thickening ℓ (F.configuration (Fin.last n) a).input
  kept_window := fun _ hx => self_subset_thickening hℓ _ (Or.inl hx)
  window_input := hF.collar_subset_input ha0 hℓ hsize
  gap := fun x hx y hxy => F.configuration_gap _ ha0 hx (hxy.trans_lt ha)
  support := by
    have hB : sites (H:=S) hostV (F.configuration (Fin.last n) a).B ⊆
        S.regionSites (F.configuration (Fin.last n) a).input (F.input_isBounded _ a) :=
      fun x hx => (S.mem_regionSites _ _ x).mpr
        (Or.inl ((GeometricCircuitRecovery.mem_sites hostV _ x).mp hx).2)
    have hW : radialSites S (F.configuration (Fin.last n) a).input (F.input_isBounded _ a) ℓ ⊆
        sites (H:=S) hostV (thickening ℓ (F.configuration (Fin.last n) a).input) := by
      intro x hx
      have hx' := (S.mem_regionSites _ _ x).mp hx
      exact (GeometricCircuitRecovery.mem_sites hostV _ x).mpr
        ⟨hf ((f.configuration r₀).input_subset_support
          (hF.collar_subset_input ha0 hℓ hsize hx')), hx'⟩
    exact supportCondition_of_ltqo _ (LTQO.mono _
      (K.ltqo_nontrivialOn (hW.trans (GeometricCircuitRecovery.sites_subset hostV _)) hLT)
      hB hW) Finset.subset_union_left

/-- **The channel of one replacement gate on its physical registers.** Under
`(B̃Ẽ, ℓ)`-LTQO for the smooth replacement, the Petz map of the normalized
ground projector of `B̃C̃` is a channel from the sites of `B̃` to the sites of
`B̃C̃`. Applied after erasing the other sites of `λ(a, f̃)`, it sends every
ground state of every region containing the collar of `B̃Ẽ` to a ground state
of the region with `B̃C̃` recreated. -/
theorem replacement_gate_channel {r₀ a ℓ rH : ℝ} (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (f : HalfLipschitzPair n r) (hf : (f.configuration r₀).support ⊆ ball center (target+2*r))
    (F : SmoothDiskEmbedding (n+1)) (hF : IsSmoothReplacement F f r₀)
    (hLT : ReplacementLTQO K F a ℓ hℓ) :
    ∃ g : (hostK).GrowthGate hostW,
      g.support = sites (H:=S) hostV (F.configuration (Fin.last n) a).support ∧
      g.kept = sites (H:=S) hostV (F.configuration (Fin.last n) a).B ∧
      g.fresh = sites (H:=S) hostV (F.configuration (Fin.last n) a).C ∧
      g.small = sites (H:=S) hostV (thickening ℓ (F.configuration (Fin.last n) a).input) ∧
      ∀ (Y : Finset S.Site) (hY : g.small ⊆ Y), Y ⊆ hostW →
        ∀ ρ : QState (Basis S.siteBasis Y), K.ZeroEnergy ρ →
          K.ZeroEnergy ((g.channel hY).mapState ρ) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  have hw' : (hostK).ZeroEnergy w := fun i hi => hw i.val hi
  have hdiam' : ∀ i : K.NontrivialTerm hostW, (hostK).support i ⊆ hostW →
      ∀ x ∈ (hostK).support i, ∀ y ∈ (hostK).support i,
        dist (S.position x) (S.position y) ≤ rH :=
    fun i hi => hdiam i.val i.property.2 hi
  let g := windowGate (H:=S) hostV
    (replacementThinning center S K ha0 ha hℓ hsize f hf F hF hLT) hdiam' w hw'
  refine ⟨g, rfl, rfl, rfl, rfl, ?_⟩
  intro Y hY hYW ρ hρ
  have h := g.channel_zeroEnergy hY hYW
    (LocalHamiltonian.CommutingOn.restrict _ (K.commuting_nontrivialOn hc)
      (g.maxOutput_subset hYW) w) ρ (fun i hi => hρ i.val hi)
  intro i hi
  by_cases hq : K.Q i = 1
  · rw [hq, one_mul]
  · exact h ⟨i, hi.trans (g.maxOutput_subset hYW), hq⟩ hi

/-- **Ground-state preparation from LTQO on the smooth replacement.** Assume
that every hosted standard pair `f` has a smooth replacement `f̃` (in the
sense of Proposition `prop:smooth-replacement` at thickness `r₀`) with
`(B̃Ẽ, ℓ)`-LTQO for `B̃Ẽ = Ba_a(f̃(S_-))`. If `rH < a` and
`a + ℓ ≤ c_sm r₀`, the round schedule with the gates `λ(a, f̃)` prepares
ground states in linear depth. -/
theorem ground_replacement_preparation {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ ∧
        ReplacementLTQO K F a ℓ hℓ) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  obtain ⟨F, hF, hLTF⟩ := hLT f (hball.trans hhost)
  rw [he]
  exact ⟨replacementThinning center S K ha0 ha hℓ hsize f (hball.trans hhost) F hF hLTF⟩

/-- **The fixed buffers in causal order.** The dimension fixes `c_sm` and
`m`. Then come the interaction range `rH`, the thickness `a > rH` of
`λ(a, f̃)`, the LTQO collar `ℓ`, the gate thickness `r₀ = (a + ℓ)/c_sm`, the
reference radius `r = 294912 m² r₀`, and last the target radius. With
`ℓ = a` this is the choice `2a ≤ c_sm r₀` made after Theorem 10.16. -/
theorem ground_replacement_preparation_fixed_buffers {r₀ a ℓ rH : ℝ}
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hr₀ : r₀ = (a+ℓ)/rawRecipeReplacementConstant n)
    (hr : r = 294912*(packingBound (n+1) 32 : ℝ)^2*r₀) (hT : r ≤ target)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ ∧
        ReplacementLTQO K F a ℓ hℓ) :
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
  exact ground_replacement_preparation center S K hrpos hT hr₀pos hr₀' hrH ha hℓ hsize hc w hw
    hdiam hLT

/-- **Exact weak-support form on the smooth replacement.** The same with
Eq. `eq:supps_assumption_v2` for `B = B̃`, the window `B̃^{+ℓ}` and
`B̃^{+ℓ} ∪ C̃`, in place of LTQO. -/
theorem ground_replacement_weak_support_preparation {r₀ a ℓ rH : ℝ} (hr : 0 < r)
    (hT : r ≤ target) (hr₀pos : 0 < r₀)
    (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hweak : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ ∧
        WindowSupportCondition (H:=S) hostV (hostK) (F.configuration (Fin.last n) a)
          (thickening ℓ (F.configuration (Fin.last n) a).B) (self_subset_thickening hℓ _)) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  obtain ⟨F, hF, hsupp⟩ := hweak f (hball.trans hhost)
  exact ⟨{
    p := F.configuration (Fin.last n) a
    q := f.configuration r₀
    stronger := hF.stronger a ha0 (by linarith)
    gate_eq := he
    window := thickening ℓ (F.configuration (Fin.last n) a).B
    kept_window := self_subset_thickening hℓ _
    window_input := (thickening_subset_of_subset ℓ fun _ hx => Or.inl hx).trans
      (hF.collar_subset_input ha0 hℓ hsize)
    gap := fun x hx y hxy => F.configuration_gap _ ha0 hx (hxy.trans_lt ha)
    support := hsupp }⟩

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.ground_preparation_of_window_thinnings,
      ``ExtendibilityPaper.SectionTen.ground_weak_support_preparation,
      ``ExtendibilityPaper.SectionTen.replacementThinning,
      ``ExtendibilityPaper.SectionTen.replacement_gate_channel,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_fixed_buffers,
      ``ExtendibilityPaper.SectionTen.ground_replacement_weak_support_preparation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
