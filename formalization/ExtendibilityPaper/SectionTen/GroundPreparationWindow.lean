import ExtendibilityPaper.SectionTen.GroundPreparationScheduleSequential
import ExtendibilityPaper.SectionTen.GroundPreparationWindowSwap
import ExtendibilityPaper.SectionTen.WindowCorollary

/-! Ground-state preparation from the manuscript's LTQO windows.

Equation `eq:translation_btwn_lengths` prescribes LTQO on the thickened
hemispheres `A = Ba_a(f_+(D^{d-1}))` of the standard pairs, with a collar
`ℓ`. In the notation of Theorem 10.16 this is the region `D̃Ẽ`, encoded as
`radialSites S (f.configuration a).discardedSide` in `WindowCorollary`.

The round schedule needs, for each gate `λ(r₀, f)`, the windows
`B = B̃ ∖ Ẽ ⊆ Ba_a(f_-(D^{d-1}))` and `B̃ = Ba_{r₀}(f_-(D^{d-1}))`. The lower
hemisphere of `f` is the upper hemisphere of the exchanged pair, which is in
the same family. With `a + ℓ ≤ r₀`,

  `B ⊆ A ⊆ A^{+ℓ} ⊆ B̃`  for  `A = Ba_a((f.swap)_+(D^{d-1}))`,

so `(A, ℓ)`-LTQO implies Eq. `eq:supps_assumption_v2` of every scheduled
gate by monotonicity. No hypothesis refers to the schedule.

The order of the constants is: dimension, then the interaction range `rH`,
then the thickness `a > rH`, the collar `ℓ > 0`, the gate thickness
`r₀ ≥ a + ℓ`, the reference radius `r ≥ 294912 m² r₀`, and last the target
radius. With `ℓ = a` these are the buffers `a > rH`, `2a ≤ r₀` of Theorem
10.16. Identity terms are exempt from the range bound, as in the definition
of `r_H`. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry Geometry.TameGrowth Geometry.RoundBall GeometricCircuitRecovery
open LocalHamiltonian Set Metric
open Geometry.MicroRecipe (HalfLipschitzPair)

namespace LocalHamiltonian
universe u
variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι) {A V W : Finset Ω}

/-- Indices of the nonidentity terms inside one physical window. -/
def NontrivialTerm (A : Finset Ω) : Type _ := {i // K.support i ⊆ A ∧ K.Q i ≠ 1}

/-- Finitely many terms on a window leave finitely many nonidentity terms. -/
instance nontrivialTerm_fintype [Finite {i // K.support i ⊆ A}] :
    Fintype (K.NontrivialTerm A) := by
  have : Finite {i // K.support i ⊆ A ∧ K.Q i ≠ 1} :=
    Finite.of_injective (fun i => (⟨i.val, i.property.1⟩ : {i // K.support i ⊆ A}))
      (fun x y he => by
        have hv := congrArg Subtype.val he
        exact Subtype.ext hv)
  exact Fintype.ofFinite {i // K.support i ⊆ A ∧ K.Q i ≠ 1}

/-- The nonidentity terms of one physical window. -/
def nontrivialOn (A : Finset Ω) : LocalHamiltonian H (K.NontrivialTerm A) where
  support i := K.support i.val
  Q i := K.Q i.val
  projection i := K.projection i.val

/-- Identity terms do not constrain a state, so the two families have the
same zero-energy states on every region of the window. -/
theorem zeroEnergy_nontrivialOn (h : V ⊆ A) (ρ : QState (Basis H V)) :
    (K.nontrivialOn A).ZeroEnergy ρ ↔ K.ZeroEnergy ρ := by
  constructor
  · intro hρ i hi
    by_cases hq : K.Q i = 1
    · rw [hq, one_mul]
    · exact hρ ⟨i, hi.trans h, hq⟩ hi
  · exact fun hρ i hi => hρ i.val hi

theorem ltqo_nontrivialOn (hVA : V ⊆ A) {hWV : W ⊆ V} (h : K.LTQO hWV) :
    (K.nontrivialOn A).LTQO hWV := fun ρ τ hρ hτ =>
  h ρ τ ((K.zeroEnergy_nontrivialOn hVA ρ).mp hρ) ((K.zeroEnergy_nontrivialOn hVA τ).mp hτ)

theorem commuting_nontrivialOn (hc : K.CommutingOn A) : (K.nontrivialOn A).CommutingOn A :=
  fun i hi j hj => hc i.val hi j.val hj

end LocalHamiltonian

variable {n : ℕ} (S : AmbientSpinSystem.{0,0} (Ambient (n+1)))
variable {ι : Type*} (K : LocalHamiltonian S.siteBasis ι)

/-- `(A, ℓ)`-LTQO of Definition `definition:ltqo` for the thickened upper
hemisphere `A = Ba_a(f_+(D^{d-1}))`: zero-energy states on `A^{+ℓ}` agree on `A`. -/
def HemisphereLTQO {R : ℝ} (f : HalfLipschitzPair n R) (a ℓ : ℝ) (hℓ : 0 < ℓ) : Prop :=
  K.LTQO (base_subset_radial S (discarded_isBounded f a) hℓ)

variable {S}

/-- **Inclusion of the scheduled windows in the prescribed windows.** For a
scheduled gate `λ(r₀, f)` and `a + ℓ ≤ r₀`, the retained part of the thinned
gate lies in the prescribed region `A = Ba_a((f.swap)_+(D))`, and the
prescribed window `A^{+ℓ}` lies in the scheduled window `B̃ = Ba_{r₀}(f_-(D))`. -/
theorem scheduled_windows_in_prescribed {center : Ambient (n+1)} {r target r₀ a ℓ : ℝ}
    (hsize : a + ℓ ≤ r₀) (f : HalfLipschitzPair n r)
    (hf : ScheduledPair center r₀ r target f) :
    let hV : Bornology.IsBounded (ball center (target+2*r)) := isBounded_ball
    let T := (f.swap.configuration a).discardedSide
    let hT := discarded_isBounded f.swap a
    sites (H:=S) hV (f.configuration a).B ⊆ S.regionSites T hT ∧
      radialSites S T hT ℓ ⊆ sites (H:=S) hV (f.configuration r₀).input := by
  intro hV T hT
  obtain ⟨_, c, _, hball, hhost⟩ := hf
  constructor
  · intro x hx
    refine (S.mem_regionSites _ _ x).mpr ?_
    change S.position x ∈ (f.swap.configuration a).discardedSide
    rw [f.swap_discardedSide a]
    exact Or.inl ((GeometricCircuitRecovery.mem_sites hV _ x).mp hx).2
  · intro x hx
    have hx' : S.position x ∈ thickening ℓ (f.swap.configuration a).discardedSide :=
      (S.mem_regionSites _ _ x).mp hx
    rw [f.swap_discardedSide a] at hx'
    have hin := f.thickening_thin_input_subset hsize hx'
    exact (GeometricCircuitRecovery.mem_sites hV _ x).mpr
      ⟨hhost (hball ((f.configuration r₀).input_subset_support hin)), hin⟩

/-- The manuscript LTQO on the prescribed hemisphere window gives the support
condition of the scheduled gate, for the nonidentity terms of the host. -/
theorem thinSupportCondition_of_hemisphereLTQO {center : Ambient (n+1)}
    {r target r₀ a ℓ : ℝ} (hℓ : 0 < ℓ) (hsize : a + ℓ ≤ r₀)
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    (f : HalfLipschitzPair n r) (hf : ScheduledPair center r₀ r target f)
    (hLT : HemisphereLTQO S K f.swap a ℓ hℓ) :
    ThinSupportCondition (H:=S) (isBounded_ball (x:=center) (r:=target+2*r))
      (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball))
      (f.configuration a) (f.configuration r₀)
      (f.configuration_stronger (by linarith)) := by
  obtain ⟨hB, hW⟩ := scheduled_windows_in_prescribed (S:=S) hsize f hf
  have hhost : radialSites S (f.swap.configuration a).discardedSide
      (discarded_isBounded f.swap a) ℓ ⊆
      S.regionSites (ball center (target+2*r)) isBounded_ball :=
    hW.trans (sites_subset isBounded_ball _)
  exact supportCondition_of_ltqo _
    (LTQO.mono _ (K.ltqo_nontrivialOn hhost hLT) hB hW) Finset.subset_union_left

/-- **Sequential ground-state preparation from the manuscript LTQO windows.**
Let `K` be commuting and frustration-free on the host of the target ball,
with nonidentity terms of diameter at most `rH`. Assume `(A, ℓ)`-LTQO for
`A = Ba_a(f_+(D^{d-1}))` and every standard pair `f` whose configuration
`λ(r₀, f)` lies in the host. If `rH < a`, `a + ℓ ≤ r₀` and
`r₀ ≤ r/(294912 m²)`, the circuit of thinned Lemma 10.17 gates has
`(1+⌈(target-r)/step⌉)·m` layers, touches each site in at most `9m` of
them, and maps every ground state on the seed ball to a ground state on the
target ball. -/
theorem ground_window_preparation (center : Ambient (n+1))
    (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian S.siteBasis ι)
    {r target r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ) (hsize : a + ℓ ≤ r₀)
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    (hc : K.CommutingOn (S.regionSites (ball center (target+2*r)) isBounded_ball))
    (w : QState (Basis S.siteBasis (S.regionSites (ball center (target+2*r)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 →
      K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) → HemisphereLTQO S K f a ℓ hℓ) :
    let m := packingBound (n+1) 32
    let step := scheduleGrowth m (macroNetScale r)
    0 < step ∧ step < r ∧
    ∃ plan : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).GrowthSequence
        (S.regionSites (ball center (target+2*r)) isBounded_ball)
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center (r-step)))
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center target)),
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*m) ∧
      sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center (r-step)) =
        S.regionSites (closedBall center (r-step)) isBounded_closedBall ∧
      sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center target) =
        S.regionSites (closedBall center target) isBounded_closedBall ∧
      ∀ ρ : QState (Basis S.siteBasis (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r))
          (closedBall center (r-step)))), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) := by
  intro m step
  have ha0 : 0 < a := hrH.trans_lt ha
  have hsupp : ∀ f : HalfLipschitzPair n r, ScheduledPair center r₀ r target f →
      ThinSupportCondition (H:=S) (isBounded_ball (x:=center) (r:=target+2*r))
        (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball))
        (f.configuration a) (f.configuration r₀)
        (f.configuration_stronger (show a ≤ r₀ by linarith)) := by
    intro f hf
    refine thinSupportCondition_of_hemisphereLTQO K hℓ hsize f hf (hLT f.swap ?_)
    obtain ⟨_, c, _, hball, hhost⟩ := hf
    rw [f.swap_support r₀]
    exact hball.trans hhost
  have hr₀pos : 0 < r₀ := by linarith
  have ha_le : a ≤ r₀ := by linarith
  have hw' : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).ZeroEnergy w :=
    fun i hi => hw i.val hi
  have hdiam' : ∀ i : K.NontrivialTerm (S.regionSites (ball center (target+2*r)) isBounded_ball),
      (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).support i ⊆
        S.regionSites (ball center (target+2*r)) isBounded_ball →
      ∀ x ∈ (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).support i,
      ∀ y ∈ (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).support i,
        dist (S.position x) (S.position y) ≤ rH :=
    fun i hi => hdiam i.val i.property.2 hi
  obtain ⟨hs, hs', plan, hlen, hact, hzero⟩ := ground_round_preparation_sequential center S
    (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)) hr hT hr₀pos hr₀
    ha0 ha_le ha (K.commuting_nontrivialOn hc) w hw' hdiam' hsupp
  have hsubZ : closedBall center target ⊆ ball center (target+2*r) :=
    closedBall_subset_ball (by linarith)
  have eqsites (U : Set (Ambient (n+1))) (hU : Bornology.IsBounded U)
      (h : U ⊆ ball center (target+2*r)) :
      sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) U = S.regionSites U hU := by
    ext i
    rw [GeometricCircuitRecovery.mem_sites, S.mem_regionSites]
    exact ⟨And.right, fun hi => ⟨h hi, hi⟩⟩
  refine ⟨hs, hs', plan, hlen, hact,
    eqsites _ _ ((closedBall_subset_closedBall (by linarith)).trans hsubZ), eqsites _ _ hsubZ, ?_⟩
  intro ρ hρ
  have h := hzero ρ (fun i hi => hρ i.val hi)
  intro i hi
  by_cases hq : K.Q i = 1
  · rw [hq, one_mul]
  · exact h ⟨i, hi.trans (sites_subset isBounded_ball _), hq⟩ hi

/-- The reference radius fixed by the dimension and the two LTQO lengths. -/
def schedulingRadius (n : ℕ) (a ℓ : ℝ) : ℝ := 294912*(packingBound (n+1) 32 : ℝ)^2*(a+ℓ)

theorem schedulingRadius_pos (n : ℕ) {a ℓ : ℝ} (h : 0 < a + ℓ) : 0 < schedulingRadius n a ℓ := by
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  unfold schedulingRadius
  positivity

/-- **The fixed buffers in causal order.** The thickness `a` exceeds the
interaction range, the LTQO collar `ℓ` is any positive length, the gates
have thickness `r₀ = a + ℓ`, and the reference radius is
`r = 294912 m² (a + ℓ)`. None of them depends on the target, and the depth
is linear in the target radius. -/
theorem ground_window_preparation_fixed_buffers (center : Ambient (n+1))
    (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (K : LocalHamiltonian S.siteBasis ι)
    {rH a ℓ : ℝ} (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ) {target : ℝ}
    (hT : schedulingRadius n a ℓ ≤ target)
    [Finite {i // K.support i ⊆
      S.regionSites (ball center (target+2*schedulingRadius n a ℓ)) isBounded_ball}]
    (hc : K.CommutingOn
      (S.regionSites (ball center (target+2*schedulingRadius n a ℓ)) isBounded_ball))
    (w : QState (Basis S.siteBasis
      (S.regionSites (ball center (target+2*schedulingRadius n a ℓ)) isBounded_ball)))
    (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 →
      K.support i ⊆ S.regionSites (ball center (target+2*schedulingRadius n a ℓ)) isBounded_ball →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hLT : ∀ f : HalfLipschitzPair n (schedulingRadius n a ℓ),
      (f.configuration (a+ℓ)).support ⊆ ball center (target+2*schedulingRadius n a ℓ) →
      HemisphereLTQO S K f a ℓ hℓ) :
    let r := schedulingRadius n a ℓ
    let m := packingBound (n+1) 32
    let step := scheduleGrowth m (macroNetScale r)
    0 < step ∧ step < r ∧
    ∃ plan : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis) K
        (S.regionSites (ball center (target+2*r)) isBounded_ball)).GrowthSequence
        (S.regionSites (ball center (target+2*r)) isBounded_ball)
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center (r-step)))
        (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center target)),
      plan.geometric.length = (⌈(target-r)/step⌉₊+1)*m ∧
      (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*m) ∧
      sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center (r-step)) =
        S.regionSites (closedBall center (r-step)) isBounded_closedBall ∧
      sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r)) (closedBall center target) =
        S.regionSites (closedBall center target) isBounded_closedBall ∧
      ∀ ρ : QState (Basis S.siteBasis (sites (H:=S) (isBounded_ball (x:=center) (r:=target+2*r))
          (closedBall center (r-step)))), K.ZeroEnergy ρ →
        K.ZeroEnergy (plan.channel.mapState ρ) := by
  have hpos : 0 < a + ℓ := by linarith
  have hm : (1:ℝ) ≤ packingBound (n+1) 32 := by
    exact_mod_cast one_le_packingBound_thirtyTwo (n+1)
  have hr₀ : a + ℓ ≤ schedulingRadius n a ℓ/(294912*(packingBound (n+1) 32 : ℝ)^2) := by
    rw [schedulingRadius, mul_div_cancel_left₀ _ (by positivity)]
  exact ground_window_preparation center S K (schedulingRadius_pos n hpos) hT hr₀ hrH ha hℓ
    le_rfl hc w hw hdiam hLT

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.zeroEnergy_nontrivialOn,
      ``ExtendibilityPaper.SectionTen.scheduled_windows_in_prescribed,
      ``ExtendibilityPaper.SectionTen.thinSupportCondition_of_hemisphereLTQO,
      ``ExtendibilityPaper.SectionTen.ground_window_preparation,
      ``ExtendibilityPaper.SectionTen.ground_window_preparation_fixed_buffers] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
