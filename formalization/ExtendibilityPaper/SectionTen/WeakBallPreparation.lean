import ExtendibilityPaper.SectionTen.WeakBallPreparationGate
import ExtendibilityPaper.SectionTen.ManuscriptCompletionPreparation

/-! The first preparation statement after Lemma 10.17 from the support
condition on balls.

The manuscript posits Eq. `eq:supps_assumption_v2` for a topological ball
`B̃ = B^{+ℓ}` and a region `B̂ ⊇ B̃`. Each gate `λ(r₀, f)` of the round
schedule is realized by Lemma 10.17 with

* `B = B̃Ẽ`, the whole lower collar `Ba_a(f̃(S_-))` of `λ(a, f̃)` for a smooth
  replacement `f̃` of `f`;
* `B̃ = B^{+ℓ} = Ba_{a+ℓ}(f̃(S_-))`, which is homeomorphic to the open unit
  ball and lies in the input of the gate, hence in the current region;
* `B̂ = B̃ ∪ C̃`, inside the reference ball of the gate.

Keeping `Ẽ` is harmless: the gate then outputs more sites than the geometric
step requires, and a partial trace of a ground state is a ground state.

The hypothesis is the support condition for every `B` such that `B^{+ℓ}` is a
topological ball satisfying a predicate `Tame`, and every `B̂ ⊇ B^{+ℓ}` inside
a ball of radius `r` in the host. The only requirement on `Tame` is that it
holds for open neighborhoods of a hemisphere of a tame smooth disk below its
tameness radius. No LTQO condition and no condition on arbitrary finite sets
of sites is used. The nonzero terms are indexed by distinct supports, which
gives finitely many terms in the host. -/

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

omit center in
/-- Finitely many nonzero terms in a finite window of an ambient spin system
when the nonzero terms have distinct supports: they inject into the
powerset of the window. -/
theorem finite_nonzero_sites (hinj : Set.InjOn K.support {i | K.Q i ≠ 1}) (A : Finset S.Site) :
    Finite {i // (LocalHamiltonian.nonzero (H:=S.siteBasis) K).support i ⊆ A} :=
  Finite.of_injective
    (fun i => (⟨K.support i.val.val, Finset.mem_powerset.mpr i.property⟩ : A.powerset))
    (fun x y he => by
      have hv := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext (hinj x.val.property y.val.property hv)))

/-- The data of Lemma 10.17 for the gate `λ(r₀, f)` from a stronger
configuration `p₀` with a retained region `B ⊆ p₀.input`: the window is
`B^{+ℓ}`, the recreated sites are `(p₀.input ∪ p₀.C) ∖ B`, and `p₀.D` is
erased. The sites recreated outside `B` must be farther than the interaction
range from the complement of `p₀`. -/
def retainThinning
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    {r₀ ℓ rH : ℝ} (hℓ : 0 < ℓ) (f : HalfLipschitzPair n r)
    (p₀ : Configuration (Ambient (n+1))) (hstr : p₀.Stronger (f.configuration r₀))
    (B : Set (Ambient (n+1))) (hB : B ⊆ p₀.input)
    (hwin : thickening ℓ B ⊆ (f.configuration r₀).input)
    (hgap : ∀ x ∈ (p₀.input ∪ p₀.C) \ B, ∀ y, dist x y ≤ rH → y ∈ p₀.support)
    (hsupp : WindowSupportCondition (H:=S) hostV (hostK) (p₀.retain B hB) (thickening ℓ B)
      (self_subset_thickening hℓ B)) :
    WindowThinning (H:=S) hostV (hostK) rH (f.configuration r₀).toGate where
  p := p₀.retain B hB
  q := f.configuration r₀
  stronger := Configuration.retain_stronger hstr B hB
  gate_eq := rfl
  window := thickening ℓ B
  kept_window := self_subset_thickening hℓ B
  window_input := hwin
  gap := fun x hx y hxy => by
    rw [Configuration.retain_support]
    exact hgap x hx y hxy
  support := hsupp

/-- **Reduction to one retained region per gate.** If every hosted standard
pair has a stronger configuration `p₀` and a region `B ⊆ p₀.input` such that
`B^{+ℓ}` lies in the input of the gate, the sites recreated outside `B` have
the range gap, and Eq. `eq:supps_assumption_v2` holds for `B`, `B^{+ℓ}` and
`B^{+ℓ} ∪ p₀.input ∪ p₀.C`, the round schedule prepares ground states. Any
choice of `B` for which `B^{+ℓ}` is a ball of the required kind may be used. -/
theorem weak_retained_preparation
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    {r₀ ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2)) (hℓ : 0 < ℓ)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (hgate : ∀ f : HalfLipschitzPair n r,
      (f.configuration r₀).support ⊆ ball center (target+2*r) →
      ∃ (p₀ : Configuration (Ambient (n+1))) (B : Set (Ambient (n+1))) (hB : B ⊆ p₀.input),
        p₀.Stronger (f.configuration r₀) ∧ thickening ℓ B ⊆ (f.configuration r₀).input ∧
        (∀ x ∈ (p₀.input ∪ p₀.C) \ B, ∀ y, dist x y ≤ rH → y ∈ p₀.support) ∧
        WindowSupportCondition (H:=S) hostV (hostK) (p₀.retain B hB) (thickening ℓ B)
          (self_subset_thickening hℓ B)) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hg
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hg
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  obtain ⟨p₀, B, hB, hstr, hwin, hgap, hsupp⟩ := hgate f (hball.trans hhost)
  rw [he]
  exact ⟨retainThinning center S K hℓ f p₀ hstr B hB hwin hgap hsupp⟩

/-- **Preparation from the support condition on topological balls,
finitely many terms in the host.** -/
theorem weak_ball_preparation_of_finite
    [Finite {i // K.support i ⊆ S.regionSites (ball center (target+2*r)) isBounded_ball}]
    {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (Tame : Set (Ambient (n+1)) → Prop)
    (hTame : ∀ (F : SmoothDiskEmbedding (n+1)) (R t : ℝ), F.IsTameBoundary R →
      HasReach (F.equator (Fin.last n)) R → 0 < t → t < R →
      Tame (thickening t (F.lowerPatch (Fin.last n))))
    (hsupp : ∀ (B Bhat : Set (Ambient (n+1))) (c : Ambient (n+1))
      (hB : B ⊆ thickening ℓ B) (hBhat : thickening ℓ B ⊆ Bhat),
      Nonempty (thickening ℓ B ≃ₜ ball (0 : Ambient (n+1)) 1) → Tame (thickening ℓ B) →
      Bhat ⊆ ball c r → ball c r ⊆ ball center (target+2*r) →
      (hostK).SupportCondition (sites_mono (H:=S) hostV hB)
        (sites_mono (H:=S) hostV (hB.trans hBhat))) :
    SequentialGroundPreparation center S K (r:=r) (target:=target) := by
  have ha0 : 0 < a := hrH.trans_lt ha
  have hcpos : 0 < rawRecipeReplacementConstant n*r₀ :=
    mul_pos (rawRecipeReplacementConstant_pos n) hr₀pos
  refine ground_preparation_of_window_thinnings center S K hr hT hr₀pos hr₀ hc w hw hdiam ?_
  intro gate hgate
  obtain ⟨cfg, hcfg, he, c, hcs, hball, hhost⟩ := hgate
  obtain ⟨f, rfl⟩ :=
    MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations n r₀ r hcfg
  obtain ⟨F, hF⟩ := scheduled_replacement_exists hr hr₀pos hr₀ f
  have hstr := hF.stronger a ha0 (by linarith)
  have hwin := hF.collar_subset_input ha0 hℓ hsize
  have hballs := hF.lower_windows_are_balls ha0 hℓ (by linarith)
  have htame : Tame (thickening ℓ (F.configuration (Fin.last n) a).input) := by
    rw [F.configuration_input, thickening_thickening hℓ ha0]
    exact hTame F _ _ hF.tame hF.reach (by linarith) (by linarith)
  have hBhat : thickening ℓ (F.configuration (Fin.last n) a).input ∪
      ((F.configuration (Fin.last n) a).input ∪
        (((F.configuration (Fin.last n) a).input ∪ (F.configuration (Fin.last n) a).C) \
          (F.configuration (Fin.last n) a).input)) ⊆ ball c r := by
    intro x hx
    apply hball
    have hin : (F.configuration (Fin.last n) a).input ⊆ (f.configuration r₀).support :=
      fun y hy => (f.configuration r₀).input_subset_support (hstr.input_subset hy)
    rcases hx with h | h | h
    · exact (f.configuration r₀).input_subset_support (hwin h)
    · exact hin h
    · rcases h.1 with h1 | h1
      · exact hin h1
      · exact hstr.support_subset ((F.configuration (Fin.last n) a).C_subset_support h1)
  rw [he]
  exact ⟨retainThinning center S K hℓ f (F.configuration (Fin.last n) a) hstr
    (F.configuration (Fin.last n) a).input (Subset.refl _) hwin
    (fun x hx y hxy => F.configuration_gap _ ha0 (hx.1.resolve_left hx.2) (hxy.trans_lt ha))
    (windowSupportCondition_of_sets hostV _
      (hsupp (F.configuration (Fin.last n) a).input _ c (self_subset_thickening hℓ _)
        subset_union_left hballs.2 htame hBhat hhost))⟩

set_option maxHeartbeats 2000000 in
/-- **The first preparation statement after Lemma 10.17, weak form.** Let `H`
be commuting and frustration-free on the host of the target ball, with
nonzero terms indexed by distinct supports and of diameter at most `rH`.
Assume Eq. `eq:supps_assumption_v2` for every `B` whose neighborhood
`B̃ = B^{+ℓ}` is a tame topological ball and every `B̂ ⊇ B̃`, all inside a ball
of radius `r` in the host. If `rH < a`, `a + ℓ ≤ c_sm r₀` and
`r₀ ≤ r/(294912 m²)`, there is a circuit of at most `12288 m² · target/r`
parallel layers of Lemma 10.17 gates, touching each site in at most `9m`
layers, that maps every ground state on the seed ball to a ground state on
the target ball; the seed can be the restriction of a ground state of the
host. -/
theorem weak_ball_preparation {r₀ a ℓ rH : ℝ} (hr : 0 < r) (hT : r ≤ target)
    (hr₀pos : 0 < r₀) (hr₀ : r₀ ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hrH : 0 ≤ rH) (ha : rH < a) (hℓ : 0 < ℓ)
    (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀)
    (hinj : Set.InjOn K.support {i | K.Q i ≠ 1})
    (hc : K.CommutingOn hostW) (w : QState (Basis S.siteBasis hostW)) (hw : K.ZeroEnergy w)
    (hdiam : ∀ i, K.Q i ≠ 1 → K.support i ⊆ hostW →
      ∀ x ∈ K.support i, ∀ y ∈ K.support i, dist (S.position x) (S.position y) ≤ rH)
    (Tame : Set (Ambient (n+1)) → Prop)
    (hTame : ∀ (F : SmoothDiskEmbedding (n+1)) (R t : ℝ), F.IsTameBoundary R →
      HasReach (F.equator (Fin.last n)) R → 0 < t → t < R →
      Tame (thickening t (F.lowerPatch (Fin.last n))))
    (hsupp : haveI := finite_nonzero_sites S K hinj hostW
      ∀ (B Bhat : Set (Ambient (n+1))) (c : Ambient (n+1))
      (hB : B ⊆ thickening ℓ B) (hBhat : thickening ℓ B ⊆ Bhat),
      Nonempty (thickening ℓ B ≃ₜ ball (0 : Ambient (n+1)) 1) → Tame (thickening ℓ B) →
      Bhat ⊆ ball c r → ball c r ⊆ ball center (target+2*r) →
      (LocalHamiltonian.nontrivialOn (H:=S.siteBasis)
        (LocalHamiltonian.nonzero (H:=S.siteBasis) K) hostW).SupportCondition
        (sites_mono (H:=S) hostV hB) (sites_mono (H:=S) hostV (hB.trans hBhat))) :
    haveI := finite_nonzero_sites S K hinj hostW
    ∃ plan : (LocalHamiltonian.nontrivialOn (H:=S.siteBasis)
        (LocalHamiltonian.nonzero (H:=S.siteBasis) K) hostW).GrowthSequence hostW
        (sites (H:=S) hostV (closedBall center
          (r - scheduleGrowth (packingBound (n+1) 32) (macroNetScale r))))
        (sites (H:=S) hostV (closedBall center target)),
      (plan.geometric.length : ℝ) ≤ 12288*(packingBound (n+1) 32 : ℝ)^2*(target/r) ∧
      (∀ i : S.Site, siteActivity plan.geometric i ≤ 9*packingBound (n+1) 32) ∧
      (∀ ρ, K.ZeroEnergy ρ → K.ZeroEnergy (plan.channel.mapState ρ)) ∧
      K.ZeroEnergy (plan.channel.mapState (restrictState (H:=S.siteBasis)
        (GeometricCircuitRecovery.sites_subset _ _) w)) := by
  have := finite_nonzero_sites S K hinj hostW
  have hw₁ : (LocalHamiltonian.nonzero (H:=S.siteBasis) K).ZeroEnergy w :=
    fun i hi => hw i.val hi
  have h := weak_ball_preparation_of_finite center S (LocalHamiltonian.nonzero (H:=S.siteBasis) K)
    hr hT hr₀pos hr₀ hrH ha hℓ hsize (fun i hi j hj => hc i.val hi j.val hj) w hw₁
    (fun i _ hi => hdiam i.val i.property hi) Tame hTame hsupp
  unfold SequentialGroundPreparation at h
  obtain ⟨_, _, plan, hlen, hact, _, _, hzero⟩ := h
  have back : ∀ {V : Finset S.Site} (ρ : QState (Basis S.siteBasis V)),
      (LocalHamiltonian.nonzero (H:=S.siteBasis) K).ZeroEnergy ρ → K.ZeroEnergy ρ := by
    intro V ρ hρ i hi
    by_cases hq : K.Q i = 1
    · rw [hq, one_mul]
    · exact hρ ⟨i, hq⟩ hi
  refine ⟨plan, ?_, hact, fun ρ hρ => back _ (hzero ρ (fun i hi => hρ i.val hi)),
    back _ (hzero _ (LocalHamiltonian.ZeroEnergy.restrict _ hw₁ _))⟩
  rw [hlen]
  exact preparation_depth_le hr hT

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.finite_nonzero_sites,
      ``ExtendibilityPaper.SectionTen.retainThinning,
      ``ExtendibilityPaper.SectionTen.weak_retained_preparation,
      ``ExtendibilityPaper.SectionTen.weak_ball_preparation_of_finite,
      ``ExtendibilityPaper.SectionTen.weak_ball_preparation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
