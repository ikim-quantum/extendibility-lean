import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Path lifting from a continuation criterion

The local inverse neighborhoods supply short extensions. A supremum argument
then constructs a lift on the whole interval, provided incomplete branches
have endpoints. The endpoint criterion is a separate analytic obligation,
to be discharged by the curvature and compactness estimates.
-/

noncomputable section
open Set Filter Topology

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A lift on a closed initial interval, with its starting point fixed. -/
def IsInitialPathLift (p : X → Y) (β : ℝ → Y) (x₀ : X) (t : ℝ) (γ : ℝ → X) : Prop :=
  ContinuousOn γ (Icc 0 t) ∧ EqOn (p ∘ γ) β (Icc 0 t) ∧ γ 0 = x₀

namespace IsInitialPathLift

omit [TopologicalSpace Y] in
theorem mono {p : X → Y} {β : ℝ → Y} {x₀ : X} {s t : ℝ} {γ : ℝ → X}
    (h : IsInitialPathLift p β x₀ t γ) (hst : s ≤ t) :
    IsInitialPathLift p β x₀ s γ :=
  ⟨h.1.mono (Icc_subset_Icc le_rfl hst), h.2.1.mono (Icc_subset_Icc le_rfl hst), h.2.2⟩

omit [TopologicalSpace Y] in
/-- Lifts with the same start agree throughout their common initial interval. -/
theorem eqOn [T2Space X] {p : X → Y} (hp : IsLocallyInjective p)
    {β : ℝ → Y} {x₀ : X} {s t : ℝ} {γ δ : ℝ → X}
    (hγ : IsInitialPathLift p β x₀ s γ) (hδ : IsInitialPathLift p β x₀ t δ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : EqOn γ δ (Icc 0 (min s t)) := by
  apply (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp isPreconnected_Icc
    (hγ.mono (min_le_left _ _)).1 (hδ.mono (min_le_right _ _)).1
    (fun z hz ↦ (hγ.2.1 ⟨hz.1, hz.2.trans (min_le_left _ _)⟩).trans
      (hδ.2.1 ⟨hz.1, hz.2.trans (min_le_right _ _)⟩).symm)
    ⟨le_rfl, le_min hs ht⟩ (hγ.2.2.trans hδ.2.2.symm)

/-- The actual local inverse of `p` extends any lift a little to the right. -/
theorem exists_extension {p : X → Y} (hp : IsLocalHomeomorph p)
    {β : ℝ → Y} {x₀ : X} {t T : ℝ} {γ : ℝ → X}
    (hβ : ContinuousOn β (Icc 0 T)) (ht : 0 ≤ t) (htT : t < T)
    (hγ : IsInitialPathLift p β x₀ t γ) :
    ∃ u ∈ Ioc t T, ∃ δ : ℝ → X, IsInitialPathLift p β x₀ u δ := by
  let e := hp.localInverseAt (γ t)
  have hpγ : p (γ t) = β t := hγ.2.1 ⟨ht, le_rfl⟩
  have heβ : β t ∈ e.source := by
    rw [← hpγ]
    exact hp.apply_self_mem_localInverseAt_source
  have hpre : β ⁻¹' e.source ∈ 𝓝[Icc 0 T] t :=
    (hβ t ⟨ht, htT.le⟩) (e.open_source.mem_nhds heβ)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let u := min T (t + ε/2)
  have htu : t < u := lt_min htT (by linarith)
  have huT : u ≤ T := min_le_left _ _
  have htarget : ∀ s ∈ Icc t u, β s ∈ e.source := by
    intro s hs
    apply hεsub
    refine ⟨?_, hs.1.trans' ht, hs.2.trans huT⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hsu := hs.2.trans (min_le_right T (t + ε/2))
    linarith
  refine ⟨u, ⟨htu, huT⟩, (fun s ↦ if s ≤ t then γ s else e (β s)), ?_, ?_, ?_⟩
  · apply ContinuousOn.if
    · intro s hs
      have hst : s = t := frontier_Iic_subset t hs.2
      subst s
      dsimp [e]
      rw [← hpγ, hp.localInverseAt_apply_self]
    · apply hγ.1.mono
      intro s hs
      have hclosed : IsClosed {a : ℝ | a ≤ t} := isClosed_le continuous_id' continuous_const
      have hst : s ≤ t := by
        have hs' := hs.2
        rwa [hclosed.closure_eq] at hs'
      exact ⟨hs.1.1, hst⟩
    · apply e.continuousOn.comp (hβ.mono (fun s hs ↦ ⟨hs.1.1, hs.1.2.trans huT⟩))
      intro s hs
      have hts : t ≤ s := by
        exact (closure_minimal (fun a ha ↦ (lt_of_not_ge ha).le)
          (isClosed_le continuous_const continuous_id') :
          closure {a : ℝ | ¬a ≤ t} ⊆ {a : ℝ | t ≤ a}) hs.2
      exact htarget s ⟨hts, hs.1.2⟩
  · intro s hs
    simp only [Function.comp_apply]
    split_ifs with hst
    · exact hγ.2.1 ⟨hs.1, hst⟩
    · exact hp.apply_localInverseAt_of_mem (htarget s ⟨(lt_of_not_ge hst).le, hs.2⟩)
  · simpa only [ite_eq_left ht] using hγ.2.2

end IsInitialPathLift

/-- A local homeomorphism lifts an entire path if every unfinished initial
branch has a source endpoint. The branch and its endpoint are constructed;
no pre-existing global lift is assumed. -/
theorem exists_initialPathLift_of_endpoint [T2Space X]
    {p : X → Y} (hp : IsLocalHomeomorph p) {β : ℝ → Y} {x₀ : X} {T : ℝ}
    (hT : 0 ≤ T) (hβ : ContinuousOn β (Icc 0 T)) (hzero : p x₀ = β 0)
    (hcomplete : ∀ t ∈ Ioc 0 T, ∀ γ : ℝ → X,
      ContinuousOn γ (Ico 0 t) → EqOn (p ∘ γ) β (Ico 0 t) → γ 0 = x₀ →
      ∃ x : X, Tendsto γ (𝓝[<] t) (𝓝 x) ∧ p x = β t) :
    ∃ γ : ℝ → X, IsInitialPathLift p β x₀ T γ := by
  classical
  let S : Set ℝ := {t | 0 ≤ t ∧ t ≤ T ∧ ∃ γ, IsInitialPathLift p β x₀ t γ}
  have hstart : IsInitialPathLift p β x₀ 0 (fun _ ↦ x₀) := by
    refine ⟨continuous_const.continuousOn, ?_, rfl⟩
    intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hzero
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, hT, _, hstart⟩
  by_cases hTzero : T = 0
  · subst T
    exact ⟨_, hstart⟩
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hTzero)
  have hbounded : BddAbove S := ⟨T, fun t ht ↦ ht.2.1⟩
  let a := sSup S
  have haT : a ≤ T := csSup_le ⟨0, h0⟩ (fun t ht ↦ ht.2.1)
  have hapos : 0 < a := by
    obtain ⟨u, hu, γ, hγ⟩ := hstart.exists_extension hp hβ le_rfl hTpos
    exact hu.1.trans_le (le_csSup hbounded ⟨hu.1.le, hu.2, γ, hγ⟩)
  let lift : S → ℝ → X := fun s ↦ Classical.choose s.property.2.2
  have hlift (s : S) : IsInitialPathLift p β x₀ s.val (lift s) :=
    Classical.choose_spec s.property.2.2
  have habove : ∀ t : Ico 0 a, ∃ s ∈ S, (t : ℝ) < s :=
    fun t ↦ exists_lt_of_lt_csSup ⟨0, h0⟩ t.property.2
  choose bound hboundS hbound using habove
  let γ : ℝ → X := fun t ↦ if ht : t ∈ Ico 0 a then
    lift ⟨bound ⟨t, ht⟩, hboundS ⟨t, ht⟩⟩ t else x₀
  have hcompare (s : S) {t : ℝ} (ht : t ∈ Ico 0 a) (hts : t ≤ s.val) :
      γ t = lift s t := by
    dsimp only [γ]
    rw [dite_eq_left ht]
    exact (hlift ⟨bound ⟨t, ht⟩, hboundS ⟨t, ht⟩⟩).eqOn hp.isLocallyInjective
      (hlift s) (hboundS ⟨t, ht⟩).1 s.property.1
      ⟨ht.1, le_min (hbound ⟨t, ht⟩).le hts⟩
  have hγ : ContinuousOn γ (Ico 0 a) := by
    intro t ht
    let s : S := ⟨bound ⟨t, ht⟩, hboundS ⟨t, ht⟩⟩
    have hts : t < s.val := hbound ⟨t, ht⟩
    have hnhds : Icc 0 s.val ∈ 𝓝[Ico 0 a] t := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with q hq hqs
      exact ⟨hq.1, hqs.le⟩
    apply ((hlift s).1 t ⟨ht.1, hts.le⟩).mono_of_mem_nhdsWithin hnhds
      |>.congr_of_eventuallyEq ?_ (hcompare s ht hts.le)
    filter_upwards [self_mem_nhdsWithin, hnhds] with q hq hqs
    exact hcompare s hq hqs.2
  have hγproj : EqOn (p ∘ γ) β (Ico 0 a) := by
    intro t ht
    let s : S := ⟨bound ⟨t, ht⟩, hboundS ⟨t, ht⟩⟩
    change p (γ t) = β t
    rw [hcompare s ht (hbound ⟨t, ht⟩).le]
    exact (hlift s).2.1 ⟨ht.1, (hbound ⟨t, ht⟩).le⟩
  have hγzero : γ 0 = x₀ := by
    rw [hcompare ⟨0, h0⟩ ⟨le_rfl, hapos⟩ le_rfl]
    exact (hlift ⟨0, h0⟩).2.2
  obtain ⟨x, hx, hpx⟩ := hcomplete a ⟨hapos, haT⟩ γ hγ hγproj hγzero
  have hwhole : IsInitialPathLift p β x₀ a (Function.update γ a x) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [continuousOn_update_iff, Icc_sdiff_right]
      exact ⟨hγ, fun _ ↦ hx.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)⟩
    · intro t ht
      change p (Function.update γ a x t) = β t
      by_cases hta : t = a
      · subst t
        simpa using hpx
      · rw [Function.update_of_ne hta]
        exact hγproj ⟨ht.1, lt_of_le_of_ne ht.2 hta⟩
    · rw [Function.update_of_ne (ne_of_lt hapos)]
      exact hγzero
  have haeq : a = T := by
    by_contra hne
    obtain ⟨u, hu, δ, hδ⟩ := hwhole.exists_extension hp hβ hapos.le (lt_of_le_of_ne haT hne)
    have hua := le_csSup hbounded (show u ∈ S from ⟨hapos.le.trans hu.1.le, hu.2, δ, hδ⟩)
    exact (not_le_of_gt hu.1) hua
  exact ⟨_, haeq ▸ hwhole⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.IsInitialPathLift.exists_extension,
      ``ExtendibilityPaper.Geometry.exists_initialPathLift_of_endpoint] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
