import ExtendibilityPaper.SectionNine.ReverseLineQuantum
import ExtendibilityPaper.SectionNine.ReverseEmptyCore
import ExtendibilityPaper.Geometry.HalfLipschitzPairOneDimensionalInterior
import ExtendibilityPaper.MainBrouwerLargerMicroRecovery

/-! # Theorem 9.13 in physical dimension one

A half-Lipschitz pair with `n=0` is a pair of distinct points `l`, `u` on a
line. Its configuration at thickness `a` has
`B = ball l a \ ball u a`, `D = ball u a \ ball l a`,
`E = ball l a ∩ ball u a` and `C` the open segment between `l` and `u`
with both balls removed.

If `dist l u < 2*a`, the two balls cover the segment and `C` is empty. If
`2*a ≤ dist l u`, the two open balls are disjoint and `E` is empty; this
includes equality. In the first case reverse extendibility holds for every
state (`reverse_of_empty_site_core`). In the second it follows from
extendibility of the same reference (`reverse_of_empty_site_E`).

Hence on a line reverse extendibility follows from extendibility
configuration by configuration, at every thickness and every radius, and
the forward theorem `BrouwerLargerMicroRecovery.larger_micro_of_thickness`
supplies both at large scales. No hypothesis on the dimension of unit
balls is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace HalfLipschitzPair
variable {R : ℝ} (p : HalfLipschitzPair 0 R)

/-- Two overlapping endpoint neighborhoods cover the enclosed segment. -/
theorem configuration_C_eq_empty_of_dist_lt {a : ℝ}
    (h : dist (p.lower 0) (p.upper 0) < 2*a) : (p.configuration a).C = ∅ := by
  rw [p.configuration_eq_fromRegions, Configuration.fromRegions_C]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hnot⟩
  have hs := dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ _ _ hx)
  by_cases hl : dist x (p.lower 0) < a
  · exact hnot (Or.inl (mem_ball.mpr hl))
  · refine hnot (Or.inr (mem_ball.mpr ?_))
    rw [dist_comm (p.lower 0) x] at hs
    linarith

/-- Two endpoint neighborhoods at separation at least twice the thickness
are disjoint. Equality is included, since the neighborhoods are open. -/
theorem configuration_E_eq_empty_of_le_dist {a : ℝ}
    (h : 2*a ≤ dist (p.lower 0) (p.upper 0)) : (p.configuration a).E = ∅ := by
  rw [p.configuration_eq_fromRegions]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hl,hu⟩
  have ht := dist_triangle_left (p.lower 0) (p.upper 0) x
  have hl' : dist x (p.lower 0) < a := mem_ball.mp hl
  have hu' : dist x (p.upper 0) < a := mem_ball.mp hu
  linarith

/-- On a line, at every thickness, the core or the overlap is empty. -/
theorem configuration_C_or_E_eq_empty (a : ℝ) :
    (p.configuration a).C = ∅ ∨ (p.configuration a).E = ∅ := by
  rcases lt_or_ge (dist (p.lower 0) (p.upper 0)) (2*a) with h | h
  · exact Or.inl (p.configuration_C_eq_empty_of_dist_lt h)
  · exact Or.inr (p.configuration_E_eq_empty_of_le_dist h)

end HalfLipschitzPair

namespace Configuration
universe u v
variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- An empty geometric overlap contains no site. -/
theorem ambientConfiguration_E_eq_empty (q : Configuration X) (H : AmbientSpinSystem.{u,v} X)
    (hq : Bornology.IsBounded q.support) (hE : q.E = ∅) :
    (q.ambientConfiguration H hq).E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (q.mem_ambientConfiguration_E H hq i).mp hi
  simp only [hE, Set.mem_empty_iff_false] at h

end Configuration
end ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.SectionNine.ReverseLine
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe FiniteSystem
universe u

/-- On a line, the reduced global state on the configuration of a pair of
points is reverse extendible whenever it is extendible. The thickness and
the radius are arbitrary. -/
theorem pair_reverse_of_extendible {a R : ℝ} (p : HalfLipschitzPair 0 R)
    (H : AmbientSpinSystem.{0,u} (Ambient 1))
    (hp : Bornology.IsBounded (p.configuration a).support) (σ : GlobalState H.siteBasis)
    (h : ((p.configuration a).ambientConfiguration H hp).Extendible H.siteBasis
      (σ.state ((p.configuration a).ambientConfiguration H hp).support)) :
    ReverseExtendible ((QChannel.reindex
      (((p.configuration a).ambientConfiguration H hp).supportCoordinates H.siteBasis)).mapState
      (σ.state ((p.configuration a).ambientConfiguration H hp).support)) := by
  rcases p.configuration_C_or_E_eq_empty a with hC | hE
  · exact reverse_of_empty_site_core H.siteBasis _
      ((p.configuration a).ambientConfiguration_C_eq_empty H hp hC) _
  · exact reverse_of_empty_site_E H.siteBasis _
      ((p.configuration a).ambientConfiguration_E_eq_empty H hp hE) _ h

/-- Reverse extendibility of the reduced global state on the finite site
labels of every configuration of the manuscript family on a line, at
thickness `a` and radius `R`. This is
`ReverseBrouwer.MicroReverseExtendible` for `n=0`, written here so that
this file does not import the higher-dimensional construction. -/
def MicroReverseExtendible (H : AmbientSpinSystem.{0,u} (Ambient 1))
    (σ : GlobalState H.siteBasis) (a R : ℝ) : Prop :=
  ∀ q ∈ BrouwerFrontend.configurations 0 a R, ∀ hq : Bornology.IsBounded q.support,
    ReverseExtendible ((QChannel.reindex
      ((q.ambientConfiguration H hq).supportCoordinates H.siteBasis)).mapState
      (σ.state (q.ambientConfiguration H hq).support))

/-- On a line, extendibility on the manuscript family gives reverse
extendibility on the same family, at every thickness and every radius. -/
theorem reverse_of_extendible (H : AmbientSpinSystem.{0,u} (Ambient 1))
    (σ : GlobalState H.siteBasis) {a R : ℝ}
    (h : BrouwerFrontend.MicroExtendible (n:=0) H σ a R) :
    MicroReverseExtendible H σ a R := by
  intro q hq hb
  have hq' := hq
  rw [BrouwerFrontend.configurations_eq] at hq'
  obtain ⟨p,rfl⟩ := hq'
  exact pair_reverse_of_extendible p H hb σ (h _ hq hb)

/-- **Theorem 9.13 in physical dimension one.** The threshold is
`MainLargerMicroScales.C 1*ρ`, chosen before the spin system, the state
and the scales. -/
theorem reverse_extendible_at_manuscript_scales {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧ sStar = MainLargerMicroScales.C 1*ρ ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient 1)) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀ ≤ (MainScales.constants 1).microscopic*r₁ → r₁ ≤ r₂ → r₂ ≤ ρ*r₀ →
        BrouwerFrontend.MicroExtendible (n:=0) H σ r₀ r₁ →
        ∀ s : ℝ, sStar ≤ s →
          BrouwerFrontend.MicroExtendible (n:=0) H σ (s*r₀) (s*r₁) ∧
            MicroReverseExtendible H σ (s*r₀) (s*r₁) := by
  have hC := MainLargerMicroScales.C_pos 1
  refine ⟨MainLargerMicroScales.C 1*ρ, mul_pos hC hρ, rfl, ?_⟩
  intro H σ r₀ r₁ r₂ h₀ h₁ small hier bound extendible s hs
  have hlarge : MainLargerMicroScales.C 1*r₁ ≤ s*r₀ :=
    calc
      MainLargerMicroScales.C 1*r₁ ≤ MainLargerMicroScales.C 1*(ρ*r₀) :=
        mul_le_mul_of_nonneg_left (hier.trans bound) hC.le
      _ = MainLargerMicroScales.C 1*ρ*r₀ := by ring
      _ ≤ s*r₀ := mul_le_mul_of_nonneg_right hs h₀.le
  have forward : BrouwerFrontend.MicroExtendible (n:=0) H σ (s*r₀) (s*r₁) :=
    BrouwerLargerMicroRecovery.larger_micro_of_thickness h₀ h₁ small hlarge extendible
  exact ⟨forward, reverse_of_extendible H σ forward⟩

end ExtendibilityPaper.SectionNine.ReverseLine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_C_eq_empty_of_dist_lt,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_E_eq_empty_of_le_dist,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_C_or_E_eq_empty,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.ambientConfiguration_E_eq_empty,
      ``ExtendibilityPaper.SectionNine.ReverseLine.pair_reverse_of_extendible,
      ``ExtendibilityPaper.SectionNine.ReverseLine.reverse_of_extendible,
      ``ExtendibilityPaper.SectionNine.ReverseLine.reverse_extendible_at_manuscript_scales] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseLine.reverse_extendible_at_manuscript_scales
