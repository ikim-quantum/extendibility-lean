import ExtendibilityPaper.Quantum.PatchCausalCircuit
import ExtendibilityPaper.Quantum.PatchCausalRecovery
import ExtendibilityPaper.Quantum.CircuitWitness
import Lean.Util.CollectAxioms

/-!
# Local reconstruction using only causally active recovery patches

The local comparison state need not live on the circuit's full source or
host. Only the queried output and recovery patches active in its backwards
causal computation must occur in this state. Inactive patches require no
containment or reference agreement.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem FiniteLocalAxioms
universe u v w

namespace PatchCircuit.Circuit
variable {Ω : Type*} [DecidableEq Ω]
  {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
  {W Y Z Q V : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

/-- A predicate is required exactly for the recovery queries encountered by
the backwards causal computation. No condition is imposed on inactive gates. -/
def AllCausal : {Y Z : Finset Ω} → Circuit D Y Z → Finset Ω → (ι → Prop) → Prop
  | _, _, .nil _, _, _ => True
  | _, _, .cons s t, Q, P =>
      t.AllCausal Q P ∧ (¬ Disjoint (t.causalBase Q) (D.patch s.geometry.query) → P s.geometry.query)

/-- Weakening the property required of each active query preserves AllCausal. -/
theorem AllCausal.mono (c : Circuit D Y Z) {P P' : ι → Prop}
    (h : c.AllCausal Q P) (hPP' : ∀ i, P i → P' i) : c.AllCausal Q P' := by
  induction c with
  | nil => trivial
  | cons s t ih => exact ⟨ih h.1, fun hd ↦ hPP' _ (h.2 hd)⟩

/-- Local containment of the target and active patches contains every ancestor.
There is no requirement that the circuit source lie in the local host. -/
theorem causalBase_subset_host (c : Circuit D Y Z) (hQV : Q ⊆ V)
    (hactive : c.AllCausal Q (fun i ↦ D.patch i ⊆ V)) : c.causalBase Q ⊆ V := by
  induction c with
  | nil => exact hQV
  | cons s t ih => exact s.geometry.causalBase_subset_host (ih hactive.1) hactive.2

/-- Active reference agreement includes the finite containment needed to state
its literal partial trace. The local state is positive and normalized. -/
def MatchesCausal (c : Circuit D Y Z) (Q : Finset Ω) (σ : QState (Basis H V)) : Prop :=
  c.AllCausal Q (fun i ↦ ∃ hp : D.patch i ⊆ V, restrictState hp σ = D.reference i)

theorem MatchesCausal.supports (c : Circuit D Y Z) {σ : QState (Basis H V)}
    (h : c.MatchesCausal Q σ) : c.AllCausal Q (fun i ↦ D.patch i ⊆ V) :=
  AllCausal.mono c h (fun _ hi ↦ hi.choose)

/-- The same actual causal channel reconstructs the target marginal of a local
comparison state, using only the active reference equations. -/
theorem causal_reconstruct (c : Circuit D Y Z) (hQZ : Q ⊆ Z)
    (σ : QState (Basis H V)) (hQV : Q ⊆ V) (hlocal : c.MatchesCausal Q σ) :
    (c.causalChannel hQZ).mapState
      (restrictState (c.causalBase_subset_host hQV (MatchesCausal.supports c hlocal)) σ) =
      restrictState hQV σ := by
  induction c with
  | nil => exact QChannel.mapState_id _
  | cons s t ih =>
      have htail : t.MatchesCausal Q σ := hlocal.1
      have hbaseV := t.causalBase_subset_host hQV (MatchesCausal.supports t htail)
      have hp : ¬ Disjoint (t.causalBase Q) (D.patch s.geometry.query) →
          D.patch s.geometry.query ⊆ V := fun hd ↦ (hlocal.2 hd).choose
      have href : ∀ hd, restrictState (hp hd) σ = D.reference s.geometry.query :=
        fun hd ↦ (hlocal.2 hd).choose_spec
      change (t.causalChannel hQZ).mapState
        ((s.geometry.causalChannel s.recovery (t.causalBase_subset hQZ)).mapState
          (restrictState _ σ)) = _
      rw [s.geometry.causal_reconstruct s.recovery (t.causalBase_subset hQZ)
        s.recovers σ hbaseV hp href]
      exact ih hQZ htail

end PatchCircuit.Circuit

namespace BallDataOn
variable {E : Type u} [MetricSpace E] [ProperSpace E]
  {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R r : ℝ}
  (data : BallDataOn H U R)
  {W Y Z Q : Finset H.Site} {Λ : Set (Configuration H.Site)} {ι : Type*}
  (F : data.ConfigurationFamily W Λ ι)

/-- Full overlap compatibility supplies every active recovery reference from
one admitted data ball enclosing those active supports. -/
theorem matchesCausal_data (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z)
    (center : E) (admitted : Metric.ball center R ⊆ U)
    (hactive : C.AllCausal Q (fun i ↦ (data.configurationConstraints F).patch i ⊆
      H.regionSites (Metric.ball center R) Metric.isBounded_ball)) :
    C.MatchesCausal Q (data.state center admitted) := by
  apply PatchCircuit.Circuit.AllCausal.mono C hactive
  intro i hi
  exact ⟨hi, data.finiteMarginal_independent _ center (F.center i) admitted
    (F.data_admitted i) hi (F.enclosed i)⟩

/-- Localized reconstruction in the actual supplied data ball. The original
large circuit host and its source need not be contained in that ball. -/
theorem causalChannel_on_data
    (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z) (hQZ : Q ⊆ Z)
    (center : E) (admitted : Metric.ball center R ⊆ U)
    (hQV : Q ⊆ H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (hactive : C.AllCausal Q (fun i ↦ (data.configurationConstraints F).patch i ⊆
      H.regionSites (Metric.ball center R) Metric.isBounded_ball)) :
    (C.causalChannel hQZ).mapState
      (data.finiteMarginal (C.causalBase Q) center admitted
        (C.causalBase_subset_host hQV hactive)) =
      data.finiteMarginal Q center admitted hQV := by
  exact C.causal_reconstruct hQZ (data.state center admitted) hQV
    (data.matchesCausal_data F C center admitted hactive)

/-- For an arbitrary input agreeing with this data ball on the actual causal
base, the original full circuit has the correct target marginal. Both
factorization and localized reconstruction are proved, not extra hypotheses. -/
theorem circuit_output_eq_data
    (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z) (hQZ : Q ⊆ Z)
    (center : E) (admitted : Metric.ball center R ⊆ U)
    (hQV : Q ⊆ H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (hactive : C.AllCausal Q (fun i ↦ (data.configurationConstraints F).patch i ⊆
      H.regionSites (Metric.ball center R) Metric.isBounded_ball))
    (ρ : QState (Basis H.siteBasis Y))
    (hbase : restrictState (H := H.siteBasis) (C.causalBase_subset hQZ) ρ =
      data.finiteMarginal (C.causalBase Q) center admitted
        (C.causalBase_subset_host hQV hactive)) :
    restrictState (H := H.siteBasis) hQZ (C.channel.mapState ρ) =
      data.finiteMarginal Q center admitted hQV := by
  rw [C.causal_factorization_state hQZ, hbase]
  exact data.causalChannel_on_data F C hQZ center admitted hQV hactive

/-- The concrete circuit produces a positive consistent output when every
queried reference has an enclosing active cone and the input has the required
causal-base marginal. There is no separate simulation or output-consistency
assumption. -/
theorem circuit_output_consistent {κ : Type*}
    (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z)
    (target : data.ReferenceBallFamily Z r κ) (hr : r ≤ R)
    (ρ : QState (Basis H.siteBasis Y))
    (center : κ → E) (admitted : ∀ i, Metric.ball (center i) R ⊆ U)
    (hQV : ∀ i, (data.referenceConstraints target hr).patch i ⊆
      H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball)
    (hactive : ∀ i, C.AllCausal ((data.referenceConstraints target hr).patch i)
      (fun j ↦ (data.configurationConstraints F).patch j ⊆
        H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball))
    (hbase : ∀ i,
      restrictState (H := H.siteBasis) (C.causalBase_subset (target.sites_available i)) ρ =
        data.finiteMarginal (C.causalBase ((data.referenceConstraints target hr).patch i))
          (center i) (admitted i) (C.causalBase_subset_host (hQV i) (hactive i))) :
    (data.referenceConstraints target hr).IsConsistent (C.channel.mapState ρ) := by
  intro i
  exact (data.circuit_output_eq_data F C (target.sites_available i)
    (center i) (admitted i) (hQV i) (hactive i) ρ (hbase i)).trans
      (data.referenceConstraints_eq_finiteMarginal target hr i
        (center i) (admitted i) (hQV i)).symm

end BallDataOn
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.Circuit.AllCausal.mono,
      ``ExtendibilityPaper.PatchCircuit.Circuit.causalBase_subset_host,
      ``ExtendibilityPaper.PatchCircuit.Circuit.causal_reconstruct,
      ``ExtendibilityPaper.BallDataOn.matchesCausal_data,
      ``ExtendibilityPaper.BallDataOn.causalChannel_on_data,
      ``ExtendibilityPaper.BallDataOn.circuit_output_eq_data,
      ``ExtendibilityPaper.BallDataOn.circuit_output_consistent] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
