import ExtendibilityPaper.Quantum.BallLayer
import ExtendibilityPaper.Quantum.PatchCausalHost
import ExtendibilityPaper.Geometry.TameGrowthCausalPullback

/-!
# Local-data simulation of the actual parallel recovery circuit

Raw compatible ball data determine every active reference inside one admitted
data ball. This reconstructs each target marginal through the circuit's actual
causal channel. An arbitrary positive input therefore produces a positive
consistent output once its actual causal bases agree with these local data.
No separate causal-factorization or output-consistency hypothesis is used.
-/
noncomputable section
namespace ExtendibilityPaper.BallCircuit.LayerCircuit
open FiniteSystem PatchCircuit
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
  {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R r : ℝ}
  {data : BallDataOn H U R} {W Y Z Q V : Finset H.Site}
  {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} {ι : Type*}
  {F : data.ConfigurationFamily W Λ ι}

theorem causal_factorization_state (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z) (ρ : QState (Basis H.siteBasis Y)) :
    restrictState (H := H.siteBasis) hQZ ((c.channel hdata).mapState ρ) =
      (c.causalChannel hdata hQZ).mapState
        (restrictState (H := H.siteBasis) (c.causalBase_subset hdata hQZ) ρ) := by
  apply QState.ext
  exact c.causal_factorization hdata hQZ ρ.val

theorem causalBase_subset_host (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQV : Q ⊆ V)
    (hactive : (c.toPlan hdata).AllCausal Q
      (fun i ↦ (data.configurationConstraints F).patch i ⊆ V)) :
    c.causalBase hdata Q ⊆ V :=
  (c.toPlan hdata).causalBase_subset_host hQV hactive

/-- Full overlap compatibility supplies all active reference equations from
one admitted ball, even when the circuit's full source lies outside it. -/
theorem matchesCausal_data (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (center : E) (admitted : Metric.ball center R ⊆ U)
    (hactive : (c.toPlan hdata).AllCausal Q
      (fun i ↦ (data.configurationConstraints F).patch i ⊆
        H.regionSites (Metric.ball center R) Metric.isBounded_ball)) :
    (c.toPlan hdata).MatchesCausal Q (data.state center admitted) := by
  apply LayerPlan.Sequence.AllCausal.mono _ hactive
  intro i hi
  exact ⟨hi, data.finiteMarginal_independent _ center (F.center i) admitted
    (F.data_admitted i) hi (F.enclosed i)⟩

/-- Local reconstruction is performed by the same physical causal channel
already extracted from the actual parallel recovery circuit. -/
theorem causalChannel_on_data (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQZ : Q ⊆ Z) (center : E) (admitted : Metric.ball center R ⊆ U)
    (hQV : Q ⊆ H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (hactive : (c.toPlan hdata).AllCausal Q
      (fun i ↦ (data.configurationConstraints F).patch i ⊆
        H.regionSites (Metric.ball center R) Metric.isBounded_ball)) :
    (c.causalChannel hdata hQZ).mapState
      (data.finiteMarginal (c.causalBase hdata Q) center admitted
        (c.causalBase_subset_host hdata hQV hactive)) =
      data.finiteMarginal Q center admitted hQV :=
  (c.toPlan hdata).causal_reconstruct hQZ (data.state center admitted) hQV
    (c.matchesCausal_data hdata center admitted hactive)

theorem output_eq_data (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQZ : Q ⊆ Z) (center : E) (admitted : Metric.ball center R ⊆ U)
    (hQV : Q ⊆ H.regionSites (Metric.ball center R) Metric.isBounded_ball)
    (hactive : (c.toPlan hdata).AllCausal Q
      (fun i ↦ (data.configurationConstraints F).patch i ⊆
        H.regionSites (Metric.ball center R) Metric.isBounded_ball))
    (ρ : QState (Basis H.siteBasis Y))
    (hbase : restrictState (H := H.siteBasis) (c.causalBase_subset hdata hQZ) ρ =
      data.finiteMarginal (c.causalBase hdata Q) center admitted
        (c.causalBase_subset_host hdata hQV hactive)) :
    restrictState (H := H.siteBasis) hQZ ((c.channel hdata).mapState ρ) =
      data.finiteMarginal Q center admitted hQV := by
  rw [c.causal_factorization_state hdata hQZ, hbase]
  exact c.causalChannel_on_data hdata hQZ center admitted hQV hactive

/-- The actual circuit produces a positive state satisfying all target
references from local base agreement and active-patch enclosures. -/
theorem output_consistent {κ : Type*} (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (target : data.ReferenceBallFamily Z r κ) (hr : r ≤ R)
    (ρ : QState (Basis H.siteBasis Y))
    (center : κ → E) (admitted : ∀ i, Metric.ball (center i) R ⊆ U)
    (hQV : ∀ i, (data.referenceConstraints target hr).patch i ⊆
      H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball)
    (hactive : ∀ i, (c.toPlan hdata).AllCausal ((data.referenceConstraints target hr).patch i)
      (fun j ↦ (data.configurationConstraints F).patch j ⊆
        H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball))
    (hbase : ∀ i,
      restrictState (H := H.siteBasis) (c.causalBase_subset hdata (target.sites_available i)) ρ =
        data.finiteMarginal (c.causalBase hdata ((data.referenceConstraints target hr).patch i))
          (center i) (admitted i) (c.causalBase_subset_host hdata (hQV i) (hactive i))) :
    (data.referenceConstraints target hr).IsConsistent ((c.channel hdata).mapState ρ) := by
  intro i
  exact (c.output_eq_data hdata (target.sites_available i)
    (center i) (admitted i) (hQV i) (hactive i) ρ (hbase i)).trans
      (data.referenceConstraints_eq_finiteMarginal target hr i
        (center i) (admitted i) (hQV i)).symm

/-- Enclosing the original parallel geometric cone provides every active
support hypothesis; its depth is unaffected by gate serialization. -/
theorem allCausal_supports_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (hcone : c.geometric.cone Q ⊆ (V : Set H.Site)) :
    (c.toPlan hdata).AllCausal Q (fun i ↦ (data.configurationConstraints F).patch i ⊆ V) := by
  apply (c.toPlan hdata).allCausal_supports_subset_host
  simpa only [toPlan_geometric] using hcone

theorem target_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hcone : c.geometric.cone Q ⊆ (V : Set H.Site)) : Q ⊆ V :=
  fun _ hx ↦ hcone (c.geometric.subset_cone Q hx)

theorem causalBase_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (hcone : c.geometric.cone Q ⊆ (V : Set H.Site)) :
    c.causalBase hdata Q ⊆ V :=
  fun _ hx ↦ hcone (c.causalBase_subset_cone hdata Q hx)

theorem output_eq_data_of_cone (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQZ : Q ⊆ Z) (center : E) (admitted : Metric.ball center R ⊆ U)
    (hcone : c.geometric.cone Q ⊆
      (H.regionSites (Metric.ball center R) Metric.isBounded_ball : Set H.Site))
    (ρ : QState (Basis H.siteBasis Y))
    (hbase : restrictState (H := H.siteBasis) (c.causalBase_subset hdata hQZ) ρ =
      data.finiteMarginal (c.causalBase hdata Q) center admitted
        (c.causalBase_subset_host_of_cone hdata hcone)) :
    restrictState (H := H.siteBasis) hQZ ((c.channel hdata).mapState ρ) =
      data.finiteMarginal Q center admitted (c.target_subset_host_of_cone hcone) :=
  c.output_eq_data hdata hQZ center admitted (c.target_subset_host_of_cone hcone)
    (c.allCausal_supports_subset_host_of_cone hdata hcone) ρ hbase

theorem output_consistent_of_cones {κ : Type*} (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (target : data.ReferenceBallFamily Z r κ) (hr : r ≤ R)
    (ρ : QState (Basis H.siteBasis Y))
    (center : κ → E) (admitted : ∀ i, Metric.ball (center i) R ⊆ U)
    (hcone : ∀ i, c.geometric.cone ((data.referenceConstraints target hr).patch i) ⊆
      (H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball : Set H.Site))
    (hbase : ∀ i,
      restrictState (H := H.siteBasis) (c.causalBase_subset hdata (target.sites_available i)) ρ =
        data.finiteMarginal (c.causalBase hdata ((data.referenceConstraints target hr).patch i))
          (center i) (admitted i) (c.causalBase_subset_host_of_cone hdata (hcone i))) :
    (data.referenceConstraints target hr).IsConsistent ((c.channel hdata).mapState ρ) :=
  c.output_consistent hdata target hr ρ center admitted
    (fun i ↦ c.target_subset_host_of_cone (hcone i))
    (fun i ↦ c.allCausal_supports_subset_host_of_cone hdata (hcone i)) hbase

/-- A physical-coordinate cone enclosure bounds all site labels in the cone.
The physical-coordinate map need not be injective. -/
theorem cone_subset_dataBall_of_physical (c : LayerCircuit F Y Z)
    (physical : Geometry.Circuit E)
    (hmap : Geometry.Circuit.SupportsMap H.position c.geometric physical)
    (center : E)
    (hphysical : physical.cone (H.position '' (Q : Set H.Site)) ⊆ Metric.ball center R) :
    c.geometric.cone Q ⊆
      (H.regionSites (Metric.ball center R) Metric.isBounded_ball : Set H.Site) := by
  intro x hx
  apply (H.mem_regionSites _ _ x).mpr
  exact hphysical (hmap.image_cone_subset Q ⟨x, hx, rfl⟩)

theorem output_consistent_of_physical_cones {κ : Type*} (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) (target : data.ReferenceBallFamily Z r κ) (hr : r ≤ R)
    (physical : Geometry.Circuit E)
    (hmap : Geometry.Circuit.SupportsMap H.position c.geometric physical)
    (ρ : QState (Basis H.siteBasis Y))
    (center : κ → E) (admitted : ∀ i, Metric.ball (center i) R ⊆ U)
    (hphysical : ∀ i, physical.cone
      (H.position '' ((data.referenceConstraints target hr).patch i : Set H.Site)) ⊆
        Metric.ball (center i) R)
    (hbase : ∀ i,
      restrictState (H := H.siteBasis) (c.causalBase_subset hdata (target.sites_available i)) ρ =
        data.finiteMarginal (c.causalBase hdata ((data.referenceConstraints target hr).patch i))
          (center i) (admitted i) (c.causalBase_subset_host_of_cone hdata
            (c.cone_subset_dataBall_of_physical physical hmap (center i) (hphysical i)))) :
    (data.referenceConstraints target hr).IsConsistent ((c.channel hdata).mapState ρ) :=
  c.output_consistent_of_cones hdata target hr ρ center admitted
    (fun i ↦ c.cone_subset_dataBall_of_physical physical hmap (center i) (hphysical i)) hbase

end ExtendibilityPaper.BallCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallCircuit.LayerCircuit.causal_factorization_state,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.matchesCausal_data,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.causalChannel_on_data,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.output_eq_data,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.output_consistent,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.output_eq_data_of_cone,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.output_consistent_of_cones,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.cone_subset_dataBall_of_physical,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.output_consistent_of_physical_cones] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
