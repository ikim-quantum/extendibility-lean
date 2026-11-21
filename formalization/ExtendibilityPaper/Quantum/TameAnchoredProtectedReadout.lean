import ExtendibilityPaper.Quantum.TameAnchoredProtectedGeometry
import ExtendibilityPaper.Quantum.TameNearbyProtectedChannel
import ExtendibilityPaper.Quantum.ProtectedInnerCollarReadout
import ExtendibilityPaper.Quantum.TameQuantumChart

/-!
# Protected collar readout of the existing anchored channels

Canonical source collar coordinates identify the joint readout with a fixed
base point. The same chosen macro channels and anchored comparisons preserve
that readout; the geometric neighborhood is chosen before the protected
boundary subset, its open source neighborhood, or the inward collar width.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameAnchoredProtectedReadout
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe Geometry.ProtectedInnerCollar
open TameStateFamily TameNearbyBidirectional TameAnchoredChannel ImmersedConstraints
open ProtectedInnerCollarReadout TameCoreReadout

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {hr : 0 < r} {hw : 8*r < R}

/-- Parameterwise source equality preserves the whole closed collar
marginal in one fixed base coordinate system, for the retained channel. -/
theorem channel_readout_eq_of_parameter (a : Anchor p hr hw) (data : BallDataOn H U R)
    (hrR : r ≤ R) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (q s : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (Ψ : QChannel (OriginalBasis (H := H) q.val) (Host (H := H) q.val hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data hrR q.val Ψ)
    (hcore : MacroCore.{u,v,w,uA} q.val Ψ)
    (base : Point b R) (K : Set N) {width : ℝ} (hwidth : width < R)
    (hqb : PhysicalAgreement q.val base K width) (hsb : PhysicalAgreement s.val base K width)
    (hparameter : ∀ z : Parameter K width,
      (a.embedding (H := H) q s).map
        (WorkingCollar.original b (3*r) (collarMap s.val K width z)) =
      WorkingCollar.original b (8*r) (collarMap q.val K width z))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) q.val))
    (hρ : ρ ∈ statesA data hr hw hrR q.val A) :
    ((readout H base s.val K hwidth hsb).ancilla A).mapState
      (((a.channel q s Ψ).ancilla A).mapState ρ) =
        ((readout H base q.val K hwidth hqb).ancilla A).mapState ρ := by
  let e := a.embedding (H := H) q s
  let hV := TameNearbyWitnessRestriction.visible_subset_host e hr (a.embedding_witness q s)
  let himage := embedded_region_image H e K hparameter
  let hsq := hsb.trans hqb.symm
  have h := TameNearbyProtectedChannel.originalSubsetReadout_comparison_ancilla_state
    q.val data hr hw hrR hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore e
    (region s.val K width) (region q.val K width) himage hV A ρ hρ
  rw [nearby_coordinates_eq H e K hwidth hparameter hsq himage] at h
  have hh := congrArg ((coordinates H q.val base K hwidth hqb).ancilla A).mapState h
  rw [readout, readout, QChannel.mapState_ancilla_comp, QChannel.mapState_ancilla_comp]
  have hcomp := coordinates_comp_ancilla_state H s.val q.val base K hwidth hsq hqb A
    (((originalSubsetReadout s.val (region s.val K width)).ancilla A).mapState
      (((a.channel q s Ψ).ancilla A).mapState ρ))
  exact hcomp.symm.trans hh

end ExtendibilityPaper.TameAnchoredProtectedReadout

namespace ExtendibilityPaper.TameQuantumChart.Chart
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe Geometry.ProtectedInnerCollar
open TameStateFamily TameNearbyBidirectional TameAnchoredChannel
open ProtectedInnerCollarReadout TameAnchoredProtectedReadout

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {hr : 0 < r} {hw : 8*r < R} {hrR : r ≤ R}
variable {data : BallDataOn H U R}

/-- One open neighborhood for the already chosen chart channels preserves
every stationary closed inner collar in fixed base coordinates. The
neighborhood is chosen before the base, protected subset, width, and spectator. -/
theorem exists_open_protected_readout (C : Chart.{u,v,w,uA} data hr hw hrR p)
    {micro : ℝ} (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    ∃ (V : Set (Point b R)) (_hV : IsOpen V) (_hp : p ∈ V) (hVa : V ⊆ C.anchor.domain),
      ∀ (base : Point b R) (K : Set N) (O : Set M) (hO : IsOpen O)
        (hKO : b.inclusion '' K ⊆ O) (_hpbase : EqOn p.f.map base.f.map O)
        (width : ℝ) (_hwidth0 : 0 ≤ width) (hwidth : width < R)
        (q s : BufferedPoint b R (8*r) U) (hqV : q.val ∈ V) (hsV : s.val ∈ V)
        (hqbase : EqOn q.val.f.map base.f.map O) (hsbase : EqOn s.val.f.map base.f.map O)
        (A : Type uA) [Fintype A] [DecidableEq A]
        (ρ : QState (A × OriginalBasis (H := H) q.val)),
        ρ ∈ statesA data hr hw hrR q.val A →
        ((readout H base s.val K hwidth
          (physicalAgreement_of_stationary s.val base K hwidth hO hKO hsbase)).ancilla A).mapState
          (((C.channel (hVa hqV) (hVa hsV)).ancilla A).mapState ρ) =
        ((readout H base q.val K hwidth
          (physicalAgreement_of_stationary q.val base K hwidth hO hKO hqbase)).ancilla A).mapState ρ := by
  obtain ⟨V,hV,hp,hVa,hfixed⟩ := C.anchor.exists_open_protected_embedding (H := H)
  refine ⟨V,hV,hp,hVa,?_⟩
  intro base K O hO hKO hpbase width hwidth0 hwidth q s hqV hsV hqbase hsbase A _ _ ρ hρ
  let q' : C.anchor.domain := ⟨q.val,hVa hqV⟩
  let s' : C.anchor.domain := ⟨s.val,hVa hsV⟩
  have hpq : EqOn p.f.map q.val.f.map O := fun x hx => (hpbase hx).trans (hqbase hx).symm
  have hps : EqOn p.f.map s.val.f.map O := fun x hx => (hpbase hx).trans (hsbase hx).symm
  have hparameter := (hfixed q' s' hqV hsV K O hO hKO hpq hps width hwidth0 hwidth).1
  exact channel_readout_eq_of_parameter C.anchor data hrR hmicro hsmall hscale hdata q' s'
    q.property (C.macroChannel q' q.property) (C.preserves q' q.property).2 (C.core q' q.property)
    base K hwidth
    (physicalAgreement_of_stationary q.val base K hwidth hO hKO hqbase)
    (physicalAgreement_of_stationary s.val base K hwidth hO hKO hsbase)
    hparameter A ρ hρ

end ExtendibilityPaper.TameQuantumChart.Chart

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameAnchoredProtectedReadout.channel_readout_eq_of_parameter,
      ``ExtendibilityPaper.TameQuantumChart.Chart.exists_open_protected_readout] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
