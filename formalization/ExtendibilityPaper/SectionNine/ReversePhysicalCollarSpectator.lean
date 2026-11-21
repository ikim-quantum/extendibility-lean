import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery
import ExtendibilityPaper.Quantum.BoundaryGluing
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla
import ExtendibilityPaper.Quantum.FiniteSystemAncilla

/-! Keep a physical exterior collar in the purifier by moving its actual
sites from a positive full glued witness into the spectator. No second
copy of the collar is introduced. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {W N V O : Finset Ω} (P : Type*) [Fintype P] [DecidableEq P]

/-- Keep the old exterior sites jointly with the external purifier. -/
def withOuterSites (ho : O⊆W) (hn : N⊆W) (d : Disjoint O N) (ρ : QState (P × Basis H W)) :
    QState ((P × Basis H O) × Basis H N) :=
  relabel (unionSplitAncilla P d) (((restriction (H:=H) (Finset.union_subset ho hn)).ancilla P).mapState ρ)

theorem withOuterSites_restrict (ho : O⊆W) (hn : N⊆W) (d : Disjoint O N) (hv : V⊆N)
    (ρ : QState (P × Basis H W)) :
    ((restriction (H:=H) hv).ancilla (P×Basis H O)).mapState (withOuterSites H P ho hn d ρ) =
    withOuterSites H P ho (hv.trans hn) (d.mono_right hv) ρ := by
  let μ := ((restriction (H:=H) (Finset.union_subset ho hn)).ancilla P).mapState ρ
  have h : ((restriction (H:=H) hv).ancilla (P×Basis H O)).mapState (relabel (unionSplitAncilla P d) μ) =
      relabel (unionSplitAncilla P (d.mono_right hv))
        (((restriction (H:=H) (Finset.union_subset_union (Finset.Subset.refl O) hv)).ancilla P).mapState μ) :=
    QState.ext ((restriction_union_subregion_ancilla (H:=H) P d hv μ.val).symm)
  apply h.trans
  apply congrArg (relabel (unionSplitAncilla P (d.mono_right hv)))
  exact restriction_comp_ancilla_state P _ _ ρ

theorem withOuterSites_marginal (ho : O⊆W) (hn : N⊆W) (d : Disjoint O N)
    (ρ : QState (P × Basis H W)) :
    Source.ptQ (P×Basis H O) (withOuterSites H P ho hn d ρ) = restrictState hn (Source.ptQ P ρ) := by
  apply QState.ext
  let μ := ((restriction (H:=H) (Finset.union_subset ho hn)).ancilla P).mapState ρ
  apply (unionSplitAncilla_marginal P d μ.val).trans
  change (restriction (H:=H) Finset.subset_union_right).toLinearMap
    (partialTraceLeft (((restriction (H:=H) (Finset.union_subset ho hn)).ancilla P).toLinearMap ρ.val)) = _
  rw [ancilla_traceLeft,restriction_comp]
  rfl

theorem withOuterSites_of_restrict {K : Finset Ω} (hKW : K⊆W) (ho : O⊆K) (hn : N⊆K)
    (d : Disjoint O N) (ρ : QState (P×Basis H W)) :
    withOuterSites H P ho hn d (((restriction hKW).ancilla P).mapState ρ) =
    withOuterSites H P (ho.trans hKW) (hn.trans hKW) d ρ := by
  apply congrArg (relabel (unionSplitAncilla P d))
  exact restriction_comp_ancilla_state P _ _ _

/-- For a finite purification window, the whole exterior collar can be
absorbed into the purifier while preserving every remaining joint readout. -/
theorem withOuterSites_regroup (hNW : N⊆W) (hVN : V⊆N) (ρ : QState (P×Basis H W)) :
    withOuterSites H P (Finset.sdiff_subset (s:=W) (t:=N)) (hVN.trans hNW)
      (DoubledFiniteSourceRecovery.exterior_disjoint hVN) ρ =
      ((restriction (H:=H) hVN).ancilla (P×Basis H (W \ N))).mapState
        (relabel (FiniteSystem.regroup P hNW) ρ) :=
  QState.ext (DoubledFiniteSourceRecovery.regroup_joint_restriction P hNW hVN ρ.val)

section Source
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {G : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source G X) {U : Set E} {D N V O : Set X} {R r : ℝ}
  (data : BallDataOn G U R) (hr : r≤R)

theorem promoted_positive_witness (ho : O⊆D) (hn : N⊆D) (dis : Disjoint O N) (hv : V⊆N)
    (ρ : QState (P×s.RegionBasis D)) (hρ : IsConsistentOn s data D r hr (Source.ptQ P ρ)) :
    let d : Disjoint (s.regionSites O) (s.regionSites N) := Finset.disjoint_left.mpr fun i h k =>
      Set.disjoint_left.mp dis ((s.mem_regionSites _ i).mp h) ((s.mem_regionSites _ i).mp k)
    withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono (hv.trans hn))
      (d.mono_right (s.regionSites_mono hv)) ρ ∈
      (constraints s data N r hr).informationConvexWithAncilla (P×s.RegionBasis O) (s.regionSites_mono hv) := by
  intro d
  let Z := P×s.RegionBasis O
  let ω := withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hn) d ρ
  have heq := withOuterSites_marginal s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hn) d ρ
  have ok := IsConsistentOn.restrict s data hρ hn
  have hω : IsConsistentOn s data N r hr (Source.ptQ Z ω) :=
    (congrArg (IsConsistentOn s data N r hr) heq).mpr ok
  have hm : ((s.restriction hv).ancilla Z).mapState ω ∈
      (constraints s data N r hr).informationConvexWithAncilla Z (s.regionSites_mono hv) :=
    ⟨ω,hω,rfl⟩
  have hout := withOuterSites_restrict s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hn) d
    (s.regionSites_mono hv) ρ
  exact hout ▸ hm
/-- The collar in an expanded visible arm can be moved into the spectator
starting from Section 8's positive information-convex conclusion. -/
theorem promote_glued_visible {U₀ : Set X} (hUW : U₀⊆D) (ho : O⊆U₀) (hvU : V⊆U₀)
    (hn : N⊆D) (dis : Disjoint O N) (hv : V⊆N)
    (γ : QState (P×s.RegionBasis U₀))
    (hγ : γ∈(constraints s data D r hr).informationConvexWithAncilla P (s.regionSites_mono hUW)) :
    let d : Disjoint (s.regionSites O) (s.regionSites N) := Finset.disjoint_left.mpr fun i h k =>
      Set.disjoint_left.mp dis ((s.mem_regionSites _ i).mp h) ((s.mem_regionSites _ i).mp k)
    withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hvU)
      (d.mono_right (s.regionSites_mono hv)) γ ∈
      (constraints s data N r hr).informationConvexWithAncilla (P×s.RegionBasis O) (s.regionSites_mono hv) := by
  intro d
  obtain ⟨ρ,hρ,rfl⟩ := hγ
  have hs := promoted_positive_witness P s data hr (ho.trans hUW) hn dis hv ρ hρ
  have he := withOuterSites_of_restrict s.localBasis P (s.regionSites_mono hUW) (s.regionSites_mono ho)
    (s.regionSites_mono hvU) (d.mono_right (s.regionSites_mono hv)) ρ
  exact he.symm ▸ hs

end Source
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.promote_glued_visible,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.withOuterSites_regroup] do
   for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
