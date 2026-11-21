import ExtendibilityPaper.Geometry.TameGrowthCompletionAdmission
import ExtendibilityPaper.Geometry.SelectedWitness
import Mathlib.Topology.Connected.Clopen

/-! Entire admitted physical-ball branches stay in one clopen boundary
component. This concerns the actual continuous branch into boundary × depth,
not just a gate support and not the complete physical preimage of a ball. -/
noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : Type*} [TopologicalSpace N] {c : E} {radius : ℝ}

/-- Convexity of the physical ball and continuity of its actual source
branch force the entire branch into one side of a clopen boundary subset. -/
theorem ballBranch_clopen_dichotomy (branch : ball c radius → N × ℝ)
    (hb : Continuous branch) {K : Set N} (hK : IsClopen K) :
    range branch ⊆ Prod.fst ⁻¹' K ∨ Disjoint (range branch) (Prod.fst ⁻¹' K) := by
  have hp : IsPreconnected (range branch) := by
    have : PreconnectedSpace (ball c radius) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball c radius).isPreconnected
    exact isPreconnected_range hb
  have hC : IsClopen (Prod.fst ⁻¹' K : Set (N × ℝ)) := hK.preimage continuous_fst
  by_cases h : (range branch ∩ Prod.fst ⁻¹' K).Nonempty
  · exact Or.inl (hp.subset_isClopen hC h)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- One point of a retained nonempty gate determines the side of the whole
admitted branch. No branch-confinement hypothesis is assumed. -/
theorem ballBranch_disjoint_of_gate (branch : ball c radius → N × ℝ)
    (hb : Continuous branch) {K : Set N} (hK : IsClopen K)
    (g : Gate (N × ℝ)) (hmem : g.support.Nonempty)
    (hbranch : g.support ⊆ range branch) (hkeep : Disjoint g.support (Prod.fst ⁻¹' K)) :
    Disjoint (range branch) (Prod.fst ⁻¹' K) := by
  rcases ballBranch_clopen_dichotomy branch hb hK with h | h
  · obtain ⟨x,hx⟩ := hmem
    exact (Set.disjoint_left.mp hkeep hx (h (hbranch hx))).elim
  · exact h

/-- Admission supplies nonemptiness through its physical support center;
this avoids an extra nonempty-support assumption for actual recipe gates. -/
theorem admittedBallBranch_disjoint (branch : ball c radius → N × ℝ)
    (hb : IsOpenEmbedding branch) {K : Set N} (hK : IsClopen K)
    (g : Gate (N × ℝ)) (physical : N × ℝ → E) (physicalGate : Gate E)
    (himage : g.image physical = physicalGate) (hcenter : c ∈ physicalGate.support)
    (hbranch : g.support ⊆ range branch) (hkeep : Disjoint g.support (Prod.fst ⁻¹' K)) :
    Disjoint (range branch) (Prod.fst ⁻¹' K) := by
  have hcenter' : c ∈ physical '' g.support := by
    change c ∈ (g.image physical).support
    rwa [himage]
  obtain ⟨x,hx,_⟩ := hcenter'
  exact ballBranch_disjoint_of_gate branch hb.continuous hK g ⟨x,hx⟩ hbranch hkeep

namespace WorkingCollar
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Moving boundary labels and the actual strict exterior height bound put
all completed branch points in the selected witness, including the full ball. -/
theorem completeSourceBranch_subset_selected
    (u : f.InnerNormalCollar normal R) (a b w : ℝ)
    {c : Ambient d} {radius : ℝ} (branch : ball c radius → N × ℝ)
    (hband : ∀z, (branch z).2 ∈ Icc (-b) a) {K : Set N}
    (hmove : Disjoint (range branch) (Prod.fst ⁻¹' K))
    (hheight : ∀z, (branch z).2 < w) :
    range (completeSourceBranch u a b branch hband) ⊆ selectedWitnessRegion f.boundary a K w := by
  rintro _ ⟨z,rfl⟩
  have hn : (branch z).1 ∉ K := fun hk => Set.disjoint_left.mp hmove ⟨z,rfl⟩ hk
  change signedChart u a b (outwardToSigned a b ((branch z).1,⟨(branch z).2,hband z⟩)) ∈ _
  by_cases ht : (branch z).2 ≤ 0
  · rw [signedChart_of_nonneg u a b _ (show 0 ≤ -(branch z).2 by linarith)]
    exact original_mem_selectedWitnessRegion _ _ _ _ _
  · rw [signedChart_of_nonpos u a b _ (show -(branch z).2 ≤ 0 by linarith)]
    apply (outer_mem_selectedWitnessRegion_iff _ _ _ _ _).mpr
    exact Or.inr ⟨hn,show -w < -(branch z).2 from neg_lt_neg (hheight z)⟩

/-- The actual admitted moving gate has its entire chosen reference ball
inside the selected witness. Neither the branch nor the gate is clipped. -/
theorem admitted_completeSourceBranch_subset_selected
    (u : f.InnerNormalCollar normal R) (a b w : ℝ)
    {c : Ambient d} {radius : ℝ} (branch : ball c radius → N × ℝ)
    (hb : IsOpenEmbedding branch) (hband : ∀z, (branch z).2 ∈ Icc (-b) a)
    {K : Set N} (hK : IsClopen K)
    (g : Gate (N × ℝ)) (physicalGate : Gate (Ambient d))
    (himage : g.image (f.sourceOffsetMap normal) = physicalGate)
    (hcenter : c ∈ physicalGate.support) (hbranch : g.support ⊆ range branch)
    (hkeep : Disjoint g.support (Prod.fst ⁻¹' K)) (hheight : ∀z, (branch z).2 < w) :
    range (completeSourceBranch u a b branch hband) ⊆ selectedWitnessRegion f.boundary a K w :=
  completeSourceBranch_subset_selected u a b w branch hband
    (admittedBallBranch_disjoint branch hb hK g (f.sourceOffsetMap normal) physicalGate
      himage hcenter hbranch hkeep) hheight

end WorkingCollar
end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ballBranch_clopen_dichotomy,
      ``ExtendibilityPaper.Geometry.admittedBallBranch_disjoint,
      ``ExtendibilityPaper.Geometry.WorkingCollar.admitted_completeSourceBranch_subset_selected] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
