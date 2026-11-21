import ExtendibilityPaper.Quantum.TameMacroRecovery
import ExtendibilityPaper.Geometry.TameGrowthSelectedCompletion

/-! Actual source cuts retaining all fixed boundary components. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedMacroRecovery
open Geometry Geometry.TameParameterSpace Geometry.WorkingCollar

universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Moving components use the indicated cut; fixed components retain the original source. -/
def cut (p : Point b R) (a : ℝ) (K : Set N) (t : ℝ) : Set (Completion b a) :=
  p.boundary_eq ▸ selectedCut p.collar a a K t

theorem cut_mono (p : Point b R) (a : ℝ) (K : Set N) : Monotone (cut p a K) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact selectedCut_mono hu.some a a K

@[simp] theorem cut_zero (p : Point b R) {a : ℝ} (ha : 0 ≤ a) (K : Set N) :
    cut p a K 0 = visibleRegion b a := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact selectedCut_zero hu.some a a ha K

theorem cut_subset_visible (p : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (K : Set N) {t : ℝ} (ht : t ≤ 0) : cut p a K t ⊆ visibleRegion b a := by
  rw [← cut_zero p ha K]
  exact cut_mono p a K ht

theorem visible_subset_cut (p : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (K : Set N) {t : ℝ} (ht : 0 ≤ t) : visibleRegion b a ⊆ cut p a K t := by
  rw [← cut_zero p ha K]
  exact cut_mono p a K ht

theorem cut_subset_selectedWitness (p : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (K : Set N) {t w : ℝ} (ht : 0 ≤ t) (htw : t < w) :
    cut p a K t ⊆ selectedWitnessRegion b a K w := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact selectedCut_subset_selectedWitnessRegion hu.some a a ha K ht htw

theorem initial_cut_subset_witness (p : Point b R) (K : Set N) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) K (-2*r) ⊆ selectedWitnessRegion b (8*r) K (2*r) :=
  (cut_subset_visible p (by positivity) K (by linarith)).trans
    (visibleRegion_subset_selectedWitnessRegion b (8*r) K (2*r))

theorem positive_cut_subset_full_cut (p : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (K : Set N) {t : ℝ} (ht : 0 ≤ t) :
    cut p a K t ⊆ TameMacroRecovery.cut p a t := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  rintro z (⟨hz,_⟩ | ⟨hz,_⟩)
  · exact hz
  · exact (cutRegion_zero hu.some a a ha ▸ cutRegion_mono hu.some a a ht) hz

/-- The grown moving cut contains the selected strict witness in the same source coordinates. -/
theorem selectedWitness_subset_cut (p : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (haR : a < R) (K : Set N) {w t : ℝ} (ht : 0 ≤ t) (hwt : w ≤ t) :
    selectedWitnessRegion b a K w ⊆ cut p a K t := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  rintro z (hz | ⟨q,hq,rfl⟩)
  · exact visibleRegion_subset_selectedCut hu.some a a ha K ht hz
  · change outer f.boundary a q ∈ selectedCut hu.some a a K t
    rw [selectedCut_eq_placed hu.some a a ha haR]
    let v : OutwardBand N a a := (q.1, ⟨-q.2.val, by
      constructor <;> linarith [q.2.property.1,q.2.property.2]⟩)
    refine Or.inr ⟨v,Or.inl ⟨?_,hq.1⟩,?_⟩
    · change -q.2.val ≤ t
      linarith [hq.2]
    · rw [outwardPlacement, signedChart_of_nonpos hu.some a a _ (by
        change -(-q.2.val) ≤ 0
        simpa only [neg_neg] using q.2.property.2)]
      apply congrArg (outer f.boundary a)
      exact Prod.ext rfl (Subtype.ext (neg_neg _))

end ExtendibilityPaper.TameSelectedMacroRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedMacroRecovery.cut_zero,
      ``ExtendibilityPaper.TameSelectedMacroRecovery.initial_cut_subset_witness,
      ``ExtendibilityPaper.TameSelectedMacroRecovery.positive_cut_subset_full_cut,
      ``ExtendibilityPaper.TameSelectedMacroRecovery.selectedWitness_subset_cut] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
