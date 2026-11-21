import ExtendibilityPaper.SectionNine.ReversePhysicalCutReadouts

/-! A full material face in the topological boundary gives the open
marking required by both cuts, including disconnected spherical faces. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry Set Topology Function
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [T2Space N]
theorem exists_mark_of_boundary_components (b : SmoothBoundary d M N)
    (v : C(RoundBall.Boundary d,M)) (inj : Injective v)
    (face : range v⊆range b.inclusion)
    (whole : ∀z, b.inclusion z∈range v → ∀x∈connectedComponent z,b.inclusion x∈range v) :
    ∃ j : RoundBall.Boundary d↪N, IsOpenEmbedding j ∧ ∀z,b.inclusion (j z)=v z := by
  let j (z : RoundBall.Boundary d) := (face (mem_range_self z)).choose
  have eq (z) : b.inclusion (j z)=v z := (face (mem_range_self z)).choose_spec
  have jinj : Injective j := fun x y h => inj ((eq x).symm.trans ((congrArg b.inclusion h).trans (eq y)))
  have jc : Continuous j := b.embedding.continuous_iff.mpr (show Continuous (b.inclusion ∘ j) from
    (show b.inclusion ∘ j=v from funext eq) ▸ v.continuous)
  have jr : range j=b.inclusion ⁻¹' range v := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n,(eq n).symm⟩
    · rintro ⟨n,h⟩
      exact ⟨n,b.embedding.injective ((eq n).trans h)⟩
  let : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (Ambient (d-1)) N
  refine ⟨⟨j,jinj⟩,⟨(jc.isClosedEmbedding jinj).isEmbedding,?_⟩,eq⟩
  change IsOpen (range j)
  rw [jr]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (whole z hz)
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_mark_of_boundary_components do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
