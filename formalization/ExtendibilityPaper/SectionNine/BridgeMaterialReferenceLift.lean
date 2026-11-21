import ExtendibilityPaper.SectionNine.BridgeReferencePunctured
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping

/-! Recover the smooth structure of a *given* immersed material source from
the physical maps on the three reference pieces. Only the two cutting
faces need two-sided physical data. Elsewhere one sheet suffices, even at
an exterior boundary point or at a hole. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry ThreeDiskReference

variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
local notation "V" => Ambient d

/-- The physical immersion agrees near the material point with an ordinary
regular ambient map evaluated on its continuous reference position. -/
def HasPhysicalReadout (g : ImmersedRegion d M N) (j : M → V) (x : M) : Prop :=
  ∃ k : V → V, ContDiffAt ℝ ∞ k (j x) ∧ RegularAt k (j x) ∧ k ∘ j =ᶠ[𝓝 x] g.map

theorem smooth_regular_of_physical_readout (g : ImmersedRegion d M N) {j : M → V} {x : M}
    (cj : ContinuousAt j x) (readout : HasPhysicalReadout g j x) :
    ContMDiffAt (𝓡∂ d) (𝓡 d) ∞ j x ∧ Injective (mfderiv (𝓡∂ d) (𝓡 d) j x) := by
  obtain ⟨k,sk,rk,eq⟩ := readout
  let L := ((fderiv ℝ k (j x)).toLinearMap.linearEquivOfInjective rk.injective_fderiv rfl).toContinuousLinearEquiv
  have dk : HasFDerivAt k L.toContinuousLinearMap (j x) := rk.differentiableAt.hasFDerivAt
  let e := sk.toOpenPartialHomeomorph k dk (by simp)
  have src : j x ∈ e.source := sk.mem_toOpenPartialHomeomorph_source dk (by simp)
  have inv : j =ᶠ[𝓝 x] e.symm ∘ g.map := by
    filter_upwards [cj.eventually (e.open_source.mem_nhds src),eq] with y hy ky
    exact (e.left_inv hy).symm.trans (congrArg e.symm ky)
  have ske : ContDiffAt ℝ ∞ e.symm (k (j x)) := sk.to_localInverse dk (by simp)
  have atx : k (j x) = g.map x := eq.self_of_nhds
  rw [atx] at ske
  have sj := (ske.contMDiffAt.comp x g.map.contMDiff.contMDiffAt).congr_of_eventuallyEq inv
  refine ⟨sj,?_⟩
  have dg := g.differential_injective x
  have chain : mfderiv (𝓡∂ d) (𝓡 d) (k ∘ j) x = mfderiv (𝓡∂ d) (𝓡 d) g.map x := eq.mfderiv_eq
  rw [←chain,mfderiv_comp x
    (sk.contMDiffAt.mdifferentiableAt (by simp)) (sj.mdifferentiableAt (by simp))] at dg
  exact fun a b h => dg (congrArg (mfderiv (𝓡 d) (𝓡 d) k (j x)) h)

private theorem one_sheet_readout (g : ImmersedRegion d M N) {j : M → V} {x : M}
    {P : Set V} {u k : V → V} (one : ∀ᶠ y in 𝓝 x, j y ∈ P)
    (su : ContDiffAt ℝ ∞ u (j x)) (ru : RegularAt u (j x))
    (sk : ContDiffAt ℝ ∞ k (u (j x))) (rk : RegularAt k (u (j x)))
    (eq : ∀ y, j y ∈ P → k (u (j y)) = g.map y) : HasPhysicalReadout g j x :=
  ⟨k ∘ u,sk.comp _ su,rk.comp ru,one.mono (fun y hy => eq y hy)⟩

/-- Single-sheet tests are stated in the unfolded end and middle disks.
On the two cutting faces the physical expression must agree on a whole
material neighborhood; the material map may have other sheets at the
same physical location. -/
theorem physical_readout_from_three_pieces (g : ImmersedRegion d M N) {p : V} (hp : ‖p‖=1)
    {j : M → V} (cj : Continuous j) (jb : ∀ x, j x ∈ closedBall (0:V) 1)
    (k₀ kₘ k₁ : V → V)
    (end₀ : ∀ x, j x ∈ end0 p → k₀ (unfoldEnd0 p (j x)) = g.map x)
    (middle : ∀ x, j x ∈ mid p → kₘ (unfoldMid p (j x)) = g.map x)
    (end₁ : ∀ x, j x ∈ end1 p → k₁ (unfoldEnd1 p (j x)) = g.map x)
    (regular₀ : ∀ x, j x ∈ end0 p → j x ∉ face0 p →
      ContDiffAt ℝ ∞ k₀ (unfoldEnd0 p (j x)) ∧ RegularAt k₀ (unfoldEnd0 p (j x)))
    (regularₘ : ∀ x, j x ∈ mid p → j x ∉ face0 p → j x ∉ face1 p →
      ContDiffAt ℝ ∞ kₘ (unfoldMid p (j x)) ∧ RegularAt kₘ (unfoldMid p (j x)))
    (regular₁ : ∀ x, j x ∈ end1 p → j x ∉ face1 p →
      ContDiffAt ℝ ∞ k₁ (unfoldEnd1 p (j x)) ∧ RegularAt k₁ (unfoldEnd1 p (j x)))
    (seams : ∀ x, j x ∈ face0 p ∪ face1 p → HasPhysicalReadout g j x) :
    ∀ x, HasPhysicalReadout g j x := by
  intro x
  by_cases cut : j x ∈ face0 p ∪ face1 p
  · exact seams x cut
  have n₀ : j x ∉ face0 p := fun h => cut (Or.inl h)
  have n₁ : j x ∉ face1 p := fun h => cut (Or.inr h)
  have nr₀ : j x ∉ rim p := fun h => n₀ ⟨h.1.le,h.2⟩
  have nr₁ : j x ∉ rim1 p := fun h => n₁ ⟨h.1,h.2.2⟩
  have cover (y : M) : (j y ∈ end0 p ∨ j y ∈ mid p) ∨ j y ∈ end1 p := by
    simpa only [←pieces_cover (p:=p),mem_union] using jb y
  have away {S : Set V} (cl : IsClosed S) (out : j x ∉ S) : ∀ᶠ y in 𝓝 x, j y ∉ S :=
    cj.continuousAt.eventually (cl.isOpen_compl.mem_nhds out)
  have cross₀ : ¬(j x ∈ mid p ∧ j x ∈ end0 p) := fun h => n₀ (mid_inter_end0 hp ▸ h)
  have cross₁ : ¬(j x ∈ mid p ∧ j x ∈ end1 p) := fun h => n₁ (mid_inter_end1 (p:=p) ▸ h)
  have separate {v : V} (h₀ : v ∈ end0 p) (h₁ : v ∈ end1 p) : False :=
    Set.disjoint_left.mp (end0_disjoint_end1 hp) h₀ h₁
  rcases cover x with (h|h)|h
  · have only₀ : ∀ᶠ y in 𝓝 x, j y ∈ end0 p := by
      filter_upwards [away (isCompact_mid hp).isClosed (fun hm => cross₀ ⟨hm,h⟩),
        away (isCompact_end1 hp).isClosed (separate h)] with y hm he
      exact ((cover y).resolve_right he).resolve_right hm
    exact one_sheet_readout g only₀ (contDiffAt_unfoldEnd0 hp h) (unfoldEnd0_regularAt hp h nr₀)
      (regular₀ x h n₀).1 (regular₀ x h n₀).2 end₀
  · have onlyₘ : ∀ᶠ y in 𝓝 x, j y ∈ mid p := by
      filter_upwards [away isCompact_end0.isClosed (fun he => cross₀ ⟨h,he⟩),
        away (isCompact_end1 hp).isClosed (fun he => cross₁ ⟨h,he⟩)] with y h0 h1
      exact ((cover y).resolve_right h1).resolve_left h0
    exact one_sheet_readout g onlyₘ (contDiffAt_unfoldMid hp h) (unfoldMid_regularAt hp h nr₀ nr₁)
      (regularₘ x h n₀ n₁).1 (regularₘ x h n₀ n₁).2 middle
  · have only₁ : ∀ᶠ y in 𝓝 x, j y ∈ end1 p := by
      filter_upwards [away isCompact_end0.isClosed (fun he => separate he h),
        away (isCompact_mid hp).isClosed (fun hm => cross₁ ⟨hm,h⟩)] with y h0 hm
      exact (cover y).resolve_left (fun hh => hh.elim h0 hm)
    exact one_sheet_readout g only₁ (contDiffAt_unfoldEnd1 hp h) (unfoldEnd1_regularAt hp h nr₁)
      (regular₁ x h n₁).1 (regular₁ x h n₁).2 end₁

namespace TubeFaces
section Material
variable {m : ℕ} {W B : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m+1)) W]
  [TopologicalSpace B] [ChartedSpace (Ambient ((m+1)-1)) B]
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
variable (A : BallMatch f (refMiddle m) h (refEnd m))
  (X Y : Bool → SmoothDiskEmbedding (m+1))
  (insideX : ∀ i, (X i).image⊆ball 0 1) (insideY : ∀ i, (Y i).image⊆ball 0 1)
  (holes : ∀ i, A.C i '' (X i).image=(Y i).image)
  (E : W ≃ₜ ↥(Attachment.punctured f h X)) (g : ImmersedRegion (m+1) W B)

/-- A topological identification with the punctured quotient and local
physical readouts give a smooth presentation on the original manifold.
The boundary data of the given immersion are retained in that presentation. -/
def BallMatch.materialPresentation
    (read : ∀ x, HasPhysicalReadout g (A.puncturedPoint X ∘ E) x) :
    PuncturedPresentation (m+1) W B := by
  let j := A.puncturedPoint X ∘ E
  have cj : Continuous j := (A.isEmbedding_puncturedPoint (X:=X)).continuous.comp E.continuous
  have sj (x : W) := smooth_regular_of_physical_readout g (cj.continuousAt (x:=x)) (read x)
  exact {
    j := { boundary := g.boundary, map := ⟨j,fun x => (sj x).1⟩,
           differential_injective := fun x => (sj x).2 }
    injective := (A.puncturedPoint_injective (X:=X)).comp E.injective
    body := SmoothDiskEmbedding.round (0:Ambient (m+1)) 1 one_pos
    hole := fun i => placedHole i (Y i) (insideY i)
    inside := fun i => placedHole_subset_interior_round i _ _
    apart := placedHoles_disjoint Y insideY
    occupied := (E.surjective.range_comp _).trans (A.range_puncturedPoint insideX insideY holes) }

end Material
end TubeFaces

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.smooth_regular_of_physical_readout,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.physical_readout_from_three_pieces,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.BallMatch.materialPresentation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
