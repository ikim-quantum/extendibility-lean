import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionRim

/-! Where the smooth one-handle enters the source recognition, and what a
recognition says about the capped source.

If the tube of a bridge is only required to be a topological product, a
compact smooth domain of the ambient space which is a topological ball can
be joined to the free wall of the tube. A recognition of the resulting
source, compatible with the two physical caps, would make that domain a
smooth ball. In dimension four this is the smooth Schoenflies problem. The
argument is not formalized here. Two of its formal ingredients are.

First, a punctured presentation of a source is an embedding whose image,
together with the two holes, is the image of a smooth disk. If an ambient
diffeomorphism matches another embedding of the source and two caps with
the presentation and its holes, the capped set of that embedding is the
image of a smooth disk. The ambient match near the caps is what an isotopy
of the embedded outer collars provides. It is a hypothesis here.

Second, for a standard handle presentation whose tube fills its cylinder
off the two corner neighborhoods, the capped body is the capped handle off
the two rim bands. Thus no domain can be inserted in the middle of the
tube: this coverage hypothesis is the smooth product structure of the
handle, and it is what excludes the topological reading.

Audit and file by Claude Fable 5.2. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry

section Capped
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

namespace PuncturedPresentation
variable (P : PuncturedPresentation d M N)

/-- The body of a punctured presentation is the image of the source
together with the two holes. -/
theorem body_eq_capped :
    P.body.image = range P.j.map ∪ ((P.hole false).image ∪ (P.hole true).image) := by
  apply Subset.antisymm
  · intro x hx
    by_cases h : x ∈ interior (P.hole false).image ∪ interior (P.hole true).image
    · rcases h with h|h
      · exact Or.inr (Or.inl (interior_subset h))
      · exact Or.inr (Or.inr (interior_subset h))
    · left
      rw [P.occupied]
      exact ⟨hx,h⟩
  · rintro x (hx|hx|hx)
    · rw [P.occupied] at hx
      exact hx.1
    · exact interior_subset (P.inside false hx)
    · exact interior_subset (P.inside true hx)

/-- Extension of a recognition over two caps, given an ambient match. The
map `k` is another position of the source and `cap` are two sets. An
ambient diffeomorphism sends `k` to the embedding of the presentation and
the caps onto the holes. Then the capped set of `k` is the image of a
smooth disk. -/
theorem capped_disk_of_ambient_match
    (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (k : M → Ambient d)
    (cap : Bool → Set (Ambient d)) (matched : ∀ x, e (k x) = P.j.map x)
    (caps : ∀ i, e '' cap i = (P.hole i).image) :
    ∃ B : SmoothDiskEmbedding d, B.image = range k ∪ (cap false ∪ cap true) := by
  refine ⟨P.body.postcompose e.symm,?_⟩
  have source : range P.j.map = e '' range k := by
    rw [←range_comp]
    exact congrArg range (funext fun x => (matched x).symm)
  rw [SmoothDiskEmbedding.postcompose_image,P.body_eq_capped,source,←caps false,←caps true,
    ←image_union,←image_union]
  exact e.toEquiv.symm_image_image _

end PuncturedPresentation
end Capped

namespace CapHandle
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- With the coverage hypothesis the capped body of a standard handle
presentation is the capped handle off the two rim bands. In particular it
is the standard handle between the bands, with nothing inserted. -/
theorem StandardHandlePresentation.cappedBody_iff_handleBody_off_rims
    (A : StandardHandlePresentation f) {ε : ℝ} (hε : 0<ε) (small : ε≤1/16)
    (tubeFull : ∀ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|q.1|≤1-ε ∨ ‖q.2‖≤1-ε) →
      q∈A.attachment.coord '' A.attachment.tube)
    (t : ℝ) (x : Ambient m) (far : 4*ε≤abs (|t|-3)) :
    (t,x)∈A.cappedBody ↔ (t,x)∈handleBody m := by
  refine ⟨fun h => A.cappedBody_subset_handleBody h,?_⟩
  rintro (⟨q,⟨hu,hx⟩,eq⟩|cap)
  · have au : |q.1|≤1 := abs_le.mpr ⟨hu.1,hu.2⟩
    have ax : ‖q.2‖≤1 := mem_closedBall_zero_iff.mp hx
    have meet := physicalHandle_meets_caps (u:=q.1) (x:=q.2) au ax
    by_cases top : q.1=1
    · have ball := meet.1.mpr top
      rw [show ((q.1,q.2) : ℝ × Ambient m)=q from rfl,eq] at ball
      exact Or.inl ⟨true,by
        have same : ((t,x) : ℝ × Ambient m).1-3*portSign true=t-3 := by norm_num [portSign]
        rw [same]; exact ball⟩
    by_cases bot : q.1= -1
    · have ball := meet.2.mpr bot
      rw [show ((q.1,q.2) : ℝ × Ambient m)=q from rfl,eq] at ball
      exact Or.inl ⟨false,by
        have same : ((t,x) : ℝ × Ambient m).1-3*portSign false=t+3 := by norm_num [portSign]
        rw [same]; exact ball⟩
    have inner : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 :=
      ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm bot),lt_of_le_of_ne hu.2 top⟩,hx⟩
    by_cases near : |q.1|≤1-ε ∨ ‖q.2‖≤1-ε
    · exact Or.inr ⟨q,tubeFull q inner near,eq⟩
    · exfalso
      have both := not_or.mp near
      have gt := physicalHandle_height_gt hε small (not_le.mp both.1) (not_le.mp both.2)
      have le := physicalHandle_height_le au ax
      have ht : (physicalHandle q).1=t := congrArg Prod.fst eq
      rw [ht] at gt le
      rw [abs_of_nonpos (by linarith : |t|-3≤0)] at far
      linarith
  · refine Or.inl ?_
    rw [roundCaps_eq]
    exact cap

end CapHandle
end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.PuncturedPresentation.body_eq_capped,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.PuncturedPresentation.capped_disk_of_ambient_match,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.cappedBody_iff_handleBody_off_rims] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.PuncturedPresentation.capped_disk_of_ambient_match
