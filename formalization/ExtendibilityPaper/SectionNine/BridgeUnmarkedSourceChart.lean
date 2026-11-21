import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping
import ExtendibilityPaper.SectionNine.BridgeUnmarkedFaces

/-! An unmarked material presentation as a twice-punctured disk suffices
for Lemma 9.4. The physical marked spheres can initially be any two of its
three boundary components. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

namespace PuncturedPresentation
private theorem outer_then_hole (P : PuncturedPresentation d M N) {A B : Set M} (i : Bool)
    (a : P.j.map '' A=frontier P.body.image) (b : P.j.map '' B=frontier (P.hole i).image) :
    ∃ Q : PuncturedPresentation d M N,
      Q.j.map '' A=frontier (Q.hole false).image ∧ Q.j.map '' B=frontier (Q.hole true).image := by
  cases i with
  | false =>
    obtain ⟨Q,out,keep,_⟩ := P.reverseHoles.exchange
    exact ⟨Q,out A a,keep B b⟩
  | true =>
    obtain ⟨Q,out,keep,_⟩ := P.exchange
    exact ⟨Q,out A a,keep B b⟩

private theorem order_faces (P : PuncturedPresentation d M N) {A B : Set M}
    (a b : Option Bool) (ne : a≠b)
    (first : P.j.map '' A=filledFace P.body P.hole a)
    (second : P.j.map '' B=filledFace P.body P.hole b) :
    ∃ Q : PuncturedPresentation d M N,
      Q.j.map '' A=frontier (Q.hole false).image ∧ Q.j.map '' B=frontier (Q.hole true).image := by
  cases a with
  | none =>
    cases b with
    | none => exact (ne rfl).elim
    | some i => exact P.outer_then_hole i first second
  | some i =>
    cases b with
    | none =>
      obtain ⟨Q,h₁,h₂⟩ := P.outer_then_hole i second first
      exact ⟨Q.reverseHoles,h₂,h₁⟩
    | some j =>
      cases i <;> cases j <;> first | exact (ne rfl).elim | exact ⟨P,first,second⟩ | exact ⟨P.reverseHoles,first,second⟩
end PuncturedPresentation

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}

/-- An unmarked source chart can be aligned using just two exposed
boundary parametrizations, including when either is the exterior face. -/
theorem chart_from_boundary_labels (hd : 2≤d) (p : Point b R) (P : PuncturedPresentation d M N)
    (F : Bool → SmoothDiskEmbedding d) (label : Bool → RoundBall.Boundary d → N)
    (op : ∀ i, IsOpenEmbedding (label i)) (dis : Disjoint (range (label false)) (range (label true)))
    (face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (F i).image)
    (embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i))
    (inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(F i).image)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ j : ImmersedRegion d M N, Injective j.map ∧ range j.map=roundSource u v r ∧
      ∃ L : OuterFaceLabels j p u v r F, L.label=label := by
  let src (i : Bool) := b.inclusion '' range (label i)
  choose faces sides using fun i => boundary_label_has_one_face hd p P.j P.injective P.body P.hole
    P.inside P.apart P.occupied (label i) (op i)
  have ne : faces false≠faces true := by
    intro he
    have eq := (sides false).trans ((congrArg (filledFace P.body P.hole) he).trans (sides true).symm)
    have rg := (image_injective.mpr b.embedding.injective) ((image_injective.mpr P.injective) eq)
    let n := RoundBall.boundaryBasepoint d
    exact disjoint_left.mp dis (mem_range_self (f:=label false) n) (rg ▸ mem_range_self n)
  obtain ⟨Q,first,second⟩ := P.order_faces (faces false) (faces true) ne (sides false) (sides true)
  have qface (i : Bool) : Q.j.map '' src i=frontier (Q.hole i).image := by
    cases i <;> assumption
  have occ (i : Bool) : Q.j.map ⁻¹' (Q.hole i).image=src i := by
    ext x
    have hx := Q.occupied ▸ mem_range_self (f:=Q.j.map) x
    have away : Q.j.map x∉interior (Q.hole i).image := by
      cases i with
      | false => exact fun h => hx.2 (Or.inl h)
      | true => exact fun h => hx.2 (Or.inr h)
    constructor
    · intro mem
      have f : Q.j.map x∈frontier (Q.hole i).image := ⟨subset_closure mem,away⟩
      obtain ⟨y,hy,eq⟩ := (qface i).symm ▸ f
      exact Q.injective eq ▸ hy
    · intro h
      exact (Q.hole i).isClosed_image.frontier_subset ((qface i) ▸ mem_image_of_mem Q.j.map h)
  exact chart_from_capped_disk hd p F Q.j Q.injective Q.body Q.hole Q.inside Q.apart Q.occupied
    label (fun i => (op i).continuous) (fun i => (op i).isOpen_range) (fun i => (occ i).symm)
    face embedded inward u v hu hv sep hr small

/-- From a smooth material embedding in a disk with two filled holes,
construct the prescribed round source with both original annular end labels.
The input chart can interchange the outside and either hole. -/
theorem chart_from_unmarked_source (hd : 2≤d) (p : Point b R) (P : PuncturedPresentation d M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ (j : ImmersedRegion d M N) (_ : Injective j.map) (_ : range j.map=roundSource u v r)
      (L : OuterFaceLabels j p u v r (fun i => (a i).outer)),
      ∀ i, range (L.label i)=b.inclusion ⁻¹' (a i).outerSource := by
  let : T2Space N := b.embedding.t2Space
  choose label op mark face embedded inward using fun i => (a i).exposed_boundary_label p (near i)
  have mat (i) : b.inclusion '' range (label i)=(a i).outerSource := by
    rw [←range_comp]; exact congrArg range (funext (mark i))
  have dis : Disjoint (range (label false)) (range (label true)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have eq := ((mark true y).symm.trans (congrArg b.inclusion hy)).trans (mark false x)
    exact disjoint_left.mp apart (mem_range_self (x,1)) ⟨(y,1),eq⟩
  obtain ⟨j,ij,model,L,labels⟩ := chart_from_boundary_labels hd p P _ label op dis face embedded inward
    u v hu hv sep hr small
  refine ⟨j,ij,model,L,?_⟩
  intro i
  rw [labels,←mat i,preimage_image_eq _ b.embedding.injective]

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.chart_from_unmarked_source
