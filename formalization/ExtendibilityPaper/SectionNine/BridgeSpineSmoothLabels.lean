import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints

/-! Regular parameters for the original material outer faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {b : SmoothBoundary d M N} {R : ℝ} {j : ImmersedRegion d M N} {p : Point b R}
  {u v : Ambient d} {r : ℝ} {F : Bool → SmoothDiskEmbedding d}

private theorem regular_face_parameter (f : ImmersedRegion d M N) (ν : f.UnitNormal)
    (n : RoundBall.Boundary d → N) (cn : Continuous n) (D : SmoothDiskEmbedding d)
    (emb : Injective (f.boundaryMap ∘ n)) (face : range (f.boundaryMap ∘ n)=frontier D.image) :
    ∃ m : RoundBall.Boundary d → N, range m=range n ∧ f.boundaryMap ∘ m=D.boundaryMap ∧
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ m ∧ ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) m x) := by
  let : Nonempty (RoundBall.Boundary d) := ⟨RoundBall.boundaryBasepoint d⟩
  let g := f.boundaryMap ∘ n
  let a (x : RoundBall.Boundary d) := invFun g (D.boundaryMap x)
  have ranges : range g=range D.boundaryMap := face.trans D.boundaryMap_range_eq_frontier.symm
  have lift (x) : g (a x)=D.boundaryMap x := invFun_eq (show D.boundaryMap x∈range g from ranges ▸ mem_range_self x)
  have ca : Continuous a := ((f.boundaryMap.contMDiff.continuous.comp cn).isClosedEmbedding emb).isEmbedding.continuous_iff.mpr
    (show Continuous (g ∘ a) from (funext lift : g ∘ a=D.boundaryMap) ▸ D.boundaryMap.contMDiff.continuous)
  have onto : Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := ranges ▸ mem_range_self (f:=g) y
    exact ⟨x,emb ((lift x).trans hx)⟩
  have trace : f.boundaryMap ∘ (n ∘ a)=D.boundaryMap := funext lift
  have sm := smooth_boundary_parameter_lift f ν (n ∘ a) (cn.comp ca) (trace ▸ D.boundaryMap.contMDiff)
  refine ⟨n ∘ a,by rw [range_comp,onto.range_eq,image_univ],trace,sm,?_⟩
  intro x
  have reg := D.toImmersedRegion.boundaryDerivative_injective x
  change Injective (mfderiv (𝓡 (d-1)) (𝓡 d) D.boundaryMap x) at reg
  rw [←trace,mfderiv_comp x (f.boundaryMap.contMDiff.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))] at reg
  intro y z hyz
  exact reg (congrArg (mfderiv (𝓡 (d-1)) (𝓡 d) f.boundaryMap ((n ∘ a) x)) hyz)

/-- The filled disk supplies smooth regular labels with precisely the same material ranges. -/
theorem OuterFaceLabels.regular (a : OuterFaceLabels j p u v r F) :
    ∃ m : OuterFaceLabels j p u v r F, (∀ i, range (m.label i)=range (a.label i)) ∧
      (∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (m.label i)) ∧
      ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (m.label i) x) := by
  choose n ranges trace sm reg using fun i => regular_face_parameter p.f p.normal (a.label i)
    (a.continuous i) (F i) (a.embedded i) (a.face i)
  let m : OuterFaceLabels j p u v r F := {
    label := n, continuous := fun i => (sm i).continuous
    open_range := fun i => ranges i ▸ a.open_range i
    material := fun i => ranges i ▸ a.material i
    face := fun i => trace i ▸ (F i).boundaryMap_range_eq_frontier
    embedded := fun i => trace i ▸ (F i).boundaryMap_injective
    inward := fun i x => by
      obtain ⟨y,hy⟩ := ranges i ▸ mem_range_self (f:=n i) x
      exact hy ▸ a.inward i y }
  exact ⟨m,ranges,sm,reg⟩

omit [IsManifold (𝓡 (d-1)) ∞ N] in
theorem OuterFaceLabels.disjoint (a : OuterFaceLabels j p u v r F) (sep : 2≤dist u v) (hl : r<1/2) :
    Disjoint (range (a.label false)) (range (a.label true)) := by
  apply disjoint_left.mpr
  intro z h₀ h₁
  have h : dist (j.map (b.inclusion z)) u ≤ r := (a.material false).subset (mem_image_of_mem _ h₀)
  have k : dist (j.map (b.inclusion z)) v ≤ r := (a.material true).subset (mem_image_of_mem _ h₁)
  linarith [dist_triangle_left u v (j.map (b.inclusion z)),dist_comm u (j.map (b.inclusion z)),dist_comm v (j.map (b.inclusion z))]

end ExtendibilityPaper.SectionNine.BridgeSpine
