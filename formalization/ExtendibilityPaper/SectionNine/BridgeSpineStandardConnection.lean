import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints

/-! Composition of whole-bridge deformations with prescribed labeled outer faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {b : SmoothBoundary d M N} {R δ : ℝ}

def StandardOuterSlice (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p : Point b R) : Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).IsTameBoundary R ∧ Injective (p.f.boundaryMap ∘ n i) ∧
      range (p.f.boundaryMap ∘ n i)=frontier (D i).image ∧
      ∀ z, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (n i z)-s • p.normal.map (n i z)∈(D i).image) ∧
    ∀ x∈(D false).image, ∀ y∈(D true).image, δ≤dist x y

def StandardConnection (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0=p ∧ H 1=q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, StandardOuterSlice n δ (H t)

variable {n : Bool → RoundBall.Boundary d → N} {p q z : Point b R}

theorem StandardConnection.symm (h : StandardConnection n δ p q) : StandardConnection n δ q p := by
  obtain ⟨H,l,r,s,h⟩ := h
  exact ⟨fun t => H (1-t),by simpa using r,by simpa using l,
    s.comp (((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst).prodMk contMDiff_snd),fun t => h (1-t)⟩

theorem StandardConnection.trans (h : StandardConnection n δ p q) (h' : StandardConnection n δ q z) :
    StandardConnection n δ p z := by
  obtain ⟨A,a₀,a₁,sA,hA⟩ := h
  obtain ⟨B,b₀,b₁,sB,hB⟩ := h'
  let H (t : ℝ) := if t≤1/2 then A (firstJoinClock t) else B (lastJoinClock t)
  have eq (t : ℝ) : (H t).f = joinedMaterialPath (fun s => (A s).f) (fun s => (B s).f) t := by
    dsimp [H,joinedMaterialPath]; split_ifs <;> rfl
  refine ⟨H,by norm_num [H,firstJoinClock,a₀],by norm_num [H,lastJoinClock,b₁],?_,?_⟩
  · exact (smooth_joinedMaterialPath _ _ sA sB (by rw [a₁,b₀]; intro; rfl)).congr
      (fun t => congrArg (fun f : ImmersedRegion d M N => f.map t.2) (eq t.1))
  · intro t
    dsimp [H]; split_ifs
    · apply hA
    · apply hB

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] {b' : SmoothBoundary d M' N'}
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N]
  [IsManifold (𝓡 (d-1)) ∞ N']

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N]
    [IsManifold (𝓡 (d-1)) ∞ N'] in
theorem StandardConnection.relabel {p' q' : Point b' R} {m : Bool → RoundBall.Boundary d → N'}
    (h : StandardConnection m δ p' q') (e : SmoothBoundaryReparametrization b b')
    (inj : ∀ i, Injective (n i)) (marks : ∀ i, e.boundary '' range (n i)=range (m i)) :
    StandardConnection n δ (e.point p') (e.point q') := by
  obtain ⟨H,l,r,s,h⟩ := h
  refine ⟨fun t => e.point (H t),congrArg e.point l,congrArg e.point r,
    s.comp (contMDiff_fst.prodMk (e.source.contMDiff.comp contMDiff_snd)),?_⟩
  intro t
  obtain ⟨D,std,gap⟩ := h t
  refine ⟨D,fun i => ?_,gap⟩
  let P := H t
  have rim (u : N) : (e.point P).f.boundaryMap u=P.f.boundaryMap (e.boundary u) :=
    DFunLike.congr_fun (e.boundaryMap_eq P.f P.boundary_eq) u
  have locate (x : RoundBall.Boundary d) : e.boundary (n i x)∈range (m i) :=
    marks i ▸ mem_image_of_mem e.boundary (mem_range_self x)
  obtain ⟨ht,embed,face,inside⟩ := std i
  refine ⟨ht,?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨u,hu⟩ := locate x
    obtain ⟨v,hv⟩ := locate y
    change (e.point P).f.boundaryMap _=(e.point P).f.boundaryMap _ at hxy
    rw [rim,rim,←hu,←hv] at hxy
    exact inj i (e.boundary.injective (hu.symm.trans ((congrArg (m i) (embed hxy)).trans hv)))
  · have fn : (e.point P).f.boundaryMap ∘ n i = P.f.boundaryMap ∘ e.boundary ∘ n i := funext (fun x => rim _)
    rw [fn,range_comp,range_comp,marks,←range_comp]
    exact face
  · intro x
    obtain ⟨u,hu⟩ := locate x
    change ∀ᶠ s in 𝓝[>] (0:ℝ), (e.point P).f.boundaryMap _-s • P.normal.map (e.boundary (n i x))∈_
    rw [rim,←hu]
    exact inside u

end ExtendibilityPaper.SectionNine.BridgeSpine
