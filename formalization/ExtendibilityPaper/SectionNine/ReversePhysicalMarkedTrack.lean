import ExtendibilityPaper.SectionNine.ReversePhysicalMaterialNormal

/-! On an original marked end the old normal ray lifts to the actual
material point of the annulus. All its depths below the macroscopic
width avoid the inner attaching face. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar ImmersedRegion
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (hR : 0<R)
 (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
variable (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (ai : Injective A.map)
 {μ : A.UnitNormal} (v : A.InnerNormalCollar μ R)
 (F : SmoothDiskEmbedding d) (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
 (m : C(RoundAnnulus.Source d,M)) (physical : ∀z,f.map (m z)=A.map z)
 (rim : ∀n,f.boundary.inclusion (j n)=m (n,1))

include u hc hR hj hb ai v F out physical rim in
theorem marked_material_track (z : RoundBall.Boundary d) {t : ℝ} (ht : 0≤t) (htR : t<R) :
    u.chart (j z,inwardHalf t)=m (v.chart (.inr z,inwardHalf t)) ∧
      u.chart (j z,inwardHalf t)∉range (fun n : RoundBall.Boundary d => m (n,0)) := by
  let K := range m
  have hk : IsCompact K := isCompact_range m.continuous
  have inj : InjOn f.map K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [physical,physical] at h
    exact congrArg m (ai h)
  have im : f.map '' K=range A.map := by
    rw [show K=range m from rfl,←range_comp]
    exact congrArg range (funext physical)
  have face (n : RoundBall.Boundary d) : f.boundary.inclusion (j n)∈K := rim n ▸ mem_range_self _
  have pt (n : RoundBall.Boundary d) : f.boundaryMap (j n)=A.boundaryMap (.inr n) := by
    change f.map (f.boundary.inclusion (j n))=A.map (A.boundary.inclusion (.inr n))
    rw [rim,physical,hb]; rfl
  have norm := normal_eq_on_marked_material u hc hR K hk inj A hb v F out j hj im face pt
  have ray (n : RoundBall.Boundary d) (s : ℝ) (hs : 0 ≤ s) (hsR : s<R) :
      A.map (v.chart (.inr n,inwardHalf s))=f.boundaryMap (j n)-s • ν.map (j n) := by
    let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (.inr n,inwardHalf s)
    have dep : collarParameter p=s := max_eq_right hs
    change A.map (v.chart p)=_
    rw [v.normal_formula p (by rw [v.source_eq]; exact dep.trans_lt hsR),dep,pt,norm]
  have stay := ray_at_depth_from_original u j K hk inj face ht htR (fun n s hs => by
    rw [im]
    exact ⟨_,ray n _ hs.1 (hs.2.trans_lt htR)⟩) z t ⟨ht,le_rfl⟩
  let p := (j z,inwardHalf t)
  have dep : collarParameter p=t := max_eq_right ht
  have eq : u.chart (j z,inwardHalf t)=m (v.chart (.inr z,inwardHalf t)) := by
    apply inj stay (mem_range_self _)
    rw [physical,ray z t ht htR]
    change f.map (u.chart p)=_
    rw [u.normal_formula p (by rw [u.source_eq]; exact dep.trans_lt htR),dep]
  refine ⟨eq,?_⟩
  rintro ⟨n,he⟩
  have mm (x y : RoundAnnulus.Source d) (h : m x=m y) : x=y := ai ((physical x).symm.trans ((congrArg f.map h).trans (physical y)))
  have hxy := mm _ _ (he.trans eq)
  have edge : v.chart (Sum.inl n,0)=(n,0) := by rw [v.boundary_eq,hb]; rfl
  have hcoll := v.chart.injOn (v.boundary_mem_source hR (.inl n))
    (show (Sum.inr z,inwardHalf t)∈v.chart.source by rw [v.source_eq]; exact (max_eq_right ht).trans_lt htR)
    (edge.trans hxy)
  have impossible : (Sum.inl n : RoundAnnulus.Boundary d)=Sum.inr z := congrArg (fun p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 => p.1) hcoll
  cases impossible

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.marked_material_track do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
