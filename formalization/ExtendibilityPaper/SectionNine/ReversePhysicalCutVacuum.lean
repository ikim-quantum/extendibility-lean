import ExtendibilityPaper.SectionNine.ReversePhysicalMaterialNormal
import ExtendibilityPaper.SectionNine.ReversePhysicalTwoTrimmedEnds

/-! The signed gluing overlap of the trimmed parent is inside the original
marked vacuum annulus, as an occurrence set in the old working source. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R r a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8) (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
 (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
local notation "o" => workingSource H (pointOfCollar u hc hR) a ha.le (show a<R by linarith)
local notation "ι" => WorkingCollar.original f.boundary a
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

include hj in
theorem TrimmedBridgeEnd.vacuum_data (hd : δ∈Ioo (3*R/16) (5*R/16)) (hr : 0<r) (hra : r≤a)
    (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (hi : Injective A.map) (tame : A.IsTame R)
    (F : SmoothDiskEmbedding d) (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (m : C(RoundAnnulus.Source d,M)) (physical : ∀z,f.map (m z)=A.map z)
    (rim : ∀n,f.boundary.inclusion (j n)=m (n,1)) :
    let OA := ι '' range m
    IsCompact OA ∧ InjOn (o).map OA ∧ (o).map '' OA=range A.map ∧ OA⊆witnessRegion f.boundary a (2*r) ∧
      E.e.map '' witnessRegion E.g.boundary a (2*r)⊆witnessRegion f.boundary a (2*r) ∧
      (∀z,E.e.map (WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j z)))∈OA) ∧
      MapsTo (E.e.map ∘ rightCutPoint E.v j) {p : Slab (RoundBall.Boundary d) a | p.2.val∈Icc (-r) r} OA ∧
      ∀ z t, t∈Icc (-r) r → E.g.boundaryMap (j z)-t • E.ν.map (j z)∈(o).map '' OA := by
  intro OA
  obtain ⟨_,μ,_,⟨v⟩⟩ := tame
  let K := range m
  have hk : IsCompact K := isCompact_range m.continuous
  have ik : InjOn f.map K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    rw [physical,physical] at e
    exact congrArg m (hi e)
  have image : f.map '' K=range A.map := by
    rw [show K=range m from rfl,←range_comp]
    exact congrArg range (funext physical)
  have face (z : RoundBall.Boundary d) : f.boundary.inclusion (j z)∈K := rim z ▸ mem_range_self _
  have pt (z : RoundBall.Boundary d) : f.boundaryMap (j z)=A.boundaryMap (.inr z) := by
    change f.map (f.boundary.inclusion (j z))=A.map (A.boundary.inclusion (.inr z))
    rw [rim,physical,hb]; rfl
  have normal := normal_eq_on_marked_material u hc hR K hk ik A hb v F out j hj image face pt
  have contains (z : RoundBall.Boundary d) (t : ℝ) (ht : t∈Icc 0 (δ+r)) :
      f.boundaryMap (j z)-t • ν.map (j z)∈f.map '' K := by
    rw [pt,normal,image]
    let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (.inr z,inwardHalf t)
    have dep : ImmersedRegion.collarParameter p=t := max_eq_right ht.1
    exact ⟨v.chart p,(v.normal_formula p (by rw [v.source_eq]; exact dep.trans_lt (by linarith [ht.2,hd.2]))).trans (by rw [dep])⟩
  obtain ⟨mark,strip,cover⟩ := E.signed_on_annulus u hc H hR ha haw j K hk ik hr hra
    (by linarith [hd.1]) (by linarith [hd.2]) face contains
  have orig (x : M) : (o).map (ι x)=f.map x := (pointOfCollar u hc hR).completedMap_original a x
  have mat : (o).map '' OA=f.map '' K := by
    change _ '' (ι '' K)=_
    rw [image_image]
    exact congrArg (fun h : M→Ambient d => h '' K) (funext orig)
  refine ⟨hk.image (continuous_original f.boundary a),?_,mat.trans image,?_,
    (E.witness (2*r) (by positivity)).image_subset,mark,strip,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [orig,orig] at eq
    exact congrArg ι (ik hx hy eq)
  · rintro _ ⟨x,_,rfl⟩
    change -(2*r)<0
    linarith
  · rw [mat]
    exact cover

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.vacuum_data do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
