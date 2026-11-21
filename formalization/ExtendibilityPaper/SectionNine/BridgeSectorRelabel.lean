import ExtendibilityPaper.Geometry.TameReferenceReparametrization
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarSectors
import ExtendibilityPaper.Quantum.TameReparametrizationRecovery
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality

/-! Change of material coordinates for the geometric collar sectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness
universe u
section
variable {E X Y : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {s : Source H X} {t : Source H Y} (e : SourceEmbedding s t) {U : Set E}

omit [ProperSpace E] [CompactSpace X] [CompactSpace Y] in
private theorem transport_tests {K : Set X} {L : Set Y} (h : e.map '' K=L)
    (emb : InjOn s.map K) (win : s.map '' K⊆U) : InjOn t.map L ∧ t.map '' L⊆U := by
  subst L
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg e.map (emb hx hy (by simpa only [e.physical] using he))
  · rwa [FiniteEmbeddedSourceNaturality.physical_image]

private theorem transport_density_iff {K V : Set X} {K' V' : Set Y} (vk : e.map '' K=K') (vv : e.map '' V=V')
    (inc : K⊆V) (inc' : K'⊆V') (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hi : InjOn s.map K) (hu : s.map '' K ⊆ U) (hj : InjOn t.map K') (hw : t.map '' K' ⊆ U)
    (ρ : s.RegionState V) :
    (s.restriction inc).mapState ρ=(toSource s hi hU hu).mapState σ ↔
    (t.restriction inc').mapState ((e.toRegion V V' vv).mapState ρ)=(toSource t hj hU hw).mapState σ := by
  subst K'; subst V'
  change _ ↔ (t.restriction _).mapState ((e.toTarget V).mapState ρ)=_
  rw [e.restriction_toTarget_state inc]
  have ref : (e.fromTarget K).mapState ((toSource t hj hU hw).mapState σ)=(toSource s hi hU hu).mapState σ :=
    QState.ext (FiniteEmbeddedSourceNaturality.fromTarget_toSource e K hj hU hw σ.val)
  constructor
  · intro eq
    rw [eq,←ref,e.toTarget_fromTarget_state]
  · intro eq
    have h := congrArg (e.fromTarget K).mapState eq
    rwa [e.fromTarget_toTarget_state,ref] at h

private theorem transport_consistency_iff {R r : ℝ} (eh : Topology.IsEmbedding e.map) (data : BallDataOn H U R)
    {V W : Set X} {V' W' : Set Y} (hv : e.map '' V=V') (hw : e.map '' W=W')
    (inc : V⊆W) (inc' : V'⊆W') (hr : r≤R) (ρ : s.RegionState V) :
    ρ∈informationConvexOn s data V W inc r hr ↔
      (e.toRegion V V' hv).mapState ρ∈informationConvexOn t data V' W' inc' r hr := by
  subst V'; subst W'
  exact e.informationConvexOn_toTarget_iff eh data _ _ inc hr ρ
end

variable {d : ℕ} [NeZero d] {M N M' N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R r a : ℝ}
  (e : SmoothBoundaryReparametrization b b') (q : Point b' R) {H : AmbientSpinSystem.{0,u} (Ambient d)}
  {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (n : Bool → Set N) (m : Bool → Set N')
  (marks : ∀ i, e.boundary '' n i=m i)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
    [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] in
theorem image_halfCollar_occurrence (S : Set N) :
    completionHomeomorph e a '' occurrence (e.point q) a S = occurrence q a (e.boundary '' S) := by
  unfold occurrence
  rw [completionHomeomorph_image_original]
  apply congrArg (original b' a '' ·)
  have same (y : N) (t : EuclideanHalfSpace 1) (ht : t.val 0 < R/2) :
      e.source ((e.point q).collar.chart (y,t))=q.collar.chart (e.boundary y,t) := by
    let τ : Icc (0:ℝ) (R/2) := ⟨t.val 0,t.property,ht.le⟩
    have h := e.point_inwardStrip q (half_lt_self q.positive) (y,τ)
    change (e.point q).collar.chart (y,inwardHalf (t.val 0)) =
      e.source.symm (q.collar.chart (e.boundary y,inwardHalf (t.val 0))) at h
    rw [inwardHalf_of_half] at h
    rw [h,e.source.apply_symm_apply]
  ext x
  constructor
  · rintro ⟨_,⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩,rfl⟩
    refine ⟨(e.boundary y,t),⟨mem_image_of_mem _ hy,ht⟩,?_⟩
    exact (same y t ht).symm
  · rintro ⟨⟨_,t⟩,⟨⟨y,hy,rfl⟩,ht⟩,rfl⟩
    exact ⟨_,⟨(y,t),⟨hy,ht⟩,rfl⟩,same y t ht⟩

local notation "S" => workingSource H (e.point q) a ha haR
local notation "T" => workingSource H q a ha haR
local notation "J" => TameReparametrization.workingEmbedding (H:=H) e q a ha haR
local notation "V" => visibleRegion b a
local notation "V'" => visibleRegion b' a
local notation "K" => fun i => occurrence (e.point q) a (n i)
local notation "L" => fun i => occurrence q a (m i)
local notation "channel" => TameReparametrization.visibleToTarget (H:=H) e q a ha haR

include marks in
theorem relabel_separate_sector
    (hi : ∀ i, InjOn (S).map (K i)) (hw : ∀ i, (S).map '' K i⊆U) :
    ∃ (hi' : ∀ i, InjOn (T).map (L i)) (hw' : ∀ i, (T).map '' L i⊆U), ∀ ρ,
      ρ∈separateSector hU σ (e.point q) ha haR hr hrR n hi hw ↔
      (channel).mapState ρ∈separateSector hU σ q ha haR hr hrR m hi' hw' := by
  have labels (i) : (J).map '' K i=L i := (image_halfCollar_occurrence e q (n i)).trans (congrArg (occurrence q a) (marks i))
  have ret (i) := transport_tests J (labels i) (hi i) (hw i)
  let hV := completionHomeomorph_image_visibleRegion e a
  let hW := completionHomeomorph_image_witnessRegion e a (2*r)
  refine ⟨fun i => (ret i).1,fun i => (ret i).2,fun ρ => and_congr ?_ (forall_congr' (fun i => ?_))⟩
  · exact transport_consistency_iff J (completionHomeomorph e a).isEmbedding _ hV hW _ _ hrR ρ
  · exact transport_density_iff J (labels i) hV _ _ hU σ (hi i) (hw i) (ret i).1 (ret i).2 ρ

include marks in
theorem relabel_joint_sector
    (hi : InjOn (S).map (K false ∪ K true)) (hw : (S).map '' (K false ∪ K true)⊆U) :
    ∃ (hi' : InjOn (T).map (L false ∪ L true)) (hw' : (T).map '' (L false ∪ L true)⊆U), ∀ ρ,
      ρ∈jointSector hU σ (e.point q) ha haR hr hrR n hi hw ↔
      (channel).mapState ρ∈jointSector hU σ q ha haR hr hrR m hi' hw' := by
  have labels (i) : (J).map '' K i=L i := (image_halfCollar_occurrence e q (n i)).trans (congrArg (occurrence q a) (marks i))
  have both : (J).map '' (K false ∪ K true)=L false ∪ L true := by rw [image_union,labels,labels]
  obtain ⟨hi',hw'⟩ := transport_tests J both hi hw
  let hV := completionHomeomorph_image_visibleRegion e a
  refine ⟨hi',hw',fun ρ => and_congr ?_ ?_⟩
  · exact transport_consistency_iff J (completionHomeomorph e a).isEmbedding _ hV
      (completionHomeomorph_image_witnessRegion e a (2*r)) _ _ hrR ρ
  · exact transport_density_iff J both hV _ _ hU σ hi hw hi' hw' ρ

end ExtendibilityPaper.SectionNine.GeometricCollar
