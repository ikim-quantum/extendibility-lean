import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedOccupied
import ExtendibilityPaper.SectionNine.ReversePhysicalCutLevel
import ExtendibilityPaper.SectionNine.ReversePhysicalMaterialNormal
import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedCap

/-! Both source cuts and their actual physical readouts, on one perturbed
parallel level. The two fixed-boundary reference holes are preserved. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

structure CutReadout {j : RoundBall.Boundary d ↪ N} (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
    (K : Set M) (F hole : SmoothDiskEmbedding d) where
  cut : SmoothDiskEmbedding d
  g : Ambient d→ℝ
  smooth : ContDiff ℝ ∞ g
  regular : ∀z, g z=1 → 0<‖fderiv ℝ g z‖
  closed_level : {z | g z≤1}=cut.image
  open_level : {z | g z<1}=interior cut.image
  retained_compact : IsCompact (E.F ⁻¹' K)
  retained_embedded : InjOn E.g.map (E.F ⁻¹' K)
  marked : range (fun n => E.g.boundaryMap (j n))=range cut.boundaryMap
  retained_mark : range (fun n => E.g.boundary.inclusion (j n))⊆E.F ⁻¹' K
  retained_image : E.g.map '' (E.F ⁻¹' K)=cut.image \ interior hole.image
  occupied : cut.image=F.image \ markedDiscarded (f:=f) (ν:=ν) j δ
  hole_inside : hole.image⊆cut.image
  inside : cut.image⊆F.image
  continuous_mark : Continuous (fun n => E.g.boundaryMap (j n))
  injective_mark : Injective (fun n => E.g.boundaryMap (j n))
  marked_level : range (fun n => E.g.boundaryMap (j n))={z | g z=1}
  normal : ∀n, SmoothLevel.normal g (E.g.boundaryMap (j n))=E.ν.map (j n)
  tube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=1} => z.val)
    (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-(R/8)) (R/8))
  shape : ∀z, g z=1 → ∀v : Ambient d, fderiv ℝ g z v=0 →
    (R/8)*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖

theorem TrimmedBridgeEnd.exists_cut_readout (j : RoundBall.Boundary d ↪ N) (hj : IsOpenEmbedding j)
    (E : TrimmedBridgeEnd u hc H hR ha haw j δ) (hd : δ∈Ioo (3*R/16) (5*R/16))
    (B : Ann d) (hb : B.boundary=RoundAnnulus.boundary d) (bi : Injective B.map)
    {μ : B.UnitNormal} (v : B.InnerNormalCollar μ R) (cv : B.CurvatureBound μ R)
    (F : SmoothDiskEmbedding d) (S : ReadoutHole F.image (range B.map))
    (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,1)))
    (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K) (mat : f.map '' K=range B.map)
    (face : ∀n, f.boundary.inclusion (j n)∈K)
    (point : ∀n, f.boundaryMap (j n)=B.boundaryMap (.inr n)) :
    Nonempty (CutReadout u hc H hR ha haw E K F S.disk) := by
  have norm := normal_eq_on_marked_material u hc hR K hk hi B hb v F out j hj mat face point
  obtain ⟨cut,co,inj,mark,rm,im,body,sub,ins⟩ :=
    E.exists_occupied_readout u hc H hR ha haw j B hb bi v cv F S out K hk hi mat face point norm
      (by linarith [hd.1]) (by linarith [hd.2])
  obtain ⟨cut',g,body',smooth,closed',open',reg,cm,ij,lev,nrm,tube,shape⟩ :=
    exists_regular_cut_level B hb bi F (S.region_eq ▸ sdiff_subset) out v cv hR hd
  have band : markedDiscarded (f:=f) (ν:=ν) j δ=discardedNormalBand B (ν:=μ) δ := by
    ext x
    simp only [markedDiscarded,discardedNormalBand,mem_ofPred_eq,point,norm]
  have same : cut'.image=cut.image := by rw [body,body',band]
  have eq : (fun n => E.g.boundaryMap (j n))=parallelMark B (ν:=μ) (δ:=δ) := by
    funext n
    rw [E.marked,point,norm]
    rfl
  refine ⟨⟨cut,g,smooth,reg,closed'.trans same,open'.trans (congrArg interior same),co,inj,mark,rm,im,
    body,sub,ins,eq.symm ▸ cm,eq.symm ▸ ij,(congrArg range eq).trans lev,?_,tube,shape⟩⟩
  intro n
  rw [show E.g.boundaryMap (j n)=parallelMark B (ν:=μ) (δ:=δ) n from congrFun eq n,nrm,E.normal_eq,norm]

/-- The actual parametrized compact material readouts are sufficient. All
source embeddings, normalized cuts, scalar functions, and signs are outputs. -/
theorem exists_two_cut_readouts (j : Bool→(RoundBall.Boundary d↪N)) (hj : ∀i,IsOpenEmbedding (j i))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d) (bi : ∀i,Injective (B i).map)
    (tame : ∀i,(B i).IsTame R) (F : SmoothDiskEmbedding d) (S : ∀i,ReadoutHole F.image (range (B i).map))
    (out : ∀i,range F.boundaryMap=range (fun n : RoundBall.Boundary d => (B i).map (n,1)))
    (m : Bool→C(RoundAnnulus.Source d,M)) (physical : ∀i z,f.map (m i z)=(B i).map z)
    (rim : ∀i n,f.boundary.inclusion (j i n)=m i (n,1)) {ε : ℝ} (hε : 0<ε) :
    ∃ δ∈Ioo (3*R/16) (5*R/16), |δ-R/4|<ε ∧
      ∀i, ∃ E : TrimmedBridgeEnd u hc H hR ha haw (j i) δ,
        Nonempty (CutReadout u hc H hR ha haw E (range (m i)) F (S i).disk) := by
  obtain ⟨δ,hd,near,ends⟩ := exists_two_trimmed_ends u hc H hR ha haw j hj hε
  refine ⟨δ,hd,near,fun i => ?_⟩
  obtain ⟨E⟩ := ends i
  obtain ⟨_,μ,cv,⟨v⟩⟩ := tame i
  refine ⟨E,E.exists_cut_readout u hc H hR ha haw (j i) (hj i) hd (B i) (hb i) (bi i) v cv F (S i)
    (out i) _ (isCompact_range (m i).continuous) ?_ ?_ ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [physical,physical] at he
    exact congrArg (m i) (bi i he)
  · rw [←range_comp]
    exact congrArg range (funext (physical i))
  · intro n
    rw [rim]
    exact mem_range_self _
  · intro n
    change f.map (f.boundary.inclusion (j i n))=(B i).map ((B i).boundary.inclusion (.inr n))
    rw [rim,physical,hb]
    rfl

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_two_cut_readouts do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
