import ExtendibilityPaper.SectionNine.ReversePhysicalTrimRetained
import ExtendibilityPaper.SectionNine.ReversePhysicalOccupiedCut
import ExtendibilityPaper.SectionNine.ReversePhysicalPair

/-! Identify the produced trimmed bridge material with the physical cut disk
minus the actual fixed-boundary readout hole. Only the old marked annulus,
its normal labels and its physical image enter this comparison. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8) (j : RoundBall.Boundary d ↪ N)
 (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
private abbrev MaterialAnn (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
variable (B : MaterialAnn d) (hb : B.boundary=RoundAnnulus.boundary d) (bi : Injective B.map)
  {μ : B.UnitNormal} (v : B.InnerNormalCollar μ R) (cv : B.CurvatureBound μ R)
  (F : SmoothDiskEmbedding d) (S : ReadoutHole F.image (range B.map))
  (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,1)))
  (K : Set M) (hk : IsCompact K) (hi : InjOn f.map K) (mat : f.map '' K=range B.map)
  (face : ∀n, f.boundary.inclusion (j n)∈K)
  (point : ∀n, f.boundaryMap (j n)=B.boundaryMap (.inr n))
  (norm : ∀n, ν.map (j n)=μ.map (.inr n))

include hb bi v cv out hk hi mat face point norm in
theorem TrimmedBridgeEnd.exists_occupied_readout (hδ : 0<δ) (hδR : δ<R) :
    ∃ cut : SmoothDiskEmbedding d, IsCompact (E.F ⁻¹' K) ∧ InjOn E.g.map (E.F ⁻¹' K) ∧
      range (fun n => E.g.boundaryMap (j n))=range cut.boundaryMap ∧
      range (fun n => E.g.boundary.inclusion (j n))⊆E.F ⁻¹' K ∧
      E.g.map '' (E.F ⁻¹' K)=cut.image \ interior S.disk.image ∧
      cut.image=F.image \ markedDiscarded (f:=f) (ν:=ν) j δ ∧
      S.disk.image⊆cut.image ∧ cut.image⊆F.image := by
  have inside : range B.map⊆F.image := S.region_eq ▸ sdiff_subset
  obtain ⟨hole,cut,T,_,_,wall,body,oldReg,trimReg,cutReg,hin,hout,_⟩ :=
    exists_occupied_cut_body B hb bi F inside out v cv hδ hδR
  have core : interior S.disk.image=interior hole.image := by
    have hh : interior hole.image⊆F.image := interior_subset.trans (hin.trans hout)
    have hs : interior S.disk.image⊆F.image := interior_subset.trans (S.contained.trans interior_subset)
    have he := S.region_eq.symm.trans oldReg
    exact Set.Subset.antisymm (fun z hz => by
      by_contra hh'
      have hmem := (show z∈F.image \ interior hole.image from ⟨hs hz,hh'⟩)
      rw [←he] at hmem
      exact hmem.2 hz) (fun z hz => by
        by_contra hs'
        have hmem := (show z∈F.image \ interior S.disk.image from ⟨hh hz,hs'⟩)
        rw [he] at hmem
        exact hmem.2 hz)
  have disk : S.disk.image=hole.image := by
    rw [←S.disk.closure_interior_image,←hole.closure_interior_image,core]
  have band : markedDiscarded (f:=f) (ν:=ν) j δ=discardedNormalBand B (ν:=μ) δ := by
    ext x
    simp only [markedDiscarded,discardedNormalBand,mem_setOf_eq,point,norm]
  have contains (n : RoundBall.Boundary d) (t : ℝ) (ht : t∈Icc 0 δ) :
      f.boundaryMap (j n)-t • ν.map (j n)∈f.map '' K := by
    rw [mat,point,norm]
    let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (Sum.inr n,inwardHalf t)
    have hd : ImmersedRegion.collarParameter p=t := max_eq_right ht.1
    refine ⟨v.chart p,?_⟩
    rw [v.normal_formula p (by rw [v.source_eq]; exact hd.trans_lt (ht.2.trans_lt hδR)),hd]
  obtain ⟨compact,inj,im⟩ := E.retained_material u hc H hR ha haw j K hk hi hδ.le hδR face contains
  have walleq : range (fun n => E.g.boundaryMap (j n))=range cut.boundaryMap := by
    rw [wall]
    apply congrArg range
    exact funext fun n => (E.marked n).trans (by rw [point,norm])
  have hit (n : RoundBall.Boundary d) : E.F (E.g.boundary.inclusion (j n))∈K := by
    let p : Slab (RoundBall.Boundary d) a := (n,⟨0,by linarith,ha.le⟩)
    have he := E.track p
    have qp : rightCutPoint E.v j p=WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j n)) := by
      rw [rightCutPoint,dif_pos (show 0≤p.2.val from le_rfl)]
      change WorkingCollar.original E.g.boundary a (E.v.chart (j n,inwardHalf 0))=_
      rw [inwardHalf_eq_zero le_rfl,E.v.boundary_eq]
    rw [qp,E.original] at he
    have pos := original_injective f.boundary a he
    change E.F (E.g.boundary.inclusion (j n))=u.chart (j n,inwardHalf (δ+0)) at pos
    rw [add_zero] at pos
    rw [pos]
    exact ray_at_depth_from_original u j K hk hi face hδ.le hδR contains n δ ⟨hδ.le,le_rfl⟩
  refine ⟨cut,compact,inj,walleq,?_,?_,body.trans (congrArg (fun d => F.image \ d) band.symm),
    disk.symm ▸ hin,hout⟩
  · rintro _ ⟨n,rfl⟩
    exact hit n
  · rw [im,mat,band,←trimReg,cutReg,core]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.exists_occupied_readout do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
