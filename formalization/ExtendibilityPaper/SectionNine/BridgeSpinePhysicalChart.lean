import ExtendibilityPaper.SectionNine.BridgeSpineFaceOrientation

/-! Physical derivatives in an embedded material chart, valid on the
closed material image including its boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [Nonempty M]

theorem physical_chart_derivative (f j : ImmersedRegion d M N) (ij : Injective j.map) (x : M) :
    HasFDerivWithinAt (f.map ∘ invFun j.map) (physicalFrame f j x).toContinuousLinearMap
      (range j.map) (j.map x) := by
  let b := extChartAt (𝓡∂ d) x
  let e := invFun j.map
  have ex : e (j.map x)=x := leftInverse_invFun ij x
  have ce : ContinuousOn e (range j.map) := (j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding.continuousOn_iff.mpr
    (continuousOn_id.congr (fun z hz => invFun_eq hz))
  let S := range j.map ∩ e ⁻¹' b.source
  have start : j.map x ∈ S := ⟨mem_range_self x,by change e (j.map x)∈b.source; rw [ex]; exact mem_extChartAt_source x⟩
  have localS : S∈𝓝[range j.map] (j.map x) := inter_mem self_mem_nhdsWithin
    ((ce _ (mem_range_self x)).preimage_mem_nhdsWithin (ex.symm ▸ (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)))
  let z := b x
  have hz : z∈b.target := mem_extChartAt_target x
  obtain ⟨B,hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I:=𝓡∂ d) hz
  let E (g : ImmersedRegion d M N) := (LinearEquiv.ofInjectiveEndo
    (mfderiv (𝓡∂ d) (𝓡 d) g.map x).toLinearMap (g.differential_injective x)).toContinuousLinearEquiv
  have chart (g : ImmersedRegion d M N) :
      HasFDerivWithinAt (g.map ∘ b.symm) (B.trans (E g)).toContinuousLinearMap b.target z := by
    have h := (mdifferentiableWithinAt_extChartAt_symm (I:=𝓡∂ d) hz).hasMFDerivWithinAt
    rw [←hB] at h
    have eq : b.symm z=x := extChartAt_to_inv x
    have diff := (g.map.contMDiff.mdifferentiableAt (by simp) (x:=b.symm z)).hasMFDerivAt
    have D : (mfderiv (𝓡∂ d) (𝓡 d) g.map (b.symm z) : Ambient d →L[ℝ] Ambient d)=(E g).toContinuousLinearMap := by rw [eq]; rfl
    rw [D] at diff
    exact (diff.comp_hasMFDerivWithinAt z (h.mono (extChartAt_target_subset_range (I:=𝓡∂ d) x))).hasFDerivWithinAt
  let L := b ∘ e
  have Lz : L (j.map x)=z := congrArg b ex
  have hL := hasFDerivWithinAt_lift_of_continuous
    ((continuousOn_extChartAt (I:=𝓡∂ d) x).comp (ce.mono (show S ⊆ range j.map from inter_subset_left))
      (fun _ hy => hy.2)) (fun _ hy => b.map_source hy.2)
    (f:=j.map ∘ b.symm) (h:=id) (fun y hy => by
      change j.map (b.symm (b (e y)))=y; rw [b.left_inv hy.2]; exact invFun_eq hy.1)
    start (B.trans (E j)) (Lz.symm ▸ chart j) (hasFDerivWithinAt_id _ _)
  have hf := (show HasFDerivWithinAt (f.map ∘ b.symm) (B.trans (E f)).toContinuousLinearMap b.target (L (j.map x))
    from Lz.symm ▸ chart f).comp (j.map x) hL (fun _ hy => b.map_source hy.2)
  have same : EqOn (f.map ∘ e) ((f.map ∘ b.symm) ∘ L) S := fun y hy => by
    change f.map (e y)=f.map (b.symm (b (e y))); rw [b.left_inv hy.2]
  have df := (hf.congr same (same start)).mono_of_mem_nhdsWithin localS
  convert df using 1
  apply ContinuousLinearMap.ext
  intro a
  change E f ((E j).symm a)=E f (B (B.symm ((E j).symm a)))
  rw [B.apply_symm_apply]
end ExtendibilityPaper.SectionNine.BridgeSpine
