import ExtendibilityPaper.SectionNine.BridgeShellMaterialMotion

/-! # Regularity of the extension over the whole source

At a moved point the signed collar coordinates recover the derivative
of the source map. Composing those coordinates with the cylinder
diffeomorphism keeps the derivative injective up to the boundary. On
the complement of a compact inner band the map is the identity. -/
noncomputable section
set_option quotPrecheck false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.InwardCollarMotion
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R a : ℝ} (p : Point b R) (T : InwardCollarMotion (d:=d) N a)
local notation "Cyl" => (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)

private theorem compact_support_band (haR : a<R) :
    ∃ K : Set M, IsCompact K ∧ K⊆p.collar.chart.target ∧ ∀ x∉K, ∀ t, T.push p t x=x := by
  let : CompactSpace N := b.compactSpace
  let mark (z : N × Icc (0:ℝ) a) := (z.1,inwardHalf z.2.val)
  have cont : Continuous mark := continuous_fst.prodMk (continuous_inwardHalf.comp
    (continuous_subtype_val.comp continuous_snd))
  have src (z : N×Icc (0:ℝ) a) : mark z ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    change max 0 z.2.val<R
    rw [max_eq_right z.2.property.1]
    exact z.2.property.2.trans_lt haR
  let place := p.collar.chart ∘ mark
  have cp : Continuous place := p.collar.chart.continuousOn.comp_continuous cont src
  refine ⟨range place,isCompact_range cp,?_,?_⟩
  · rintro _ ⟨z,rfl⟩; exact p.collar.chart.map_source (src z)
  · intro x hx t
    by_cases hit : x∈p.collar.chart.target
    · let w := p.collar.chart.symm x
      have depth : a≤ImmersedRegion.collarParameter w := by
        by_contra small
        have pos := ImmersedRegion.collarParameter_nonneg w
        apply hx
        refine ⟨(w.1,⟨_,⟨pos,(not_le.mp small).le⟩⟩),?_⟩
        change p.collar.chart (w.1,inwardHalf (w.2.val 0))=x
        rw [inwardHalf_of_half]
        exact p.collar.chart.right_inv hit
      rw [push,ite_eq_left hit,T.param_fixed t depth,p.collar.chart.right_inv hit]
    · exact T.push_off p t hit

theorem smooth_push (haR : a<R) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞
      (fun z : ℝ × M => T.push p z.1 z.2) := by
  obtain ⟨K,hK,KT,fixed⟩ := compact_support_band p T haR
  intro z
  by_cases target : z.2∈p.collar.chart.target
  · have start := p.collar.chart.map_target target
    have path := (T.smooth_param).contMDiffAt.comp z
      (contMDiffAt_fst.prodMk (((p.collar.smooth_symm _ target).contMDiffAt
        (p.collar.chart.open_target.mem_nhds target)).comp z contMDiffAt_snd))
    have endpt := T.param_mem_source p haR z.1 start
    have reg := ((p.collar.smooth _ endpt).contMDiffAt (p.collar.chart.open_source.mem_nhds endpt)).comp z path
    apply reg.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually (p.collar.chart.open_target.mem_nhds target)]
      with y hy using if_pos hy
  · apply (contMDiffAt_snd (I:=𝓘(ℝ,ℝ)) (J:=𝓡∂ d)).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually (hK.isClosed.isOpen_compl.mem_nhds (fun h => target (KT h)))]
      with y hy using fixed y.2 hy y.1

theorem smooth_push_time (haR : a<R) (t : ℝ) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (T.push p t) :=
  (T.smooth_push p haR).comp (contMDiff_const.prodMk contMDiff_id)

private def signedReadout (x : M) := signed (p.collar.chart.symm x)

private theorem smooth_readout {x : M} (hx : x∈p.collar.chart.target) :
    ContMDiffAt (𝓡∂ d) Cyl ∞ (signedReadout p) x :=
  smooth_signed.contMDiffAt.comp x ((p.collar.smooth_symm _ hx).contMDiffAt
    (p.collar.chart.open_target.mem_nhds hx))

private theorem readout_recovers {x : M} (hx : x∈p.collar.chart.target) :
    p.f.map x = rimOffset p (signedReadout p x).1 (signedReadout p x).2 := by
  have h := p.collar.normal_formula _ (p.collar.chart.map_target hx)
  rw [p.collar.chart.right_inv hx] at h
  simpa only [rimOffset,signedReadout,signed,neg_smul,sub_eq_add_neg] using h

private theorem readout_regular {x : M} (hx : x∈p.collar.chart.target) :
    Injective (mfderiv (𝓡∂ d) Cyl (signedReadout p) x) := by
  let phys (z : N × ℝ) := rimOffset p z.1 z.2
  have sp : ContMDiff Cyl (𝓡 d) ∞ phys := (p.f.boundaryMap.contMDiff.comp contMDiff_fst).add
    (contMDiff_snd.smul (p.normal.map.contMDiff.comp contMDiff_fst))
  have near : (fun m => p.f.map m) =ᶠ[𝓝 x] phys ∘ signedReadout p :=
    Filter.Eventually.mono (p.collar.chart.open_target.mem_nhds hx)
      (fun _ hit => readout_recovers p hit)
  have eq := near.mfderiv_eq (I:=𝓡∂ d) (I':=𝓡 d)
  rw [mfderiv_comp x (sp.mdifferentiableAt (by simp)) ((smooth_readout p hx).mdifferentiableAt (by simp))] at eq
  intro v w same
  apply p.f.differential_injective x
  change (mfderiv (𝓡∂ d) (𝓡 d) (fun m => p.f.map m) x) v = _
  rw [eq]
  simp only [ContinuousLinearMap.comp_apply, same]

private theorem readout_push {x : M} (hx : x∈p.collar.chart.target) (haR : a<R) (t : ℝ) :
    signedReadout p (T.push p t x)= T.map t (signedReadout p x) := by
  simp only [signedReadout,push,if_pos hx,p.collar.chart.left_inv
    (T.param_mem_source p haR t (p.collar.chart.map_target hx)),T.signed_param]

theorem push_regular (haR : a<R) (t : ℝ) (x : M) : Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (T.push p t) x) := by
  by_cases hx : x∈p.collar.chart.target
  · have htx := (T.push_mem_iff p haR t x).mpr hx
    have near : signedReadout p ∘ T.push p t =ᶠ[𝓝 x] (T.map t) ∘ signedReadout p :=
      Filter.Eventually.mono (p.collar.chart.open_target.mem_nhds hx)
        (fun _ hit => readout_push p T hit haR t)
    have eq := near.mfderiv_eq (I:=𝓡∂ d) (I':=Cyl)
    rw [mfderiv_comp x ((smooth_readout p htx).mdifferentiableAt (by simp))
      ((T.smooth_push_time p haR t).mdifferentiableAt (by simp)),mfderiv_comp x
      ((T.map t).contMDiff.mdifferentiableAt (by simp)) ((smooth_readout p hx).mdifferentiableAt (by simp))] at eq
    intro v w same
    apply readout_regular p hx
    apply ((T.map t).mfderivToContinuousLinearEquiv (by simp) (signedReadout p x)).injective
    have h := congrArg (mfderiv (𝓡∂ d) Cyl (signedReadout p) (T.push p t x)) same
    exact (DFunLike.congr_fun eq v).symm.trans (h.trans (DFunLike.congr_fun eq w))
  · obtain ⟨K,hK,KT,fixed⟩ := compact_support_band p T haR
    have near : T.push p t =ᶠ[𝓝 x] id :=
      Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds (fun h => hx (KT h)))
        (fun y hy => fixed y hy t)
    rw [near.mfderiv_eq (I:=𝓡∂ d) (I':=𝓡∂ d),mfderiv_id]
    exact injective_id

/-- The given immersion precomposed with the motion of its material. -/
def region (haR : a<R) (t : ℝ) : ImmersedRegion d M N where
  boundary := p.f.boundary
  map := ⟨p.f.map ∘ T.push p t,p.f.map.contMDiff.comp (T.smooth_push_time p haR t)⟩
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ d) (𝓡 d) (p.f.map ∘ T.push p t) x)
    rw [mfderiv_comp x (p.f.map.contMDiff.mdifferentiableAt (by simp))
      ((T.smooth_push_time p haR t).mdifferentiableAt (by simp))]
    exact (p.f.differential_injective _).comp (T.push_regular p haR t x)

end ExtendibilityPaper.SectionNine.BridgeSpine.InwardCollarMotion
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.InwardCollarMotion.region
