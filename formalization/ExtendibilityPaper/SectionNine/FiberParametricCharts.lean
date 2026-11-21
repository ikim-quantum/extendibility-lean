import ExtendibilityPaper.Geometry.WorkingCollarNearbyCover
import ExtendibilityPaper.Geometry.WorkingCollarLiftInverse
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion

/-! Physical charts at original points can be inverted jointly with an
arbitrary moving family of tame host immersions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {P : Type*} [TopologicalSpace P]

theorem exists_family_original_chart (q : P→Point b R) (hq : Continuous q)
    {a : ℝ} (ha : 0<a) (haR : a<R) (t : P) (x : M) :
    ∃ e : OpenPartialHomeomorph (P×Completion b a) (P×Ambient d),
      (t,original b a x)∈e.source ∧
      (fun z : P×Completion b a => (z.1,(q z.1).completedMap a z.2)) = e := by
  classical
  let c := a/2
  let s := a/4
  have hca : c<a := half_lt_self ha
  have hsc : s<c := by dsimp [s,c]; linarith
  have hs : 0<s := by dsimp [s]; positivity
  have hsa := hsc.le.trans hca.le
  let L := (q t).nearbyCompletionLift a c (hs.le.trans hsc.le) hca haR a hca
  obtain ⟨O,hO,htO,hgood⟩ := (q t).exists_open_completed_lift_embedding_cover a c s hs.le hsc hca.le haR L
  let U := q ⁻¹' O
  have hU : IsOpen U := hO.preimage hq
  have htU : t∈U := htO
  let par (z : U) : L.maps := ⟨(q z.val).completedContinuous c,(hgood _ z.property).choose⟩
  have hpar : Continuous par :=
    (((Point.continuous_completedContinuous (b := b) (hs.le.trans hsc.le)).comp hq).comp continuous_subtype_val).subtype_mk _
  let E (z:U) := L.map (par z)
  have hE : Continuous (fun z : U×Completion b c => E z.1 z.2) :=
    L.continuous_lift.comp ((hpar.comp continuous_fst).prodMk continuous_snd)
  have hcov (z : U) : range (inclusion (b := b) hsa) ⊆ range (E z) :=
    (hgood _ z.property).choose_spec.2
  have hinj (z : U) : Function.Injective (E z) := (hgood _ z.property).choose_spec.1.injective
  let I (z : U) := inverseLift (E z) hsa (hcov z)
  have hI : Continuous (fun z : U×Completion b s => I z.1 z.2) :=
    continuous_inverseLift_joint (P := U) (b := b) (c := c)
      (fun t z => E t z) hsa hcov hE hinj
  have hphysical (u : U) (z : Completion b s) :
      (q u.val).completedMap c (I u z) = (q t).completedMap s z :=
    inverseLift_physical (q t) (q u.val) _ hsa (hcov u) (fun z => L.physical (par u,z)) z
  obtain ⟨_,_,e,hex,he,_,_⟩ := (q t).exists_original_ball_chart s hs (hsa.trans_lt haR) s hs x
  let B := U ×ˢ e.target
  have hB : IsOpen B := hU.prod e.open_target
  let F := fun z : P×Completion b a => (z.1,(q z.1).completedMap a z.2)
  have hF : Continuous F := continuous_fst.prodMk
    ((Point.continuous_completedMap_joint ha.le).comp (hq.prodMap continuous_id))
  have htx : F (t,original b a x) ∈ B := by
    refine ⟨htU,?_⟩
    change (q t).completedMap a (original b a x) ∈ e.target
    simpa only [←he,Point.completedMap_original] using e.map_source hex
  let J : B → P×Completion b a := fun z => (z.val.1,
    inclusion hca.le (I ⟨z.val.1,z.property.1⟩ (e.symm z.val.2)))
  have hJ : Continuous J := by
    have hu : Continuous (fun z : B => (⟨z.val.1,z.property.1⟩ : U)) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hy : Continuous (fun z : B => e.symm z.val.2) :=
      e.continuousOn_symm.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun z => z.property.2)
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((WorkingCollar.continuous_inclusion hca.le).comp (hI.comp (hu.prodMk hy)))
  have hjright (z : B) : F (J z) = z.val := by
    refine Prod.ext rfl ?_
    change (q z.val.1).completedMap a (inclusion hca.le _) = z.val.2
    rw [Point.completedMap_inclusion,hphysical ⟨z.val.1,z.property.1⟩ (e.symm z.val.2),he,e.right_inv z.property.2]
  have hjbase : J ⟨F (t,original b a x),htx⟩ = (t,original b a x) := by
    let t₀ : U := ⟨t,htU⟩
    have he₀ : e.symm ((q t).completedMap a (original b a x)) = original b s x := by
      rw [Point.completedMap_original,← e.left_inv hex]
      rw [← he,Point.completedMap_original]
    have hEt (z : Completion b c) : E t₀ z = inclusion hca.le z := L.base_lift z
    have hIt : I t₀ (original b s x) = original b c x := by
      apply hinj t₀
      rw [show E t₀ (I t₀ (original b s x)) = _ from inverseLift_right _ _ _ _, hEt]
      rfl
    refine Prod.ext rfl ?_
    change inclusion hca.le (I t₀ (e.symm ((q t).completedMap a (original b a x)))) = _
    rw [he₀,hIt,inclusion_original]
  let J' (z : P×Ambient d) : P×Completion b a := if hz : z∈B then J ⟨z,hz⟩ else (t,original b a x)
  have hJ' : ContinuousOn J' B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hJ.congr (fun z => by simp [J',z.property])
  apply exists_openPartialHomeomorph_of_local_section hF
    (Point.completedMap_parameterized_isLocallyInjective q hq ha.le haR _) hB htx J' hJ'
  · intro y hy
    simpa only [J',dif_pos hy] using hjright ⟨y,hy⟩
  · simpa only [J',dif_pos htx] using hjbase

end ExtendibilityPaper.SectionNine.MovingAnnuli
