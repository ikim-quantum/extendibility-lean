import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportWidth
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCover
import ExtendibilityPaper.Geometry.WorkingCollarLiftInverse
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion

/-! Uniform inverse motion on the entire strict interior of a moving host completion. -/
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

theorem exists_family_interior_chart (q : P→Point b R) (hq : Continuous q)
    {a w : ℝ} (hw : 0≤w) (hwa : w<a) (haR : a<R) (t : P) (x : Completion b w) :
    ∃ e : OpenPartialHomeomorph (P×Completion b a) (P×Ambient d),
      (t,inclusion hwa.le x)∈e.source ∧
      (fun z : P×Completion b a => (z.1,(q z.1).completedMap a z.2)) = e := by
  classical
  have ha := hw.trans_lt hwa
  let c := (w+2*a)/3
  let s := (2*w+a)/3
  have hca : c<a := by dsimp [c]; linarith
  have hsc : s<c := by dsimp [s,c]; linarith
  have hws : w<s := by dsimp [s]; linarith
  have hs := hw.trans_lt hws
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
  obtain ⟨e,hex,he⟩ := (q t).exists_interior_openPartialHomeomorph s hs (hsa.trans_lt haR)
    (inclusion hws.le x) ((neg_lt_neg hws).trans_le (height_lower_bound hw x))
  let B := U ×ˢ e.target
  have hB : IsOpen B := hU.prod e.open_target
  let F := fun z : P×Completion b a => (z.1,(q z.1).completedMap a z.2)
  have hF : Continuous F := continuous_fst.prodMk
    ((Point.continuous_completedMap_joint ha.le).comp (hq.prodMap continuous_id))
  have htx : F (t,inclusion hwa.le x) ∈ B := by
    refine ⟨htU,?_⟩
    change (q t).completedMap a (inclusion hwa.le x) ∈ e.target
    simpa only [←he,Point.completedMap_inclusion] using e.map_source hex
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
  have hjbase : J ⟨F (t,inclusion hwa.le x),htx⟩ = (t,inclusion hwa.le x) := by
    let t₀ : U := ⟨t,htU⟩
    have he₀ : e.symm ((q t).completedMap a (inclusion hwa.le x)) = inclusion hws.le x := by
      have hh : (q t).completedMap a (inclusion hwa.le x) = e (inclusion hws.le x) := by
        rw [←he,Point.completedMap_inclusion,Point.completedMap_inclusion]
      exact hh ▸ e.left_inv hex
    have hEt (z : Completion b c) : E t₀ z = inclusion hca.le z := L.base_lift z
    have hIt : I t₀ (inclusion hws.le x) = inclusion (hws.le.trans hsc.le) x := by
      apply hinj t₀
      rw [show E t₀ (I t₀ (inclusion hws.le x)) = _ from inverseLift_right _ _ _ _, hEt]
      rfl
    refine Prod.ext rfl ?_
    change inclusion hca.le (I t₀ (e.symm ((q t).completedMap a (inclusion hwa.le x)))) = _
    rw [he₀,hIt]; rfl
  let J' (z : P×Ambient d) : P×Completion b a := if hz : z∈B then J ⟨z,hz⟩ else (t,inclusion hwa.le x)
  have hJ' : ContinuousOn J' B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hJ.congr (fun z => by simp [J',z.property])
  apply exists_openPartialHomeomorph_of_local_section hF
    (Point.completedMap_parameterized_isLocallyInjective q hq ha.le haR _) hB htx J' hJ'
  · intro y hy
    simpa only [J',dif_pos hy] using hjright ⟨y,hy⟩
  · simpa only [J',dif_pos htx] using hjbase


/-- Every short Euclidean displacement has an inverse on the specified host
sheet, uniformly over time and over the closed narrower completion. -/
theorem exists_uniform_inverse_step [CompactSpace P] [T2Space P]
    (q : P → Point b R) (hq : Continuous q) {a w : ℝ}
    (hw : 0≤w) (hwa : w<a) (haR : a<R) :
    ∃ δ : ℝ, 0<δ ∧ ∃ G : C((P × Completion b w) × Metric.ball (0:Ambient d) δ,Completion b a),
      (∀ t z v, (q t).completedMap a (G ((t,z),v))=(q t).completedMap w z+v.val) ∧
      ∀ t z (hz : (0:Ambient d) ∈ Metric.ball 0 δ),
        G ((t,z),⟨0,hz⟩)=inclusion hwa.le z := by
  let F (v : P×Completion b a) := (v.1,(q v.1).completedMap a v.2)
  have hF : Continuous F := continuous_fst.prodMk
    ((Point.continuous_completedMap_joint (hw.trans hwa.le)).comp (hq.prodMap continuous_id))
  let Q (v : Ambient d) (x : P×Completion b w) := (x.1,(q x.1).completedMap w x.2+v)
  have hQ : Continuous (fun z : Ambient d×(P×Completion b w) => Q z.1 z.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (((Point.continuous_completedMap_joint hw).comp ((hq.prodMap continuous_id).comp continuous_snd)).add continuous_fst)
  let B (v : Ambient d) : C(P×Completion b w,P×Ambient d) := ⟨Q v,hQ.comp (continuous_const.prodMk continuous_id)⟩
  have hB : Continuous B := ContinuousMap.continuous_of_continuous_uncurry _ hQ
  let init : C(P×Completion b w,P×Completion b a) :=
    ⟨fun z => (z.1,inclusion hwa.le z.2),continuous_id.prodMap (continuous_inclusion hwa.le)⟩
  obtain ⟨L⟩ := nonempty_nearbyMapLift F hF
    (Point.completedMap_parameterized_isLocallyInjective q hq (hw.trans hwa.le) haR)
    init (B 0) (fun z => Prod.ext rfl (by simpa [Q,B,init,F] using (q z.1).completedMap_inclusion hwa.le z.2))
    (fun z => exists_family_interior_chart q hq hw hwa haR z.1 z.2)
    univ isOpen_univ (fun _ => mem_univ _)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((L.open_maps.preimage hB).mem_nhds L.base_mem)
  let D (v : Metric.ball (0:Ambient d) δ) : L.maps := ⟨B v.val,hball v.property⟩
  have hD : Continuous D := (hB.comp continuous_subtype_val).subtype_mk _
  let G (z : (P×Completion b w) × Metric.ball (0:Ambient d) δ) :=
    (L.lift (D z.2,z.1)).2
  have hG : Continuous G := continuous_snd.comp
    (L.continuous_lift.comp ((hD.comp continuous_snd).prodMk continuous_fst))
  refine ⟨δ,hδ,⟨G,hG⟩,?_,?_⟩
  · intro t z v
    have h := L.physical (D v,(t,z))
    have ht : (L.lift (D v,(t,z))).1=t := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    change (q (L.lift (D v,(t,z))).1).completedMap a _=(q t).completedMap w z+v.val at he
    rwa [ht] at he
  · intro t z hz
    exact congrArg Prod.snd (L.base_lift (t,z))

end ExtendibilityPaper.SectionNine.MovingAnnuli
