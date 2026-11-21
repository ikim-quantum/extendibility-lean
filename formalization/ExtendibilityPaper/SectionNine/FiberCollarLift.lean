import ExtendibilityPaper.SectionNine.FiberParametricCharts
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletion
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion

/-! Lift a thin completed annulus into a bridge directly from its original
source occurrence. A bridge may have many physical sheets: uniqueness in
a local inverse chart retains the specified one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

private def depthClamp (a : ℝ) (t : ℝ) (x : Completion b a) : Completion b a :=
  ⟨(x.val.1,max (-(max t 0)) x.val.2), by
    rcases x.property with h|⟨hn,h⟩
    · left
      rw [h,max_eq_right]
      exact neg_nonpos.mpr (le_max_right _ _)
    · right
      exact ⟨hn,h.1.trans (le_max_right _ _),max_le (neg_nonpos.mpr (le_max_right _ _)) h.2⟩⟩

private theorem continuous_depthClamp (a : ℝ) :
    Continuous (fun p : ℝ × Completion b a => depthClamp a p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
    ((continuous_fst.max continuous_const).neg.max
      ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))

private theorem depthClamp_zero (a : ℝ) (z : Completion b a) :
    depthClamp a 0 z = original b a z.val.1 := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change max (-(max (0:ℝ) 0)) z.val.2 = 0
  simp only [sup_idem,neg_zero]
  rcases z.property with h|h
  · simp [h]
  · exact max_eq_left h.2.2

private theorem depthClamp_inclusion {a t w : ℝ} (ht : 0≤t) (hwt : w≤t) (hwa : w≤a) (hw : 0≤w)
    (z : Completion b w) : depthClamp a t (inclusion hwa z) = inclusion hwa z := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change max (-(max t 0)) z.val.2 = z.val.2
  rw [max_eq_left ht,max_eq_right]
  exact (neg_le_neg hwt).trans (height_lower_bound hw z)

variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- A compact moving annulus can be thickened uniformly inside a prescribed
completion of the moving bridge. The joint lift retains the original source
occurrence and every physical normal coordinate. -/
theorem exists_family_completed_occurrence (p : P→Point b R) (q : P→Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P×M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x)) = (p t).f.map x) (hi : ∀ t, Function.Injective (p t).f.map)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<a ∧ ∀ w, 0≤w → w≤ε →
      ∃ J : P×Completion b w → Completion bH a, Continuous J ∧
      (∀ t, IsClosedEmbedding (fun z => J (t,z))) ∧
      (∀ t z, (q t).completedMap a (J (t,z)) = (p t).completedMap w z) ∧
      ∀ t x, J (t,original b w x) = original bH a (j (t,x)) := by
  let Q (z : P×Completion bH a) := (z.1,(q z.1).completedMap a z.2)
  have hQ : Continuous Q := continuous_fst.prodMk
    ((Point.continuous_completedMap_joint ha.le).comp (hq.prodMap continuous_id))
  let orig (z : P×Completion b a) := (z.1,z.2.val.1)
  have ho : Continuous orig := continuous_fst.prodMk
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
  let base : C(P×Completion b a,P×Ambient d) :=
    ⟨fun z => (z.1,(p z.1).f.map z.2.val.1),continuous_fst.prodMk
      (((Point.continuous_mapContinuous.comp hp).comp continuous_fst).eval
        ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))⟩
  let initial : C(P×Completion b a,P×Completion bH a) :=
    ⟨fun z => (z.1,original bH a (j (orig z))),continuous_fst.prodMk
      ((continuous_original bH a).comp (j.continuous.comp ho))⟩
  obtain ⟨L⟩ := nonempty_nearbyMapLift Q hQ
    (Point.completedMap_parameterized_isLocallyInjective q hq ha.le haR) initial base
    (fun z => Prod.ext rfl (((q z.1).completedMap_original _ _).trans (hj z.1 z.2.val.1)))
    (fun z => exists_family_original_chart q hq ha haR z.1 (j (orig z)))
    univ isOpen_univ (fun _ => mem_univ _)
  let B (t : ℝ) (z : P×Completion b a) := (z.1,(p z.1).completedMap a (depthClamp a t z.2))
  have hB : Continuous (fun v : ℝ×(P×Completion b a) => B v.1 v.2) :=
    (continuous_fst.comp continuous_snd).prodMk ((Point.continuous_completedMap_joint ha.le).comp
      ((hp.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_depthClamp a).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  let F (t : ℝ) : C(P×Completion b a,P×Ambient d) := ⟨B t,hB.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ hB
  have hzero : F 0=base := by
    apply ContinuousMap.ext
    intro z
    refine Prod.ext rfl ?_
    change (p z.1).completedMap a (depthClamp a 0 z.2) = _
    rw [depthClamp_zero, Point.completedMap_original]
    rfl
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((L.open_maps.preimage hF).mem_nhds
    (show 0∈F ⁻¹' L.maps from by change F 0∈L.maps; rw [hzero]; exact L.base_mem))
  obtain ⟨b₀,hb,_,hinj⟩ := Point.exists_uniform_small_embedded_completion p hp (ha.trans haR) hi
  let ε := min (δ/2) (min b₀ (a/2))
  have hε : 0<ε := lt_min (by positivity) (lt_min hb (by positivity))
  have hεa : ε<a := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self ha))
  have hεδ : ε<δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmem : F ε∈L.maps := hball (mem_ball.mpr (by simpa [Real.dist_eq,abs_of_pos hε] using hεδ))
  refine ⟨ε,hε,hεa,?_⟩
  intro w hw hwε
  let hwa := hwε.trans hεa.le
  let k (z : P×Completion b w) := (z.1,inclusion hwa z.2)
  let J (z : P×Completion b w) := (L.map ⟨F ε,hmem⟩ (k z)).2
  have hJ : Continuous J := continuous_snd.comp
    ((L.map ⟨F ε,hmem⟩).continuous.comp (continuous_id.prodMap (WorkingCollar.continuous_inclusion hwa)))
  have hphys (t : P) (z : Completion b w) : (q t).completedMap a (J (t,z)) = (p t).completedMap w z := by
    have h := L.physical (⟨F ε,hmem⟩,k (t,z))
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (L.map ⟨F ε,hmem⟩ (k (t,z))).1=t at h₁
    change (q (L.map ⟨F ε,hmem⟩ (k (t,z))).1).completedMap a (J (t,z)) =
      (p t).completedMap a (depthClamp a ε (inclusion hwa z)) at h₂
    rwa [h₁,depthClamp_inclusion hε.le hwε hwa hw,Point.completedMap_inclusion] at h₂
  refine ⟨J,hJ,fun t => (hJ.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    (fun z z' he => (hinj t w hw (hwε.trans ((min_le_right _ _).trans (min_le_left _ _)))).injective
      ((hphys t z).symm.trans ((congrArg _ he).trans (hphys t z')))),hphys,?_⟩
  intro t x
  let z := k (t,original b w x)
  have hbase : Q (initial z) = F ε z := by
    refine Prod.ext rfl ?_
    change (q t).completedMap a (original bH a (j (t,x))) =
      (p t).completedMap a (depthClamp a ε (inclusion hwa (original b w x)))
    rw [depthClamp_inclusion hε.le hwε hwa hw,Point.completedMap_inclusion,
      Point.completedMap_original,Point.completedMap_original,hj]
  exact congrArg Prod.snd (L.unique ⟨F ε,hmem⟩ z (initial z) (L.original_mem z) hbase).symm

/-- For each prescribed positive host collar width, the entire original
occurrence lifts to embedded closed readout collars of one uniform positive
width and every smaller width. The lift is proved from the physical identity
on the originals and injectivity of the original readout. -/
theorem exists_completed_occurrence (p : Point b R) (q : Point bH R) (j : C(M,MH))
    (hj : ∀ x, q.f.map (j x) = p.f.map x) (hi : Function.Injective p.f.map)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<a ∧ ∀ w, 0≤w → w≤ε →
      ∃ J : Completion b w → Completion bH a, IsClosedEmbedding J ∧
      (∀ z, q.completedMap a (J z) = p.completedMap w z) ∧
      ∀ x, J (original b w x) = original bH a (j x) := by
  let J : C(Unit×M,MH) := j.comp ⟨Prod.snd,continuous_snd⟩
  obtain ⟨ε,hε,hεa,h⟩ := exists_family_completed_occurrence (fun _ : Unit => p) (fun _ => q)
    continuous_const continuous_const J (fun _ => hj) (fun _ => hi) ha haR
  refine ⟨ε,hε,hεa,?_⟩
  intro w hw hwε
  obtain ⟨L,_,hL,hphys,horig⟩ := h w hw hwε
  exact ⟨fun z => L ((),z),hL (),hphys (),horig ()⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli
