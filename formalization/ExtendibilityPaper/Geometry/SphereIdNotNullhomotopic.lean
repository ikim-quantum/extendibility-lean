import ExtendibilityPaper.Geometry.GraphLensGaussInterior
import QICLean.Topology.CompactConvexFixedPoint

/-!
# The identity of a unit sphere is not nullhomotopic

For every finite-dimensional real normed space `F`, the identity of the unit sphere is not
nullhomotopic. The proof goes through the no-retraction theorem, which is derived from the
Brouwer fixed-point theorem of `QICLean`. Consequences for the Gauss maps of graph lenses follow.
-/

noncomputable section
open Set Topology unitInterval Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe

section Brouwer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Brouwer's fixed-point theorem for the closed unit ball of a finite-dimensional real
normed space. -/
theorem brouwer_closedBall {f : F → F} (hf : ContinuousOn f (closedBall 0 1))
    (hm : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : F) 1, f x = x := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv (Module.finBasis ℝ F).equivFun
  obtain ⟨z, hz, hfz⟩ := brouwer_fixedPoint_compactConvex
    (S := e '' closedBall (0 : F) 1) (T := fun w => e (f (e.symm w)))
    ⟨e 0, 0, by simp, rfl⟩
    ((isCompact_closedBall (0 : F) 1).image e.continuous)
    ((convex_closedBall (0 : F) 1).linear_image e.toLinearEquiv.toLinearMap)
    (by
      have h1 : ContinuousOn (fun w => e.symm w) (e '' closedBall (0 : F) 1) :=
        e.symm.continuous.continuousOn
      refine e.continuous.comp_continuousOn (hf.comp h1 ?_)
      rintro _ ⟨v, hv, rfl⟩
      simpa using hv)
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨f v, hm hv, by simp⟩)
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨v, hv, ?_⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hfz
  exact e.injective hfz

/-- There is no continuous retraction of the closed unit ball onto the unit sphere. -/
theorem no_retraction_closedBall_sphere (r : F → F)
    (hr : ContinuousOn r (closedBall 0 1))
    (hmaps : ∀ v ∈ closedBall (0 : F) 1, ‖r v‖ = 1)
    (hfix : ∀ v : F, ‖v‖ = 1 → r v = v) : False := by
  obtain ⟨x, hx, hxe⟩ := brouwer_closedBall (f := fun v => -r v) hr.neg
    (fun v hv => by simp [hmaps v hv])
  have hn : ‖x‖ = 1 := by
    rw [← hxe, norm_neg, hmaps x hx]
  have := hfix x hn
  have h2 : x = -x := by
    nth_rewrite 1 [← hxe]; rw [this]
  have : x = 0 := by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
    simpa using this
  simp [this] at hn

/-- The identity of the unit sphere of a finite-dimensional real normed space is not
nullhomotopic. -/
theorem not_nullhomotopic_id_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ¬ (ContinuousMap.id {v : F // ‖v‖ = 1}).Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  let t : F → I := fun v => Set.projIcc 0 1 zero_le_one (2 - 2 * ‖v‖)
  have ht : Continuous t := continuous_projIcc.comp (by fun_prop)
  let A : Set F := {v | 1 / 2 ≤ ‖v‖}
  let B : Set F := {v | ‖v‖ ≤ 1 / 2}
  let g : A → F := fun v => (H (t v, ⟨NormedSpace.normalize (v : F),
    NormedSpace.norm_normalize (norm_ne_zero_iff.mp
      (lt_of_lt_of_le (by norm_num) v.2).ne')⟩)).val
  let r : F → F := fun v => if h : 1 / 2 ≤ ‖v‖ then g ⟨v, h⟩ else y.val
  have hgcont : Continuous g := by
    refine continuous_subtype_val.comp (H.continuous.comp (Continuous.prodMk
      (ht.comp continuous_subtype_val) ?_))
    refine Continuous.subtype_mk ?_ _
    have : ContinuousOn (fun v : F => NormedSpace.normalize v) A := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn ?_)
        continuousOn_id
      intro v hv
      exact (lt_of_lt_of_le (by norm_num) hv).ne'
    exact this.domRestrict
  have hrpos : ∀ (v : F) (h : 1 / 2 ≤ ‖v‖), r v = g ⟨v, h⟩ := fun v h => by simp only [r]; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hrneg : ∀ (v : F), ¬ 1 / 2 ≤ ‖v‖ → r v = y.val := fun v h => by simp only [r]; rw [dite_eq_right_of_eq_false (eq_false h)]
  have hrA : ContinuousOn r A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hgcont.congr fun v => (hrpos v v.2).symm
  have hy1 : ∀ v : F, ‖v‖ ≤ 1 / 2 → r v = y.val := by
    intro v hv
    by_cases h : 1 / 2 ≤ ‖v‖
    · have hv' : ‖v‖ = 1 / 2 := le_antisymm hv h
      have ht1 : t v = 1 := by
        apply Subtype.ext
        simp [t, Set.projIcc, hv']
        norm_num
      rw [hrpos v h]
      simp only [g, ht1]
      have := H.apply_one ⟨NormedSpace.normalize v, NormedSpace.norm_normalize
        (norm_ne_zero_iff.mp (by rw [hv']; norm_num))⟩
      simp [this]
    · exact hrneg v h
  have hrB : ContinuousOn r B := by
    refine (continuousOn_const (c := y.val)).congr ?_
    intro v hv
    exact hy1 v hv
  have hrc : ContinuousOn r (A ∪ B) := hrA.union_of_isClosed hrB
    (isClosed_le continuous_const continuous_norm) (isClosed_le continuous_norm continuous_const)
  have hAB : A ∪ B = univ := by
    ext v; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact (le_total _ _).symm
  rw [hAB] at hrc
  refine no_retraction_closedBall_sphere r (hrc.mono (subset_univ _)) ?_ ?_
  · intro v _
    by_cases h : 1 / 2 ≤ ‖v‖
    · rw [hrpos v h]
      exact (H _).property
    · rw [hrneg v h]; exact y.property
  · intro v hv
    have h : 1 / 2 ≤ ‖v‖ := by rw [hv]; norm_num
    have ht0 : t v = 0 := by
      apply Subtype.ext
      simp [t, Set.projIcc, hv]
    rw [hrpos v h]
    simp only [g, ht0]
    have hn : NormedSpace.normalize v = v := by
      simp [NormedSpace.normalize, hv]
    have := H.apply_zero (⟨NormedSpace.normalize v, NormedSpace.norm_normalize
      (norm_ne_zero_iff.mp (by rw [hv]; norm_num))⟩ : {v : F // ‖v‖ = 1})
    simp only [ContinuousMap.id_apply] at this
    rw [this]
    exact hn

end Brouwer

section Project

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The identity of the project's unit sphere in `E × ℝ` is not nullhomotopic. -/
theorem not_nullhomotopic_id_unitSphere :
    ¬ (ContinuousMap.id (UnitSphere E)).Nullhomotopic :=
  not_nullhomotopic_id_sphere (F := WithLp 2 (E × ℝ))

/-- A map homotopic to the identity of the unit sphere is not nullhomotopic. -/
theorem not_nullhomotopic_of_homotopic_id {f : C(UnitSphere E, UnitSphere E)}
    (hf : f.Homotopic (ContinuousMap.id (UnitSphere E))) : ¬ f.Nullhomotopic := by
  rintro ⟨y, hy⟩
  exact not_nullhomotopic_id_unitSphere ⟨y, hf.symm.trans hy⟩

namespace GraphLens

/-- The Gauss map at an interior point of a graph lens is not nullhomotopic. -/
theorem interiorGaussMap_not_nullhomotopic (g : GraphLens E) (x : E × ℝ)
    (hx : x ∈ g.interior) : ¬ (g.interiorGaussMap x hx).Nullhomotopic :=
  not_nullhomotopic_of_homotopic_id (g.interiorGaussMap_homotopic_id x hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point off the graph sphere lies in the closed lens only if it is in the strict interior. -/
theorem mem_interior_of_mem_closedLens_of_avoid (g : GraphLens E) (x : E × ℝ)
    (hav : ∀ p, g.euclideanSphereMap p ≠ WithLp.toLp 2 x) (hc : x ∈ g.closedLens) :
    x ∈ g.interior := by
  have hn : x ∉ Set.range (graphSphereMap g.lower g.upper) := by
    rintro ⟨p, hp⟩
    exact hav p (congrArg (WithLp.toLp 2) hp)
  rw [range_graphSphereMap g.boundary_eq] at hn
  obtain ⟨h1, h2, h3⟩ := hc
  have hl : x.2 ≠ g.lower x.1 := fun h => hn (Or.inl ⟨h1, h⟩)
  have hu : x.2 ≠ g.upper x.1 := fun h => hn (Or.inr ⟨h1, h⟩)
  refine ⟨?_, lt_of_le_of_ne h2 (Ne.symm hl), lt_of_le_of_ne h3 hu⟩
  refine lt_of_le_of_ne h1 fun h => hl ?_
  have hb := g.boundary_eq _ h
  linarith

/-- For a point off the graph sphere, lying in the strict interior of the graph lens is
equivalent to the Gauss map at that point being not nullhomotopic. -/
theorem mem_interior_iff_not_nullhomotopic (g : GraphLens E) (x : E × ℝ)
    (hav : ∀ p, g.euclideanSphereMap p ≠ WithLp.toLp 2 x) :
    x ∈ g.interior ↔
      ¬ (gaussMap g.euclideanSphereMap (WithLp.toLp 2 x) hav).Nullhomotopic := by
  constructor
  · intro hx
    exact g.interiorGaussMap_not_nullhomotopic x hx
  · intro hnn
    by_contra hx
    exact hnn (g.gaussMap_nullhomotopic x fun hc =>
      hx (g.mem_interior_of_mem_closedLens_of_avoid x hav hc))

end GraphLens

end Project

end ExtendibilityPaper.Geometry.MicroRecipe
