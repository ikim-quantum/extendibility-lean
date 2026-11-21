import ExtendibilityPaper.SectionNine.BridgeThreeDiskReference
import ExtendibilityPaper.SectionNine.BridgeCapRimChart

/-! A single ambient inverse chart at each entire reference attaching face.
At the near cut this inverts the extra change from the end hemisphere to
the middle ball. At the far cut it identifies a neighborhood of the curved
cut in the uncut reference ball with a neighborhood of the flat disk. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Only the behavior near the compact set enters. The rational maps of
the reference construction can have poles away from it. -/
private theorem chart_near_face {K : Set V} (compact : IsCompact K)
    {f : V → V} (inj : InjOn f K)
    (sm : ∀ x∈K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (reg : ∀ x∈K, RegularAt f x) :
    ∃ e : OpenPartialHomeomorph V V, K ⊆ e.source ∧
      (∀ x, e x = f x) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let S := interior {x | ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible}
  have inside : K ⊆ S := by
    intro x hx
    have inv : (fderiv ℝ f x).IsInvertible :=
      ⟨((fderiv ℝ f x).toLinearMap.linearEquivOfInjective
        ((reg x hx).injective_fderiv) rfl).toContinuousLinearEquiv,rfl⟩
    have near := ((sm x hx).self_of_nhds).continuousAt_fderiv (by simp)
    exact mem_interior_iff_mem_nhds.mpr ((sm x hx).and
      (near.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds inv)))
  have localDeriv {x : V} (hx : x ∈ S) :
      ∃ L : V ≃L[ℝ] V, HasFDerivAt f L.toContinuousLinearMap x := by
    obtain ⟨hs,hinv⟩ := interior_subset hx
    obtain ⟨L,eq⟩ := hinv
    exact ⟨L,eq ▸ (hs.differentiableAt (by simp)).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn f S := by
    intro x hx
    obtain ⟨L,hL⟩ := localDeriv hx
    have hs := (interior_subset hx).1
    exact ⟨hs.toOpenPartialHomeomorph f hL (by simp),
      hs.mem_toOpenPartialHomeomorph_source hL (by simp),rfl⟩
  obtain ⟨U,hU,kU,injU⟩ := inj.exists_isOpen_superset compact
    (fun x hx => (interior_subset (inside hx)).1.continuousAt)
    (fun x hx => by
      obtain ⟨e,he,eq⟩ := loc x (inside hx)
      exact ⟨e.source,e.open_source.mem_nhds he,eq ▸ e.injOn⟩)
  let W := U ∩ S
  have op : IsOpen W := hU.inter isOpen_interior
  have sub : W ⊆ S := inter_subset_right
  have hOpen : IsOpenMap (W.domRestrict f) := by
    apply IsLocalHomeomorph.isOpenMap
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact loc.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => sub x.property)
  have sw : ContDiffOn ℝ ∞ f W := fun x hx => (interior_subset (sub hx)).1.contDiffWithinAt
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injU.mono (inter_subset_left (t:=S))).toPartialEquiv f W) sw.continuousOn hOpen op
  refine ⟨e,subset_inter kU inside,fun _ => rfl,sw,?_⟩
  intro y hy
  obtain ⟨L,hL⟩ := localDeriv (sub (e.map_target hy))
  exact (e.contDiffAt_symm hy hL (interior_subset (sub (e.map_target hy))).1).contDiffWithinAt

variable {p : V}

omit [FiniteDimensional ℝ V] in
private theorem smooth_near_fold {x : V} (hx : foldDen p x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fold p) y :=
  (contDiff_foldDen.continuous.continuousAt.eventually_ne hx).mono fun _ hy => contDiffAt_fold hy

omit [FiniteDimensional ℝ V] in
private theorem smooth_near_sigma {x : V} (hx : x ≠ (2:ℝ) • p) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (sigma p) y :=
  Filter.Eventually.mono (isOpen_ne.mem_nhds hx) fun _ hy => contDiffAt_invo 3 hy

private theorem isCompact_back : IsCompact (backHemisphere p) := by
  have cl : IsClosed (backHemisphere p) := (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le (continuous_const.inner (𝕜 := ℝ) (f := fun _ : V => p) continuous_id) continuous_const)
  exact (isCompact_closedBall (0:V) 1).of_isClosed_subset cl backHemisphere_subset

/-- One smooth inverse for the near transition on a whole neighborhood of
the back hemisphere, including its boundary. -/
theorem near_face_chart (hp : ‖p‖=1) :
    ∃ e : OpenPartialHomeomorph V V, backHemisphere p ⊆ e.source ∧
      (∀ x, e x = transition p x) ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have inj : InjOn (transition p) (backHemisphere p) := (transition_injOn hp).mono (by
    intro x hx
    exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  apply chart_near_face isCompact_back inj _ (fun x hx => transition_regularAt hp hx.1 (by linarith [hx.2]))
  intro x hx
  have pos : 0 ≤ ⟪p,sigma p x⟫_ℝ := by
    rw [inner_sigma_sphere hp hx.1]
    exact div_nonneg (by linarith [hx.2]) (by linarith [hx.2])
  have sx : sigma p x ∈ halfBall p := ⟨(norm_sigma_eq_one hp hx.1).le,pos⟩
  have sg := smooth_near_sigma (ne_two hp hx.1.le)
  have fd := smooth_near_fold (zero_lt_one.trans_le (one_le_foldDen hp sx)).ne'
  filter_upwards [sg,(sg.self_of_nhds.continuousAt.tendsto.eventually fd)] with y s f
  exact f.comp y s

omit [FiniteDimensional ℝ V] in
private theorem face1_subset_end {x : V} (hx : x ∈ face1 p) : x∈end1 p := ⟨hx.1,hx.2.le⟩

private theorem isCompact_face1 (hp : ‖p‖=1) : IsCompact (face1 p) := by
  rw [←mid_inter_end1]
  exact (isCompact_mid hp).inter_right (isCompact_end1 hp).isClosed

/-- One smooth coordinate on a whole neighborhood of the *curved* second
cutting disk. It takes that disk onto the flat reference disk. -/
theorem far_face_chart (hp : ‖p‖=1) :
    ∃ e : OpenPartialHomeomorph V V, face1 p ⊆ e.source ∧
      (∀ x, e x = sigma p (fold p x)) ∧ e '' face1 p = face0 p ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have inj : InjOn (sigma p ∘ fold p) (face1 p) := by
    intro x hx y hy eq
    change sigma p (fold p x) = sigma p (fold p y) at eq
    apply fold_injOn hp hx.1 hy.1
    rw [← sigma_sigma hp (norm_fold_le hp hx.1),eq,sigma_sigma hp (norm_fold_le hp hy.1)]
  obtain ⟨e,inside,he,sm,si⟩ := chart_near_face (isCompact_face1 hp) inj
    (fun x hx => by
      have f := smooth_near_fold (zero_lt_one.trans_le (one_le_foldDen hp hx.1)).ne'
      have s := smooth_near_sigma (ne_two hp (norm_fold_le hp hx.1))
      filter_upwards [f,f.self_of_nhds.continuousAt.tendsto.eventually s] with y fy sy
      exact sy.comp y fy)
    (fun x hx => sigma_fold_regularAt hp hx.1 (rim_disjoint_end1 hp (face1_subset_end hx)))
  exact ⟨e,inside,he,(image_congr (fun x _ => he x)).trans (sigma_fold_image_face1 hp),sm,si⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.near_face_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.far_face_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
