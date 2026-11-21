import ExtendibilityPaper.Geometry.SmoothLevelManifold
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The actual closed scalar sublevel as a manifold with boundary

Regular level points have flattening charts into a halfspace. Interior
points have ordinary affine charts translated into its strict interior.
All topology is the inherited topology of the literal closed sublevel.
-/

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothSublevel

variable {d : ℕ} [NeZero d]

private def axis : Ambient d := EuclideanSpace.single 0 1
private theorem norm_axis : ‖axis (d := d)‖ = 1 := by simp [axis]
private theorem inner_axis (z : Ambient d) : inner ℝ (axis (d := d)) z = z 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

private def halfspaceFrame (n : Ambient d) (hn : ‖n‖ = 1) :
    (normalHyperplane n × ℝ) ≃L[ℝ] Ambient d :=
  (((normalHyperplaneCoordinates n hn).trans
    (normalHyperplaneCoordinates (axis (d := d)) norm_axis).symm).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.neg ℝ (M := ℝ))).trans (normalFrame (axis (d := d)) norm_axis)

private theorem halfspaceFrame_zero (n : Ambient d) (hn : ‖n‖ = 1)
    (p : normalHyperplane n × ℝ) : halfspaceFrame n hn p 0 = -p.2 := by
  rw [← inner_axis]
  exact inner_normalFrame (axis (d := d)) norm_axis _

variable {f : Ambient d → ℝ} {a : ℝ}

/-- Actual smooth ambient coordinates which identify the sublevel locally
with a halfspace, and identify the base point's boundary status exactly. -/
theorem exists_sublevel_ambient_chart (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    ∃ e : OpenPartialHomeomorph (Ambient d) (Ambient d),
      x.val ∈ e.source ∧ ContDiff ℝ ∞ (e : Ambient d → Ambient d) ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, f z ≤ a ↔ 0 ≤ e z 0) ∧
      (e x.val 0 = 0 ↔ f x.val = a) := by
  by_cases hxa : f x.val = a
  · have hx := hreg ⟨x.val,hxa⟩
    obtain ⟨e,hxe,hex,he,hF,hG⟩ := SmoothLevel.exists_smooth_level_flattening hf hx
    let Q := halfspaceFrame (SmoothLevel.normal f x.val) (SmoothLevel.norm_normal f hx)
    let c := e.trans Q.toHomeomorph.toOpenPartialHomeomorph
    have hformula (z : Ambient d) : c z 0 = -(f z-f x.val)/‖fderiv ℝ f x.val‖ := by
      change Q (e z) 0 = _
      rw [halfspaceFrame_zero,he]
      simp only [neg_div]
    refine ⟨c,?_,Q.contDiff.comp hF,?_,?_,?_⟩
    · simpa only [c,mfld_simps] using hxe
    · apply hG.comp Q.symm.contDiff.contDiffOn
      intro z hz
      simp only [c,mfld_simps] at hz
      exact hz
    · intro z _
      rw [hformula,hxa]
      rw [le_div_iff₀ hx]
      constructor <;> intro hz <;> linarith
    · rw [hformula,hxa]
      simp
  · have hlt : f x.val < a := lt_of_le_of_ne x.property hxa
    let T : Ambient d ≃ₜ Ambient d := {
      toFun := fun z => z-x.val+axis
      invFun := fun z => z+x.val-axis
      left_inv := fun z => by dsimp; abel
      right_inv := fun z => by dsimp; abel
      continuous_toFun := (continuous_id.sub continuous_const).add continuous_const
      continuous_invFun := (continuous_id.add continuous_const).sub continuous_const }
    let U := {z : Ambient d | f z < a ∧ 0 < T z 0}
    have hU : IsOpen U := (isOpen_lt hf.continuous continuous_const).inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp T.continuous))
    let c := T.toOpenPartialHomeomorph.restr U
    have hxU : x.val ∈ U := by
      refine ⟨hlt,?_⟩
      simp [T,axis]
    refine ⟨c,?_,?_,?_,?_,?_⟩
    · rw [show c.source = univ ∩ U from T.toOpenPartialHomeomorph.restr_source' U hU]
      exact ⟨mem_univ _,hxU⟩
    · exact (contDiff_id.sub contDiff_const).add contDiff_const
    · exact ((contDiff_id.add contDiff_const).sub contDiff_const).contDiffOn
    · intro z hz
      have hzU : z ∈ U := by
        rw [show c.source = univ ∩ U from T.toOpenPartialHomeomorph.restr_source' U hU] at hz
        exact hz.2
      exact iff_of_true hzU.1.le hzU.2.le
    · change (x.val-x.val+axis (d := d)) 0 = 0 ↔ f x.val = a
      simp [axis,hxa]

/-- The ambient chart restricts to a genuine chart of the literal sublevel. -/
theorem exists_sublevel_chart (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    ∃ c : OpenPartialHomeomorph {z : Ambient d | f z ≤ a} (EuclideanHalfSpace d),
      x ∈ c.source ∧ ((c x).val 0 = 0 ↔ f x.val = a) ∧
      ∃ F G : Ambient d → Ambient d,
        ContDiff ℝ ∞ F ∧
        (∀ y ∈ c.target, ContDiffAt ℝ ∞ G y.val) ∧
        (∀ z ∈ c.source, (c z).val = F z.val) ∧
        (∀ y ∈ c.target, (c.symm y).val = G y.val) := by
  classical
  let M := {z : Ambient d | f z ≤ a}
  obtain ⟨e,hxe,hF,hG,hcompat,hboundary⟩ := exists_sublevel_ambient_chart hf hreg x
  let toHalf : M → EuclideanHalfSpace d := fun z => (𝓡∂ d).symm (e z.val)
  have hforward {z : M} (hz : z.val ∈ e.source) : (toHalf z).val = e z.val := by
    dsimp only [toHalf]
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le ((hcompat z.val hz).mp z.property)]
  have hinv {y : EuclideanHalfSpace d} (hy : y.val ∈ e.target) : f (e.symm y.val) ≤ a := by
    apply (hcompat _ (e.map_target hy)).mpr
    rw [e.right_inv hy]
    exact y.property
  let inv : EuclideanHalfSpace d → M := fun y =>
    if hy : y.val ∈ e.target then ⟨e.symm y.val,hinv hy⟩ else x
  have hinv_apply {y : EuclideanHalfSpace d} (hy : y.val ∈ e.target) :
      (inv y).val = e.symm y.val := by simp only [inv,dite_eq_left hy]
  let c : OpenPartialHomeomorph M (EuclideanHalfSpace d) := {
    toFun := toHalf
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := fun z hz => by
      change (toHalf z).val ∈ e.target
      rw [hforward hz]
      exact e.map_source hz
    map_target' := fun y hy => by
      change (inv y).val ∈ e.source
      rw [hinv_apply hy]
      exact e.map_target hy
    left_inv' := fun z hz => by
      apply Subtype.ext
      have ht : (toHalf z).val ∈ e.target := by rw [hforward hz]; exact e.map_source hz
      rw [hinv_apply ht,hforward hz,e.left_inv hz]
    right_inv' := fun y hy => by
      apply Subtype.ext
      have hs : (inv y).val ∈ e.source := by rw [hinv_apply hy]; exact e.map_target hy
      rw [hforward hs,hinv_apply hy,e.right_inv hy]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := (𝓡∂ d).continuous_symm.comp_continuousOn
      (e.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (e.continuousOn_invFun.comp continuous_subtype_val.continuousOn (fun _ hy => hy)).congr
      intro y hy
      exact hinv_apply hy }
  refine ⟨c,hxe,?_,e,e.symm,hF,?_,?_,?_⟩
  · change (toHalf x).val 0 = 0 ↔ f x.val = a
    rw [hforward hxe]
    exact hboundary
  · intro y hy
    exact (hG y.val hy).contDiffAt (e.open_target.mem_nhds hy)
  · intro z hz
    exact hforward hz
  · intro y hy
    exact hinv_apply hy

/-- Smooth extensions of a chart obtained from the actual ambient function. -/
structure SublevelChartData (f : Ambient d → ℝ) (a : ℝ) where
  chart : OpenPartialHomeomorph {z : Ambient d | f z ≤ a} (EuclideanHalfSpace d)
  forward : Ambient d → Ambient d
  inverse : Ambient d → Ambient d
  forward_smooth : ContDiff ℝ ∞ forward
  inverse_smooth : ∀ y ∈ chart.target, ContDiffAt ℝ ∞ inverse y.val
  chart_eq : ∀ z ∈ chart.source, (chart z).val = forward z.val
  symm_eq : ∀ y ∈ chart.target, (chart.symm y).val = inverse y.val

private theorem exists_sublevelChartData (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    ∃ c : SublevelChartData f a,
      x ∈ c.chart.source ∧ ((c.chart x).val 0 = 0 ↔ f x.val = a) := by
  obtain ⟨c,hc,hb,F,G,hF,hG,he,hi⟩ := exists_sublevel_chart hf hreg x
  exact ⟨⟨c,F,G,hF,hG,he,hi⟩,hc,hb⟩

def sublevelChartData (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) : SublevelChartData f a :=
  (exists_sublevelChartData hf hreg x).choose

theorem mem_sublevelChartData_source (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) : x ∈ (sublevelChartData hf hreg x).chart.source :=
  (exists_sublevelChartData hf hreg x).choose_spec.1

theorem sublevelChartData_boundary_iff (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    ((sublevelChartData hf hreg x).chart x).val 0 = 0 ↔ f x.val = a :=
  (exists_sublevelChartData hf hreg x).choose_spec.2

/-- The literal closed sublevel has its constructed halfspace atlas. -/
@[instance_reducible] def sublevelChartedSpace (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    ChartedSpace (EuclideanHalfSpace d) {z : Ambient d | f z ≤ a} where
  atlas := Set.range (fun x => (sublevelChartData hf hreg x).chart)
  chartAt x := (sublevelChartData hf hreg x).chart
  mem_chart_source := mem_sublevelChartData_source hf hreg
  chart_mem_atlas x := ⟨x,rfl⟩

theorem sublevel_isManifold (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    IsManifold (𝓡∂ d) ∞ {z : Ambient d | f z ≤ a} := by
  let := sublevelChartedSpace hf hreg
  apply isManifold_of_contDiffOn
  intro c c' hc hc'
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨y,rfl⟩ := hc'
  let A := sublevelChartData hf hreg x
  let B := sublevelChartData hf hreg y
  have heq : EqOn ((𝓡∂ d) ∘ (A.chart.symm ≫ₕ B.chart) ∘ (𝓡∂ d).symm)
      (B.forward ∘ A.inverse)
      ((𝓡∂ d).symm ⁻¹' (A.chart.symm ≫ₕ B.chart).source ∩ range (𝓡∂ d)) := by
    rintro z ⟨hz,⟨u,rfl⟩⟩
    simp only [mfld_simps] at hz ⊢
    change (B.chart (A.chart.symm u)).val = B.forward (A.inverse u.val)
    rw [B.chart_eq _ hz.2,A.symm_eq _ hz.1]
  apply ContDiffOn.congr _ heq
  rintro z ⟨hz,⟨u,rfl⟩⟩
  simp only [mfld_simps] at hz
  exact (B.forward_smooth.contDiffAt.comp u.val (A.inverse_smooth u hz.1)).contDiffWithinAt

theorem contMDiff_sublevel_coe (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    ContMDiff (𝓡∂ d) (𝓡 d) ∞ (fun x : {z : Ambient d | f z ≤ a} => x.val) := by
  let := sublevelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val,?_⟩
  intro x y
  simp only [extChartAt,mfld_simps]
  apply ContDiffOn.congr (f := (sublevelChartData hf hreg x).inverse)
  · rintro z ⟨⟨u,rfl⟩,hu⟩
    simp only [mfld_simps] at hu
    exact ((sublevelChartData hf hreg x).inverse_smooth u hu).contDiffWithinAt
  · rintro z ⟨⟨u,rfl⟩,hu⟩
    simp only [mfld_simps] at hu ⊢
    exact (sublevelChartData hf hreg x).symm_eq u hu

omit [NeZero d] in
theorem isClosedEmbedding_sublevel_coe (hf : ContDiff ℝ ∞ f) :
    Topology.IsClosedEmbedding (fun x : {z : Ambient d | f z ≤ a} => x.val) :=
  (isClosed_le hf.continuous continuous_const).isClosedEmbedding_subtypeVal

theorem mfderiv_sublevel_coe_injective (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    letI := sublevelChartedSpace hf hreg
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (fun z : {z : Ambient d | f z ≤ a} => z.val) x) := by
  let := sublevelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  let F := (sublevelChartData hf hreg x).forward
  have hi := (contMDiff_sublevel_coe hf hreg).mdifferentiableAt (x := x) (by simp)
  have hF : MDifferentiableAt (𝓡 d) (𝓡 d) F x.val :=
    (sublevelChartData hf hreg x).forward_smooth.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have heq : F ∘ (fun z : {z : Ambient d | f z ≤ a} => z.val) =ᶠ[𝓝 x]
      extChartAt (𝓡∂ d) x := by
    have hmem : ∀ᶠ z in 𝓝 x, z ∈ (sublevelChartData hf hreg x).chart.source :=
      (sublevelChartData hf hreg x).chart.open_source.mem_nhds (mem_sublevelChartData_source hf hreg x)
    filter_upwards [hmem] with z hz
    change F z.val = ((sublevelChartData hf hreg x).chart z).val
    exact ((sublevelChartData hf hreg x).chart_eq z hz).symm
  have hcomp := mfderiv_comp x hF hi
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at hcomp
  intro v v' hv
  have h := congrArg (fun A => A v) hcomp
  have h' := congrArg (fun A => A v') hcomp
  apply (tangentSpaceCast (𝓡 d) (extChartAt (𝓡∂ d) x x)
    ((F ∘ fun z : {z : Ambient d | f z ≤ a} => z.val) x)).injective
  exact h.trans ((congrArg (mfderiv (𝓡 d) (𝓡 d) F x.val) hv).trans h'.symm)

/-- The constructed manifold boundary is precisely the literal scalar level. -/
theorem isBoundaryPoint_sublevel_iff (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z ≤ a}) :
    letI := sublevelChartedSpace hf hreg
    (𝓡∂ d).IsBoundaryPoint x ↔ f x.val = a := by
  let := sublevelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 = ((sublevelChartData hf hreg x).chart x).val 0) ↔ f x.val = a
  exact eq_comm.trans (sublevelChartData_boundary_iff hf hreg x)

theorem sublevel_boundary_eq_level (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    (𝓡∂ d).boundary {z : Ambient d | f z ≤ a} = {x | f x.val = a} := by
  let := sublevelChartedSpace hf hreg
  ext x
  exact isBoundaryPoint_sublevel_iff hf hreg x

section IntoSublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Ambient smoothness lifts to the constructed sublevel atlas. -/
theorem contMDiffWithinAt_sublevel_of_coe (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    {g : X → {z : Ambient d | f z ≤ a}} {s : Set X} {x : X}
    (hg : ContMDiffWithinAt J (𝓡 d) ∞ (fun z => (g z).val) s x) :
    letI := sublevelChartedSpace hf hreg
    ContMDiffWithinAt J (𝓡∂ d) ∞ g s x := by
  let := sublevelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  have hcont : ContinuousWithinAt g s x :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hg.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont,?_⟩
  have hlocal := (sublevelChartData hf hreg (g x)).forward_smooth.contDiffAt.comp_contMDiffWithinAt
    (f := fun z : X => (g z).val) (x := x) hg
  apply hlocal.congr_of_eventuallyEq
  · have hmem : ∀ᶠ z in 𝓝[s] x, g z ∈ (sublevelChartData hf hreg (g x)).chart.source :=
      hcont ((sublevelChartData hf hreg (g x)).chart.open_source.mem_nhds
        (mem_sublevelChartData_source hf hreg (g x)))
    filter_upwards [hmem] with z hz
    change ((sublevelChartData hf hreg (g x)).chart (g z)).val =
      (sublevelChartData hf hreg (g x)).forward (g z).val
    exact (sublevelChartData hf hreg (g x)).chart_eq (g z) hz
  · change ((sublevelChartData hf hreg (g x)).chart (g x)).val =
      (sublevelChartData hf hreg (g x)).forward (g x).val
    exact (sublevelChartData hf hreg (g x)).chart_eq (g x)
      (mem_sublevelChartData_source hf hreg (g x))

end IntoSublevel

omit [NeZero d] in
/-- The literal inclusion of the level into the closed sublevel. -/
def levelInclusion : {z : Ambient d | f z = a} → {z : Ambient d | f z ≤ a} :=
  fun z => ⟨z.val,z.property.le⟩

theorem contMDiff_levelInclusion (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ (levelInclusion (f := f) (a := a)) := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  intro x
  exact contMDiffWithinAt_sublevel_of_coe hf hreg (SmoothLevel.contMDiff_level_coe hf hreg x)

theorem mfderiv_levelInclusion_injective (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z = a}) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) (levelInclusion (f := f) (a := a)) x) := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  let := SmoothLevel.level_isManifold hf hreg
  have hi := (contMDiff_levelInclusion hf hreg).mdifferentiableAt (x := x) (by simp)
  have hc := (contMDiff_sublevel_coe hf hreg).mdifferentiableAt (x := levelInclusion x) (by simp)
  have hcomp := mfderiv_comp x hc hi
  have hinj : Function.Injective
      ((mfderiv (𝓡∂ d) (𝓡 d) (fun z : {z : Ambient d | f z ≤ a} => z.val) (levelInclusion x)).comp
        (mfderiv (𝓡 (d-1)) (𝓡∂ d) (levelInclusion (f := f) (a := a)) x)) := by
    rw [← hcomp]
    exact SmoothLevel.mfderiv_level_coe_injective hf hreg x
  intro v v' hv
  apply hinj
  exact congrArg (mfderiv (𝓡∂ d) (𝓡 d)
    (fun z : {z : Ambient d | f z ≤ a} => z.val) (levelInclusion x)) hv

/-- The independently constructed level atlas parametrizes exactly the
manifold boundary of the independently constructed sublevel atlas. -/
def smoothBoundary (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    SmoothBoundary d {z : Ambient d | f z ≤ a} {z : Ambient d | f z = a} := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  refine {
    inclusion := ⟨levelInclusion,contMDiff_levelInclusion hf hreg⟩
    embedding := ?_
    range_eq := ?_
    differential_injective := mfderiv_levelInclusion_injective hf hreg }
  · exact Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  · rw [sublevel_boundary_eq_level hf hreg]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩

/-- The actual closed sublevel and its actual level boundary form an
immersed region under the literal ambient inclusion. -/
def immersedRegion (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    ImmersedRegion d {z : Ambient d | f z ≤ a} {z : Ambient d | f z = a} := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  exact {
    boundary := smoothBoundary hf hreg
    map := ⟨Subtype.val,contMDiff_sublevel_coe hf hreg⟩
    differential_injective := mfderiv_sublevel_coe_injective hf hreg }

end ExtendibilityPaper.Geometry.SmoothSublevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothSublevel.exists_sublevel_ambient_chart,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.exists_sublevel_chart,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.sublevelChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.sublevel_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.contMDiff_sublevel_coe,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.isClosedEmbedding_sublevel_coe,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.mfderiv_sublevel_coe_injective,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.sublevel_boundary_eq_level,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.contMDiffWithinAt_sublevel_of_coe,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.contMDiff_levelInclusion,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.mfderiv_levelInclusion_injective,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.smoothBoundary,
      ``ExtendibilityPaper.Geometry.SmoothSublevel.immersedRegion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in actual closed-sublevel coordinates"
