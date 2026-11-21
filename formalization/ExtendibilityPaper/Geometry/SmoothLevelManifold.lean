import ExtendibilityPaper.Geometry.SmoothLevelGraph
import ExtendibilityPaper.Geometry.TameGrowthHorizontalCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Genuine local smooth coordinates of regular scalar levels

The ambient scalar function supplies a smooth flattening diffeomorphism.
In these coordinates its actual level is a horizontal slice. The inverse
is smooth on one entire open target, not merely smooth at the base point.
-/

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exists_smooth_local_equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) {x : E} (A : E ≃L[ℝ] F)
    (hA : HasFDerivAt g (A : E →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph E F,
      x ∈ e.source ∧ (e : E → F) = g ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hA (by simp)
  let U := {z : E | (fderiv ℝ g z).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hg.continuous_fderiv (by simp))
  have hxU : x ∈ U := by
    change (fderiv ℝ g x).IsInvertible
    rw [hA.fderiv]
    exact ⟨A,rfl⟩
  let e := e₀.restr U
  have he : (e : E → F) = g := rfl
  refine ⟨e,?_,he,?_⟩
  · rw [show e.source = e₀.source ∩ U from e₀.restr_source' U hU]
    exact ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp),hxU⟩
  · intro y hy
    have hs := e.map_target hy
    rw [show e.source = e₀.source ∩ U from e₀.restr_source' U hU] at hs
    obtain ⟨B,hB⟩ := hs.2
    apply (e.contDiffAt_symm hy (f₀' := B) ?_ ?_).contDiffWithinAt
    · rw [he,hB]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    · rw [he]
      exact hg.contDiffAt

/-- An actual ambient flattening chart for a regular scalar function.
Its last coordinate is the normalized scalar displacement, and its inverse
is C∞ throughout its open target. -/
theorem exists_smooth_level_flattening {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : 0 < ‖fderiv ℝ f x‖) :
    ∃ e : OpenPartialHomeomorph E (normalHyperplane (normal f x) × ℝ),
      x ∈ e.source ∧ e x = 0 ∧
      (∀ z : E, e z =
        ((normalFrame (normal f x) (norm_normal f hx)).symm (z-x) |>.1,
          (f z-f x)/‖fderiv ℝ f x‖)) ∧
      ContDiff ℝ ∞ (e : E → normalHyperplane (normal f x) × ℝ) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let n := normal f x
  let V := normalHyperplane n
  let c := ‖fderiv ℝ f x‖
  have hc : 0 < c := hx
  have hn : ‖n‖ = 1 := norm_normal f hx
  let A : E ≃L[ℝ] (V × ℝ) := (normalFrame n hn).symm
  let g : E → V × ℝ := fun z => ((A (z-x)).1,(f z-f x)/c)
  have hg : ContDiff ℝ ∞ g := by
    exact ((A.contDiff.comp (contDiff_id.sub contDiff_const)).fst).prodMk
      ((hf.sub contDiff_const).div_const c)
  have hgrad : scalarGradient f x = c • n := by
    dsimp only [c,n,normal]
    rw [smul_smul,norm_scalarGradient,mul_inv_cancel₀ hx.ne',one_smul]
  have hA : HasFDerivAt g (A : E →L[ℝ] V × ℝ) x := by
    have hh := ((A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).fst).prodMk
      (((hf.differentiable (by simp) x).hasFDerivAt.sub_const (f x)).mul_const c⁻¹)
    convert hh using 1
    · rfl
    · ext u
      · simp
      · change (A u).2 = c⁻¹*(fderiv ℝ f x u)
        rw [← inner_scalarGradient,hgrad,real_inner_smul_left]
        change inner ℝ n u = c⁻¹*(c*inner ℝ n u)
        field_simp
  obtain ⟨e,he,heq,hci⟩ := exists_smooth_local_equiv hg A hA
  refine ⟨e,he,?_,?_,?_,hci⟩
  · rw [heq]
    simp [g]
  · intro z
    rw [heq]
  · rw [heq]
    exact hg

/-- Restricting the actual flattening to its horizontal slice gives a
genuine local chart of the literal level subtype, with smooth ambient
extensions of both coordinate directions. -/
theorem exists_smooth_level_chart {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (x : {z : E | f z = a}) (hx : 0 < ‖fderiv ℝ f x.val‖) :
    ∃ e : OpenPartialHomeomorph {z : E | f z = a} (normalHyperplane (normal f x.val)),
      x ∈ e.source ∧
      ∃ F : E → normalHyperplane (normal f x.val),
      ∃ G : normalHyperplane (normal f x.val) → E,
        ContDiff ℝ ∞ F ∧ ContDiffOn ℝ ∞ G e.target ∧
        (∀ z, e z = F z.val) ∧ EqOn (fun v => (e.symm v).val) G e.target := by
  classical
  let M := {z : E | f z = a}
  let V := normalHyperplane (normal f x.val)
  obtain ⟨e,hxe,hex,he,hF,hG⟩ := exists_smooth_level_flattening hf hx
  have hez (z : M) : (e z.val).2 = 0 := by
    rw [he]
    change (f z.val-f x.val)/‖fderiv ℝ f x.val‖ = 0
    rw [show f z.val = a from z.property,show f x.val = a from x.property]
    simp
  have hinv {v : V} (hv : (v,0) ∈ e.target) : f (e.symm (v,0)) = a := by
    have hh := congrArg Prod.snd (e.right_inv hv)
    rw [he] at hh
    change (f (e.symm (v,0))-f x.val)/‖fderiv ℝ f x.val‖ = 0 at hh
    have hz := (div_eq_zero_iff).mp hh
    rcases hz with hz | hz
    · exact (sub_eq_zero.mp hz).trans x.property
    · exact (hx.ne' hz).elim
  let inv : V → M := fun v => if hv : (v,0) ∈ e.target then ⟨e.symm (v,0),hinv hv⟩ else x
  have hinv_apply {v : V} (hv : (v,0) ∈ e.target) : (inv v).val = e.symm (v,0) := by
    simp only [inv,dite_eq_left hv]
  have hsource {z : M} (hz : z.val ∈ e.source) : ((e z.val).1,0) ∈ e.target := by
    have hh := e.map_source hz
    simpa only [← hez z,Prod.mk.eta] using hh
  let c : OpenPartialHomeomorph M V := {
    toFun := fun z => (e z.val).1
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := {v | (v,0) ∈ e.target}
    map_source' := fun _ hz => hsource hz
    map_target' := fun v hv => by
      change (inv v).val ∈ e.source
      rw [hinv_apply hv]
      exact e.map_target hv
    left_inv' := fun z hz => by
      apply Subtype.ext
      rw [hinv_apply (hsource hz)]
      have heq : ((e z.val).1,0) = e z.val := by rw [← hez z]
      rw [heq,e.left_inv hz]
    right_inv' := fun v hv => by
      change (e (inv v).val).1 = v
      rw [hinv_apply hv,e.right_inv hv]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun :=
      (e.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz)).fst
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (e.continuousOn_invFun.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => hv)).congr
      intro v hv
      exact hinv_apply hv }
  refine ⟨c,hxe,(fun z => (e z).1),(fun v => e.symm (v,0)),hF.fst,?_,?_,?_⟩
  · exact hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hv => hv)
  · intro z
    rfl
  · intro v hv
    exact hinv_apply hv

section Euclidean

variable {d : ℕ} {f : Ambient d → ℝ} {a : ℝ}

/-- Each actual scalar level chart can use the same `(d-1)`-dimensional
Euclidean model, including the zero-dimensional horizontal case. -/
theorem exists_smooth_level_chart_euclidean (hf : ContDiff ℝ ∞ f)
    (x : {z : Ambient d | f z = a}) (hx : 0 < ‖fderiv ℝ f x.val‖) :
    ∃ e : OpenPartialHomeomorph {z : Ambient d | f z = a} (Ambient (d-1)),
      x ∈ e.source ∧
      ∃ F : Ambient d → Ambient (d-1), ∃ G : Ambient (d-1) → Ambient d,
        ContDiff ℝ ∞ F ∧ ContDiffOn ℝ ∞ G e.target ∧
        (∀ z, e z = F z.val) ∧ EqOn (fun v => (e.symm v).val) G e.target := by
  obtain ⟨c,hc,F,G,hF,hG,he,hi⟩ := exists_smooth_level_chart hf x hx
  let T := (normalHyperplaneCoordinates (normal f x.val) (norm_normal f hx)).toContinuousLinearEquiv
  let e := c.trans T.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e,?_,T ∘ F,G ∘ T.symm,T.contDiff.comp hF,?_,?_,?_⟩
  · simpa only [e,mfld_simps] using hc
  · apply hG.comp T.symm.contDiff.contDiffOn
    intro v hv
    simp only [e,mfld_simps] at hv
    exact hv
  · intro z
    change T (c z) = T (F z.val)
    rw [he]
  · intro v hv
    change (c.symm (T.symm v)).val = G (T.symm v)
    apply hi
    simp only [e,mfld_simps] at hv
    exact hv

/-- Chart data obtained from the actual function, including smooth ambient
extensions. The construction below supplies this data at every regular point. -/
structure LevelChartData (f : Ambient d → ℝ) (a : ℝ) where
  chart : OpenPartialHomeomorph {z : Ambient d | f z = a} (Ambient (d-1))
  forward : Ambient d → Ambient (d-1)
  inverse : Ambient (d-1) → Ambient d
  forward_smooth : ContDiff ℝ ∞ forward
  inverse_smooth : ContDiffOn ℝ ∞ inverse chart.target
  chart_eq : ∀ z, chart z = forward z.val
  symm_eq : EqOn (fun v => (chart.symm v).val) inverse chart.target

private theorem exists_levelChartData (hf : ContDiff ℝ ∞ f)
    (x : {z : Ambient d | f z = a}) (hx : 0 < ‖fderiv ℝ f x.val‖) :
    ∃ c : LevelChartData f a, x ∈ c.chart.source := by
  obtain ⟨c,hc,F,G,hF,hG,he,hi⟩ := exists_smooth_level_chart_euclidean hf x hx
  exact ⟨⟨c,F,G,hF,hG,he,hi⟩,hc⟩

/-- The chart at each point is constructed by flattening the given function. -/
def levelChartData (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z = a}) : LevelChartData f a :=
  (exists_levelChartData hf x (hreg x)).choose

theorem mem_levelChartData_source (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z = a}) : x ∈ (levelChartData hf hreg x).chart.source :=
  (exists_levelChartData hf x (hreg x)).choose_spec

/-- The actual regular level carries the atlas of its constructed charts. -/
@[instance_reducible] def levelChartedSpace (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    ChartedSpace (Ambient (d-1)) {z : Ambient d | f z = a} where
  atlas := Set.range (fun x => (levelChartData hf hreg x).chart)
  chartAt x := (levelChartData hf hreg x).chart
  mem_chart_source := mem_levelChartData_source hf hreg
  chart_mem_atlas x := ⟨x,rfl⟩

theorem level_isManifold (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := levelChartedSpace hf hreg
    IsManifold (𝓡 (d-1)) ∞ {z : Ambient d | f z = a} := by
  let := levelChartedSpace hf hreg
  apply isManifold_of_contDiffOn
  intro c c' hc hc'
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨y,rfl⟩ := hc'
  let A := levelChartData hf hreg x
  let B := levelChartData hf hreg y
  have heq : EqOn ((𝓡 (d-1)) ∘ (A.chart.symm ≫ₕ B.chart) ∘ (𝓡 (d-1)).symm)
      (B.forward ∘ A.inverse)
      ((𝓡 (d-1)).symm ⁻¹' (A.chart.symm ≫ₕ B.chart).source ∩ range (𝓡 (d-1))) := by
    intro v hv
    simp only [mfld_simps] at hv ⊢
    rw [B.chart_eq]
    exact congrArg B.forward (A.symm_eq hv.1)
  apply ContDiffOn.congr _ heq
  intro v hv
  simp only [mfld_simps] at hv
  exact (B.forward_smooth.contDiffAt.comp v
    ((A.inverse_smooth v hv.1).contDiffAt (A.chart.open_target.mem_nhds hv.1))).contDiffWithinAt

theorem contMDiff_level_coe (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖) :
    letI := levelChartedSpace hf hreg
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun x : {z : Ambient d | f z = a} => x.val) := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val,?_⟩
  intro x y
  simp only [extChartAt,mfld_simps]
  change ContDiffOn ℝ ∞ (fun v => ((levelChartData hf hreg x).chart.symm v).val)
    (levelChartData hf hreg x).chart.target
  exact (levelChartData hf hreg x).inverse_smooth.congr (levelChartData hf hreg x).symm_eq

/-- The literal level inclusion is a closed topological embedding. -/
theorem isClosedEmbedding_level_coe (hf : ContDiff ℝ ∞ f) :
    Topology.IsClosedEmbedding (fun x : {z : Ambient d | f z = a} => x.val) :=
  (isClosed_eq hf.continuous continuous_const).isClosedEmbedding_subtypeVal

/-- The ambient inclusion of the constructed level manifold has injective
differential, since its smooth chart coordinates provide a local left inverse. -/
theorem mfderiv_level_coe_injective (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
    (x : {z : Ambient d | f z = a}) :
    letI := levelChartedSpace hf hreg
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d)
      (fun z : {z : Ambient d | f z = a} => z.val) x) := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  let F := (levelChartData hf hreg x).forward
  have hi := (contMDiff_level_coe hf hreg).mdifferentiableAt (x := x) (by simp)
  have hF : MDifferentiableAt (𝓡 d) (𝓡 (d-1)) F x.val :=
    (levelChartData hf hreg x).forward_smooth.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have heq : F ∘ (fun z : {z : Ambient d | f z = a} => z.val) =ᶠ[𝓝 x]
      extChartAt (𝓡 (d-1)) x := by
    apply Filter.Eventually.of_forall
    intro z
    change F z.val = (levelChartData hf hreg x).chart z
    exact ((levelChartData hf hreg x).chart_eq z).symm
  have hcomp := mfderiv_comp x hF hi
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at hcomp
  intro v v' hv
  have h := congrArg (fun A => A v) hcomp
  have h' := congrArg (fun A => A v') hcomp
  apply (tangentSpaceCast (𝓡 (d-1)) (extChartAt (𝓡 (d-1)) x x)
    ((F ∘ fun z : {z : Ambient d | f z = a} => z.val) x)).injective
  exact h.trans ((congrArg (mfderiv (𝓡 d) (𝓡 (d-1)) F x.val) hv).trans h'.symm)

end Euclidean

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.exists_smooth_level_flattening,
      ``ExtendibilityPaper.Geometry.SmoothLevel.exists_smooth_level_chart,
      ``ExtendibilityPaper.Geometry.SmoothLevel.exists_smooth_level_chart_euclidean,
      ``ExtendibilityPaper.Geometry.SmoothLevel.levelChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothLevel.level_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contMDiff_level_coe,
      ``ExtendibilityPaper.Geometry.SmoothLevel.isClosedEmbedding_level_coe,
      ``ExtendibilityPaper.Geometry.SmoothLevel.mfderiv_level_coe_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in actual regular-level coordinates"
