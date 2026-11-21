import ExtendibilityPaper.Geometry.WorkingCollarLiftInterior

/-! Actual smooth local inverses of the signed normal tube and smoothness
of continuous lifts. The source of a lift may have boundary; no global
physical injectivity or unique-differentiability of its image is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡 (d-1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
namespace ImmersedRegion.LocalBoundaryGraph

theorem offsetMap_exists_smooth_inverse {y : N} {r : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hc : f.CurvatureBound normal R)
    (p : normalHyperplane (normal.map y)×ℝ)
    (hp : p.1∈Metric.ball (f.projectedBoundary normal y y) r) (ht : |p.2|<R) :
    ∃e : OpenPartialHomeomorph (normalHyperplane (normal.map y)×ℝ) (Ambient d),
      p∈e.source ∧ g.offsetMap=e ∧ ContDiffAt ℝ ∞ e.symm (g.offsetMap p) := by
  let S := Metric.ball (f.projectedBoundary normal y y) r
  let A := f.ambientGraphDerivative normal y g.map S p.1
  let B := f.normalGraphDerivative normal y g.map S p.1
  have hA : HasFDerivAt (f.boundaryMap ∘ g.map) A p.1 :=
    (f.ambientGraph_hasFDerivWithinAt normal y g.smooth hp).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hp)
  have hB : HasFDerivAt (normal.map ∘ g.map) B p.1 :=
    (f.normalGraph_hasFDerivWithinAt normal y g.smooth hp).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hp)
  have hproj := f.ambientGraphDerivative_projection_eq_id normal y
    Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection hp
  have hAi : Function.Injective A := by
    intro v w hvw
    have hh := congrArg (projectionToHyperplane (normal.map y) (normal.norm_one y)) hvw
    change ((projectionToHyperplane (normal.map y) (normal.norm_one y)).comp A) v =
      ((projectionToHyperplane (normal.map y) (normal.norm_one y)).comp A) w at hh
    rw [hproj] at hh
    exact hh
  have hAtan : ∀ v, inner ℝ (normal.map (g.map p.1)) (A v) = 0 :=
    f.ambientGraphDerivative_orthogonal normal y g.map S p.1
  have hBtan : ∀ v, inner ℝ (normal.map (g.map p.1)) (B v) = 0 :=
    unit_derivative_orthogonal hB (fun v => normal.norm_one (g.map v))
  have hD := hasFDerivAt_normalOffset hA hB (p := p)
  have hDi := joint_normalOffset_injective A B (normal.map (g.map p.1)) hAi
    (normal.norm_one _) hAtan hBtan ht (fun v => hc (g.map p.1) _)
  have hG : ContDiffAt ℝ ∞ g.offsetMap p :=
    ((g.offsetMap_contDiffOn univ) p ⟨hp, mem_univ _⟩).contDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  let e : (normalHyperplane (normal.map y) × ℝ) ≃L[ℝ] Ambient d :=
    ((jointNormalDerivative A B (normal.map (g.map p.1)) p.2).toLinearMap.linearEquivOfInjective
      hDi (normalFrame (normal.map y) (normal.norm_one y)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have he : HasFDerivAt g.offsetMap e.toContinuousLinearMap p := by
    convert! hD using 1
  exact ⟨hG.toOpenPartialHomeomorph g.offsetMap he (by simp),
    hG.mem_toOpenPartialHomeomorph_source he (by simp), rfl,
    hG.to_localInverse he (by simp)⟩

end ImmersedRegion.LocalBoundaryGraph
namespace WorkingCollar
variable [CompactSpace N] [T2Space N]

/-- A smooth ambient inverse branch through each actual strict-depth normal
coordinate. It is only local and retains the chosen source sheet. -/
theorem exists_signedNormalTube_smooth_inverse
    (hc : f.CurvatureBound normal R) (hR : 0<R) (n : N) (t : ℝ) (ht : |t|<R) :
    ∃k : Ambient d→N×ℝ,
      ContMDiffAt (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ k
        (f.boundaryMap n-t • normal.map n) ∧
      k (f.boundaryMap n-t • normal.map n)=(n,t) ∧
      ∀ᶠz in 𝓝 (f.boundaryMap n-t • normal.map n),
        f.boundaryMap (k z).1-(k z).2 • normal.map (k z).1=z := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR n
  let v := f.projectedBoundary normal n n
  have hv : v∈Metric.ball v (R/8) := Metric.mem_ball_self (by positivity)
  obtain ⟨e,he,heq,hsm⟩ := g.offsetMap_exists_smooth_inverse hc (v,-t) hv
    (by simpa only [abs_neg] using ht)
  let z := f.boundaryMap n-t • normal.map n
  have hz : g.offsetMap (v,-t)=z := by
    simp only [ImmersedRegion.LocalBoundaryGraph.offsetMap,g.basepoint,neg_smul,sub_eq_add_neg,v,z]
  have hei : e.symm z=(v,-t) := by rw [←hz,heq,e.left_inv he]
  let k : Ambient d→N×ℝ := fun x => (g.map (e.symm x).1,-(e.symm x).2)
  have hk : ContMDiffAt (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ k z := by
    rw [hz] at hsm
    have hfst := hsm.fst.contMDiffAt
    have hsnd := hsm.snd.neg.contMDiffAt
    have hg := (g.smooth v hv).contMDiffAt (Metric.isOpen_ball.mem_nhds hv)
    have hbase : (e.symm z).1=v := congrArg Prod.fst hei
    rw [←hbase] at hg
    exact (hg.comp z hfst).prodMk hsnd
  refine ⟨k,hk,?_,?_⟩
  · change (g.map (e.symm z).1,-(e.symm z).2)=(n,t)
    rw [hei,g.basepoint,neg_neg]
  · have htarget : z∈e.target := by rw [←hz,heq]; exact e.map_source he
    filter_upwards [e.open_target.mem_nhds htarget] with x hx
    change f.boundaryMap (g.map (e.symm x).1)-(-(e.symm x).2) • normal.map (g.map (e.symm x).1)=x
    rw [neg_smul,sub_neg_eq_add]
    change g.offsetMap (e.symm x)=x
    rw [heq,e.right_inv hx]

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- A continuous lift through the genuine signed normal tube is smooth
within an arbitrary source set whenever its actual physical map is smooth. -/
theorem contMDiffWithinAt_signedNormalTube_lift
    (hc : f.CurvatureBound normal R) (hR : 0<R)
    {J : P→N×ℝ} {h : P→Ambient d} {T : Set P} {p : P}
    (hp : p∈T) (hJ : ContinuousWithinAt J T p)
    (ht : |(J p).2|<R) (hh : ContMDiffWithinAt IP (𝓡 d) ∞ h T p)
    (hphysical : ∀q∈T, f.boundaryMap (J q).1-(J q).2 • normal.map (J q).1=h q) :
    ContMDiffWithinAt IP ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ J T p := by
  obtain ⟨k,hk,hkp,hki⟩ := exists_signedNormalTube_smooth_inverse hc hR (J p).1 (J p).2 ht
  have he := hphysical p hp
  rw [he] at hk hkp hki
  obtain ⟨U,hU,hJU,hinj⟩ := signedNormalTube_injOn_open hc hR (J p).1 (J p).2 ht
  have hkJ : ContinuousWithinAt (k∘h) T p := hk.continuousAt.comp_continuousWithinAt hh.continuousWithinAt
  have hJU' : ∀ᶠq in 𝓝[T] p, J q∈U := hJ (hU.mem_nhds hJU)
  have hkU : ∀ᶠq in 𝓝[T] p, k (h q)∈U :=
    hkJ (hU.mem_nhds (by simpa only [Function.comp_apply,hkp] using hJU))
  have hki' := hh.continuousWithinAt hki
  apply (hk.comp_contMDiffWithinAt p hh).congr_of_eventuallyEq ?_ hkp.symm
  filter_upwards [hJU',hkU,hki',self_mem_nhdsWithin] with q hq hkq hkiq hqT
  exact hinj hq hkq ((hphysical q hqT).trans hkiq.symm)

theorem contMDiffOn_signedNormalTube_lift
    (hc : f.CurvatureBound normal R) (hR : 0<R)
    {J : P→N×ℝ} {h : P→Ambient d} {T : Set P}
    (hJ : ContinuousOn J T) (ht : ∀p∈T, |(J p).2|<R)
    (hh : ContMDiffOn IP (𝓡 d) ∞ h T)
    (hphysical : ∀p∈T, f.boundaryMap (J p).1-(J p).2 • normal.map (J p).1=h p) :
    ContMDiffOn IP ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ J T :=
  fun p hp => contMDiffWithinAt_signedNormalTube_lift hc hR hp (hJ p hp) (ht p hp) (hh p hp) hphysical

end WorkingCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_exists_smooth_inverse,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_signedNormalTube_smooth_inverse,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contMDiffWithinAt_signedNormalTube_lift,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contMDiffOn_signedNormalTube_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
