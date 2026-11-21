import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal
import ExtendibilityPaper.Geometry.RoundBallOffset

/-! Round sublevel geometry determines the actual outward normalized gradient.
The defining scalar function need not be a squared distance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {d : ℕ} {g : Ambient d→ℝ} {a ρ : ℝ} {c : Ambient d}
    (hg : ContDiff ℝ ∞ g) (hρ : 0<ρ)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hball : {z | g z≤a}=closedBall c ρ)

include hg hρ hreg hball

theorem roundSublevel_level : {z | g z=a}=sphere c ρ := by
  rw [←frontier_closedSublevel hg.continuous (fun z hz => norm_pos_iff.mp (hreg z hz)),
    hball,frontier_closedBall _ hρ.ne']

/-- The actual normal is radial and outward, derived from the scalar sublevel. -/
theorem normal_roundSublevel {z : Ambient d} (hz : g z=a) :
    normal g z=ρ⁻¹ • (z-c) := by
  have hlevel := roundSublevel_level hg hρ hreg hball
  have hd : dist z c=ρ := by
    have : z∈sphere c ρ := hlevel ▸ hz
    exact this
  obtain ⟨t,ht,hab⟩ := normal_direction_of_level_minimizer hg (hreg z hz) hz (z:=c) (by
    intro y hy
    have hdy : dist y c=ρ := (show y∈sphere c ρ from hlevel ▸ hy)
    rw [dist_comm c z,dist_comm c y,hd,hdy])
  have hm : IsLocalMaxOn g {x | g x≤a} z := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (show g x≤a from hx).trans_eq hz.symm
  have hc : c∈closedBall c ρ := mem_closedBall_self hρ.le
  have hzB : z∈closedBall c ρ := hd.le
  have hseg : segment ℝ z c ⊆ {x | g x≤a} := by
    rw [hball]
    exact (convex_closedBall c ρ).segment_subset hzB hc
  have hneg := hm.hasFDerivWithinAt_nonpos
    (hg.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  have hnormal : fderiv ℝ g z (normal g z)=‖fderiv ℝ g z‖ :=
    SmoothLevelFamily.spatialDerivative_normal (fun p : Unit×Ambient d => g p.2) ((),z) (hreg z hz)
  have hsub : c-z=t • normal g z := by rw [ht]; abel
  rw [hsub,map_smul,smul_eq_mul,hnormal] at hneg
  have ht0 : t≤0 := by nlinarith [hreg z hz]
  have htρ : t= -ρ := by rw [abs_of_nonpos ht0,dist_comm,hd] at hab; linarith
  have hv : z-c=ρ • normal g z := by
    rw [htρ,neg_smul] at hsub
    simpa only [neg_sub,neg_neg] using congrArg Neg.neg hsub
  rw [hv,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]

/-- The actual signed tube is injective up to the round radius. -/
theorem roundSublevel_normalMap_injOn {Q : ℝ} (hQρ : Q≤ρ) :
    InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // g z=a} => normal g z.val)) (univ ×ˢ Ioo (-Q) Q) := by
  let e : {z:Ambient d // g z=a} → RoundBall.RadialCollar.Sphere (Ambient d) := fun z =>
    ⟨ρ⁻¹ • (z.val-c),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
        ←dist_eq_norm]
      have hd : dist z.val c=ρ := (show z.val∈sphere c ρ from
        roundSublevel_level hg hρ hreg hball ▸ z.property)
      rw [hd,inv_mul_cancel₀ hρ.ne']⟩
  have he (p : {z:Ambient d // g z=a} × ℝ) :
      NormalTube.normalMap Subtype.val (fun z => normal g z.val) p=
        RoundBall.radialOffset c ρ (e p.1,p.2) := by
    rw [NormalTube.normalMap,normal_roundSublevel hg hρ hreg hball p.1.property]
    change p.1.val+p.2 • (ρ⁻¹ • (p.1.val-c))=c+(ρ+p.2) • (ρ⁻¹ • (p.1.val-c))
    simp only [smul_smul,add_mul,mul_inv_cancel₀ hρ.ne',add_smul,one_smul]
    abel
  intro p hp q hq hpq
  rw [he,he] at hpq
  have hh := RoundBall.radialOffset_injOn_positive c ρ
    (show -ρ<p.2 from lt_of_le_of_lt (neg_le_neg hQρ) hp.2.1)
    (show -ρ<q.2 from lt_of_le_of_lt (neg_le_neg hQρ) hq.2.1) hpq
  apply Prod.ext
  swap
  · exact congrArg (fun z : RoundBall.RadialCollar.Sphere (Ambient d) × ℝ => z.2) hh
  apply Subtype.ext
  have hv := congrArg (fun z => (z.1 : Ambient d)) hh
  change ρ⁻¹ • (p.1.val-c)=ρ⁻¹ • (q.1.val-c) at hv
  exact sub_left_injective (smul_right_injective (M:=Ambient d) (inv_ne_zero hρ.ne') hv)

/-- Differentiating the actual level graph gives the round shape operator
on every tangent vector; there is no ambient normal-derivative premise. -/
theorem fderiv_normal_roundSublevel_tangent {z v : Ambient d} (hz : g z=a)
    (hv : fderiv ℝ g z v=0) : fderiv ℝ (normal g) z v=ρ⁻¹ • v := by
  obtain ⟨ψ,hψ0,_hψ,hψD,hgraph⟩ := exists_local_smooth_level_graph hg (hreg z hz)
  let V := normalHyperplane (normal g z)
  let k : V→Ambient d := fun u => z+(u:Ambient d)+ψ u • normal g z
  have hk0 : k 0=z := by simp only [k,Submodule.coe_zero,add_zero,hψ0,zero_smul]
  have hkD : HasFDerivAt k V.subtypeL 0 := by
    have hh := (V.subtypeL.hasFDerivAt.const_add z).add (hψD.smul_const (normal g z))
    simp only [ContinuousLinearMap.zero_smulRight,add_zero] at hh
    convert hh using 1
    ext u
    rfl
  have hparam : Tendsto (fun u:V => (u,ψ u)) (𝓝 0) (𝓝 (0:V×ℝ)) := by
    have hh : Tendsto (fun u:V => (u,ψ u)) (𝓝 0) (𝓝 ((0:V),ψ 0)) :=
      continuousAt_id.prodMk hψD.continuousAt
    simpa only [hψ0,Prod.mk_zero_zero] using hh
  have he : (fun u:V => normal g (k u)) =ᶠ[𝓝 0] (fun u => ρ⁻¹ • (k u-c)) := by
    filter_upwards [hparam hgraph] with u hu
    exact normal_roundSublevel hg hρ hreg hball ((hu.mpr rfl).trans hz)
  have hnD := ((contDiffAt_normal hg (hreg z hz)).differentiableAt (by simp)).hasFDerivAt
  have hnD' : HasFDerivAt (normal g) (fderiv ℝ (normal g) z) (k 0) := by
    simpa only [hk0] using hnD
  have hleft := hnD'.comp (0:V) hkD
  have hright := (hkD.sub_const c).const_smul ρ⁻¹
  have hEq := (hleft.congr_of_eventuallyEq he.symm).unique hright
  have hvV : v∈V := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simpa only [real_inner_comm] using normal_orthogonal g z hv
  have hh := congrArg (fun D:V→L[ℝ] Ambient d => D ⟨v,hvV⟩) hEq
  simpa only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    smul_apply] using hh

theorem roundSublevel_curvature {Q : ℝ} (_hQ : 0≤Q) (hQρ : Q≤ρ)
    {z : Ambient d} (hz : g z=a) (v : Ambient d) (hv : fderiv ℝ g z v=0) :
    Q*‖fderiv ℝ (normal g) z v‖≤‖v‖ := by
  rw [fderiv_normal_roundSublevel_tangent hg hρ hreg hball hz hv,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  calc
    Q*(ρ⁻¹*‖v‖) ≤ ρ*(ρ⁻¹*‖v‖) := mul_le_mul_of_nonneg_right hQρ (by positivity)
    _ = ‖v‖ := by rw [←mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]

end ExtendibilityPaper.Geometry.SmoothLevel
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_level,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_roundSublevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_roundSublevel_tangent,
      ``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_curvature] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
