import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothStandard
import ExtendibilityPaper.Geometry.SmoothHoledBallGlobalDerivativeTameness
import ExtendibilityPaper.Geometry.RawFamilyNormalCollar

/-! Tameness of the smooth normalized bridge.

The round two-holed ball is tame as a regular sublevel: its hole function
has a globally Lipschitz differential and a uniform gradient on the two
hole spheres. Its inward collar is a reference collar on the common source
manifold. The physical immersion of the fixed bridge shape has the same
source boundary, so compactness of the source gives it a positive tame
radius. The shape and this radius precede every physical scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open scoped Topology ContDiff Manifold NNReal InnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle StandardMerging
variable {n : ℕ} [NeZero n]
local notation "E" => Geometry.Ambient n

section Gradient
variable {u v : Geometry.Ambient n} {r : ℝ}

/-- Weight of the first hole in the differential of the hole function. -/
private def weight (u v : E) (r : ℝ) (z : E) : ℝ :=
  smoothMaxWeight (1/8) (-(‖z-u‖^2-r^2)) (-(‖z-v‖^2-r^2))

omit [NeZero n] in
private theorem fderiv_hole_apply (z w : E) :
    fderiv ℝ (holeFunction u v r) z w =
      weight u v r z*(2*⟪z-u,w⟫_ℝ)+(1-weight u v r z)*(2*⟪z-v,w⟫_ℝ) := by
  have da : HasFDerivAt (fun y : E => ‖y-u‖^2-r^2) (fderiv ℝ (fun y : E => ‖y-u‖^2-r^2) z) z :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const :
      ContDiff ℝ ∞ (fun y : E => ‖y-u‖^2-r^2)).differentiable (by simp) z |>.hasFDerivAt
  have db : HasFDerivAt (fun y : E => ‖y-v‖^2-r^2) (fderiv ℝ (fun y : E => ‖y-v‖^2-r^2) z) z :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const :
      ContDiff ℝ ∞ (fun y : E => ‖y-v‖^2-r^2)).differentiable (by simp) z |>.hasFDerivAt
  have h := hasFDerivAt_smoothMin_comp (ε:=1/8) (by norm_num) da db
  have e : fderiv ℝ (holeFunction u v r) z=_ := h.fderiv
  rw [e]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    fderiv_sq_apply,weight]

omit [NeZero n] in
private theorem weight_lipschitz (z z' : E) :
    |weight u v r z-weight u v r z'|≤64*‖u-v‖*‖z-z'‖ := by
  unfold weight smoothMaxWeight
  refine (abs_softStep_sub_le _ _).trans ?_
  have key : (-(‖z-u‖^2-r^2)- -(‖z-v‖^2-r^2))/(1/8)-(-(‖z'-u‖^2-r^2)- -(‖z'-v‖^2-r^2))/(1/8) =
      16*⟪z-z',u-v⟫_ℝ := by
    have e1 (c y : E) : ‖y-c‖^2=‖y‖^2-2*⟪y,c⟫_ℝ+‖c‖^2 := norm_sub_sq_real y c
    rw [e1 u z,e1 v z,e1 u z',e1 v z']
    simp only [inner_sub_left,inner_sub_right]
    ring
  rw [key,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
  have := abs_real_inner_le_norm (z-z') (u-v)
  nlinarith [norm_nonneg (z-z'),norm_nonneg (u-v)]

omit [NeZero n] in
/-- The differential of the hole function is globally Lipschitz. -/
theorem holeFunction_fderiv_lipschitz (u v : E) (r : ℝ) :
    LipschitzWith (Real.toNNReal (2+128*‖u-v‖^2)) (fderiv ℝ (holeFunction u v r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [ContinuousLinearMap.sub_apply,fderiv_hole_apply,fderiv_hole_apply,Real.norm_eq_abs]
  have e : weight u v r z*(2*⟪z-u,w⟫_ℝ)+(1-weight u v r z)*(2*⟪z-v,w⟫_ℝ)-
      (weight u v r z'*(2*⟪z'-u,w⟫_ℝ)+(1-weight u v r z')*(2*⟪z'-v,w⟫_ℝ)) =
      2*⟪z-z',w⟫_ℝ+(weight u v r z-weight u v r z')*(2*⟪v-u,w⟫_ℝ) := by
    simp only [inner_sub_left]
    ring
  rw [e]
  have h1 := abs_real_inner_le_norm (z-z') w
  have h2 := abs_real_inner_le_norm (v-u) w
  have h3 := weight_lipschitz (u:=u) (v:=v) (r:=r) z z'
  have h4 : ‖v-u‖=‖u-v‖ := norm_sub_rev v u
  rw [h4] at h2
  have t1 : |2*⟪z-z',w⟫_ℝ| ≤ 2*(‖z-z'‖*‖w‖) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have t2 : |(weight u v r z-weight u v r z')*(2*⟪v-u,w⟫_ℝ)| ≤
      (64*‖u-v‖*‖z-z'‖)*(2*(‖u-v‖*‖w‖)) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity) (by positivity)
  have t3 := abs_add_le (2*⟪z-z',w⟫_ℝ) ((weight u v r z-weight u v r z')*(2*⟪v-u,w⟫_ℝ))
  nlinarith [t1,t2,t3]

omit [NeZero n] in
/-- On the two hole spheres the gradient has length twice the radius. -/
theorem holeFunction_gradient (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r) (z : E)
    (hz : holeFunction u v r z=0) : 2*r≤‖fderiv ℝ (holeFunction u v r) z‖ := by
  have key (c : E) (hc : z∈sphere c r) (hw : ∀ w, fderiv ℝ (holeFunction u v r) z w=2*⟪z-c,w⟫_ℝ) :
      2*r≤‖fderiv ℝ (holeFunction u v r) z‖ := by
    rw [mem_sphere,dist_eq_norm] at hc
    have h := (fderiv ℝ (holeFunction u v r) z).le_opNorm (z-c)
    rw [hw,real_inner_self_eq_norm_sq,hc,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
    nlinarith
  rcases ((holeFunction_sign sep small hr z).2.2).mp hz with h|h
  · apply key u h
    intro w
    have near : ∀ᶠ y in 𝓝 z, ‖y-u‖^2-r^2≤1/4 := by
      have c : Continuous (fun y : E => ‖y-u‖^2-r^2) := by fun_prop
      have lt : ‖z-u‖^2-r^2<1/4 := by
        rw [mem_sphere,dist_eq_norm] at h; rw [h]; norm_num
      exact (c.continuousAt.eventually_lt_const lt).mono fun _ hy => hy.le
    have germ : holeFunction u v r =ᶠ[𝓝 z] (fun y : E => ‖y-u‖^2-r^2) :=
      near.mono fun y hy => holeFunction_left sep small hr hy
    rw [germ.fderiv_eq,fderiv_sq_apply]
  · apply key v h
    intro w
    have near : ∀ᶠ y in 𝓝 z, ‖y-v‖^2-r^2≤1/4 := by
      have c : Continuous (fun y : E => ‖y-v‖^2-r^2) := by fun_prop
      have lt : ‖z-v‖^2-r^2<1/4 := by
        rw [mem_sphere,dist_eq_norm] at h; rw [h]; norm_num
      exact (c.continuousAt.eventually_lt_const lt).mono fun _ hy => hy.le
    have germ : holeFunction u v r =ᶠ[𝓝 z] (fun y : E => ‖y-v‖^2-r^2) :=
      near.mono fun y hy => holeFunction_right sep small hr hy
    rw [germ.fderiv_eq,fderiv_sq_apply]

end Gradient

section Tame
variable {u v : Geometry.Ambient n} {r : ℝ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) (small : r<1/2) (hr : 0<r)

local notation "g" => holeFunction u v r
local notation "hg" => holeFunction_smooth u v r
local notation "hL" => (by norm_num : (0:ℝ)<3)
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "M" => SmoothHoledBall.Source g 0 (0:E) 3
local notation "N" => SmoothHoledBall.Boundary g 0 (0:E) 3

/-- The round two-holed ball is tame at an explicit positive radius. -/
theorem roundChart_isTame :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ ρ : ℝ, (SmoothHoledBall.immersedRegion hg hL hhole hreg).IsTame ρ := by
  let K : ℝ≥0 := Real.toNNReal (2+128*‖u-v‖^2)
  have hK : (K:ℝ)=2+128*‖u-v‖^2 := Real.coe_toNNReal _ (by positivity)
  have hKpos : 0<(K:ℝ) := by rw [hK]; positivity
  let ρ : ℝ := min (2*r/(4*(K:ℝ))) (1/2)
  have hρ : 0<ρ := lt_min (by positivity) (by norm_num)
  have depth : {z : E | g z=(0:ℝ)} ⊆ closedBall (0:E) (3-2*ρ) := by
    intro z hz
    have hρ' : ρ≤1/2 := min_le_right _ _
    rw [mem_closedBall,dist_zero_right]
    rcases ((holeFunction_sign sep small hr z).2.2).mp hz with h|h
    · rw [mem_sphere,dist_eq_norm] at h
      linarith [norm_sub_norm_le z u]
    · rw [mem_sphere,dist_eq_norm] at h
      linarith [norm_sub_norm_le z v]
  exact ⟨ρ,SmoothHoledBall.isTame_of_lipschitz_fderiv hg hL hhole (holeFunction_fderiv_lipschitz u v r)
    (by positivity : (0:ℝ)<2*r) hKpos (holeFunction_gradient sep small hr) hρ (min_le_left _ _)
    ((min_le_right _ _).trans (by norm_num)) depth⟩

/-- Every immersed region on the two-holed ball with the boundary of the
round chart is tame at some positive radius. -/
theorem isTame_of_round_boundary :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∀ p : ImmersedRegion n M N,
      p.boundary=(SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary → ∃ ε : ℝ, p.IsTame ε := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace M := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  intro p hb
  obtain ⟨ρ,hρ,normal,_,⟨collar⟩⟩ := roundChart_isTame hu hv sep small hr
  exact collar.exists_isTame_of_compact_source hρ p hb.symm

end Tame

variable {d : ℕ}
local notation "V" => Geometry.Ambient (d+1+1)

/-- **One smooth tame normalized bridge.** The fixed bridge shape is a
smooth immersed region on the round two-holed ball, tame at a positive
radius, with the pieces and outer faces described in
`BridgeShape.exists_smooth_bridge`. -/
theorem BridgeShape.exists_tame_smooth_bridge (S : BridgeShape d) (hw : S.w≤1) (u v : V)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    letI := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    letI := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    ∃ (p : ImmersedRegion (d+1+1) (SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3)
        (SmoothHoledBall.Boundary (holeFunction u v r) 0 (0:V) 3)) (ε : ℝ), p.IsTame ε ∧
      p.boundary=(SmoothHoledBall.immersedRegion (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
        (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)).boundary ∧
      (∀ m, (∃ i, p.map m∈((S.outerDisk i).image \ interior (S.holeDisk i).image) ∪ S.rimNeighborhood i) ∨
        p.map m∈S.tubeMap '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) ∧
      (∀ m, p.map m∈range S.shapeMap) ∧
      (∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, w∉S.rimNeighborhood i →
        ∃ m, p.map m=w) ∧
      (∀ q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1,
        S.tubeMap q∉S.rimNeighborhood false ∪ S.rimNeighborhood true → ∃ m, p.map m=S.tubeMap q) ∧
      ∀ i, p.map '' {m | m.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
        InjOn p.map {m | m.val∈sphere (if i then v else u) r} := by
  let := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  let := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  obtain ⟨p,hb,rest⟩ := S.exists_smooth_bridge hw u v hu hv sep hr small
  obtain ⟨ε,tame⟩ := isTame_of_round_boundary hu hv sep small hr p hb
  exact ⟨p,ε,tame,hb,rest⟩

open TameParameterSpace in
/-- The same bridge as a tame point of the parameter space on the fixed
source, together with all of its dilations. The tame radius of the
dilation by `s` is `s` times the normalized radius. -/
theorem BridgeShape.exists_tame_bridge_point (S : BridgeShape d) (hw : S.w≤1) (u v : V)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    letI := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    letI := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
      (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
    ∃ (ε : ℝ) (P : Point (SmoothHoledBall.immersedRegion (holeFunction_smooth u v r)
        (by norm_num : (0:ℝ)<3) (holeFunction_hole hu hv sep small hr)
        (holeFunction_regular sep small hr)).boundary ε),
      (∀ m, (∃ i, P.f.map m∈((S.outerDisk i).image \ interior (S.holeDisk i).image) ∪ S.rimNeighborhood i) ∨
        P.f.map m∈S.tubeMap '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) ∧
      (∀ m, P.f.map m∈range S.shapeMap) ∧
      (∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, w∉S.rimNeighborhood i →
        ∃ m, P.f.map m=w) ∧
      (∀ q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1,
        S.tubeMap q∉S.rimNeighborhood false ∪ S.rimNeighborhood true → ∃ m, P.f.map m=S.tubeMap q) ∧
      (∀ i, P.f.map '' {m | m.val∈sphere (if i then v else u) r}=frontier (S.outerDisk i).image ∧
        InjOn P.f.map {m | m.val∈sphere (if i then v else u) r}) ∧
      ∀ (s : ℝ) (_ : 0<s), ∃ Q : Point (SmoothHoledBall.immersedRegion (holeFunction_smooth u v r)
          (by norm_num : (0:ℝ)<3) (holeFunction_hole hu hv sep small hr)
          (holeFunction_regular sep small hr)).boundary (s*ε), ∀ m, Q.f.map m=s • P.f.map m := by
  let := SmoothHoledBall.sourceChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  let := SmoothHoledBall.boundaryChartedSpace (holeFunction_smooth u v r) (by norm_num : (0:ℝ)<3)
    (holeFunction_hole hu hv sep small hr) (holeFunction_regular sep small hr)
  obtain ⟨p,ε,⟨pos,normal,curv,collar⟩,hb,h1,h2,h3,h4,h5⟩ :=
    S.exists_tame_smooth_bridge hw u v hu hv sep hr small
  let P : Point (SmoothHoledBall.immersedRegion (holeFunction_smooth u v r)
      (by norm_num : (0:ℝ)<3) (holeFunction_hole hu hv sep small hr)
      (holeFunction_regular sep small hr)).boundary ε := ⟨p,hb,normal,pos,curv,collar⟩
  refine ⟨ε,P,h1,h2,h3,h4,h5,fun s hs => ?_⟩
  refine ⟨Point.similarity 0 s hs (LinearIsometryEquiv.refl ℝ _) P,fun m => ?_⟩
  rw [Point.similarity_map]
  simp

end ExtendibilityPaper.SectionNine.HairpinJoin
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_standardAttachment,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_physical_immersion,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_round_realization,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.exists_immersedRegion_of_local,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.roundChart_spec,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_smooth_bridge,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.roundChart_isTame,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.isTame_of_round_boundary,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_tame_smooth_bridge,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_tame_bridge_point] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
