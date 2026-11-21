import ExtendibilityPaper.SectionNine.BridgeRimChartTransition
import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognitionRim

/-! Disk recognition for a corner smoothing written in an arbitrary corner
chart of the two rims of the capped handle.

A corner chart is a pair of smooth functions `U'`, `V'` on an open set `O`
containing the two rims, such that the capped handle is, in `O`, the union
of their nonpositive sets. Both vanish on the rims and have nonzero
differentials there. Which of the two belongs to the cap and which to the
wall is not specified, and neither is their behavior beyond the corner.

The radial direction is outward for the wall and the cap of the capped
handle at the rims. This is computed from the two explicit faces and is
not a hypothesis. By `RimChart.exists_chart_window` the radial direction is
then outward for `U'` and `V'` on a metric neighborhood of the rims, of a
radius `ρ` which depends on the chart.

A body whose rounded frontier points lie in that neighborhood, and which
near each of them is the nonpositive set of a monotone function of `U'`
and `V'`, passes the radial test and is a disk. No flow box is supplied.
For the standard smooth union of `U'` and `V'` every depth below a
threshold `σ₀` qualifies, when the rounded frontier lies in a compact part
of the chart in which the rims are the only common zeros.

The radius `ρ` and the threshold `σ₀` are produced after the chart. A
rounding whose size was fixed beforehand is covered only if it lies in the
neighborhood. In the planar model of
`RimChart.exists_chart_failing_profile` the corresponding test fails for a
profile fixed before the chart. Such a rounding is related to one of depth
at most `σ₀` by the family of intermediate depths, whose bodies are nested
by `RimChart.smoothUnion_antitone_depth` and agree off the zone of the
larger depth by `RimChart.smoothUnion_depth_agree`. The radial test says
nothing about the members of that family above `σ₀`.

A monotone function of `U'` and `V'` which is a smooth union has a
nonpositive set containing the capped handle, so these roundings add
material. The results are stated for a compact body containing the open
round caps and for a fillet attachment. The capped body of a standard
handle presentation lies in the capped handle, and
`StandardHandlePresentation.plain_of_union_germ` shows that it is a smooth
union only where it is the capped handle itself. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

namespace RimChart

/-- The wall of the handle as a function on the handle chart. -/
private def wallFace (q : P) : ℝ := ‖q.2‖^2-(2-(q.1/3)^2)^2

/-- The two round caps as a function on the handle chart. -/
private def capFace (q : P) : ℝ := ‖q.2‖^2-(1-(|q.1|-3)^2)

private theorem contDiff_wallFace : ContDiff ℝ ∞ (wallFace (m:=m)) :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).sub
    ((contDiff_const.sub ((contDiff_fst.div_const 3).pow 2)).pow 2)

private theorem contDiffAt_capFace {q : P} (hq : q.1≠0) : ContDiffAt ℝ ∞ (capFace (m:=m)) q := by
  have a : ContDiffAt ℝ ∞ (fun p : P => |p.1|) q :=
    (contDiffAt_abs (n:=(⊤:ℕ∞)) hq).comp q contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖^2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_snd
  exact b.sub (contDiffAt_const.sub ((a.sub contDiffAt_const).pow 2))

private theorem vertical_fderiv {φ : P → ℝ} {t : ℝ} {x : E}
    (dφ : DifferentiableAt ℝ φ (t,x)) (w : E) :
    fderiv ℝ φ (t,x) (0,w)=fderiv ℝ (fun y => φ (t,y)) x w := by
  have h := (dφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
  change _=fderiv ℝ (φ ∘ fun y => (t,y)) x w
  rw [h]
  rfl

/-- The radial direction is outward for the wall off the axis. -/
private theorem wallFace_radial (t : ℝ) {x : E} (hx : x≠0) :
    0<fderiv ℝ wallFace ((t,x) : P) (0,x) := by
  have posX : 0<‖x‖^2 := by
    have := norm_pos_iff.mpr hx
    positivity
  rw [vertical_fderiv (contDiff_wallFace.contDiffAt.differentiableAt (by simp))]
  change 0 < (fderiv ℝ (fun y : E => ‖y‖^2-(2-(t/3)^2)^2) x) x
  rw [fderiv_sub_const (f:=fun y : E => ‖y‖^2) ((2-(t/3)^2)^2),fderiv_norm_sq_apply]
  simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)

/-- The radial direction is outward for the caps off the axis and off the
middle height. -/
private theorem capFace_radial {t : ℝ} (ht : t≠0) {x : E} (hx : x≠0) :
    0<fderiv ℝ capFace ((t,x) : P) (0,x) := by
  have posX : 0<‖x‖^2 := by
    have := norm_pos_iff.mpr hx
    positivity
  rw [vertical_fderiv ((contDiffAt_capFace (q:=(t,x)) ht).differentiableAt (by simp))]
  change 0 < (fderiv ℝ (fun y : E => ‖y‖^2-(1-(|t|-3)^2)) x) x
  rw [fderiv_sub_const (f:=fun y : E => ‖y‖^2) (1-(|t|-3)^2),fderiv_norm_sq_apply]
  simpa [real_inner_self_eq_norm_sq] using (mul_pos (by norm_num : (0:ℝ)<2) posX)

/-- Near the two center heights the capped handle is the union of the
nonpositive sets of the wall and the caps. -/
private theorem handleBody_iff_faces {q : P} (near : abs (|q.1|-3)<1/4) :
    q∈handleBody m ↔ wallFace q ≤ 0 ∨ capFace q ≤ 0 := by
  obtain ⟨t,x⟩ := q
  change abs (|t|-3)<1/4 at near
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  have sq : (t/3)^2=|t|^2/9 := by rw [div_pow,sq_abs]; norm_num
  rw [handleBody_slice]
  change (if |t| ≤ 3 then ‖x‖ ≤ 2-(t/3)^2 else (|t|-3)^2+‖x‖^2 ≤ 1) ↔
    ‖x‖^2-(2-(t/3)^2)^2 ≤ 0 ∨ ‖x‖^2-(1-(|t|-3)^2) ≤ 0
  rw [sq]
  have a0 := abs_nonneg t
  by_cases h3 : |t| ≤ 3
  · rw [ite_eq_left h3]
    have base : 1 ≤ 2-|t|^2/9 := by nlinarith
    have w : ‖x‖ ≤ 2-|t|^2/9 ↔ ‖x‖^2-(2-|t|^2/9)^2 ≤ 0 := by
      rw [sub_nonpos]
      exact (sq_le_sq₀ (norm_nonneg x) (by linarith)).symm
    rw [w]
    constructor
    · exact Or.inl
    · rintro (h|h)
      · exact h
      · nlinarith [sq_nonneg (|t|-3)]
  · rw [ite_eq_right h3]
    have h3' := not_le.mp h3
    constructor
    · intro h
      exact Or.inr (by linarith)
    · rintro (h|h)
      · have g0 : 0 ≤ 2-|t|^2/9 := by nlinarith
        have g1 : 2-|t|^2/9 ≤ 1-2*(|t|-3)/3 := by nlinarith [sq_nonneg (|t|-3)]
        have g2 : (2-|t|^2/9)^2 ≤ (1-2*(|t|-3)/3)^2 := pow_le_pow_left₀ g0 g1 2
        nlinarith [mul_pos (sub_pos.mpr h3') (sub_pos.mpr hi)]
      · linarith

private theorem rim_data {p : P} (hp : p∈attachingRims m) : |p.1|=3 ∧ ‖p.2‖=1 := by
  obtain ⟨h1,h2⟩ := hp
  refine ⟨?_,mem_sphere_zero_iff_norm.mp h2⟩
  rcases h1 with h|h
  · rw [h]
    norm_num
  · rw [mem_singleton_iff.mp h]
    norm_num

/-- The radial window of a corner chart at the rims of the capped handle.
On an open set `O` containing the rims the capped handle is the union of
the nonpositive sets of `U'` and `V'`, which vanish on the rims and have
nonzero differentials there. Then on a metric neighborhood of the rims the
radial direction is outward for `U'` and `V'`. That the radial direction
is outward for the wall and the caps is computed here. -/
theorem exists_radial_window {O : Set P} (openO : IsOpen O) (rims : attachingRims m ⊆ O)
    {U' V' : P → ℝ} (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O)
    (same : ∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0))
    (zero : ∀ p∈attachingRims m, U' p=0 ∧ V' p=0)
    (regular : ∀ p∈attachingRims m, fderiv ℝ U' p≠0 ∧ fderiv ℝ V' p≠0) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ q∈thickening ρ (attachingRims m),
      q∈O ∧ 0<fderiv ℝ U' q (0,q.2) ∧ 0<fderiv ℝ V' q (0,q.2) := by
  have openBand : IsOpen {q : P | abs (|q.1|-3)<1/4} :=
    isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const
  have openO₀ : IsOpen (O ∩ {q : P | abs (|q.1|-3)<1/4}) := openO.inter openBand
  have sub : attachingRims m ⊆ O ∩ {q : P | abs (|q.1|-3)<1/4} := by
    intro p hp
    refine ⟨rims hp,?_⟩
    change abs (|p.1|-3)<1/4
    rw [(rim_data hp).1]
    norm_num
  have off : ∀ q∈O ∩ {q : P | abs (|q.1|-3)<1/4}, q.1≠0 := by
    rintro q ⟨-,hq⟩ h
    have hq' : abs (|q.1|-3)<1/4 := hq
    rw [h,abs_zero] at hq'
    have := (abs_lt.mp hq').1
    linarith
  have one : (1:WithTop ℕ∞) ≤ ∞ := by simp
  have sW : ContDiffOn ℝ 1 (wallFace (m:=m)) (O ∩ {q : P | abs (|q.1|-3)<1/4}) :=
    (contDiff_wallFace.of_le one).contDiffOn
  have sC : ContDiffOn ℝ 1 (capFace (m:=m)) (O ∩ {q : P | abs (|q.1|-3)<1/4}) := fun q hq =>
    ((contDiffAt_capFace (off q hq)).of_le one).contDiffWithinAt
  have compact : IsCompact (attachingRims m) :=
    (Set.toFinite ({-3,3} : Set ℝ)).isCompact.prod (isCompact_sphere (0:E) 1)
  obtain ⟨ρ,hρ,window⟩ := exists_chart_window (ν:=fun q : P => ((0:ℝ),q.2)) compact openO₀ sub sW sC
    ((sU.mono inter_subset_left).of_le one) ((sV.mono inter_subset_left).of_le one)
    (fun p hp => by
      obtain ⟨ht,hx⟩ := rim_data hp
      refine ⟨?_,?_,(zero p hp).1,(zero p hp).2⟩
      · change ‖p.2‖^2-(2-(p.1/3)^2)^2=0
        rw [div_pow,←sq_abs p.1,ht,hx]
        norm_num
      · change ‖p.2‖^2-(1-(|p.1|-3)^2)=0
        rw [ht,hx]
        norm_num)
    (fun q hq => (handleBody_iff_faces hq.2).symm.trans (same q hq.1)) regular
    (continuous_const.prodMk continuous_snd).continuousOn
    (fun p hp => by
      obtain ⟨ht,hx⟩ := rim_data hp
      have px : p.2≠0 := by
        intro h
        rw [h,norm_zero] at hx
        exact zero_ne_one hx
      have pt : p.1≠0 := by
        intro h
        rw [h,abs_zero] at ht
        norm_num at ht
      exact ⟨wallFace_radial p.1 px,capFace_radial pt px⟩)
  exact ⟨ρ,hρ,fun q hq => ⟨(window q hq).1.1,(window q hq).2⟩⟩

/-- The radial window together with the depth threshold of the standard
smooth union. On a compact set `J` in the chart in which the rims are the
only common zeros of `U'` and `V'`, values of both functions below twice
the depth place a point in the radial window, for every depth up to
`σ₀`. Both `ρ` and `σ₀` depend on the chart. -/
theorem exists_union_depth_window {O : Set P} (openO : IsOpen O) (rims : attachingRims m ⊆ O)
    {U' V' : P → ℝ} (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O)
    (same : ∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0))
    (zero : ∀ p∈attachingRims m, U' p=0 ∧ V' p=0)
    (regular : ∀ p∈attachingRims m, fderiv ℝ U' p≠0 ∧ fderiv ℝ V' p≠0)
    {J : Set P} (compactJ : IsCompact J) (subJ : J ⊆ O)
    (corner : ∀ q∈J, U' q=0 → V' q=0 → q∈attachingRims m) :
    ∃ ρ σ₀ : ℝ, 0<ρ ∧ 0<σ₀ ∧
      (∀ q∈thickening ρ (attachingRims m),
        q∈O ∧ 0<fderiv ℝ U' q (0,q.2) ∧ 0<fderiv ℝ V' q (0,q.2)) ∧
      ∀ σ : ℝ, 0<σ → σ≤σ₀ → ∀ q∈J, |U' q| ≤ 2*σ → |V' q| ≤ 2*σ →
        q∈thickening ρ (attachingRims m) := by
  obtain ⟨ρ,hρ,window⟩ := exists_radial_window openO rims sU sV same zero regular
  obtain ⟨η,hη,level⟩ := exists_level_window compactJ (sU.continuousOn.mono subJ)
    (sV.continuousOn.mono subJ) corner hρ
  refine ⟨ρ,η/2,hρ,half_pos hη,window,?_⟩
  intro σ _ le q hq hu hv
  exact level q hq (by linarith) (by linarith)

/-- The radial test for a monotone function of a corner chart at a point
where the radial direction is outward for both chart functions. -/
theorem chart_profile_radial {O : Set P} (openO : IsOpen O) {U' V' : P → ℝ}
    (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O) {ψ : ℝ × ℝ → ℝ} (sψ : ContDiff ℝ ∞ ψ)
    (mono : ∀ w, 0≤fderiv ℝ ψ w (1,0) ∧ 0≤fderiv ℝ ψ w (0,1) ∧
      0<fderiv ℝ ψ w (1,0)+fderiv ℝ ψ w (0,1))
    {t : ℝ} {x : E} (mem : (t,x)∈O) (hU : 0<fderiv ℝ U' (t,x) (0,x))
    (hV : 0<fderiv ℝ V' (t,x) (0,x)) :
    ContDiffAt ℝ ∞ (fun q => ψ (U' q,V' q)) (t,x) ∧
      0<fderiv ℝ (fun y => ψ (U' (t,y),V' (t,y))) x x := by
  have near := openO.mem_nhds mem
  have cU := sU.contDiffAt near
  have cV := sV.contDiffAt near
  have smooth : ContDiffAt ℝ ∞ (fun q => ψ (U' q,V' q)) (t,x) :=
    sψ.contDiffAt.comp (t,x) (cU.prodMk cV)
  refine ⟨smooth,?_⟩
  have h := monotone_profile_outward (sψ.differentiable (by simp) _)
    (cU.differentiableAt (by simp)).hasFDerivAt (cV.differentiableAt (by simp)).hasFDerivAt
    (mono _).1 (mono _).2.1 (mono _).2.2 hU hV
  rw [vertical_fderiv (smooth.differentiableAt (by simp))] at h
  exact h

/-- Disk recognition for a compact body rounded in a corner chart. The
body contains the open round caps and is the capped handle away from the
rim heights. Each rounded frontier point of the rim bands lies in the
radial window `ρ` of the chart, and near it the body is the nonpositive
set of the monotone function `ψ` of `U'` and `V'`. -/
theorem disk_of_rim_chart_rounding [NeZero m] {O : Set P} (openO : IsOpen O) {U' V' : P → ℝ}
    (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O) {ρ : ℝ}
    (window : ∀ q∈thickening ρ (attachingRims m),
      q∈O ∧ 0<fderiv ℝ U' q (0,q.2) ∧ 0<fderiv ℝ V' q (0,q.2))
    {ψ : ℝ × ℝ → ℝ} (sψ : ContDiff ℝ ∞ ψ)
    (mono : ∀ w, 0≤fderiv ℝ ψ w (1,0) ∧ 0≤fderiv ℝ ψ w (0,1) ∧
      0<fderiv ℝ ψ w (1,0)+fderiv ℝ ψ w (0,1))
    (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ} (hδ : 0<δ) (small : δ≤1/4)
    (outside : ∀ (t : ℝ) (x : E), δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (caps : {p : P | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ Ω)
    (rounded : ∀ (t : ℝ) (x : E), abs (|t|-3)<2*δ → (t,x)∈frontier Ω →
      (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ q∈handleBody m)) →
      (t,x)∈thickening ρ (attachingRims m) ∧ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ ψ (U' q,V' q)≤0)) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] P, Z '' closedBall 0 1=Ω := by
  obtain ⟨σ,-,-,main⟩ := exists_rounded_frontier_window (m:=m) (ε:=1) one_pos
  apply main Ω compact hδ small outside caps
  intro t x band front rd
  obtain ⟨mem,germ⟩ := rounded t x band front rd
  obtain ⟨inO,hU,hV⟩ := window (t,x) mem
  obtain ⟨smooth,radial⟩ := chart_profile_radial openO sU sV sψ mono inO hU hV
  exact ⟨fun q => ψ (U' q,V' q),smooth,germ,Or.inl radial⟩


/-- A frontier point at a center height near which a closed body is the
capped handle lies on a rim, when the body contains the open round caps. -/
private theorem rim_of_plain {Ω : Set P} (closed : IsClosed Ω)
    (caps : {p : P | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ Ω) {t : ℝ} {x : E} (eq : |t|=3)
    (front : (t,x)∈frontier Ω) (plain : ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ q∈handleBody m)) :
    (t,x)∈attachingRims m := by
  have openCaps : IsOpen {p : P | (|p.1|-3)^2+‖p.2‖^2<1} :=
    isOpen_lt (((continuous_fst.abs.sub continuous_const).pow 2).add
      (continuous_snd.norm.pow 2)) continuous_const
  have inBody := plain.self_of_nhds.mp (closed.frontier_subset front)
  rw [handleBody_slice,ite_eq_left eq.le] at inBody
  have sq : (t/3)^2=1 := by
    rw [div_pow,←sq_abs t,eq]
    norm_num
  rw [sq] at inBody
  have one : ‖x‖=1 := by
    by_contra ne
    have lt : ‖x‖<1 := lt_of_le_of_ne (by linarith) ne
    apply front.2
    apply interior_maximal caps openCaps
    change (|t|-3)^2+‖x‖^2<1
    rw [eq]
    nlinarith [norm_nonneg x]
  refine ⟨?_,mem_sphere_zero_iff_norm.mpr one⟩
  rcases (abs_eq (by norm_num : (0:ℝ)≤3)).mp eq with h|h
  · exact Or.inr h
  · exact Or.inl h

/-- Disk recognition for a compact body rounded by the standard smooth
union of a corner chart at depth `σ`. The capped handle is the union of
the nonpositive sets of `U'` and `V'` in `O`, and both vanish on the rims.
Each rounded frontier point of the rim bands lies in a set `J` of the
chart, and near it the body is the nonpositive set of the smooth union. In
`J`, values of both functions below `2 σ` place a point in the radial
window. A rounded frontier point at which the two functions differ by more
than `σ` would lie on an unmodified face, and there is none. -/
theorem disk_of_rim_chart_union [NeZero m] {O : Set P} (openO : IsOpen O) {U' V' : P → ℝ}
    (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O)
    (same : ∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0))
    (zero : ∀ p∈attachingRims m, U' p=0 ∧ V' p=0) {ρ : ℝ}
    (window : ∀ q∈thickening ρ (attachingRims m),
      q∈O ∧ 0<fderiv ℝ U' q (0,q.2) ∧ 0<fderiv ℝ V' q (0,q.2))
    {J : Set P} (subJ : J ⊆ O) {σ : ℝ} (hσ : 0<σ)
    (level : ∀ q∈J, |U' q| ≤ 2*σ → |V' q| ≤ 2*σ → q∈thickening ρ (attachingRims m))
    (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ} (hδ : 0<δ) (small : δ≤1/4)
    (outside : ∀ (t : ℝ) (x : E), δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (caps : {p : P | (|p.1|-3)^2+‖p.2‖^2<1} ⊆ Ω)
    (rounded : ∀ (t : ℝ) (x : E), abs (|t|-3)<2*δ → (t,x)∈frontier Ω →
      (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ q∈handleBody m)) →
      (t,x)∈J ∧ ∀ᶠ q in 𝓝 (t,x), (q∈Ω ↔ smoothUnion σ U' V' q≤0)) :
    ∃ Z : Ambient (m+1) ≃ₘ[ℝ] P, Z '' closedBall 0 1=Ω := by
  obtain ⟨τ,-,-,main⟩ := exists_rounded_frontier_window (m:=m) (ε:=1) one_pos
  apply main Ω compact hδ small outside caps
  intro t x band front rd
  obtain ⟨memJ,germ⟩ := rounded t x band front rd
  have inO := subJ memJ
  have nearO := openO.mem_nhds inO
  have cU : ContinuousAt U' (t,x) := (sU.contDiffAt nearO).continuousAt
  have cV : ContinuousAt V' (t,x) := (sV.contDiffAt nearO).continuousAt
  have closed : IsClosed Ω := compact.isClosed
  have cΦ : ContinuousAt (smoothUnion σ U' V') (t,x) :=
    cU.sub (continuousAt_const.mul (contDiff_ramp.continuous.continuousAt.comp
      (continuousAt_const.mul (cU.sub cV))))
  have value : smoothUnion σ U' V' (t,x)=0 := by
    apply le_antisymm (germ.self_of_nhds.mp (closed.frontier_subset front))
    by_contra neg
    have inside : ∀ᶠ q in 𝓝 ((t,x) : P), q∈Ω := by
      filter_upwards [cΦ.eventually (Iio_mem_nhds (not_le.mp neg)),germ] with q lt mem
      exact mem.mpr (le_of_lt lt)
    exact front.2 (mem_interior_iff_mem_nhds.mpr inside)
  by_cases near : |U' (t,x)-V' (t,x)| ≤ σ
  · obtain ⟨bu,bv⟩ := smoothUnion_zero_small hσ value near
    obtain ⟨-,hU,hV⟩ := window (t,x) (level (t,x) memJ bu bv)
    obtain ⟨smooth,radial⟩ := chart_profile_radial openO sU sV (contDiff_unionProfile σ)
      (unionProfile_monotone hσ.ne') inO hU hV
    exact ⟨smoothUnion σ U' V',smooth,germ,Or.inl radial⟩
  · exfalso
    have cD : ContinuousAt (fun q : P => U' q-V' q) (t,x) := cU.sub cV
    have onRim : (∀ᶠ q in 𝓝 ((t,x) : P), (q∈Ω ↔ q∈handleBody m)) → (t,x)∈attachingRims m := by
      intro plain
      by_cases h3 : |t|=3
      · exact rim_of_plain closed caps h3 front plain
      · exact absurd plain (rd h3)
    rcases lt_abs.mp (not_le.mp near) with above|below
    · have eqV : smoothUnion σ U' V' (t,x)=V' (t,x) := smoothUnion_of_ge hσ above.le
      have posU : 0<U' (t,x) := by
        rw [value] at eqV
        linarith
      have plain : ∀ᶠ q in 𝓝 ((t,x) : P), (q∈Ω ↔ q∈handleBody m) := by
        filter_upwards [germ,nearO,cD.eventually (lt_mem_nhds above),
          cU.eventually (lt_mem_nhds posU)] with q g qO far pos
        rw [g,same q qO,smoothUnion_of_ge hσ (le_of_lt far)]
        exact ⟨Or.inr,fun h => h.resolve_left (not_le.mpr pos)⟩
      rw [(zero _ (onRim plain)).1] at posU
      exact lt_irrefl _ posU
    · have eqU : smoothUnion σ U' V' (t,x)=U' (t,x) := smoothUnion_of_le hσ (by linarith)
      have posV : 0<V' (t,x) := by
        rw [value] at eqU
        linarith
      have plain : ∀ᶠ q in 𝓝 ((t,x) : P), (q∈Ω ↔ q∈handleBody m) := by
        filter_upwards [germ,nearO,
          cD.eventually (gt_mem_nhds (show U' (t,x)-V' (t,x) < -σ by linarith)),
          cV.eventually (lt_mem_nhds posV)] with q g qO far pos
        rw [g,same q qO,smoothUnion_of_le hσ (le_of_lt far)]
        exact ⟨Or.inl,fun h => h.resolve_right (not_le.mpr pos)⟩
      rw [(zero _ (onRim plain)).2] at posV
      exact lt_irrefl _ posV

/-- The wall and the caps form a corner chart at the rims, so the
hypotheses of `exists_radial_window` can be met. -/
theorem exists_corner_chart :
    ∃ (O : Set P) (U' V' : P → ℝ), IsOpen O ∧ attachingRims m ⊆ O ∧ ContDiffOn ℝ ∞ U' O ∧
      ContDiffOn ℝ ∞ V' O ∧ (∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0)) ∧
      (∀ p∈attachingRims m, U' p=0 ∧ V' p=0) ∧
      ∀ p∈attachingRims m, fderiv ℝ U' p≠0 ∧ fderiv ℝ V' p≠0 := by
  have off : ∀ q∈{q : P | abs (|q.1|-3)<1/4}, q.1≠0 := by
    intro q hq h
    have hq' : abs (|q.1|-3)<1/4 := hq
    rw [h,abs_zero] at hq'
    have := (abs_lt.mp hq').1
    linarith
  refine ⟨{q : P | abs (|q.1|-3)<1/4},wallFace,capFace,
    isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const,?_,
    contDiff_wallFace.contDiffOn,fun q hq => (contDiffAt_capFace (off q hq)).contDiffWithinAt,
    fun q hq => handleBody_iff_faces hq,?_,?_⟩
  · intro p hp
    change abs (|p.1|-3)<1/4
    rw [(rim_data hp).1]
    norm_num
  · intro p hp
    obtain ⟨ht,hx⟩ := rim_data hp
    constructor
    · change ‖p.2‖^2-(2-(p.1/3)^2)^2=0
      rw [div_pow,←sq_abs p.1,ht,hx]
      norm_num
    · change ‖p.2‖^2-(1-(|p.1|-3)^2)=0
      rw [ht,hx]
      norm_num
  · intro p hp
    obtain ⟨ht,hx⟩ := rim_data hp
    have px : p.2≠0 := by
      intro h
      rw [h,norm_zero] at hx
      exact zero_ne_one hx
    have pt : p.1≠0 := by
      intro h
      rw [h,abs_zero] at ht
      norm_num at ht
    have w := wallFace_radial p.1 px
    have c := capFace_radial pt px
    constructor
    · intro h
      rw [h] at w
      exact lt_irrefl _ w
    · intro h
      rw [h] at c
      exact lt_irrefl _ c

end RimChart

open RimChart

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]

/-- The capped body of a standard handle presentation admits no proper
rounding by a smooth union. That body lies in the capped handle and the
nonpositive set of a smooth union of a corner chart contains the capped
handle. Where the capped body is such a nonpositive set, it is the capped
handle. The corner smoothings treated here add material and are stated for
a fillet attachment. -/
theorem StandardHandlePresentation.plain_of_union_germ {f : ImmersedRegion (m+1) M N}
    (A : StandardHandlePresentation f) {O : Set P} (openO : IsOpen O) {U' V' : P → ℝ}
    (same : ∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0)) {σ : ℝ} (hσ : 0<σ) {q : P}
    (hq : q∈O) (germ : ∀ᶠ p in 𝓝 q, (p∈A.cappedBody ↔ smoothUnion σ U' V' p≤0)) :
    ∀ᶠ p in 𝓝 q, (p∈A.cappedBody ↔ p∈handleBody m) := by
  filter_upwards [germ,openO.mem_nhds hq] with p g pO
  refine ⟨fun h => A.cappedBody_subset_handleBody h,fun h => g.mpr ?_⟩
  have low := smoothUnion_le_min hσ U' V' p
  rcases (same p pO).mp h with u|v
  · exact low.trans ((min_le_left _ _).trans u)
  · exact low.trans ((min_le_right _ _).trans v)

namespace FilletAttachment
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of a full fillet attachment
whose rounded frontier is written in a corner chart, within the radial
window `ρ` of the chart. Near each rounded frontier point of the rim bands
the capped body is the nonpositive set of the monotone function `ψ` of
`U'` and `V'`. The radial test is derived and no flow box is supplied. -/
theorem puncturedPresentation_of_rim_chart_rounding [NeZero m] [T2Space M] [CompactSpace M]
    (B : FilletAttachment S f) (round : S.Round)
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)
    {O : Set P} (openO : IsOpen O) {U' V' : P → ℝ}
    (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O) {ρ : ℝ}
    (window : ∀ q∈thickening ρ (attachingRims m),
      q∈O ∧ 0<fderiv ℝ U' q (0,q.2) ∧ 0<fderiv ℝ V' q (0,q.2))
    {ψ : ℝ × ℝ → ℝ} (sψ : ContDiff ℝ ∞ ψ)
    (mono : ∀ w, 0≤fderiv ℝ ψ w (1,0) ∧ 0≤fderiv ℝ ψ w (0,1) ∧
      0<fderiv ℝ ψ w (1,0)+fderiv ℝ ψ w (0,1))
    {δ : ℝ} (hδ : 0<δ) (small : δ≤1/4)
    (outside : ∀ (t : ℝ) (x : E), δ≤abs (|t|-3) →
      ((t,x)∈B.cappedBody ↔ (t,x)∈handleBody m))
    (rounded : ∀ (t : ℝ) (x : E), abs (|t|-3)<2*δ → (t,x)∈frontier B.cappedBody →
      (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ q∈handleBody m)) →
      (t,x)∈thickening ρ (attachingRims m) ∧
        ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ ψ (U' q,V' q)≤0)) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  B.puncturedPresentation_of_disk round full
    (RimChart.disk_of_rim_chart_rounding openO sU sV window sψ mono B.cappedBody
      (B.compact_cappedBody round full) hδ small outside B.open_caps_subset rounded)

/-- The unmarked two-holed disk presentation of a full fillet attachment
rounded by the standard smooth union of a corner chart, at every depth
below a threshold `σ₀` which depends on the chart. The chart is given on
`O`, the rounded frontier lies in the compact set `J`, and the rims are
the only common zeros of `U'` and `V'` in `J`. No transversality is
assumed and no flow box is supplied. Depths above `σ₀` are not covered. -/
theorem exists_rim_chart_union_depth [NeZero m] [T2Space M] [CompactSpace M]
    (B : FilletAttachment S f) (round : S.Round)
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)
    {O : Set P} (openO : IsOpen O) (rims : attachingRims m ⊆ O) {U' V' : P → ℝ}
    (sU : ContDiffOn ℝ ∞ U' O) (sV : ContDiffOn ℝ ∞ V' O)
    (same : ∀ q∈O, (q∈handleBody m ↔ U' q ≤ 0 ∨ V' q ≤ 0))
    (zero : ∀ p∈attachingRims m, U' p=0 ∧ V' p=0)
    (regular : ∀ p∈attachingRims m, fderiv ℝ U' p≠0 ∧ fderiv ℝ V' p≠0)
    {J : Set P} (compactJ : IsCompact J) (subJ : J ⊆ O)
    (corner : ∀ q∈J, U' q=0 → V' q=0 → q∈attachingRims m) :
    ∃ σ₀ : ℝ, 0<σ₀ ∧ ∀ σ : ℝ, 0<σ → σ≤σ₀ → ∀ {δ : ℝ}, 0<δ → δ≤1/4 →
      (∀ (t : ℝ) (x : E), δ≤abs (|t|-3) → ((t,x)∈B.cappedBody ↔ (t,x)∈handleBody m)) →
      (∀ (t : ℝ) (x : E), abs (|t|-3)<2*δ → (t,x)∈frontier B.cappedBody →
        (|t|≠3 → ¬ ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ q∈handleBody m)) →
        (t,x)∈J ∧ ∀ᶠ q in 𝓝 (t,x), (q∈B.cappedBody ↔ smoothUnion σ U' V' q≤0)) →
      Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨ρ,σ₀,-,hσ₀,window,level⟩ :=
    exists_union_depth_window openO rims sU sV same zero regular compactJ subJ corner
  refine ⟨σ₀,hσ₀,?_⟩
  intro σ hσ le δ hδ small outside rounded
  exact B.puncturedPresentation_of_disk round full
    (RimChart.disk_of_rim_chart_union openO sU sV same zero window subJ hσ (level σ hσ le)
      B.cappedBody (B.compact_cappedBody round full) hδ small outside B.open_caps_subset rounded)

end FilletAttachment
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_radial_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_union_depth_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.chart_profile_radial,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.disk_of_rim_chart_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.disk_of_rim_chart_union,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_corner_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.plain_of_union_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.puncturedPresentation_of_rim_chart_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_rim_chart_union_depth] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_rim_chart_union_depth
