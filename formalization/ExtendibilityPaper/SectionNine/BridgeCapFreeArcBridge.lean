import ExtendibilityPaper.SectionNine.BridgeCapFreeArcLinked
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Arcs transverse to their own directions, with both end collars fixed.

Two arc families agree in the end collars `c ≤ |s| ≤ S`, where `0<c<1≤S`.
In every plane the first arc is transverse to some direction and the second
arc is transverse to some direction. The two directions need not be
related, and both may depend on the plane in any way. Then the families are
linked by a plane-preserving diffeomorphism supported in a given
neighborhood of two straight segments of arcs, with both end collars fixed.
No isotopy is given and there is no common direction.

The proof inserts one arc between the two. The bridge of an arc follows its
first collar up to the parameter `-k`, moves along the chord from the point
of parameter `-k` to the point of parameter `k`, and follows the second
collar from the parameter `k` on, where `c ≤ k ≤ 1`. Its velocity is a
combination with nonnegative weights, not all zero, of velocities of the
arc in the collars and of the chord. A functional which increases along an
arc is positive on its collar velocities and on its chord. In the collars
the two arcs are the same, and the chord joins common points, so both
functionals are positive on the velocity of the bridge. Thus the first arc
and the bridge have a common increasing direction, and so have the bridge
and the second arc. `arc_extension_of_common_direction` applies twice.

The bridge depends on the arc only through its collars, with fixed
reparametrizations, so it is smooth in all parameters without any
assumption on how the directions vary. The reparametrizations have
derivative between zero and one. They are primitives of a smooth step. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The gate, equal to one up to `-1` and to zero from `-c` on. -/
def gate (c u : ℝ) : ℝ := Real.smoothTransition ((-c-u)/(1-c))

theorem smooth_gate (c : ℝ) : ContDiff ℝ ∞ (gate c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem gate_nonneg (c u : ℝ) : 0≤gate c u := Real.smoothTransition.nonneg _

theorem gate_le_one (c u : ℝ) : gate c u≤1 := Real.smoothTransition.le_one _

theorem gate_of_le {c u : ℝ} (hc : c<1) (h : u≤-1) : gate c u=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

theorem gate_of_ge {c u : ℝ} (hc : c<1) (h : -c≤u) : gate c u=0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The first reparametrization, with derivative the gate. It is the
identity up to `-1` and constant from `-c` on. -/
def lead (c s : ℝ) : ℝ := -1+∫ u in (-1:ℝ)..s, gate c u

theorem hasDerivAt_lead (c s : ℝ) : HasDerivAt (lead c) (gate c s) s :=
  ((smooth_gate c).continuous.integral_hasStrictDerivAt (-1) s).hasDerivAt.const_add (-1)

theorem smooth_lead (c : ℝ) : ContDiff ℝ ∞ (lead c) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_lead c s).differentiableAt,?_⟩
  have eq : deriv (lead c)=gate c := funext fun s => (hasDerivAt_lead c s).deriv
  rw [eq]
  exact smooth_gate c

theorem lead_of_le {c s : ℝ} (hc : c<1) (h : s≤-1) : lead c s=s := by
  have eq : ∫ u in (-1:ℝ)..s, gate c u=∫ _ in (-1:ℝ)..s, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_ge h] at hu
    exact gate_of_le hc hu.2
  change -1+∫ u in (-1:ℝ)..s, gate c u=s
  rw [eq,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

theorem lead_of_ge {c s : ℝ} (hc : c<1) (h : -c≤s) : lead c s=lead c (-c) := by
  have int (p q : ℝ) : IntervalIntegrable (gate c) MeasureTheory.volume p q :=
    (smooth_gate c).continuous.intervalIntegrable p q
  have zero : ∫ u in (-c)..s, gate c u=0 := by
    have eq : ∫ u in (-c)..s, gate c u=∫ _ in (-c)..s, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le h] at hu
      exact gate_of_ge hc hu.1
    rw [eq,intervalIntegral.integral_zero]
  have split := intervalIntegral.integral_add_adjacent_intervals (int (-1) (-c)) (int (-c) s)
  change -1+∫ u in (-1:ℝ)..s, gate c u= -1+∫ u in (-1:ℝ)..(-c), gate c u
  rw [←split,zero,add_zero]

theorem lead_mono (c : ℝ) : Monotone (lead c) :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_lead c s).differentiableAt) fun s => by
    rw [(hasDerivAt_lead c s).deriv]
    exact gate_nonneg c s

theorem lead_le_self {c : ℝ} (hc : c<1) (s : ℝ) : lead c s≤s := by
  rcases le_total s (-1) with low|high
  · exact (lead_of_le hc low).le
  · have d (s : ℝ) : HasDerivAt (fun s => s-lead c s) (1-gate c s) s :=
      (hasDerivAt_id s).sub (hasDerivAt_lead c s)
    have mono : Monotone (fun s => s-lead c s) :=
      monotone_of_deriv_nonneg (fun s => (d s).differentiableAt) fun s => by
        rw [(d s).deriv]
        linarith [gate_le_one c s]
    have h : -1-lead c (-1)≤s-lead c s := mono high
    rw [lead_of_le hc le_rfl] at h
    linarith

theorem lead_le {c : ℝ} (hc : c<1) (s : ℝ) : lead c s≤-c := by
  rcases le_total s (-c) with low|high
  · exact (lead_le_self hc s).trans low
  · rw [lead_of_ge hc high]
    exact lead_le_self hc (-c)

theorem le_lead {c s S : ℝ} (hc : c<1) (hS : 1≤S) (h : -S≤s) : -S≤lead c s := by
  have step := lead_mono c h
  rwa [lead_of_le hc (by linarith)] at step

/-- The parameter at which the bridge leaves the first collar. -/
def reach (c : ℝ) : ℝ := -lead c 0

theorem le_reach {c : ℝ} (hc : c<1) : c≤reach c := by
  have h := lead_le hc 0
  change c≤-lead c 0
  linarith

theorem reach_le_one {c : ℝ} (hc : c<1) : reach c≤1 := by
  have h := lead_mono c (show (-1:ℝ)≤0 by norm_num)
  rw [lead_of_le hc le_rfl] at h
  change -lead c 0≤1
  linarith

theorem lead_const {c s : ℝ} (pos : 0<c) (hc : c<1) (h : -c≤s) : lead c s=-reach c := by
  change lead c s=-(-lead c 0)
  rw [neg_neg,lead_of_ge hc h,lead_of_ge hc (show -c≤(0:ℝ) by linarith)]

/-- The second reparametrization, the reflection of the first. It is
constant up to `c` and the identity from `1` on. -/
def follow (c s : ℝ) : ℝ := -lead c (-s)

theorem hasDerivAt_follow (c s : ℝ) : HasDerivAt (follow c) (gate c (-s)) s := by
  have h : HasDerivAt (fun s => -lead c (-s)) (-(gate c (-s)*(-1))) s :=
    ((hasDerivAt_lead c (-s)).comp s (hasDerivAt_neg s)).neg
  have eq : -(gate c (-s)*(-1))=gate c (-s) := by ring
  rw [eq] at h
  exact h

theorem smooth_follow (c : ℝ) : ContDiff ℝ ∞ (follow c) := ((smooth_lead c).comp contDiff_neg).neg

theorem follow_of_ge {c s : ℝ} (hc : c<1) (h : 1≤s) : follow c s=s := by
  change -lead c (-s)=s
  rw [lead_of_le hc (by linarith),neg_neg]

theorem follow_const {c s : ℝ} (pos : 0<c) (hc : c<1) (h : s≤c) : follow c s=reach c := by
  change -lead c (-s)=reach c
  rw [lead_const pos hc (by linarith),neg_neg]

theorem le_follow {c : ℝ} (hc : c<1) (s : ℝ) : c≤follow c s := by
  have h := lead_le hc (-s)
  change c≤-lead c (-s)
  linarith

theorem follow_le {c s S : ℝ} (hc : c<1) (hS : 1≤S) (h : s≤S) : follow c s≤S := by
  have step := le_lead (s:=-s) hc hS (by linarith)
  change -lead c (-s)≤S
  linarith

/-- The fraction of the chord covered by the bridge. -/
def weight (c s : ℝ) : ℝ := (s-lead c s-follow c s+reach c)/(2*reach c)

theorem hasDerivAt_weight (c s : ℝ) :
    HasDerivAt (weight c) ((1-gate c s-gate c (-s))/(2*reach c)) s :=
  ((((hasDerivAt_id s).sub (hasDerivAt_lead c s)).sub (hasDerivAt_follow c s)).add_const
    (reach c)).div_const (2*reach c)

theorem smooth_weight (c : ℝ) : ContDiff ℝ ∞ (weight c) :=
  (((contDiff_id.sub (smooth_lead c)).sub (smooth_follow c)).add contDiff_const).div_const _

/-- The bridge of an arc family. It follows the first collar of each arc,
then the chord, then the second collar. -/
def bridge (c : ℝ) (α : Λ × ℝ → ℝ × ℝ) (p : Λ × ℝ) : ℝ × ℝ :=
  α (p.1,lead c p.2)+α (p.1,follow c p.2)-α (p.1,reach c)+
    weight c p.2 • (α (p.1,reach c)-α (p.1,-reach c))

theorem smooth_bridge (c : ℝ) {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (bridge c α) :=
  (((smooth.comp (contDiff_fst.prodMk ((smooth_lead c).comp contDiff_snd))).add
    (smooth.comp (contDiff_fst.prodMk ((smooth_follow c).comp contDiff_snd)))).sub
    (smooth.comp (contDiff_fst.prodMk contDiff_const))).add
    (((smooth_weight c).comp contDiff_snd).smul
      ((smooth.comp (contDiff_fst.prodMk contDiff_const)).sub
        (smooth.comp (contDiff_fst.prodMk contDiff_const))))

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- In the first collar the bridge is the arc. -/
theorem bridge_of_le {c : ℝ} (pos : 0<c) (hc : c<1) (α : Λ × ℝ → ℝ × ℝ) (θ : Λ) {s : ℝ}
    (h : s≤-1) : bridge c α (θ,s)=α (θ,s) := by
  have zero : weight c s=0 := by
    change (s-lead c s-follow c s+reach c)/(2*reach c)=0
    rw [lead_of_le hc h,follow_const pos hc (by linarith)]
    simp
  change α (θ,lead c s)+α (θ,follow c s)-α (θ,reach c)+
    weight c s • (α (θ,reach c)-α (θ,-reach c))=α (θ,s)
  rw [zero,zero_smul,add_zero,lead_of_le hc h,follow_const pos hc (by linarith),
    add_sub_cancel_right]

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- In the second collar the bridge is the arc. -/
theorem bridge_of_ge {c : ℝ} (pos : 0<c) (hc : c<1) (α : Λ × ℝ → ℝ × ℝ) (θ : Λ) {s : ℝ}
    (h : 1≤s) : bridge c α (θ,s)=α (θ,s) := by
  have k : reach c≠0 := (pos.trans_le (le_reach hc)).ne'
  have one : weight c s=1 := by
    change (s-lead c s-follow c s+reach c)/(2*reach c)=1
    rw [lead_const pos hc (by linarith),follow_of_ge hc h,div_eq_one_iff_eq (mul_ne_zero two_ne_zero k)]
    ring
  change α (θ,lead c s)+α (θ,follow c s)-α (θ,reach c)+
    weight c s • (α (θ,reach c)-α (θ,-reach c))=α (θ,s)
  rw [one,one_smul,lead_const pos hc (by linarith),follow_of_ge hc h]
  abel

/-- The derivative of an arc of a family along a reparametrization. -/
theorem hasDerivAt_reparam {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (θ : Λ) {p : ℝ → ℝ}
    {p' s : ℝ} (hp : HasDerivAt p p' s) :
    HasDerivAt (fun s => α (θ,p s)) (p' • fderiv ℝ α (θ,p s) (0,1)) s := by
  have inner : HasDerivAt (fun s : ℝ => ((θ,p s) : Λ × ℝ)) (0,p') s :=
    (hasDerivAt_const s θ).prodMk hp
  have total := (smooth.differentiable (by simp) (θ,p s)).hasFDerivAt.comp_hasDerivAt s inner
  have split : ((0,p') : Λ × ℝ)=p' • ((0,1) : Λ × ℝ) := Prod.ext (by simp) (by simp)
  rwa [split,map_smul] at total

/-- The velocity of an arc of a family is its derivative in the arc
parameter. -/
theorem hasDerivAt_plain {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (θ : Λ) (s : ℝ) :
    HasDerivAt (fun s => α (θ,s)) (fderiv ℝ α (θ,s) (0,1)) s := by
  have h := hasDerivAt_reparam smooth θ (hasDerivAt_id s)
  rw [one_smul] at h
  exact h

/-- The velocity of the bridge is a combination of two collar velocities
of the arc and of its chord. -/
theorem fderiv_bridge (c : ℝ) {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (θ : Λ) (s : ℝ) :
    fderiv ℝ (bridge c α) (θ,s) (0,1)=
      gate c s • fderiv ℝ α (θ,lead c s) (0,1)+gate c (-s) • fderiv ℝ α (θ,follow c s) (0,1)+
        ((1-gate c s-gate c (-s))/(2*reach c)) • (α (θ,reach c)-α (θ,-reach c)) := by
  have explicit : HasDerivAt (fun s => bridge c α (θ,s))
      (gate c s • fderiv ℝ α (θ,lead c s) (0,1)+gate c (-s) • fderiv ℝ α (θ,follow c s) (0,1)+
        ((1-gate c s-gate c (-s))/(2*reach c)) • (α (θ,reach c)-α (θ,-reach c))) s :=
    (((hasDerivAt_reparam smooth θ (hasDerivAt_lead c s)).add
      (hasDerivAt_reparam smooth θ (hasDerivAt_follow c s))).sub_const (α (θ,reach c))).add
      ((hasDerivAt_weight c s).smul_const (α (θ,reach c)-α (θ,-reach c)))
  exact (hasDerivAt_plain (smooth_bridge c smooth) θ s).unique explicit

/-- A functional positive on the collar velocities of an arc and on its
chord is positive on the velocity of the bridge. -/
theorem bridge_direction {c : ℝ} (pos : 0<c) (hc : c<1) {α : Λ × ℝ → ℝ × ℝ}
    (smooth : ContDiff ℝ ∞ α) {S : ℝ} (hS : 1≤S) (θ : Λ) (l : ℝ × ℝ →L[ℝ] ℝ)
    (collar : ∀ u∈Icc (-S) S, c≤|u| → 0<l (fderiv ℝ α (θ,u) (0,1)))
    (chord : 0<l (α (θ,reach c)-α (θ,-reach c))) {s : ℝ} (hs : s∈Icc (-S) S) :
    0<l (fderiv ℝ (bridge c α) (θ,s) (0,1)) := by
  have k : 0<reach c := pos.trans_le (le_reach hc)
  have first : 0<l (fderiv ℝ α (θ,lead c s) (0,1)) := by
    apply collar _ ⟨le_lead hc hS hs.1,(lead_le hc s).trans (by linarith)⟩
    rw [abs_of_nonpos ((lead_le hc s).trans (by linarith))]
    linarith [lead_le hc s]
  have second : 0<l (fderiv ℝ α (θ,follow c s) (0,1)) := by
    apply collar _ ⟨by linarith [le_follow hc s],follow_le hc hS hs.2⟩
    rw [abs_of_nonneg (pos.le.trans (le_follow hc s))]
    exact le_follow hc s
  rw [fderiv_bridge c smooth,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul]
  rcases le_total s 0 with left|right
  · have off : gate c (-s)=0 := gate_of_ge hc (by linarith)
    rw [off,zero_mul,add_zero,sub_zero]
    rcases eq_or_lt_of_le (gate_nonneg c s) with none|some
    · rw [←none,zero_mul,zero_add,sub_zero]
      exact mul_pos (div_pos one_pos (by linarith)) chord
    · exact add_pos_of_pos_of_nonneg (mul_pos some first)
        (mul_nonneg (div_nonneg (by linarith [gate_le_one c s]) (by linarith)) chord.le)
  · have off : gate c s=0 := gate_of_ge hc (by linarith)
    rw [off,zero_mul,zero_add,sub_zero]
    rcases eq_or_lt_of_le (gate_nonneg c (-s)) with none|some
    · rw [←none,zero_mul,zero_add,sub_zero]
      exact mul_pos (div_pos one_pos (by linarith)) chord
    · exact add_pos_of_pos_of_nonneg (mul_pos some second)
        (mul_nonneg (div_nonneg (by linarith [gate_le_one c (-s)]) (by linarith)) chord.le)

/-- A functional with positive derivative along an arc increases along
it. -/
theorem lt_of_direction {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) {S : ℝ} (θ : Λ)
    (l : ℝ × ℝ →L[ℝ] ℝ) (direction : ∀ s∈Icc (-S) S, 0<l (fderiv ℝ α (θ,s) (0,1))) {u v : ℝ}
    (hu : u∈Icc (-S) S) (hv : v∈Icc (-S) S) (lt : u<v) : 0<l (α (θ,v)-α (θ,u)) := by
  have curve : Continuous fun s => α (θ,s) :=
    smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have mono : StrictMonoOn (fun s => l (α (θ,s))) (Icc (-S) S) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (l.continuous.comp curve).continuousOn
    intro s hs
    have d : HasDerivAt (fun s => l (α (θ,s))) (l (fderiv ℝ α (θ,s) (0,1))) s :=
      l.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_plain smooth θ s)
    change 0<deriv (fun s => l (α (θ,s))) s
    rw [d.deriv]
    exact direction s (interior_subset hs)
  rw [map_sub,sub_pos]
  exact mono hu hv lt

/-- An arc transverse to a direction is increasing along a functional. If
a functional does not vanish on the velocities of an arc, then it or its
opposite is positive on all of them. -/
theorem exists_direction_of_transverse {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) {S : ℝ}
    (θ : Λ) (transverse : ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, l (fderiv ℝ α (θ,s) (0,1))≠0) :
    ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, 0<l (fderiv ℝ α (θ,s) (0,1)) := by
  obtain ⟨l,hl⟩ := transverse
  have speed : Continuous fun s => l (fderiv ℝ α (θ,s) (0,1)) :=
    l.continuous.comp (((smooth.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  by_cases some : ∃ s₀∈Icc (-S) S, 0<l (fderiv ℝ α (θ,s₀) (0,1))
  · obtain ⟨s₀,h₀,pos⟩ := some
    refine ⟨l,fun s hs => ?_⟩
    by_contra neg
    have cross := intermediate_value_uIcc (a:=s) (b:=s₀) speed.continuousOn
      (show (0:ℝ)∈uIcc (l (fderiv ℝ α (θ,s) (0,1))) (l (fderiv ℝ α (θ,s₀) (0,1))) from
        mem_uIcc_of_le (not_lt.mp neg) pos.le)
    obtain ⟨r,hr,zero⟩ := cross
    exact hl r (ordConnected_Icc.uIcc_subset hs h₀ hr) zero
  · refine ⟨-l,fun s hs => ?_⟩
    have nonpos : l (fderiv ℝ α (θ,s) (0,1))≤0 := not_lt.mp fun h => some ⟨s,hs,h⟩
    have neg := lt_of_le_of_ne nonpos (hl s hs)
    change 0 < -(l (fderiv ℝ α (θ,s) (0,1)))
    linarith

/-- Two arcs which agree on an interval have the same velocity on it,
including at its ends. -/
theorem fderiv_eq_of_eqOn {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β)
    (θ : Λ) {p q : ℝ} (lt : p<q) (same : ∀ u∈Icc p q, α (θ,u)=β (θ,u)) {u : ℝ}
    (hu : u∈Icc p q) : fderiv ℝ α (θ,u) (0,1)=fderiv ℝ β (θ,u) (0,1) := by
  have cont {f : Λ × ℝ → ℝ × ℝ} (sf : ContDiff ℝ ∞ f) :
      Continuous fun u : ℝ => fderiv ℝ f (θ,u) (0,1) :=
    ((sf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have inner : EqOn (fun u : ℝ => fderiv ℝ α (θ,u) (0,1)) (fun u => fderiv ℝ β (θ,u) (0,1))
      (Ioo p q) := by
    intro r hr
    have near : (fun s => α (θ,s)) =ᶠ[𝓝 r] fun s => β (θ,s) :=
      mem_of_superset (isOpen_Ioo.mem_nhds hr) fun s hs => same s (Ioo_subset_Icc_self hs)
    have dα := hasDerivAt_plain sα θ r
    have dβ := hasDerivAt_plain sβ θ r
    change fderiv ℝ α (θ,r) (0,1)=fderiv ℝ β (θ,r) (0,1)
    rw [←dα.deriv,←dβ.deriv]
    exact near.deriv_eq
  have closed := inner.closure (cont sα) (cont sβ)
  rw [closure_Ioo lt.ne] at closed
  exact closed hu

variable [FiniteDimensional ℝ Λ]

/-- Two arc families, each increasing along its own direction, with both
end collars fixed. The families agree for `c ≤ |s| ≤ S`. In every plane
over the compact parameter set one functional has positive derivative along
the first arc and another one along the second arc. The two functionals are
unrelated and depend on the plane in any way. Then the families are linked
in any neighborhood of the segments from the first family to its bridge and
from the bridge to the second family. No isotopy is given. -/
theorem ArcLinked.of_own_directions {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α)
    (sβ : ContDiff ℝ ∞ β) {C : Set Λ} (compact : IsCompact C) {S : ℝ} (hS : 1≤S) {c : ℝ}
    (pos : 0<c) (hc : c<1)
    (dirα : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, 0<l (fderiv ℝ α (θ,s) (0,1)))
    (dirβ : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, 0<l (fderiv ℝ β (θ,s) (0,1)))
    (ends : ∀ θ∈C, ∀ s∈Icc (-S) S, c≤|s| → α (θ,s)=β (θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1,
      (θ,(1-τ) • α (θ,s)+τ • bridge c α (θ,s))∈N ∧
      (θ,(1-τ) • bridge c α (θ,s)+τ • β (θ,s))∈N) :
    ArcLinked C (Icc (-S) S) N α β := by
  have k : 0<reach c := pos.trans_le (le_reach hc)
  have kc := le_reach hc
  have k1 := reach_le_one hc
  have plus : reach c∈Icc (-S) S := ⟨by linarith,by linarith⟩
  have minus : -reach c∈Icc (-S) S := ⟨by linarith,by linarith⟩
  have outer {θ : Λ} {s : ℝ} (far : 1 < |s|) : bridge c α (θ,s)=α (θ,s) := by
    rcases lt_abs.mp far with high|low
    · exact bridge_of_ge pos hc α θ high.le
    · exact bridge_of_le pos hc α θ (by linarith)
  have first : ArcLinked C (Icc (-S) S) N α (bridge c α) := by
    apply ArcLinked.of_common_direction sα (smooth_bridge c sα) compact hS _ _ openN
      fun τ hτ θ hθ s hs => (track τ hτ θ hθ s hs).1
    · intro θ hθ
      obtain ⟨l,hl⟩ := dirα θ hθ
      exact ⟨l,fun s hs => ⟨hl s hs,bridge_direction pos hc sα hS θ l (fun u hu _ => hl u hu)
        (lt_of_direction sα θ l hl minus plus (by linarith)) hs⟩⟩
    · intro θ _ s _ far
      exact (outer far).symm
  have second : ArcLinked C (Icc (-S) S) N (bridge c α) β := by
    apply ArcLinked.of_common_direction (smooth_bridge c sα) sβ compact hS _ _ openN
      fun τ hτ θ hθ s hs => (track τ hτ θ hθ s hs).2
    · intro θ hθ
      obtain ⟨l,hl⟩ := dirβ θ hθ
      have right (u : ℝ) (hu : u∈Icc c S) : α (θ,u)=β (θ,u) :=
        ends θ hθ u ⟨by linarith [hu.1],hu.2⟩ (by rw [abs_of_nonneg (pos.le.trans hu.1)]; exact hu.1)
      have left (u : ℝ) (hu : u∈Icc (-S) (-c)) : α (θ,u)=β (θ,u) :=
        ends θ hθ u ⟨hu.1,by linarith [hu.2]⟩ (by
          rw [abs_of_nonpos (by linarith [hu.2])]
          linarith [hu.2])
      have collar (u : ℝ) (hu : u∈Icc (-S) S) (far : c≤|u|) :
          0<l (fderiv ℝ α (θ,u) (0,1)) := by
        rcases le_abs.mp far with high|low
        · rw [fderiv_eq_of_eqOn sα sβ θ (by linarith) right ⟨high,hu.2⟩]
          exact hl u hu
        · rw [fderiv_eq_of_eqOn sα sβ θ (by linarith) left ⟨hu.1,by linarith⟩]
          exact hl u hu
      have chord : 0<l (α (θ,reach c)-α (θ,-reach c)) := by
        rw [right _ ⟨kc,plus.2⟩,left _ ⟨minus.1,by linarith⟩]
        exact lt_of_direction sβ θ l hl minus plus (by linarith)
      exact ⟨l,fun s hs => ⟨bridge_direction pos hc sα hS θ l collar chord hs,hl s hs⟩⟩
    · intro θ hθ s hs far
      rw [outer far]
      exact ends θ hθ s hs (by linarith)
  exact first.trans second

/-- Two arc families, each transverse to its own direction, with both end
collars fixed. In every plane each of the two arcs is transverse to the
level lines of some functional, which is not oriented and not related to
the functional of the other arc. -/
theorem ArcLinked.of_transverse {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α)
    (sβ : ContDiff ℝ ∞ β) {C : Set Λ} (compact : IsCompact C) {S : ℝ} (hS : 1≤S) {c : ℝ}
    (pos : 0<c) (hc : c<1)
    (transα : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, l (fderiv ℝ α (θ,s) (0,1))≠0)
    (transβ : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, l (fderiv ℝ β (θ,s) (0,1))≠0)
    (ends : ∀ θ∈C, ∀ s∈Icc (-S) S, c≤|s| → α (θ,s)=β (θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1,
      (θ,(1-τ) • α (θ,s)+τ • bridge c α (θ,s))∈N ∧
      (θ,(1-τ) • bridge c α (θ,s)+τ • β (θ,s))∈N) :
    ArcLinked C (Icc (-S) S) N α β :=
  ArcLinked.of_own_directions sα sβ compact hS pos hc
    (fun θ hθ => exists_direction_of_transverse sα θ (transα θ hθ))
    (fun θ hθ => exists_direction_of_transverse sβ θ (transβ θ hθ)) ends openN track

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
