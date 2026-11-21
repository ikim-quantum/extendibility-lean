import ExtendibilityPaper.SectionNine.BridgeCapRimArcPlane
import ExtendibilityPaper.SectionNine.BridgeCapRimArcBody
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Every regular embedded arc in the plane encloses nothing.

Let `c` be a smooth curve in the plane which is injective with nonvanishing
derivative on a compact interval. Then every point off the arc lies in an
unbounded preconnected set missing the arc. This is the escape hypothesis
of `body_matching`, `arc_rounding_correction` and `disk_of_arc_isotopy`,
with no restriction on the arc.

The endpoints of the arc need not be kept, so the arc is shortened inside
itself. The curves `s ↦ c (m+(1-τ*(1-η))*(s-m))` for `τ` in the unit
interval, with `m` the midpoint and `0<η≤1`, are regular embedded arcs,
all contained in the first one, the last one being the part of the arc with
parameter within `η*(b-a)/2` of the midpoint. No division by the scale and
no limit of the scale to zero is used. `sheet_isotopy_extension`, applied
with the moving part equal to the whole interval, so that there is no
condition at the ends, and with the quarter turn of the derivative as the
transversal field, gives a diffeomorphism of the plane which is the
identity off a compact set and carries the arc onto the short part.

The functional `x ↦ ⟪c' m,x⟫` has positive derivative along the curve near
the midpoint, so for small `η` it is injective on the short part. A curve
on which a linear functional is injective misses one of the two rays from
any point off it in a direction of the kernel of the functional. The
preimage of that ray under the diffeomorphism is preconnected, misses the
arc, and is unbounded because the diffeomorphism is the identity off a
compact set.

No Jordan curve theorem, no Schoenflies theorem and no statement about the
space of arcs is used. For a family of arcs the conclusion is taken arc by
arc, so nothing has to depend continuously on the parameters. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc

/-- Every point off the curve lies in an unbounded preconnected set missing
the curve. -/
def Escapes {Q : Type*} [TopologicalSpace Q] [Bornology Q] (Γ : Set Q) : Prop :=
  ∀ q, q∉Γ → ∃ R : Set Q, IsPreconnected R ∧ q∈R ∧ Disjoint R Γ ∧ ¬ Bornology.IsBounded R

/-- The escape property passes back along a homeomorphism which is the
identity off a compact set. -/
theorem Escapes.of_image {Q : Type*} [MetricSpace Q] (D : Q ≃ₜ Q) {K Γ : Set Q}
    (compact : IsCompact K) (off : ∀ x, x∉K → D x=x) (escape : Escapes (D '' Γ)) : Escapes Γ := by
  intro q hq
  have symmOff (x : Q) (hx : x∉K) : D.symm x=x := by
    have h := D.symm_apply_apply x
    rwa [off x hx] at h
  have out : D q∉D '' Γ := by
    rintro ⟨y,hy,eq⟩
    exact hq (D.injective eq ▸ hy)
  obtain ⟨R,pre,mem,disjoint,unbounded⟩ := escape (D q) out
  refine ⟨D.symm '' R,pre.image _ D.symm.continuous.continuousOn,
    ⟨D q,mem,D.symm_apply_apply q⟩,?_,fun bounded => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ inΓ
    exact disjoint_left.mp disjoint hy ⟨_,inΓ,D.apply_symm_apply y⟩
  · apply unbounded
    exact (bounded.union compact.isBounded).subset fun y hy => by
      by_cases h : y∈K
      · exact Or.inr h
      · exact Or.inl ⟨y,hy,symmOff y h⟩

/-- A ray in a nonzero direction of a normed space is unbounded. -/
theorem unbounded_ray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (q : X) {w : X}
    (hw : w≠0) {I : Set ℝ} (far : ∀ c : ℝ, ∃ r∈I, c≤|r|) :
    ¬ Bornology.IsBounded ((fun r : ℝ => q+r • w) '' I) := by
  intro bounded
  obtain ⟨c,hc⟩ := isBounded_iff_forall_norm_le.mp bounded
  have pos : 0<‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨r,hr,large⟩ := far ((c+‖q‖+1)/‖w‖)
  have h := hc (q+r • w) ⟨r,hr,rfl⟩
  have size : ‖r • w‖=|r| * ‖w‖ := by rw [norm_smul,Real.norm_eq_abs]
  have tri : ‖r • w‖≤‖q+r • w‖+‖q‖ := by
    have step := norm_sub_le (q+r • w) q
    rwa [add_sub_cancel_left] at step
  have big : c+‖q‖+1≤|r| * ‖w‖ := (div_le_iff₀ pos).mp large
  linarith

/-- A curve in the plane on which a linear functional is injective
encloses nothing. Every point off the curve lies on a ray missing it, in a
direction of the kernel of the functional. -/
theorem escapes_of_injOn_functional {Γ : Set (ℝ × ℝ)} (l : ℝ × ℝ →L[ℝ] ℝ) {w : ℝ × ℝ}
    (hw : w≠0) (kernel : l w=0) (inj : InjOn l Γ) : Escapes Γ := by
  intro q hq
  have line : Continuous (fun r : ℝ => q+r • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have level (r : ℝ) : l (q+r • w)=l q := by
    rw [map_add,map_smul,kernel,smul_zero,add_zero]
  have upper : ¬ Bornology.IsBounded ((fun r : ℝ => q+r • w) '' Ici 0) :=
    unbounded_ray q hw fun c => ⟨max 0 c,le_max_left 0 c,(le_max_right 0 c).trans (le_abs_self _)⟩
  have lower : ¬ Bornology.IsBounded ((fun r : ℝ => q+r • w) '' Iic 0) :=
    unbounded_ray q hw fun c => ⟨min 0 (-c),min_le_left 0 (-c),by
      have h : min 0 (-c)≤-c := min_le_right 0 (-c)
      linarith [neg_le_abs (min 0 (-c))]⟩
  have start : q∈(fun r : ℝ => q+r • w) '' Ici 0 := ⟨0,(le_refl (0:ℝ) : (0:ℝ)∈Ici (0:ℝ)),by simp⟩
  have start' : q∈(fun r : ℝ => q+r • w) '' Iic 0 := ⟨0,(le_refl (0:ℝ) : (0:ℝ)∈Iic (0:ℝ)),by simp⟩
  by_cases meets : ∃ r₀ : ℝ, q+r₀ • w∈Γ
  · obtain ⟨r₀,h₀⟩ := meets
    have only (r : ℝ) (hr : q+r • w∈Γ) : r=r₀ := by
      have same : q+r • w=q+r₀ • w := inj hr h₀ ((level r).trans (level r₀).symm)
      have diff : (r-r₀) • w=0 := by
        rw [sub_smul,sub_eq_zero]
        exact add_left_cancel same
      exact sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right hw)
    have ne : r₀≠0 := by
      rintro rfl
      apply hq
      simpa using h₀
    rcases lt_or_gt_of_ne ne with below|above
    · refine ⟨_,isPreconnected_Ici.image _ line.continuousOn,start,?_,upper⟩
      rw [disjoint_left]
      rintro _ ⟨r,hr,rfl⟩ mem
      have h : (0:ℝ)≤r := hr
      linarith [only r mem]
    · refine ⟨_,isPreconnected_Iic.image _ line.continuousOn,start',?_,lower⟩
      rw [disjoint_left]
      rintro _ ⟨r,hr,rfl⟩ mem
      have h : r≤0 := hr
      linarith [only r mem]
  · refine ⟨_,isPreconnected_Ici.image _ line.continuousOn,start,?_,upper⟩
    rw [disjoint_left]
    rintro _ ⟨r,hr,rfl⟩ mem
    exact meets ⟨r,mem⟩

/-- The pairing with a vector of the plane, as a linear functional. -/
def pairing (v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem pairing_apply (v x : ℝ × ℝ) : pairing v x=v.1*x.1+v.2*x.2 := rfl

theorem pairing_self_pos {v : ℝ × ℝ} (hv : v≠0) : 0<pairing v v := by
  rw [pairing_apply]
  by_contra neg
  have hx : v.1=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have hy : v.2=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  exact hv (Prod.ext hx hy)

theorem pairing_quarterTurn (v : ℝ × ℝ) : pairing v (quarterTurn v)=0 := by
  rw [pairing_apply]
  change v.1*(-v.2)+v.2*v.1=0
  ring

theorem quarterTurn_ne {v : ℝ × ℝ} (hv : v≠0) : quarterTurn v≠0 := by
  intro zero
  have h₁ : -v.2=0 := congrArg Prod.fst zero
  have h₂ : v.1=0 := congrArg Prod.snd zero
  exact hv (Prod.ext h₂ (neg_eq_zero.mp h₁))

/-- A smooth curve is strictly increasing along the pairing with its
derivative at a regular point, on a neighborhood of that point. -/
theorem exists_strictMonoOn_pairing {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) {m : ℝ}
    (regular : deriv c m≠0) :
    ∃ ε : ℝ, 0<ε ∧ StrictMonoOn (fun s => pairing (deriv c m) (c s)) (ball m ε) := by
  let l := pairing (deriv c m)
  have sd : Continuous (deriv c) := smooth.continuous_deriv (by simp)
  have speed : Continuous fun s => l (deriv c s) := l.continuous.comp sd
  have openPos : IsOpen {s | 0<l (deriv c s)} := isOpen_lt continuous_const speed
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp openPos m (pairing_self_pos regular)
  refine ⟨ε,hε,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_ball m ε)
  · exact (l.continuous.comp smooth.continuous).continuousOn
  · intro s hs
    have d : HasDerivAt (fun s => l (c s)) (l (deriv c s)) s :=
      l.hasFDerivAt.comp_hasDerivAt s (smooth.differentiable (by simp) s).hasDerivAt
    rw [d.deriv]
    exact sub (interior_subset hs)

/-- The arc shortened inside itself about the point `m`. At time `τ` the
parameter is scaled about `m` by the factor `1-τ*(1-η)`. -/
def shorten (c : ℝ → ℝ × ℝ) (m η : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := c (m+(1-q.1*(1-η))*(q.2-m))

theorem smooth_shorten {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) (m η : ℝ) :
    ContDiff ℝ ∞ (shorten c m η) :=
  smooth.comp (contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul
    (contDiff_snd.sub contDiff_const)))

/-- The quarter turn of the derivative along the shortened arc. -/
def shortenNormal (c : ℝ → ℝ × ℝ) (m η : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  quarterTurn (deriv c (m+(1-q.1*(1-η))*(q.2-m)))

theorem smooth_shortenNormal {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) (m η : ℝ) :
    ContDiff ℝ ∞ (shortenNormal c m η) :=
  smooth_quarterTurn.comp ((contDiff_infty_iff_deriv.mp smooth).2.comp
    (contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul
      (contDiff_snd.sub contDiff_const))))

theorem hasDerivAt_shorten {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) (m η τ s : ℝ) :
    HasDerivAt (fun s => shorten c m η (τ,s))
      ((1-τ*(1-η)) • deriv c (m+(1-τ*(1-η))*(s-m))) s := by
  have inner : HasDerivAt (fun s : ℝ => m+(1-τ*(1-η))*(s-m)) (1-τ*(1-η)) s := by
    have h := (((hasDerivAt_id s).sub_const m).const_mul (1-τ*(1-η))).const_add m
    simpa using h
  exact (smooth.differentiable (by simp) _).hasDerivAt.scomp s inner

/-- A point between the midpoint and a point of the interval is in the
interval. -/
theorem scaled_mem {a b : ℝ} {s : ℝ} (hs : s∈Icc a b) {k : ℝ} (h₀ : 0≤k) (h₁ : k≤1) :
    (a+b)/2+k*(s-(a+b)/2)∈Icc a b := by
  obtain ⟨sa,sb⟩ := hs
  constructor
  · nlinarith
  · nlinarith

/-- A regular embedded arc is carried onto any part of itself about its
midpoint by a diffeomorphism of the plane which is the identity off a
compact set. The part with parameters `m+η*(s-m)` has no common endpoint
with the arc. -/
theorem exists_shortening {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) {a b : ℝ}
    (embedded : InjOn c (Icc a b)) (regular : ∀ s∈Icc a b, deriv c s≠0) {η : ℝ} (hη : 0<η)
    (hη' : η≤1) :
    ∃ (D : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (K : Set (ℝ × ℝ)), IsCompact K ∧ (∀ x, x∉K → D x=x) ∧
      ∀ s∈Icc a b, D (c s)=c ((a+b)/2+η*(s-(a+b)/2)) := by
  let m : ℝ := (a+b)/2
  have scale {τ : ℝ} (hτ : τ∈Icc (0:ℝ) 1) : 0<1-τ*(1-η) ∧ 1-τ*(1-η)≤1 := by
    obtain ⟨h₀,h₁⟩ := hτ
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨D,K,compactK,-,off,-,carry⟩ := sheet_isotopy_extension (Y:=ℝ) (X:=ℝ × ℝ) (Λ:=ℝ) rfl
    (smooth_shorten smooth m η) (smooth_shortenNormal smooth m η) (B₀:=Icc a b) (B:=Icc a b)
    isCompact_Icc isCompact_Icc subset_rfl
    (by
      intro τ hτ s hs s' hs' eq
      obtain ⟨pos,le⟩ := scale hτ
      have same : m+(1-τ*(1-η))*(s-m)=m+(1-τ*(1-η))*(s'-m) :=
        embedded (scaled_mem hs pos.le le) (scaled_mem hs' pos.le le) eq
      have h := mul_left_cancel₀ pos.ne' (add_left_cancel same)
      linarith)
    (by
      intro τ hτ s hs u r zero
      obtain ⟨pos,le⟩ := scale hτ
      have d := hasDerivAt_shorten smooth m η τ s
      have value : fderiv ℝ (fun y => shorten c m η (τ,y)) s u=
          u • ((1-τ*(1-η)) • deriv c (m+(1-τ*(1-η))*(s-m))) := by
        rw [d.hasFDerivAt.fderiv]
        simp
      rw [value,smul_smul] at zero
      obtain ⟨first,second⟩ :=
        quarter_independent (regular _ (scaled_mem hs pos.le le)) zero
      exact ⟨(mul_eq_zero.mp first).resolve_right pos.ne',second⟩)
    (fun τ _ s hs out => (out hs).elim) isOpen_univ (fun _ _ _ _ => mem_univ _)
    (0 : ℝ × ℝ →L[ℝ] ℝ) (fun _ _ => rfl)
  refine ⟨D,K,compactK,off,fun s hs => ?_⟩
  have h := carry s hs
  have zero : shorten c m η (0,s)=c s := by
    change c (m+(1-0*(1-η))*(s-m))=c s
    congr 1
    ring
  have one : shorten c m η (1,s)=c (m+η*(s-m)) := by
    change c (m+(1-1*(1-η))*(s-m))=c (m+η*(s-m))
    congr 2
    ring
  rwa [zero,one] at h

/-- Every regular embedded arc in the plane encloses nothing. The curve is
smooth, and on the compact interval it is injective with nonvanishing
derivative. No other condition is imposed. -/
theorem escapes_of_regular_arc {c : ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ c) {a b : ℝ}
    (embedded : InjOn c (Icc a b)) (regular : ∀ s∈Icc a b, deriv c s≠0) :
    Escapes (c '' Icc a b) := by
  rcases lt_or_ge b a with empty|order
  · rw [Icc_eq_empty (not_le.mpr empty),image_empty]
    exact fun q hq => escape_of_injOn_fst (injOn_empty _) q hq
  let m : ℝ := (a+b)/2
  have hm : m∈Icc a b := ⟨by change a≤(a+b)/2; linarith,by change (a+b)/2≤b; linarith⟩
  have nonzero := regular m hm
  obtain ⟨ε,hε,mono⟩ := exists_strictMonoOn_pairing smooth nonzero
  have width : 0<b-a+1 := by linarith
  let η : ℝ := min 1 (ε/(b-a+1))
  have hη : 0<η := lt_min one_pos (div_pos hε width)
  have hη' : η≤1 := min_le_left _ _
  have short (s : ℝ) (hs : s∈Icc a b) : m+η*(s-m)∈ball m ε := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hη]
    have near : |s-m|≤b-a := by
      obtain ⟨sa,sb⟩ := hs
      rw [abs_le]
      constructor
      · change -(b-a)≤s-(a+b)/2
        linarith
      · change s-(a+b)/2≤b-a
        linarith
    have bound : η*(b-a+1)≤ε := by
      have h : η≤ε/(b-a+1) := min_le_right _ _
      exact (le_div_iff₀ width).mp h
    nlinarith [abs_nonneg (s-m)]
  obtain ⟨D,K,compactK,off,carry⟩ := exists_shortening smooth embedded regular hη hη'
  apply Escapes.of_image D.toHomeomorph compactK off
  apply escapes_of_injOn_functional (pairing (deriv c m)) (quarterTurn_ne nonzero)
    (pairing_quarterTurn _)
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ _ ⟨_,⟨s',hs',rfl⟩,rfl⟩ eq
  change pairing (deriv c m) (D (c s))=pairing (deriv c m) (D (c s')) at eq
  change D (c s)=D (c s')
  rw [carry s hs,carry s' hs'] at eq ⊢
  rw [mono.injOn (short s hs) (short s' hs') eq]

/-- Every arc of a smooth family of plane curves which is injective with
nonvanishing velocity on the compact interval encloses nothing. The arc is
taken at one time and one parameter, and nothing is assumed about the other
arcs of the family. -/
theorem escapes_of_regular_family {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) (τ : ℝ) (θ : Λ) {a b : ℝ}
    (embedded : InjOn (fun s => γ (τ,θ,s)) (Icc a b))
    (regular : ∀ s∈Icc a b, velocity γ (τ,θ,s)≠0) :
    Escapes ((fun s => γ (τ,θ,s)) '' Icc a b) := by
  have curve : ContDiff ℝ ∞ (fun s => γ (τ,θ,s)) :=
    smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  apply escapes_of_regular_arc curve embedded
  intro s hs
  rw [(hasDerivAt_arc smooth τ θ s).deriv]
  exact regular s hs

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
