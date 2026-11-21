import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.Jacobian

/-! Invariance of domain in a finite-dimensional real normed space, from
Brouwer's fixed-point theorem.

A continuous injective map `f` of the closed unit ball has `f 0` in the
interior of its image. The inverse of `f` on the image `K` is extended to a
continuous map `G` of the whole space. By the fixed-point theorem every
continuous `H` on `K` with `‖G-H‖ ≤ 1` has a zero in `K`. If `f 0` were not
interior, there would be a point `c` near `f 0` outside `K`. Push the part
of `K` near `c` radially from `c` onto a small sphere, approximate `G` by a
smooth map `P` and subtract a small vector outside the null image under `P`
of that sphere. The result is a zero-free `H` with `‖G-H‖ ≤ 1`.

Consequently a continuous injective map of an open set is open, and a
bijection between two subsets, continuous in both directions, maps the
interior of one onto the interior of the other. -/
noncomputable section
open Set Metric Topology MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The centre of the unit ball is mapped to an interior point of the image. -/
theorem mem_interior_image_closedBall {f : E → E} (cont : ContinuousOn f (closedBall 0 1))
    (inj : InjOn f (closedBall 0 1)) : f 0∈interior (f '' closedBall (0:E) 1) := by
  rcases subsingleton_or_nontrivial E with sub|non
  · have all : f '' closedBall (0:E) 1=univ :=
      eq_univ_of_forall fun y => ⟨0,mem_closedBall_self zero_le_one,Subsingleton.elim _ _⟩
    rw [all,interior_univ]
    trivial
  have zeroB : (0:E)∈closedBall (0:E) 1 := mem_closedBall_self zero_le_one
  haveI : CompactSpace ↥(closedBall (0:E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have cr : Continuous ((closedBall (0:E) 1).restrict f) :=
    continuousOn_iff_continuous_restrict.mp cont
  have ir : Function.Injective ((closedBall (0:E) 1).restrict f) := injOn_iff_injective.mp inj
  have emb := cr.isClosedEmbedding ir
  let e := emb.isEmbedding.toHomeomorph
  let G₀ : C(↥(range ((closedBall (0:E) 1).restrict f)),E) :=
    ⟨fun y => ((e.symm y : ↥(closedBall (0:E) 1)) : E),
      continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq emb.isClosed_range G₀
  have key : ∀ x (hx : x∈closedBall (0:E) 1), G (f x)=x := by
    intro x hx
    have mem : f x∈range ((closedBall (0:E) 1).restrict f) := ⟨⟨x,hx⟩,rfl⟩
    have h1 := congrArg
      (fun φ : C(↥(range ((closedBall (0:E) 1).restrict f)),E) => φ ⟨f x,mem⟩) hG
    have h2 : e.symm ⟨f x,mem⟩=⟨x,hx⟩ := e.symm_apply_eq.mpr (Subtype.ext rfl)
    change G (f x)=((e.symm ⟨f x,mem⟩ : ↥(closedBall (0:E) 1)) : E) at h1
    rw [h1,h2]
  obtain ⟨K,hK⟩ : ∃ K : Set E, K=f '' closedBall (0:E) 1 := ⟨_,rfl⟩
  rw [←hK]
  have compK : IsCompact K := hK ▸ (isCompact_closedBall 0 1).image_of_continuousOn cont
  have mapsK : MapsTo f (closedBall (0:E) 1) K := fun x hx => hK ▸ mem_image_of_mem f hx
  have memK {y : E} (hy : y∈K) : ∃ x∈closedBall (0:E) 1, f x=y := by
    rw [hK] at hy
    exact hy
  have stable : ∀ H : E → E, ContinuousOn H K → (∀ y∈K, ‖G y-H y‖ ≤ 1) → ∃ y∈K, H y=0 := by
    intro H cH close
    obtain ⟨x,hx,fix⟩ := ExtendibilityPaper.Geometry.MicroRecipe.brouwer_closedBall
      (f:=fun x => x-H (f x)) (continuousOn_id.sub (cH.comp cont mapsK)) (fun x hx => by
        rw [mem_closedBall_zero_iff]
        have := close (f x) (mapsK hx)
        rwa [key x hx] at this)
    exact ⟨f x,mapsK hx,sub_eq_self.mp fix⟩
  by_contra notInt
  have G0 : G (f 0)=0 := key 0 zeroB
  obtain ⟨ε,hε,small⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y (f 0) < 2*ε → ‖G y‖ < 1/10 := by
    obtain ⟨η,hη,h⟩ := Metric.continuousAt_iff.mp (G.continuous.continuousAt (x:=f 0)) (1/10)
      (by norm_num)
    refine ⟨η/2,by positivity,fun y hy => ?_⟩
    have := h (by linarith : dist y (f 0) < η)
    rwa [G0,dist_zero_right] at this
  obtain ⟨c,hc,cK⟩ : ∃ c, dist c (f 0) < ε ∧ c∉K := by
    by_contra none
    push Not at none
    exact notInt (mem_interior.mpr ⟨ball (f 0) ε,fun y hy => none y hy,isOpen_ball,
      mem_ball_self hε⟩)
  have near : ∀ y, ‖y-c‖ ≤ ε → ‖G y‖ < 1/10 := fun y hy => small y (by
    have := dist_triangle y c (f 0)
    rw [dist_eq_norm y c] at this
    linarith)
  obtain ⟨δ,hδ,low⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y∈K, ε ≤ ‖y-c‖ → δ ≤ ‖G y‖ := by
    have comp1 : IsCompact (K ∩ {y | ε ≤ ‖y-c‖}) :=
      compK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    rcases (K ∩ {y | ε ≤ ‖y-c‖}).eq_empty_or_nonempty with em|ne
    · exact ⟨1,one_pos,fun y hy far =>
        absurd (show y∈K ∩ {y | ε ≤ ‖y-c‖} from ⟨hy,far⟩) (by rw [em]; exact notMem_empty y)⟩
    obtain ⟨y₀,hy₀,min⟩ := comp1.exists_isMinOn ne G.continuous.norm.continuousOn
    refine ⟨‖G y₀‖,?_,fun y hy far => min ⟨hy,far⟩⟩
    rw [norm_pos_iff]
    intro zero
    obtain ⟨x,hx,rfl⟩ := memK hy₀.1
    have x0 : x=0 := by rw [←key x hx,zero]
    have far : ε ≤ ‖f x-c‖ := hy₀.2
    rw [x0,←dist_eq_norm,dist_comm] at far
    linarith
  obtain ⟨δ',hδ',δδ,δten⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ 1/10 :=
    ⟨min δ (1/10),lt_min hδ (by norm_num),min_le_left _ _,min_le_right _ _⟩
  have compC : IsCompact (K ∪ closedBall c ε) := compK.union (isCompact_closedBall c ε)
  obtain ⟨P,smooth,approx⟩ : ∃ P : E → E, ContDiff ℝ ∞ P ∧
      ∀ a∈K ∪ closedBall c ε, ‖P a-G a‖ ≤ δ'/4 := by
    have uc := (compC.cthickening (r:=1)).uniformContinuousOn_of_continuous
      G.continuous.continuousOn
    obtain ⟨η,hη,hunif⟩ := Metric.uniformContinuousOn_iff.mp uc (δ'/4) (by positivity)
    obtain ⟨P,smooth,hP⟩ := G.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
      (lt_min hη one_pos)
    refine ⟨P,smooth,fun a ha => ?_⟩
    rw [←dist_eq_norm]
    apply hP a (δ'/4)
    intro x hx
    have xa : dist x a < min η 1 := hx
    have aC : a∈cthickening 1 (K ∪ closedBall c ε) := self_subset_cthickening _ ha
    have xC : x∈cthickening 1 (K ∪ closedBall c ε) :=
      mem_cthickening_of_dist_le x a 1 _ ha (by linarith [min_le_right η 1])
    exact (hunif x xC a aC (xa.trans_le (min_le_left _ _))).le
  borelize E
  have null : (Measure.addHaar : Measure E) (P '' sphere c ε)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar
      (smooth.differentiable (by simp)).differentiableOn (Measure.addHaar_sphere _ c ε)
  obtain ⟨v,hv,vout⟩ : ∃ v : E, ‖v‖ < δ'/4 ∧ v∉P '' sphere c ε := by
    by_contra none
    push Not at none
    have sub : ball (0:E) (δ'/4) ⊆ P '' sphere c ε := fun v hv => none v (mem_ball_zero_iff.mp hv)
    have pos : 0 < (Measure.addHaar : Measure E) (ball (0:E) (δ'/4)) :=
      Metric.measure_ball_pos _ 0 (by positivity)
    exact pos.ne' (measure_mono_null sub null)
  have cne : ∀ y∈K, y-c ≠ 0 := fun y hy eq => cK (by rw [←sub_eq_zero.mp eq]; exact hy)
  let Φ : E → E := fun y => c+max (ε/‖y-c‖) 1 • (y-c)
  have cΦ : ContinuousOn Φ K := by
    apply continuousOn_const.add
    have cdiv : ContinuousOn (fun y : E => ε/‖y-c‖) K :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const).norm
        (fun y hy => norm_ne_zero_iff.mpr (cne y hy))
    have cmax : ContinuousOn (fun y : E => max (ε/‖y-c‖) 1) K :=
      continuous_max.comp_continuousOn (cdiv.prodMk continuousOn_const)
    exact cmax.smul (continuousOn_id.sub continuousOn_const)
  have Φfar : ∀ y, ε ≤ ‖y-c‖ → Φ y=y := by
    intro y far
    have one : max (ε/‖y-c‖) 1=1 := max_eq_right ((div_le_one (hε.trans_le far)).mpr far)
    simp only [Φ]
    rw [one,one_smul]
    abel
  have Φnear : ∀ y∈K, ‖y-c‖ < ε → ‖Φ y-c‖=ε := by
    intro y hy lt
    have pos : 0 < ‖y-c‖ := norm_pos_iff.mpr (cne y hy)
    have big : max (ε/‖y-c‖) 1=ε/‖y-c‖ := max_eq_left ((one_le_div pos).mpr lt.le)
    simp only [Φ]
    rw [big,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ pos.ne']
  have cH : ContinuousOn (fun y => P (Φ y)-v) K :=
    (smooth.continuous.comp_continuousOn cΦ).sub continuousOn_const
  obtain ⟨y,hy,zero⟩ := stable (fun y => P (Φ y)-v) cH (by
    intro y hy
    by_cases far : ε ≤ ‖y-c‖
    · rw [Φfar y far]
      have a := approx y (Or.inl hy)
      have e1 : G y-(P y-v)=-(P y-G y)+v := by abel
      have t := norm_add_le (-(P y-G y)) v
      rw [norm_neg] at t
      rw [e1]
      linarith
    · rw [not_le] at far
      have onS := Φnear y hy far
      have a := approx (Φ y) (Or.inr (by rw [mem_closedBall,dist_eq_norm]; exact onS.le))
      have g1 := near y far.le
      have g2 := near (Φ y) onS.le
      have e1 : G y-(P (Φ y)-v)=G y-G (Φ y)-(P (Φ y)-G (Φ y))+v := by abel
      have t1 := norm_add_le (G y-G (Φ y)-(P (Φ y)-G (Φ y))) v
      have t2 := norm_sub_le (G y-G (Φ y)) (P (Φ y)-G (Φ y))
      have t3 := norm_sub_le (G y) (G (Φ y))
      rw [e1]
      linarith)
  by_cases far : ε ≤ ‖y-c‖
  · rw [Φfar y far] at zero
    have a := approx y (Or.inl hy)
    have l := low y hy far
    have Pv : P y=v := sub_eq_zero.mp zero
    have t := norm_sub_le (P y) (P y-G y)
    rw [sub_sub_cancel] at t
    have nv : ‖P y‖=‖v‖ := by rw [Pv]
    linarith
  · rw [not_le] at far
    exact vout ⟨Φ y,by rw [mem_sphere,dist_eq_norm]; exact Φnear y hy far,sub_eq_zero.mp zero⟩

/-- **Invariance of domain.** -/
theorem isOpen_image_of_injOn {U : Set E} (hU : IsOpen U) {f : E → E} (cont : ContinuousOn f U)
    (inj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hU x hx
  have inside : ∀ v∈closedBall (0:E) 1, x+(r/2) • v∈U := by
    intro v hv
    apply sub
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
    have := mem_closedBall_zero_iff.mp hv
    nlinarith
  have core := mem_interior_image_closedBall (f:=fun v => f (x+(r/2) • v))
    (cont.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) inside)
    (fun v hv w hw eq => by
      have := inj (inside v hv) (inside w hw) eq
      have h2 : (r/2) • v=(r/2) • w := add_left_cancel this
      exact smul_right_injective E (by positivity : r/2 ≠ 0) h2)
  simp only [smul_zero,add_zero] at core
  apply mem_interior_iff_mem_nhds.mp
  refine interior_mono ?_ core
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,inside v hv,rfl⟩

/-- A bijection between two sets, continuous in both directions, maps the
interior of one onto the interior of the other. -/
theorem image_interior_eq_interior {A B : Set E} {f g : E → E} (cf : ContinuousOn f A)
    (cg : ContinuousOn g B) (fA : MapsTo f A B) (gB : MapsTo g B A)
    (left : ∀ x∈A, g (f x)=x) (right : ∀ y∈B, f (g y)=y) :
    f '' interior A=interior B := by
  have open1 : IsOpen (f '' interior A) := isOpen_image_of_injOn isOpen_interior
    (cf.mono interior_subset) (fun x hx y hy eq => by
      rw [←left x (interior_subset hx),←left y (interior_subset hy),eq])
  have open2 : IsOpen (g '' interior B) := isOpen_image_of_injOn isOpen_interior
    (cg.mono interior_subset) (fun x hx y hy eq => by
      rw [←right x (interior_subset hx),←right y (interior_subset hy),eq])
  apply Subset.antisymm
  · exact interior_maximal (image_subset_iff.mpr fun x hx => fA (interior_subset hx)) open1
  · intro y hy
    have back : g y∈interior A :=
      interior_maximal (image_subset_iff.mpr fun x hx => gB (interior_subset hx)) open2 ⟨y,hy,rfl⟩
    exact ⟨g y,back,right y (interior_subset hy)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.isOpen_image_of_injOn
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.image_interior_eq_interior
