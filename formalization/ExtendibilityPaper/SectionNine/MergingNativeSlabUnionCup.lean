import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionProfile

/-!
# The collar chart of the top face of the lower set

Let `D₁`, `D₂` be in slab position with a profile (`SlabPosition`,
`SlabProfile`). In the box the lower set `D₁` is the nonpositive set of
`q (v,t) = smoothMax ε (σ₁ t) (W v)`. `exists_cup_collar` produces a collar
chart `c` of its top face: the source of `c` contains a box
`[-T,T] × closedBall 0 (1+μ)` on which `D₁` is the side `0 ≤ t`, the points
of that side are in `D₂`, and every point of `D₁` which is a limit of points
of `D₂ \ D₁` is in the chart image of `(-T₀,T₀) × ball 0 1`. These are the
hypotheses of `disk_union_of_plate` on the chart.

The chart is the graph chart of `exists_graph_collar` for `q` in the flared
coordinates `(x,t) ↦ (λ (1 + s t) x, t)`. In these coordinates the height
derivative of `q` is
`ω σ₁' + (1 - ω) (s / (1 + s t)) (fderiv W v v)`, which is positive near the
zero level by `WallBounds.derivative_pos` for small `s`; at the level `0` of
the slab the flared disc of radius `1+μ` is strictly inside the cylinder,
and the top face is inside the flared disc of radius `1`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {m : ℕ}
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

theorem finrank_slab_eq : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V := by
  rw [Module.finrank_prod]
  simp [Ambient]

/-- **The collar chart of the top face of the lower set.** -/
theorem exists_cup_collar {D₁ D₂ : Set V} {Φ : E × ℝ → V} {R r h h₀ ε η : ℝ} {σ₁ σ₂ : ℝ → ℝ}
    {W : E → ℝ} (S : SlabPosition D₁ D₂ Φ R r h h₀)
    (Pf : SlabProfile D₁ D₂ Φ R r h ε η σ₁ σ₂ W) (closed₂ : IsClosed D₂) :
    ∃ (c : OpenPartialHomeomorph (ℝ × E) V) (T₀ T μ : ℝ), 0 < T₀ ∧ T₀ < T ∧ 0 < μ ∧
      Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source ∧ ContDiffOn ℝ ∞ c c.source ∧
      ContDiffOn ℝ ∞ c.symm c.target ∧
      (∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ D₁ ↔ 0 ≤ p.1)) ∧
      (∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), 0 ≤ p.1 → c p ∈ D₂) ∧
      D₁ ∩ closure (D₂ \ D₁) ⊆ c '' (Ioo (-T₀) T₀ ×ˢ ball (0 : E) 1) := by
  obtain ⟨Ω,openΩ,subΩ,smoothW⟩ := Pf.smoothW
  have hR := S.hR
  have hr := S.hr
  have hh₀ := S.hh₀
  have hh := S.hh
  have hε := Pf.hε
  have hη : 0 < η := by linarith [Pf.hη]
  have hh' : 0 < h := by linarith
  have contW := Pf.continuousW
  obtain ⟨r₂,δ,M,r₂r,B⟩ :=
    exists_wallBounds hR hr hη contW Pf.wall openΩ subΩ smoothW Pf.regularW
  obtain ⟨m₀,hm₀,slope⟩ := exists_pos_lower_bound (isCompact_Icc (a := -h) (b := h))
    (f := deriv σ₁) (Pf.smooth₁.continuous_deriv (by simp)).continuousOn Pf.increasing
  have mono₁ : StrictMonoOn σ₁ (Icc (-h) h) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Pf.smooth₁.continuous.continuousOn
      (fun x hx => Pf.increasing x (interior_subset hx))
  have hω₀ : 0 < min 1 (δ/(4*ε)) := lt_min one_pos (div_pos B.hδ (by positivity))
  -- the profile
  let q : E × ℝ → ℝ := fun p => smoothMax ε (σ₁ p.2) (W p.1)
  have contq : Continuous q := (contDiff_smoothMax ε).continuous.comp
    ((Pf.smooth₁.continuous.comp continuous_snd).prodMk (contW.comp continuous_fst))
  have qD₁ : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h → (Φ (v,t) ∈ D₁ ↔ q (v,t) ≤ 0) := Pf.lower
  -- constants
  obtain ⟨T',hT',T'δ,T'ε⟩ : ∃ T', 0 < T' ∧ T' ≤ δ/2 ∧ T' ≤ ε/2 :=
    ⟨min (δ/2) (ε/2),lt_min (by linarith [B.hδ]) (by linarith),min_le_left _ _,min_le_right _ _⟩
  obtain ⟨s,hs,sh,sR,sM⟩ : ∃ s, 0 < s ∧ s*h ≤ 1/2 ∧ s*(R*h) ≤ r₂ ∧
      2*s*M < min 1 (δ/(4*ε)) * m₀ := by
    have p1 : 0 < 1/(2*h) := by positivity
    have p2 : 0 < r₂/(R*h) := div_pos B.hr₂ (mul_pos hR hh')
    have p3 : 0 < min 1 (δ/(4*ε)) * m₀/(2*M+2) :=
      div_pos (mul_pos hω₀ hm₀) (by linarith [B.hM])
    refine ⟨min (1/(2*h)) (min (r₂/(R*h)) (min 1 (δ/(4*ε)) * m₀/(2*M+2))),
      lt_min p1 (lt_min p2 p3),?_,?_,?_⟩
    · have := mul_le_mul_of_nonneg_right (min_le_left (1/(2*h))
        (min (r₂/(R*h)) (min 1 (δ/(4*ε)) * m₀/(2*M+2)))) hh'.le
      have e : 1/(2*h)*h = 1/2 := by field_simp
      linarith
    · have := mul_le_mul_of_nonneg_right ((min_le_right (1/(2*h))
        (min (r₂/(R*h)) (min 1 (δ/(4*ε)) * m₀/(2*M+2)))).trans (min_le_left _ _))
        (mul_pos hR hh').le
      rwa [div_mul_cancel₀ _ (mul_pos hR hh').ne'] at this
    · have le3 := (min_le_right (1/(2*h))
        (min (r₂/(R*h)) (min 1 (δ/(4*ε)) * m₀/(2*M+2)))).trans (min_le_right _ _)
      have pos := lt_min p1 (lt_min p2 p3)
      have := mul_le_mul_of_nonneg_right le3 (by linarith [B.hM] : (0:ℝ) ≤ 2*M+2)
      rw [div_mul_cancel₀ _ (by linarith [B.hM] : (2*M+2 : ℝ) ≠ 0)] at this
      nlinarith
  have den : 0 < 1 + s*h₀/2 := by positivity
  obtain ⟨lam,hlam,lamR⟩ : ∃ lam : ℝ, 0 < lam ∧ lam*(1 + s*h₀/2) = R :=
    ⟨R/(1 + s*h₀/2),div_pos hR den,div_mul_cancel₀ _ den.ne'⟩
  have hμ : 0 < s*h₀/4 := by positivity
  have scale : ∀ t, -h ≤ t → 1/2 ≤ 1 + s*t := by
    intro t ht
    have := mul_le_mul_of_nonneg_left ht hs.le
    linarith
  have scalePos : ∀ t, -h ≤ t → 0 < lam*(1 + s*t) := fun t ht =>
    mul_pos hlam (by linarith [scale t ht])
  -- the flared coordinates
  let Γ : E × ℝ → E × ℝ := fun p => ((lam*(1 + s*p.2)) • p.1,p.2)
  have smoothΓ : ContDiff ℝ ∞ Γ :=
    ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_snd))).smul
      contDiff_fst).prodMk contDiff_snd
  have normΓ : ∀ (x : E) t, -h ≤ t → ‖(lam*(1 + s*t)) • x‖ = lam*(1 + s*t)*‖x‖ := by
    intro x t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scalePos t ht)]
  have cylBound : ∀ (x : E) t, ‖x‖ < 1 + s*h₀/2 → -h ≤ t → t ≤ h →
      ‖(lam*(1 + s*t)) • x‖ < R + r₂ := by
    intro x t hx ht ht'
    rw [normΓ x t ht]
    have h1 : lam*(1 + s*t)*‖x‖ < lam*(1 + s*t)*(1 + s*h₀/2) :=
      mul_lt_mul_of_pos_left hx (scalePos t ht)
    have h2 : lam*(1 + s*t)*(1 + s*h₀/2) = R*(1 + s*t) := by
      rw [← lamR]
      ring
    have h3 : s*t ≤ s*h := mul_le_mul_of_nonneg_left ht' hs.le
    nlinarith
  let SΨ : Set (E × ℝ) := {p | p.2 ∈ Ioo (-h) h ∧ ‖(Γ p).1‖ < R + r}
  have openSΨ : IsOpen SΨ := (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp smoothΓ.continuous)) continuous_const)
  have boxΓ : ∀ p ∈ SΨ, Γ p ∈ closedBall (0 : E) (R+r) ×ˢ Icc (-h) h := fun p hp =>
    ⟨mem_closedBall_zero_iff.mpr hp.2.le,⟨hp.1.1.le,hp.1.2.le⟩⟩
  have injΨ : InjOn (fun p => Φ (Γ p)) SΨ := by
    rintro ⟨x,t⟩ hp ⟨x',t'⟩ hp' eq
    have key : Γ (x,t) = Γ (x',t') := S.inj (boxΓ _ hp) (boxΓ _ hp') eq
    have ht : t = t' := congrArg Prod.snd key
    subst ht
    have hx : (lam*(1 + s*t)) • x = (lam*(1 + s*t)) • x' := congrArg Prod.fst key
    rw [smul_right_injective E (scalePos t hp.1.1.le).ne' hx]
  have regΨ : ∀ p ∈ SΨ, Injective (fderiv ℝ (fun p => Φ (Γ p)) p) := by
    intro p hp
    have dΓ : DifferentiableAt ℝ Γ p := (smoothΓ.differentiable (by simp)).differentiableAt
    have dΦ : DifferentiableAt ℝ Φ (Γ p) := (S.smooth.differentiable (by simp)).differentiableAt
    have chain : fderiv ℝ (fun p => Φ (Γ p)) p = (fderiv ℝ Φ (Γ p)).comp (fderiv ℝ Γ p) :=
      fderiv_comp p dΦ dΓ
    rw [chain]
    refine (S.regular (Γ p) (boxΓ p hp)).comp ?_
    let G : E × ℝ → E × ℝ := fun z => ((lam*(1 + s*z.2))⁻¹ • z.1,z.2)
    have ne : lam*(1 + s*(Γ p).2) ≠ 0 := (scalePos p.2 hp.1.1.le).ne'
    have dscal : DifferentiableAt ℝ (fun z : E × ℝ => lam*(1 + s*z.2)) (Γ p) :=
      (differentiableAt_const _).mul ((differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_snd))
    have dG : DifferentiableAt ℝ G (Γ p) :=
      ((dscal.inv ne).smul differentiableAt_fst).prodMk differentiableAt_snd
    refine injective_fderiv_of_leftInverse dΓ dG ?_
    have open' : IsOpen {z : E × ℝ | -h < z.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [open'.mem_nhds (show p ∈ {z : E × ℝ | -h < z.2} from hp.1.1)] with z hz
    change ((lam*(1 + s*z.2))⁻¹ • (lam*(1 + s*z.2)) • z.1,z.2) = z
    rw [inv_smul_smul₀ (scalePos z.2 (le_of_lt hz)).ne']
  -- the function whose graph chart is taken
  let g : E × ℝ → ℝ := fun p => q (Γ p)
  have contg : Continuous g := contq.comp smoothΓ.continuous
  have cylΓ : ∀ p ∈ ball (0 : E) (1 + s*h₀/2) ×ˢ Ioo (-h₀) h, ‖(Γ p).1‖ < R + r₂ := fun p hp =>
    cylBound p.1 p.2 (mem_ball_zero_iff.mp hp.1) (by linarith [hp.2.1]) hp.2.2.le
  have subS : ball (0 : E) (1 + s*h₀/2) ×ˢ Ioo (-h₀) h ⊆ SΨ := fun p hp =>
    ⟨⟨by linarith [hp.2.1],hp.2.2⟩,by linarith [cylΓ p hp]⟩
  have smoothg : ∀ p ∈ ball (0 : E) (1 + s*h₀/2) ×ˢ Ioo (-h₀) h, -T' ≤ g p →
      ContDiffAt ℝ ∞ g p := by
    intro p hp hq
    have far := B.smooth_or_far hε Pf.hη (v := (Γ p).1) (u := σ₁ (Γ p).2) (cylΓ p hp).le
      (lt_of_lt_of_le (by linarith) hq)
    exact (contDiffAt_profile hε contW openΩ smoothW Pf.smooth₁ (p := Γ p) far).comp p
      smoothΓ.contDiffAt
  have posg : ∀ p ∈ ball (0 : E) (1 + s*h₀/2) ×ˢ Ioo (-h₀) h, -T' ≤ g p →
      0 < fderiv ℝ g p (0,1) := by
    rintro ⟨x,t⟩ hp hq
    have ht : -h ≤ t := by linarith [hp.2.1]
    have hg : HasFDerivAt g (fderiv ℝ g (x,t)) (x,t) :=
      ((smoothg _ hp hq).differentiableAt (by simp)).hasFDerivAt
    have line : HasDerivAt (fun τ : ℝ => ((x,τ) : E × ℝ)) ((0 : E),(1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have d1 : HasDerivAt (fun τ : ℝ => smoothMax ε (σ₁ τ) (W ((lam*(1 + s*τ)) • x)))
        (fderiv ℝ g (x,t) (0,1)) t := hg.comp_hasDerivAt t line
    have hscal : HasDerivAt (fun τ : ℝ => lam*(1 + s*τ)) (lam*s) t := by
      have := (((hasDerivAt_id t).const_mul s).const_add 1).const_mul lam
      simpa using this
    have hv : HasDerivAt (fun τ : ℝ => (lam*(1 + s*τ)) • x) ((lam*s) • x) t :=
      hscal.smul_const x
    have far := B.smooth_or_far hε Pf.hη (v := (lam*(1 + s*t)) • x) (u := σ₁ t) (cylΓ _ hp).le
      (lt_of_lt_of_le (by linarith) hq)
    have d2 := hasDerivAt_profile hε contW openΩ smoothW Pf.smooth₁ hv (hasDerivAt_id t) far
    have eq := d1.unique d2
    have radial : (lam*s) • x = (s/(1 + s*t)) • ((lam*(1 + s*t)) • x) := by
      rw [smul_smul]
      congr 1
      have : (1 + s*t) ≠ 0 := by linarith [scale t ht]
      field_simp
    rw [eq]
    simp only [id_eq, mul_one]
    rw [radial, map_smul, smul_eq_mul]
    have ρpos : 0 < s/(1 + s*t) := div_pos hs (by linarith [scale t ht])
    have ρle : s/(1 + s*t) ≤ 2*s := by
      rw [div_le_iff₀ (by linarith [scale t ht])]
      nlinarith [scale t ht]
    refine B.derivative_pos hε Pf.hη (cylΓ _ hp).le T'δ T'ε hq ρpos fun _ => ?_
    have s1 : s/(1 + s*t)*M ≤ 2*s*M := mul_le_mul_of_nonneg_right ρle B.hM
    have s2 : min 1 (δ/(4*ε)) * m₀ ≤ min 1 (δ/(4*ε)) * deriv σ₁ t :=
      mul_le_mul_of_nonneg_left (slope t ⟨ht,hp.2.2.le⟩) hω₀.le
    linarith
  -- the bottom level of the graph chart
  have lamμ : lam*(1 + s*h₀/4) < R := by nlinarith
  obtain ⟨Tc,hTc,low⟩ : ∃ Tc, 0 < Tc ∧ ∀ v : E, ‖v‖ ≤ lam*(1 + s*h₀/4) → q (v,0) ≤ -Tc := by
    obtain ⟨c,hc,lowc⟩ := exists_pos_lower_bound
      (isCompact_closedBall (0 : E) (lam*(1 + s*h₀/4))) (f := fun v => -q (v,0))
      (contq.comp (continuous_id.prodMk continuous_const)).neg.continuousOn (fun v hv => by
        have nv : ‖v‖ ≤ lam*(1 + s*h₀/4) := mem_closedBall_zero_iff.mp hv
        have Wneg : W v < 0 := wall_neg hr Pf.wall Pf.regularW (by linarith)
        have top : q (v,h₀) ≤ 0 := (qD₁ v h₀ (by linarith) ⟨by linarith,hh.le⟩).mp
          (S.slab v h₀ (by linarith) ⟨by linarith,le_rfl⟩).1
        have lt : σ₁ 0 < σ₁ h₀ := mono₁ ⟨by linarith,hh'.le⟩ ⟨by linarith,hh.le⟩ hh₀
        have := smoothMax_neg_of_lt hε lt Wneg top
        exact neg_pos.mpr this)
    exact ⟨c,hc,fun v hv => by linarith [lowc v (mem_closedBall_zero_iff.mpr hv)]⟩
  -- the top level of the graph chart
  obtain ⟨b₀,hb₀,hb₀h,Th,hTh,high⟩ : ∃ b₀, 0 < b₀ ∧ b₀ < h ∧ ∃ Th, 0 < Th ∧
      ∀ v : E, ‖v‖ ≤ R + r → Th ≤ q (v,b₀) := by
    have compactK : IsCompact ((closedBall (0 : E) (R+r) ×ˢ Icc (-h) h) ∩ {p | q p ≤ 0}) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
        (isClosed_le contq continuous_const)
    obtain ⟨c₁,hc₁,gap⟩ := exists_pos_lower_bound compactK (f := fun p => h - p.2)
      (continuous_const.sub continuous_snd).continuousOn (by
        rintro ⟨v,t⟩ ⟨⟨hv,ht⟩,hq⟩
        have mem := (qD₁ v t (mem_closedBall_zero_iff.mp hv) ht).mpr hq
        have := (S.lower v t (mem_closedBall_zero_iff.mp hv) ht mem).2.1
        exact sub_pos.mpr this)
    have hmin : 0 < min c₁ h := lt_min hc₁ hh'
    have top : ∀ v : E, ‖v‖ ≤ R + r → 0 < q (v,h - min c₁ h/2) := by
      intro v hv
      by_contra neg
      have := gap (v,h - min c₁ h/2)
        ⟨⟨mem_closedBall_zero_iff.mpr hv,⟨by linarith [min_le_right c₁ h],by linarith⟩⟩,
          not_lt.mp neg⟩
      have : c₁ ≤ min c₁ h/2 := by linarith
      linarith [min_le_left c₁ h]
    obtain ⟨Th,hTh,highc⟩ := exists_pos_lower_bound (isCompact_closedBall (0 : E) (R+r))
      (f := fun v => q (v,h - min c₁ h/2))
      (contq.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun v hv => top v (mem_closedBall_zero_iff.mp hv))
    exact ⟨h - min c₁ h/2,by linarith [min_le_right c₁ h],by linarith,Th,hTh,
      fun v hv => highc v (mem_closedBall_zero_iff.mpr hv)⟩
  obtain ⟨T,hT,TT',TTc,TTh⟩ : ∃ T, 0 < T ∧ T < T' ∧ T ≤ Tc ∧ T ≤ Th :=
    ⟨min (min Tc Th) (T'/2),lt_min (lt_min hTc hTh) (by linarith),
      (min_le_right _ _).trans_lt (by linarith),(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨c,box,sc,sic,src,mem⟩ := exists_graph_collar finrank_slab_eq
    (Ψ := fun p => Φ (Γ p)) (S.smooth.comp smoothΓ) openSΨ injΨ regΨ (g := g)
    (ρ := 1 + s*h₀/2) (a := -h₀) (b := h) (T := T) (T' := T') TT' subS contg.continuousOn
    smoothg posg (ρ₀ := 1 + s*h₀/4) (a₀ := 0) (b₀ := b₀) (by linarith) (by linarith) hb₀h
    hb₀.le
    (fun x hx => by
      have e : Γ (x,0) = (lam • x,0) := by
        change ((lam*(1 + s*0)) • x,(0:ℝ)) = (lam • x,0)
        rw [mul_zero, add_zero, mul_one]
      have n : ‖lam • x‖ ≤ lam*(1 + s*h₀/4) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left hx hlam.le
      change q (Γ (x,0)) ≤ -T
      rw [e]
      linarith [low (lam • x) n])
    (fun x hx => by
      have n : ‖(lam*(1 + s*b₀)) • x‖ ≤ R + r := by
        have := cylBound x b₀ (by linarith) (by linarith) hb₀h.le
        linarith
      exact TTh.trans (high _ n))
  refine ⟨c,T/2,T,s*h₀/4,by positivity,by linarith,hμ,box,sc,sic,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,t,hcyl,-,rfl,cp⟩ := src p (box hp)
    rw [cp]
    have hn : ‖(lam*(1 + s*t)) • x‖ ≤ R + r := by linarith [cylΓ (x,t) hcyl]
    have ht : t ∈ Icc (-h) h := ⟨by linarith [hcyl.2.1],hcyl.2.2.le⟩
    exact (qD₁ ((lam*(1 + s*t)) • x) t hn ht).trans neg_nonneg.symm
  · intro p hp h0
    obtain ⟨x,t,hcyl,-,rfl,cp⟩ := src p (box hp)
    rw [cp]
    have hn : ‖(lam*(1 + s*t)) • x‖ ≤ R + r := by linarith [cylΓ (x,t) hcyl]
    have ht : t ∈ Icc (-h) h := ⟨by linarith [hcyl.2.1],hcyl.2.2.le⟩
    have inD₁ : Φ ((lam*(1 + s*t)) • x,t) ∈ D₁ :=
      (qD₁ ((lam*(1 + s*t)) • x) t hn ht).mpr (neg_nonneg.mp h0)
    have vR := (S.lower _ t hn ht inD₁).1
    change Φ ((lam*(1 + s*t)) • x,t) ∈ D₂
    by_cases le : t ≤ h₀
    · exact (S.slab _ t vR ⟨hcyl.2.1.le,le⟩).2
    · exact (S.upper _ h₀ hn ⟨by linarith,hh.le⟩
        (S.slab _ h₀ vR ⟨by linarith,le_rfl⟩).2).2.2 t ⟨(not_le.mp le).le,ht.2⟩
  · rintro y ⟨y₁,ycl⟩
    have y₂ : y ∈ D₂ := closure_minimal sdiff_subset closed₂ ycl
    obtain ⟨⟨v,t⟩,⟨hvR,ht⟩,rfl⟩ := S.meet ⟨y₁,y₂⟩
    have vR : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hvR
    have vRr : ‖v‖ ≤ R + r := by linarith
    have tlt : t < h := (S.lower v t vRr ht y₁).2.1
    have tgt : -h < t := (S.upper v t vRr ht y₂).2.1
    have subBox : ball (0 : E) (R+r) ×ˢ Ioo (-h) h ⊆ closedBall (0 : E) (R+r) ×ˢ Icc (-h) h :=
      prod_mono ball_subset_closedBall Ioo_subset_Icc_self
    obtain ⟨eΦ,srcΦ,eqΦ,-,-⟩ := exists_chart_of_injOn_immersion_on finrank_slab_eq
      (isOpen_ball.prod isOpen_Ioo) S.smooth.contDiffOn (S.inj.mono subBox)
      (fun p hp => S.regular p (subBox hp))
    have hz : ((v,t) : E × ℝ) ∈ eΦ.source := by
      rw [srcΦ]
      exact ⟨mem_ball_zero_iff.mpr (by linarith),⟨tgt,tlt⟩⟩
    have freq : ∃ᶠ y' in 𝓝 (Φ (v,t)), y' ∈ D₂ \ D₁ := mem_closure_iff_frequently.mp ycl
    rw [← eqΦ (v,t), ← eΦ.map_nhds_eq hz, Filter.frequently_map] at freq
    have closedC : IsClosed {p : E × ℝ | 0 ≤ q p ∧ h₀ ≤ p.2} :=
      (isClosed_le continuous_const contq).inter (isClosed_le continuous_const continuous_snd)
    have inC : ((v,t) : E × ℝ) ∈ {p : E × ℝ | 0 ≤ q p ∧ h₀ ≤ p.2} := by
      have fr : ∃ᶠ z in 𝓝 ((v,t) : E × ℝ), z ∈ {p : E × ℝ | 0 ≤ q p ∧ h₀ ≤ p.2} := by
        refine (freq.and_eventually (eΦ.open_source.mem_nhds hz)).mono ?_
        rintro ⟨v',t'⟩ ⟨⟨m₂,nm₁⟩,hsrc⟩
        rw [srcΦ] at hsrc
        rw [eqΦ] at m₂ nm₁
        have nv' : ‖v'‖ ≤ R + r := (mem_ball_zero_iff.mp hsrc.1).le
        have ht' : t' ∈ Icc (-h) h := ⟨hsrc.2.1.le,hsrc.2.2.le⟩
        have qpos : 0 ≤ q (v',t') :=
          le_of_lt (not_le.mp fun le => nm₁ ((qD₁ v' t' nv' ht').mpr le))
        have v'R : ‖v'‖ ≤ R := (S.upper v' t' nv' ht' m₂).1
        refine ⟨qpos,?_⟩
        by_contra lt
        have lt' : t' < h₀ := not_le.mp lt
        by_cases lo : -h₀ ≤ t'
        · exact nm₁ (S.slab v' t' v'R ⟨lo,lt'.le⟩).1
        · exact nm₁ ((S.lower v' (-h₀) nv' ⟨by linarith,by linarith⟩
            (S.slab v' (-h₀) v'R ⟨le_rfl,by linarith⟩).1).2.2 t'
            ⟨ht'.1,(not_le.mp lo).le⟩)
      have := mem_closure_iff_frequently.mpr fr
      rwa [closedC.closure_eq] at this
    have q0 : q (v,t) = 0 := le_antisymm ((qD₁ v t vRr ht).mp y₁) inC.1
    have th₀ : h₀ ≤ t := inC.2
    have sp : 0 < lam*(1 + s*t) := scalePos t ht.1
    have Γeq : Γ ((lam*(1 + s*t))⁻¹ • v,t) = (v,t) := by
      change ((lam*(1 + s*t)) • (lam*(1 + s*t))⁻¹ • v,t) = (v,t)
      rw [smul_inv_smul₀ sp.ne']
    have xlt : ‖(lam*(1 + s*t))⁻¹ • v‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos sp, inv_mul_lt_iff₀ sp, mul_one]
      have : s*h₀ ≤ s*t := mul_le_mul_of_nonneg_left th₀ hs.le
      nlinarith
    have hcyl : (((lam*(1 + s*t))⁻¹ • v,t) : E × ℝ) ∈ ball (0 : E) (1 + s*h₀/2) ×ˢ Ioo (-h₀) h :=
      ⟨mem_ball_zero_iff.mpr (by linarith),⟨by linarith,tlt⟩⟩
    have gx : g ((lam*(1 + s*t))⁻¹ • v,t) = 0 := by
      change q (Γ ((lam*(1 + s*t))⁻¹ • v,t)) = 0
      rw [Γeq]
      exact q0
    obtain ⟨hsrc,capp⟩ := mem _ t hcyl (by rw [gx]; linarith)
    refine ⟨(-g ((lam*(1 + s*t))⁻¹ • v,t),(lam*(1 + s*t))⁻¹ • v),
      ⟨?_,mem_ball_zero_iff.mpr xlt⟩,?_⟩
    · rw [gx, neg_zero]
      exact ⟨by linarith,by linarith⟩
    · rw [capp]
      rw [Γeq]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.finrank_slab_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cup_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
