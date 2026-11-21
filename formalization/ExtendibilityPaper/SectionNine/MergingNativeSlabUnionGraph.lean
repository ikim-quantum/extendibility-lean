import ExtendibilityPaper.SectionNine.MergingNativeDiskSlabUnion

/-!
# The collar chart of the region below a graph

Let `Ψ` be a chart of the ambient space on an open set of `E × ℝ`, and let
`g` be a function on the open cylinder `ball 0 ρ × (a,b)` which is smooth
with `∂g/∂t > 0` wherever `-T' ≤ g`. Then on that part of the cylinder the
pair `(-g, x)` is a coordinate system, and its inverse followed by `Ψ` is a
collar chart `c` of the hypersurface `Ψ {g = 0}`: the image under `Ψ` of
`{g ≤ 0}` is the side `0 ≤ t` of `c` (`exists_graph_collar`). If `g ≤ -T`
on the bottom `t = a₀` and `T ≤ g` on the top `t = b₀` of a smaller closed
cylinder of radius `ρ₀`, the source of `c` contains the box
`[-T,T] × closedBall 0 ρ₀`.

Nothing is assumed of `g` where `g < -T'`; there it is only continuous.

* `exists_chart_of_injOn_immersion_on`: an injective immersion of an open
  set, smooth on that set, between spaces of the same dimension, is an open
  chart with smooth inverse;
* `strictMonoOn_of_pos_above`: a continuous function on an interval which
  has positive derivative wherever it is at least `c`, and is at least `c`
  at the left end, is at least `c` and strictly increasing;
* `exists_graph_collar`: the collar chart.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-- A `C∞` injective immersion of an open set between spaces of the same
dimension is an open chart with `C∞` inverse. The map is assumed smooth on
the open set only. -/
theorem exists_chart_of_injOn_immersion_on {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hfin : Module.finrank ℝ X = Module.finrank ℝ Y) {f : X → Y}
    {S : Set X} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hinj : InjOn f S)
    (himm : ∀ p ∈ S, Injective (fderiv ℝ f p)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = S ∧ (∀ p, e p = f p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have cda : ∀ p ∈ S, ContDiffAt ℝ ∞ f p := fun p hp => hf.contDiffAt (hS.mem_nhds hp)
  have deq : ∀ p ∈ S, ∃ D : X ≃L[ℝ] Y, HasFDerivAt f (D : X →L[ℝ] Y) p := by
    intro p hp
    refine ⟨((fderiv ℝ f p).toLinearMap.linearEquivOfInjective (himm p hp)
      hfin).toContinuousLinearEquiv,?_⟩
    exact ((cda p hp).differentiableAt (by simp)).hasFDerivAt
  have hLH : IsLocalHomeomorphOn f S := by
    intro p hp
    obtain ⟨D,hD⟩ := deq p hp
    exact ⟨(cda p hp).toOpenPartialHomeomorph f hD (by simp),
      (cda p hp).mem_toOpenPartialHomeomorph_source hD (by simp),rfl⟩
  have hopen : IsOpenMap (S.domRestrict f) := by
    have hlocal : IsLocalHomeomorph (S.domRestrict f) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact hLH.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property)
    exact hlocal.isOpenMap
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f S)
    hf.continuousOn hopen hS
  refine ⟨e,rfl,fun p => rfl,hf,?_⟩
  intro z hz
  have hp : e.symm z ∈ S := e.map_target hz
  obtain ⟨D,hD⟩ := deq _ hp
  exact (e.contDiffAt_symm hz hD (cda _ hp)).contDiffWithinAt

/-- A continuous function on `[a,b]` which is at least `c` at `a` and has a
positive derivative at every point where it is at least `c` is at least `c`
on the whole interval, and strictly increasing. -/
theorem strictMonoOn_of_pos_above {g : ℝ → ℝ} {a b c : ℝ}
    (cont : ContinuousOn g (Icc a b)) (ha : c ≤ g a)
    (pos : ∀ τ ∈ Icc a b, c ≤ g τ → ∃ g', 0 < g' ∧ HasDerivAt g g' τ) :
    (∀ τ ∈ Icc a b, c ≤ g τ) ∧ StrictMonoOn g (Icc a b) := by
  have above : ∀ τ ∈ Icc a b, c ≤ g τ := by
    by_contra hne
    obtain ⟨τ₁,hτ₁,lt₁⟩ : ∃ τ₁ ∈ Icc a b, g τ₁ < c := by
      by_contra h
      exact hne fun τ hτ => le_of_not_gt fun hlt => h ⟨τ,hτ,hlt⟩
    let S : Set ℝ := Icc a τ₁ ∩ g ⁻¹' Ici c
    have closedS : IsClosed S :=
      (cont.mono (Icc_subset_Icc_right hτ₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have neS : S.Nonempty := ⟨a,⟨le_rfl,hτ₁.1⟩,ha⟩
    have bddS : BddAbove S := ⟨τ₁,fun τ h => h.1.2⟩
    have memS : sSup S ∈ S := closedS.csSup_mem neS bddS
    have gs : c ≤ g (sSup S) := memS.2
    have lts : sSup S < τ₁ := by
      refine lt_of_le_of_ne memS.1.2 fun eq => ?_
      rw [eq] at gs
      exact absurd gs (not_le.mpr lt₁)
    obtain ⟨g',g'pos,hg'⟩ := pos (sSup S) ⟨memS.1.1,memS.1.2.trans hτ₁.2⟩ gs
    have sub : Ioi (sSup S) ⊆ ({sSup S}ᶜ : Set ℝ) := fun y hy => ne_of_gt hy
    have lim : Tendsto (slope g (sSup S)) (𝓝[>] (sSup S)) (𝓝 g') :=
      (hasDerivAt_iff_tendsto_slope.mp hg').mono_left (nhdsWithin_mono _ sub)
    have ev : ∀ᶠ τ in 𝓝[>] (sSup S), g (sSup S) < g τ := by
      filter_upwards [lim.eventually (lt_mem_nhds g'pos),self_mem_nhdsWithin] with τ hτ hgt
      rw [slope_def_field] at hτ
      have dpos : 0 < τ - sSup S := sub_pos.mpr hgt
      have := (div_pos_iff_of_pos_right dpos).mp hτ
      linarith
    obtain ⟨τ₂,up₂,io₂⟩ :=
      (ev.and (Ioo_mem_nhdsGT lts : Ioo (sSup S) τ₁ ∈ 𝓝[>] (sSup S))).exists
    have mem₂ : τ₂ ∈ S := ⟨⟨memS.1.1.trans io₂.1.le,io₂.2.le⟩,gs.trans up₂.le⟩
    exact absurd (le_csSup bddS mem₂) (not_le.mpr io₂.1)
  refine ⟨above,strictMonoOn_of_deriv_pos (convex_Icc a b) cont ?_⟩
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨g',g'pos,hg'⟩ := pos x ⟨hx.1.le,hx.2.le⟩ (above x ⟨hx.1.le,hx.2.le⟩)
  rw [hg'.deriv]
  exact g'pos

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The collar chart of the region below a graph.** -/
theorem exists_graph_collar (hfin : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V)
    {Ψ : E × ℝ → V} (smoothΨ : ContDiff ℝ ∞ Ψ) {S : Set (E × ℝ)} (openS : IsOpen S)
    (injΨ : InjOn Ψ S) (regΨ : ∀ p ∈ S, Injective (fderiv ℝ Ψ p))
    {g : E × ℝ → ℝ} {ρ a b T T' : ℝ} (hTT' : T < T')
    (subS : ball (0 : E) ρ ×ˢ Ioo a b ⊆ S)
    (contg : ContinuousOn g (ball (0 : E) ρ ×ˢ Ioo a b))
    (smoothg : ∀ p ∈ ball (0 : E) ρ ×ˢ Ioo a b, -T' ≤ g p → ContDiffAt ℝ ∞ g p)
    (pos : ∀ p ∈ ball (0 : E) ρ ×ˢ Ioo a b, -T' ≤ g p → 0 < fderiv ℝ g p (0,1))
    {ρ₀ a₀ b₀ : ℝ} (hρ₀ : ρ₀ < ρ) (ha₀ : a < a₀) (hb₀ : b₀ < b) (hab₀ : a₀ ≤ b₀)
    (low : ∀ x : E, ‖x‖ ≤ ρ₀ → g (x,a₀) ≤ -T) (high : ∀ x : E, ‖x‖ ≤ ρ₀ → T ≤ g (x,b₀)) :
    ∃ c : OpenPartialHomeomorph (ℝ × E) V,
      Icc (-T) T ×ˢ closedBall (0 : E) ρ₀ ⊆ c.source ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
      (∀ p ∈ c.source, ∃ x t, (x,t) ∈ ball (0 : E) ρ ×ˢ Ioo a b ∧ -T' < g (x,t) ∧
        p = (-g (x,t),x) ∧ c p = Ψ (x,t)) ∧
      (∀ x t, (x,t) ∈ ball (0 : E) ρ ×ˢ Ioo a b → -T' < g (x,t) →
        (-g (x,t),x) ∈ c.source ∧ c (-g (x,t),x) = Ψ (x,t)) := by
  let U : Set (E × ℝ) := ball (0 : E) ρ ×ˢ Ioo a b
  have openU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  let Ω : Set (E × ℝ) := U ∩ g ⁻¹' Ioi (-T')
  have openΩ : IsOpen Ω := contg.isOpen_inter_preimage openU isOpen_Ioi
  let Fg : E × ℝ → ℝ × E := fun p => (-g p,p.1)
  have smoothAt : ∀ p ∈ Ω, ContDiffAt ℝ ∞ g p := fun p hp => smoothg p hp.1 (le_of_lt hp.2)
  have smoothFg : ContDiffOn ℝ ∞ Fg Ω := fun p hp =>
    ((smoothAt p hp).neg.prodMk contDiffAt_fst).contDiffWithinAt
  have dg : ∀ p ∈ Ω, HasFDerivAt g (fderiv ℝ g p) p := fun p hp =>
    ((smoothAt p hp).differentiableAt (by simp)).hasFDerivAt
  have regFg : ∀ p ∈ Ω, Injective (fderiv ℝ Fg p) := by
    intro p hp
    have hF : HasFDerivAt Fg ((-fderiv ℝ g p).prod (ContinuousLinearMap.fst ℝ E ℝ)) p :=
      (dg p hp).neg.prodMk hasFDerivAt_fst
    rw [hF.fderiv]
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨ξ,θ⟩ hw
    have h1 : -fderiv ℝ g p (ξ,θ) = 0 := congrArg Prod.fst hw
    have h2 : ξ = 0 := congrArg Prod.snd hw
    subst h2
    have split : ((0 : E),θ) = θ • ((0 : E),(1 : ℝ)) := by simp
    rw [split, map_smul, smul_eq_mul, neg_eq_zero] at h1
    have hθ : θ = 0 := by
      rcases mul_eq_zero.mp h1 with h|h
      · exact h
      · exact absurd h (pos p hp.1 (le_of_lt hp.2)).ne'
    rw [hθ]
    rfl
  -- strict monotonicity on vertical segments
  have vertical : ∀ x : E, ∀ t t' : ℝ, (x,t) ∈ Ω → (x,t') ∈ U → t < t' →
      g (x,t) < g (x,t') := by
    intro x t t' hp hp' lt
    have seg : ∀ τ ∈ Icc t t', (x,τ) ∈ U := fun τ hτ =>
      ⟨hp.1.1,⟨hp.1.2.1.trans_le hτ.1,hτ.2.trans_lt hp'.2.2⟩⟩
    have cont : ContinuousOn (fun τ => g (x,τ)) (Icc t t') :=
      contg.comp (continuous_const.prodMk continuous_id).continuousOn seg
    have mono := (strictMonoOn_of_pos_above (c := -T') cont (le_of_lt hp.2) (by
      intro τ hτ hc
      have hg : HasFDerivAt g (fderiv ℝ g (x,τ)) (x,τ) :=
        ((smoothg _ (seg τ hτ) hc).differentiableAt (by simp)).hasFDerivAt
      have line : HasDerivAt (fun τ : ℝ => (x,τ)) ((0 : E),(1 : ℝ)) τ :=
        (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
      exact ⟨_,pos _ (seg τ hτ) hc,hg.comp_hasDerivAt τ line⟩)).2
    exact mono ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩ lt
  have injFg : InjOn Fg Ω := by
    rintro ⟨x,t⟩ hp ⟨x',t'⟩ hp' eq
    have hx : x = x' := congrArg Prod.snd eq
    subst hx
    have hg : g (x,t) = g (x,t') := neg_injective (congrArg Prod.fst eq)
    rcases lt_trichotomy t t' with lt|eqt|gt
    · exact absurd hg (vertical x t t' hp hp'.1 lt).ne
    · rw [eqt]
    · exact absurd hg (vertical x t' t hp' hp.1 gt).ne'
  have finF : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ (ℝ × E) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  obtain ⟨eF,srcF,eqF,sF,sFsymm⟩ :=
    exists_chart_of_injOn_immersion_on finF openΩ smoothFg injFg regFg
  obtain ⟨eΨ,srcΨ,eqΨ,sΨ,sΨsymm⟩ :=
    exists_chart_of_injOn_immersion_on hfin openS smoothΨ.contDiffOn injΨ regΨ
  have ΩS : Ω ⊆ S := fun p hp => subS hp.1
  let c : OpenPartialHomeomorph (ℝ × E) V := eF.symm.trans eΨ
  have srcC : c.source = eF.target := by
    change eF.symm.source ∩ eF.symm ⁻¹' eΨ.source = eF.target
    rw [OpenPartialHomeomorph.symm_source, srcΨ]
    refine inter_eq_left.mpr fun p hp => ΩS ?_
    rw [← srcF]
    exact eF.map_target hp
  have applyC : ∀ p, c p = Ψ (eF.symm p) := fun p => eqΨ _
  have memF : ∀ x t, (x,t) ∈ U → -T' < g (x,t) →
      (-g (x,t),x) ∈ eF.target ∧ eF.symm (-g (x,t),x) = (x,t) := by
    intro x t hU hg
    have hΩ : (x,t) ∈ eF.source := by
      rw [srcF]
      exact ⟨hU,hg⟩
    have val : eF (x,t) = (-g (x,t),x) := eqF _
    rw [← val]
    exact ⟨eF.map_source hΩ,eF.left_inv hΩ⟩
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · rintro ⟨τ₀,x⟩ ⟨hτ₀,hx⟩
    have hxn : ‖x‖ ≤ ρ₀ := mem_closedBall_zero_iff.mp hx
    have seg : ∀ τ ∈ Icc a₀ b₀, (x,τ) ∈ U := fun τ hτ =>
      ⟨mem_ball_zero_iff.mpr (hxn.trans_lt hρ₀),⟨ha₀.trans_le hτ.1,hτ.2.trans_lt hb₀⟩⟩
    have cont : ContinuousOn (fun τ => g (x,τ)) (Icc a₀ b₀) :=
      contg.comp (continuous_const.prodMk continuous_id).continuousOn seg
    have ivt := intermediate_value_Icc hab₀ cont
    obtain ⟨t,ht,val⟩ := ivt (show -τ₀ ∈ Icc (g (x,a₀)) (g (x,b₀)) from
      ⟨(low x hxn).trans (by linarith [hτ₀.2]),(by linarith [hτ₀.1] : -τ₀ ≤ T).trans (high x hxn)⟩)
    have val' : g (x,t) = -τ₀ := val
    have big : -T' < g (x,t) := by
      rw [val']
      linarith [hτ₀.2]
    obtain ⟨h1,-⟩ := memF x t (seg t ht) big
    rw [val', neg_neg] at h1
    rw [srcC]
    exact h1
  · have eqfun : ∀ p, c p = eΨ (eF.symm p) := fun p => rfl
    have sub : c.source ⊆ eF.target := srcC.subset
    refine ((sΨ.comp (sFsymm.mono sub) ?_) : ContDiffOn ℝ ∞ (eΨ ∘ eF.symm) c.source)
    intro p hp
    exact hp.2
  · have tgt : c.target = eΨ.target ∩ eΨ.symm ⁻¹' eF.source := rfl
    refine ((sF.comp (sΨsymm.mono (tgt ▸ inter_subset_left)) ?_) :
      ContDiffOn ℝ ∞ (eF ∘ eΨ.symm) c.target)
    intro p hp
    exact hp.2
  · intro p hp
    rw [srcC] at hp
    have hΩ : eF.symm p ∈ Ω := srcF ▸ eF.map_target hp
    refine ⟨(eF.symm p).1,(eF.symm p).2,hΩ.1,hΩ.2,?_,applyC p⟩
    have := eF.right_inv hp
    rw [eqF] at this
    exact this.symm
  · intro x t hU hg
    obtain ⟨h1,h2⟩ := memF x t hU hg
    refine ⟨srcC ▸ h1,?_⟩
    rw [applyC, h2]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_chart_of_injOn_immersion_on,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.strictMonoOn_of_pos_above,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_graph_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
