import ExtendibilityPaper.SectionNine.BridgeCapFreeArcEscape

/-! Arc families related by a supported diffeomorphism of the planes.

Two arc families are linked when a diffeomorphism of the product of the
parameter space with the plane preserves every plane, is the identity off a
compact subset of a given set, and carries the arcs of the first family to
the arcs of the second, parameter by parameter. No isotopy is part of the
relation, and the relation is reflexive, symmetric and transitive. An
isotopy of regular embedded arcs fixed in the end collars links its two
ends, and so does a common increasing direction. Chains of such steps are
therefore allowed, with the direction changing from step to step.

The free end argument is stated here for families. An isotopy of regular
embedded arcs with no fixed part links its two ends in any neighborhood of
its whole track. Shortening an arc inside itself towards its initial point
is such an isotopy and its track is the arc. Hence two families of regular
embedded arcs which agree on an initial interval are linked in any
neighborhood of the union of the arcs, with no further hypothesis. The
window has to contain the arcs up to their free ends. For a rim rounding
the frontier continues through both ends, so this does not replace the
comparison with both end collars fixed. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The arcs of `α` are carried to the arcs of `β`, for parameters in `C`
and arc parameters in `I`, by a diffeomorphism which preserves every plane
and is the identity off a compact subset of `N`. -/
def ArcLinked (C : Set Λ) (I : Set ℝ) (N : Set (Λ × ℝ × ℝ)) (α β : Λ × ℝ → ℝ × ℝ) : Prop :=
  ∃ (D : (Λ × ℝ × ℝ) ≃ₘ[ℝ] (Λ × ℝ × ℝ)) (K : Set (Λ × ℝ × ℝ)), IsCompact K ∧ K⊆N ∧
    (∀ x, x∉K → D x=x) ∧ (∀ x, (D x).1=x.1) ∧ ∀ θ∈C, ∀ s∈I, D (θ,α (θ,s))=(θ,β (θ,s))

theorem ArcLinked.refl (C : Set Λ) (I : Set ℝ) (N : Set (Λ × ℝ × ℝ)) (α : Λ × ℝ → ℝ × ℝ) :
    ArcLinked C I N α α :=
  ⟨Diffeomorph.refl _ _ _,∅,isCompact_empty,empty_subset N,fun _ _ => rfl,fun _ => rfl,
    fun _ _ _ _ => rfl⟩

theorem ArcLinked.symm {C : Set Λ} {I : Set ℝ} {N : Set (Λ × ℝ × ℝ)} {α β : Λ × ℝ → ℝ × ℝ}
    (h : ArcLinked C I N α β) : ArcLinked C I N β α := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  refine ⟨D.symm,K,compact,sub,fun x hx => ?_,fun x => ?_,fun θ hθ s hs => ?_⟩
  · have fixed := off x hx
    rw [←fixed,D.symm_apply_apply,fixed]
  · have step := fiber (D.symm x)
    rw [D.apply_symm_apply] at step
    exact step.symm
  · rw [←carry θ hθ s hs,D.symm_apply_apply]

theorem ArcLinked.trans {C : Set Λ} {I : Set ℝ} {N : Set (Λ × ℝ × ℝ)} {α β γ : Λ × ℝ → ℝ × ℝ}
    (h : ArcLinked C I N α β) (k : ArcLinked C I N β γ) : ArcLinked C I N α γ := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  obtain ⟨D',K',compact',sub',off',fiber',carry'⟩ := k
  refine ⟨D.trans D',K ∪ K',compact.union compact',union_subset sub sub',fun x hx => ?_,
    fun x => ?_,fun θ hθ s hs => ?_⟩
  · change D' (D x)=x
    rw [off x fun h => hx (Or.inl h),off' x fun h => hx (Or.inr h)]
  · change (D' (D x)).1=x.1
    rw [fiber',fiber]
  · change D' (D (θ,α (θ,s)))=(θ,γ (θ,s))
    rw [carry θ hθ s hs,carry' θ hθ s hs]

/-- The relation only sees the arcs over `C` and `I`. -/
theorem ArcLinked.congr {C : Set Λ} {I : Set ℝ} {N : Set (Λ × ℝ × ℝ)} {α α' β β' : Λ × ℝ → ℝ × ℝ}
    (h : ArcLinked C I N α β) (first : ∀ θ∈C, ∀ s∈I, α (θ,s)=α' (θ,s))
    (second : ∀ θ∈C, ∀ s∈I, β (θ,s)=β' (θ,s)) : ArcLinked C I N α' β' := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  refine ⟨D,K,compact,sub,off,fiber,fun θ hθ s hs => ?_⟩
  rw [←first θ hθ s hs,←second θ hθ s hs]
  exact carry θ hθ s hs

theorem ArcLinked.mono {C C' : Set Λ} {I I' : Set ℝ} {N N' : Set (Λ × ℝ × ℝ)}
    {α β : Λ × ℝ → ℝ × ℝ} (h : ArcLinked C I N α β) (hC : C'⊆C) (hI : I'⊆I) (hN : N⊆N') :
    ArcLinked C' I' N' α β := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  exact ⟨D,K,compact,sub.trans hN,off,fiber,fun θ hθ s hs => carry θ (hC hθ) s (hI hs)⟩

variable [FiniteDimensional ℝ Λ]

/-- An isotopy of regular embedded arcs, fixed in the two end collars,
links its two ends. -/
theorem ArcLinked.of_isotopy {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {C : Set Λ}
    (compact : IsCompact C) {S : ℝ} (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, 1 < |s| → γ (τ,θ,s)=γ (0,θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N) :
    ArcLinked C (Icc (-S) S) N (fun p => γ (0,p)) (fun p => γ (1,p)) :=
  arc_isotopy_extension smooth compact hS embedded regular ends openN track

/-- Two arc families with a common increasing direction in every plane,
agreeing in the two end collars, are linked. -/
theorem ArcLinked.of_common_direction {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α)
    (sβ : ContDiff ℝ ∞ β) {C : Set Λ} (compact : IsCompact C) {S : ℝ} (hS : 1≤S)
    (direction : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      0<l (fderiv ℝ α (θ,s) (0,1)) ∧ 0<l (fderiv ℝ β (θ,s) (0,1)))
    (ends : ∀ θ∈C, ∀ s∈Icc (-S) S, 1 < |s| → α (θ,s)=β (θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1, (θ,(1-τ) • α (θ,s)+τ • β (θ,s))∈N) :
    ArcLinked C (Icc (-S) S) N α β :=
  arc_extension_of_common_direction sα sβ compact hS direction ends openN track

/-- Isotopy extension for a family of regular embedded arcs with no fixed
part. The neighborhood `N` contains the whole track of the isotopy, and the
arcs may move at their ends. -/
theorem ArcLinked.of_free_isotopy {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {C : Set Λ}
    (compact : IsCompact C) {a b : ℝ}
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, InjOn (fun s => γ (τ,θ,s)) (Icc a b))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc a b, velocity γ (τ,θ,s)≠0)
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc a b, (θ,γ (τ,θ,s))∈N) :
    ArcLinked C (Icc a b) N (fun p => γ (0,p)) (fun p => γ (1,p)) := by
  have rank : Module.finrank ℝ ((Λ × ℝ) × ℝ)=Module.finrank ℝ (Λ × ℝ × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,add_assoc]
  have sσ : ContDiff ℝ ∞ (arcSheet γ) := contDiff_snd.fst.prodMk smooth
  have sν : ContDiff ℝ ∞ (arcNormal γ) :=
    contDiff_const.prodMk (smooth_quarterTurn.comp (smooth_velocity smooth))
  obtain ⟨D,K,compactK,sub,off,fiber,carry⟩ := sheet_isotopy_extension rank sσ sν
    (B₀:=C ×ˢ Icc a b) (B:=C ×ˢ Icc a b) (compact.prod isCompact_Icc)
    (compact.prod isCompact_Icc) subset_rfl
    (by
      rintro τ hτ ⟨θ,s⟩ ⟨hθ,hs⟩ ⟨θ',s'⟩ ⟨hθ',hs'⟩ eq
      have h₁ : θ=θ' := congrArg Prod.fst eq
      subst h₁
      have h₂ : γ (τ,θ,s)=γ (τ,θ,s') := congrArg Prod.snd eq
      have same : s=s' := embedded τ hτ θ hθ hs hs' h₂
      rw [same])
    (by
      rintro τ hτ ⟨θ,s⟩ ⟨hθ,hs⟩ u r zero
      have dγ : HasFDerivAt (fun y : Λ × ℝ => γ (τ,y))
          ((fderiv ℝ γ (τ,θ,s)).comp (ContinuousLinearMap.inr ℝ ℝ (Λ × ℝ))) (θ,s) :=
        (smooth.differentiable (by simp) (τ,θ,s)).hasFDerivAt.comp (θ,s)
          (hasFDerivAt_prodMk_right (𝕜:=ℝ) τ (θ,s))
      have dσ : HasFDerivAt (fun y : Λ × ℝ => arcSheet γ (τ,y))
          ((ContinuousLinearMap.fst ℝ Λ ℝ).prod
            ((fderiv ℝ γ (τ,θ,s)).comp (ContinuousLinearMap.inr ℝ ℝ (Λ × ℝ)))) (θ,s) :=
        (hasFDerivAt_fst (𝕜:=ℝ)).prodMk dγ
      rw [dσ.fderiv] at zero
      have first : u.1=0 := by
        have h := congrArg Prod.fst zero
        simpa [arcNormal] using h
      have second : fderiv ℝ γ (τ,θ,s) (0,u)+r • quarterTurn (velocity γ (τ,θ,s))=0 := by
        have h := congrArg Prod.snd zero
        simpa [arcNormal] using h
      have split : ((0,u) : ℝ × Λ × ℝ)=u.2 • ((0,0,1) : ℝ × Λ × ℝ) := by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simp [first]
      rw [split,map_smul] at second
      obtain ⟨a0,r0⟩ := quarter_independent (regular τ hτ θ hθ s hs) second
      exact ⟨Prod.ext first a0,r0⟩)
    (fun τ _ y hy out => (out hy).elim) openN
    (by
      rintro τ hτ ⟨θ,s⟩ ⟨hθ,hs⟩
      exact track τ hτ θ hθ s hs)
    (ContinuousLinearMap.fst ℝ Λ (ℝ × ℝ)) (fun _ _ => rfl)
  exact ⟨D,K,compactK,sub,off,fiber,fun θ hθ s hs => carry (θ,s) ⟨hθ,hs⟩⟩

/-- The arc family shortened inside itself towards the initial parameter
`a`. At time `τ` the arc parameter is scaled about `a` by `1-τ*(1-η)`. -/
def shortenFamily (α : Λ × ℝ → ℝ × ℝ) (a η : ℝ) (q : ℝ × Λ × ℝ) : ℝ × ℝ :=
  α (q.2.1,a+(1-q.1*(1-η))*(q.2.2-a))

omit [FiniteDimensional ℝ Λ] in
theorem smooth_shortenFamily {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (a η : ℝ) :
    ContDiff ℝ ∞ (shortenFamily α a η) :=
  smooth.comp (contDiff_snd.fst.prodMk (contDiff_const.add
    ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul
      (contDiff_snd.snd.sub contDiff_const))))

omit [FiniteDimensional ℝ Λ] in
theorem velocity_shortenFamily {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (a η τ : ℝ)
    (θ : Λ) (s : ℝ) : velocity (shortenFamily α a η) (τ,θ,s)=
      (1-τ*(1-η)) • fderiv ℝ α (θ,a+(1-τ*(1-η))*(s-a)) (0,1) := by
  have scale : HasDerivAt (fun s : ℝ => a+(1-τ*(1-η))*(s-a)) (1-τ*(1-η)) s := by
    have h := (((hasDerivAt_id s).sub_const a).const_mul (1-τ*(1-η))).const_add a
    simpa using h
  have inner : HasDerivAt (fun s : ℝ => ((θ,a+(1-τ*(1-η))*(s-a)) : Λ × ℝ))
      (0,1-τ*(1-η)) s := (hasDerivAt_const s θ).prodMk scale
  have total := (smooth.differentiable (by simp) (θ,a+(1-τ*(1-η))*(s-a))).hasFDerivAt.comp_hasDerivAt
    s inner
  have split : ((0,1-τ*(1-η)) : Λ × ℝ)=(1-τ*(1-η)) • ((0,1) : Λ × ℝ) := by
    refine Prod.ext (by simp) (by simp)
  rw [split,map_smul] at total
  exact (hasDerivAt_arc (smooth_shortenFamily smooth a η) τ θ s).unique total

/-- A point between the initial point and a point of the interval is in the
interval. -/
theorem initial_scaled_mem {a b : ℝ} {s : ℝ} (hs : s∈Icc a b) {k : ℝ} (h₀ : 0≤k) (h₁ : k≤1) :
    a+k*(s-a)∈Icc a b := by
  obtain ⟨sa,sb⟩ := hs
  constructor
  · nlinarith
  · nlinarith

/-- A family of regular embedded arcs is linked to its part with arc
parameters `a+η*(s-a)`, in any neighborhood of the arcs. -/
theorem ArcLinked.shorten {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) {C : Set Λ}
    (compact : IsCompact C) {a b : ℝ} (embedded : ∀ θ∈C, InjOn (fun s => α (θ,s)) (Icc a b))
    (regular : ∀ θ∈C, ∀ s∈Icc a b, fderiv ℝ α (θ,s) (0,1)≠0) {η : ℝ} (hη : 0<η) (hη' : η≤1)
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N) (track : ∀ θ∈C, ∀ s∈Icc a b, (θ,α (θ,s))∈N) :
    ArcLinked C (Icc a b) N α (fun p => α (p.1,a+η*(p.2-a))) := by
  have scale {τ : ℝ} (hτ : τ∈Icc (0:ℝ) 1) : 0<1-τ*(1-η) ∧ 1-τ*(1-η)≤1 := by
    obtain ⟨h₀,h₁⟩ := hτ
    constructor
    · nlinarith
    · nlinarith
  have link := ArcLinked.of_free_isotopy (smooth_shortenFamily smooth a η) compact (a:=a) (b:=b)
    (by
      intro τ hτ θ hθ s hs s' hs' eq
      obtain ⟨pos,le⟩ := scale hτ
      have same : a+(1-τ*(1-η))*(s-a)=a+(1-τ*(1-η))*(s'-a) :=
        embedded θ hθ (initial_scaled_mem hs pos.le le) (initial_scaled_mem hs' pos.le le) eq
      have h := mul_left_cancel₀ pos.ne' (add_left_cancel same)
      linarith)
    (by
      intro τ hτ θ hθ s hs zero
      obtain ⟨pos,le⟩ := scale hτ
      rw [velocity_shortenFamily smooth] at zero
      exact regular θ hθ _ (initial_scaled_mem hs pos.le le)
        ((smul_eq_zero.mp zero).resolve_left pos.ne'))
    openN
    (by
      intro τ hτ θ hθ s hs
      obtain ⟨pos,le⟩ := scale hτ
      exact track θ hθ _ (initial_scaled_mem hs pos.le le))
  refine link.congr (fun θ _ s _ => ?_) (fun θ _ s _ => ?_)
  · change α (θ,a+(1-0*(1-η))*(s-a))=α (θ,s)
    congr 2
    ring
  · change α (θ,a+(1-1*(1-η))*(s-a))=α (θ,a+η*(s-a))
    congr 3
    ring

/-- The free end comparison. Two families of regular embedded arcs which
agree on an initial interval are linked in any neighborhood of the union of
the arcs. No isotopy and no direction is given. The window `N` contains the
arcs up to their free ends, and the diffeomorphism may move every point
near the arcs, including points near the common initial interval. -/
theorem ArcLinked.of_shared_initial {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α)
    (sβ : ContDiff ℝ ∞ β) {C : Set Λ} (compact : IsCompact C) {a e b : ℝ} (hae : a<e)
    (heb : e≤b) (embα : ∀ θ∈C, InjOn (fun s => α (θ,s)) (Icc a b))
    (embβ : ∀ θ∈C, InjOn (fun s => β (θ,s)) (Icc a b))
    (regα : ∀ θ∈C, ∀ s∈Icc a b, fderiv ℝ α (θ,s) (0,1)≠0)
    (regβ : ∀ θ∈C, ∀ s∈Icc a b, fderiv ℝ β (θ,s) (0,1)≠0)
    (shared : ∀ θ∈C, ∀ s∈Icc a e, α (θ,s)=β (θ,s)) {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (trackα : ∀ θ∈C, ∀ s∈Icc a b, (θ,α (θ,s))∈N)
    (trackβ : ∀ θ∈C, ∀ s∈Icc a b, (θ,β (θ,s))∈N) : ArcLinked C (Icc a b) N α β := by
  have width : 0<b-a := by linarith
  let η : ℝ := (e-a)/(b-a)
  have hη : 0<η := div_pos (by linarith) width
  have hη' : η≤1 := (div_le_one width).mpr (by linarith)
  have short (s : ℝ) (hs : s∈Icc a b) : a+η*(s-a)∈Icc a e := by
    obtain ⟨sa,sb⟩ := hs
    have bound : η*(s-a)≤η*(b-a) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    have full : η*(b-a)=e-a := div_mul_cancel₀ _ width.ne'
    constructor
    · nlinarith
    · linarith
  have first := ArcLinked.shorten sα compact embα regα hη hη' openN trackα
  have second := ArcLinked.shorten sβ compact embβ regβ hη hη' openN trackβ
  exact first.trans (second.symm.congr (fun θ hθ s hs => (shared θ hθ _ (short s hs)).symm)
    fun _ _ _ _ => rfl)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
