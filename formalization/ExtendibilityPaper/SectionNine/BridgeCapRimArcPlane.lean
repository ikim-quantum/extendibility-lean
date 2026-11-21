import ExtendibilityPaper.SectionNine.BridgeCapRimArcSheet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Isotopy extension for families of arcs in planes.

An arc family is a smooth map `γ (τ,θ,s)` into the plane, with time `τ`,
edge parameter `θ` in a finite-dimensional space and arc parameter `s`. For
times in the unit interval and `θ` in a compact set `C`, each arc is
injective and has nonvanishing velocity on the interval `[-S,S]`, and the
arcs do not depend on time for `1 < |s| ≤ S`.

The transversal field is the quarter turn of the velocity, so no normal
field is supplied. `sheet_isotopy_extension` then gives a diffeomorphism of
the product of the parameter space with the plane which preserves every
plane, carries the arc at time zero to the arc at time one for every `θ`
in `C` and every `s` in `[-S,S]`, and is the identity off a compact subset
of any given neighborhood of the moving parts of the arcs.

For two arc families which in every plane are increasing along a common
linear functional, the straight segment between them is such an isotopy, so
no isotopy has to be given. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The quarter turn of the plane. -/
def quarterTurn (u : ℝ × ℝ) : ℝ × ℝ := (-u.2,u.1)

theorem smooth_quarterTurn : ContDiff ℝ ∞ quarterTurn := contDiff_snd.neg.prodMk contDiff_fst

/-- The velocity of an arc family in its arc parameter. -/
def velocity (γ : ℝ × Λ × ℝ → ℝ × ℝ) (q : ℝ × Λ × ℝ) : ℝ × ℝ := fderiv ℝ γ q (0,0,1)

omit [FiniteDimensional ℝ Λ] in
theorem smooth_velocity {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (velocity γ) :=
  (smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ Λ] in
/-- The velocity is the derivative of the arc in its parameter. -/
theorem hasDerivAt_arc {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) (τ : ℝ) (θ : Λ)
    (s : ℝ) : HasDerivAt (fun s => γ (τ,θ,s)) (velocity γ (τ,θ,s)) s := by
  have inner : HasDerivAt (fun s : ℝ => ((τ,θ,s) : ℝ × Λ × ℝ)) (0,0,1) s :=
    (hasDerivAt_const s τ).prodMk ((hasDerivAt_const s θ).prodMk (hasDerivAt_id s))
  exact (smooth.differentiable (by simp) (τ,θ,s)).hasFDerivAt.comp_hasDerivAt s inner

/-- A nonzero vector and its quarter turn are linearly independent. -/
theorem quarter_independent {v : ℝ × ℝ} (hv : v≠0) {a r : ℝ}
    (h : a • v+r • quarterTurn v=0) : a=0 ∧ r=0 := by
  have h₁ : a*v.1+r*(-v.2)=0 := congrArg Prod.fst h
  have h₂ : a*v.2+r*v.1=0 := congrArg Prod.snd h
  have pos : 0<v.1^2+v.2^2 := by
    by_contra neg
    have hx : v.1=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have hy : v.2=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hv (Prod.ext hx hy)
  have ea : a*(v.1^2+v.2^2)=0 := by linear_combination v.1*h₁+v.2*h₂
  have er : r*(v.1^2+v.2^2)=0 := by linear_combination v.1*h₂-v.2*h₁
  exact ⟨(mul_eq_zero.mp ea).resolve_right pos.ne',(mul_eq_zero.mp er).resolve_right pos.ne'⟩

/-- The arc family as a sheet in the product of the parameter space with
the plane. -/
def arcSheet (γ : ℝ × Λ × ℝ → ℝ × ℝ) (q : ℝ × Λ × ℝ) : Λ × ℝ × ℝ := (q.2.1,γ q)

/-- The quarter turn of the velocity as a field along the sheet. -/
def arcNormal (γ : ℝ × Λ × ℝ → ℝ × ℝ) (q : ℝ × Λ × ℝ) : Λ × ℝ × ℝ :=
  (0,quarterTurn (velocity γ q))

/-- Isotopy extension for a family of regular embedded arcs in planes, fixed
in the two end collars. The diffeomorphism preserves each plane, carries
the arc at time zero to the arc at time one over the compact parameter set,
and is the identity off a compact subset of the neighborhood `N` of the
moving parts. -/
theorem arc_isotopy_extension {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {C : Set Λ}
    (compact : IsCompact C) {S : ℝ} (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, 1 < |s| → γ (τ,θ,s)=γ (0,θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N) :
    ∃ (D : (Λ × ℝ × ℝ) ≃ₘ[ℝ] (Λ × ℝ × ℝ)) (K : Set (Λ × ℝ × ℝ)), IsCompact K ∧ K⊆N ∧
      (∀ x, x∉K → D x=x) ∧ (∀ x, (D x).1=x.1) ∧
      ∀ θ∈C, ∀ s∈Icc (-S) S, D (θ,γ (0,θ,s))=(θ,γ (1,θ,s)) := by
  have rank : Module.finrank ℝ ((Λ × ℝ) × ℝ)=Module.finrank ℝ (Λ × ℝ × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,add_assoc]
  have sσ : ContDiff ℝ ∞ (arcSheet γ) := contDiff_snd.fst.prodMk smooth
  have sν : ContDiff ℝ ∞ (arcNormal γ) :=
    contDiff_const.prodMk (smooth_quarterTurn.comp (smooth_velocity smooth))
  obtain ⟨D,K,compactK,sub,off,fiber,carry⟩ := sheet_isotopy_extension rank sσ sν
    (B₀:=C ×ˢ Icc (-1:ℝ) 1) (B:=C ×ˢ Icc (-S) S) (compact.prod isCompact_Icc)
    (compact.prod isCompact_Icc) (prod_mono subset_rfl (Icc_subset_Icc (by linarith) hS))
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
    (by
      rintro τ hτ ⟨θ,s⟩ ⟨hθ,hs⟩ out
      have far : 1 < |s| := by
        by_contra near
        exact out ⟨hθ,abs_le.mp (not_lt.mp near)⟩
      change (θ,γ (τ,θ,s))=(θ,γ (0,θ,s))
      rw [ends τ hτ θ hθ s hs far])
    openN (by
      rintro τ hτ ⟨θ,s⟩ ⟨hθ,hs⟩
      exact track τ hτ θ hθ s hs)
    (ContinuousLinearMap.fst ℝ Λ (ℝ × ℝ)) (fun _ _ => rfl)
  exact ⟨D,K,compactK,sub,off,fiber,fun θ hθ s hs => carry (θ,s) ⟨hθ,hs⟩⟩

/-- The straight segment between two arc families. -/
def segment (α β : Λ × ℝ → ℝ × ℝ) (q : ℝ × Λ × ℝ) : ℝ × ℝ := (1-q.1) • α q.2+q.1 • β q.2

omit [FiniteDimensional ℝ Λ] in
theorem smooth_segment {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (segment α β) :=
  ((contDiff_const.sub contDiff_fst).smul (sα.comp contDiff_snd)).add
    (contDiff_fst.smul (sβ.comp contDiff_snd))

omit [FiniteDimensional ℝ Λ] in
/-- The velocity of the straight segment is the segment of the velocities. -/
theorem velocity_segment {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β)
    (τ : ℝ) (θ : Λ) (s : ℝ) :
    velocity (segment α β) (τ,θ,s)=
      (1-τ) • fderiv ℝ α (θ,s) (0,1)+τ • fderiv ℝ β (θ,s) (0,1) := by
  have inner : HasDerivAt (fun s : ℝ => ((θ,s) : Λ × ℝ)) (0,1) s :=
    (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
  have dα := (sα.differentiable (by simp) (θ,s)).hasFDerivAt.comp_hasDerivAt s inner
  have dβ := (sβ.differentiable (by simp) (θ,s)).hasFDerivAt.comp_hasDerivAt s inner
  have total : HasDerivAt (fun s => segment α β (τ,θ,s))
      ((1-τ) • fderiv ℝ α (θ,s) (0,1)+τ • fderiv ℝ β (θ,s) (0,1)) s :=
    (dα.const_smul (1-τ)).add (dβ.const_smul τ)
  exact (hasDerivAt_arc (smooth_segment sα sβ) τ θ s).unique total

omit [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
theorem segment_zero (α β : Λ × ℝ → ℝ × ℝ) (θ : Λ) (s : ℝ) : segment α β (0,θ,s)=α (θ,s) := by
  change (1-(0:ℝ)) • α (θ,s)+(0:ℝ) • β (θ,s)=α (θ,s)
  rw [sub_zero,one_smul,zero_smul,add_zero]

omit [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
theorem segment_one (α β : Λ × ℝ → ℝ × ℝ) (θ : Λ) (s : ℝ) : segment α β (1,θ,s)=β (θ,s) := by
  change (1-(1:ℝ)) • α (θ,s)+(1:ℝ) • β (θ,s)=β (θ,s)
  rw [sub_self,zero_smul,one_smul,zero_add]

omit [FiniteDimensional ℝ Λ] in
/-- The straight segment between two arcs with a common increasing
direction is an isotopy of regular embedded arcs, fixed where the arcs
agree. In the plane of `θ` some linear functional has positive derivative
along both arcs on `[-S,S]`, and the arcs agree for `1 < |s| ≤ S`. -/
theorem segment_isotopy {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β)
    {S : ℝ} {θ : Λ}
    (direction : ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      0<l (fderiv ℝ α (θ,s) (0,1)) ∧ 0<l (fderiv ℝ β (θ,s) (0,1)))
    (ends : ∀ s∈Icc (-S) S, 1 < |s| → α (θ,s)=β (θ,s)) {τ : ℝ} (hτ : τ∈Icc (0:ℝ) 1) :
    InjOn (fun s => segment α β (τ,θ,s)) (Icc (-S) S) ∧
    (∀ s∈Icc (-S) S, velocity (segment α β) (τ,θ,s)≠0) ∧
    ∀ s∈Icc (-S) S, 1 < |s| → segment α β (τ,θ,s)=segment α β (0,θ,s) := by
  have smooth := smooth_segment sα sβ
  obtain ⟨l,hl⟩ := direction
  have speed (s : ℝ) (hs : s∈Icc (-S) S) : 0<l (velocity (segment α β) (τ,θ,s)) := by
    rw [velocity_segment sα sβ,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    obtain ⟨pa,pb⟩ := hl s hs
    rcases eq_or_lt_of_le hτ.1 with zero|pos
    · rw [←zero]
      simpa using pa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hτ.2) pa.le) (mul_pos pos pb)
  refine ⟨?_,?_,?_⟩
  · have mono : StrictMonoOn (fun s => l (segment α β (τ,θ,s))) (Icc (-S) S) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact (l.continuous.comp (smooth.continuous.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).continuousOn
      · intro s hs
        have d := l.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_arc smooth τ θ s)
        have eq : deriv (fun s => l (segment α β (τ,θ,s))) s=
            l (velocity (segment α β) (τ,θ,s)) := d.deriv
        rw [eq]
        exact speed s (interior_subset hs)
    intro s hs s' hs' eq
    exact mono.injOn hs hs' (congrArg l eq)
  · intro s hs zero
    have pos := speed s hs
    rw [zero,map_zero] at pos
    exact lt_irrefl _ pos
  · intro s hs far
    rw [segment_zero]
    change (1-τ) • α (θ,s)+τ • β (θ,s)=α (θ,s)
    rw [←ends s hs far,←add_smul,sub_add_cancel,one_smul]

/-- Isotopy extension without a given isotopy, for two arc families with a
common increasing direction. In every plane over the compact parameter set
some linear functional has positive derivative along both arcs on
`[-S,S]`, and the arcs agree for `1 < |s| ≤ S`. The functional may depend
on the plane in any way. Then a plane-preserving diffeomorphism carries the
first family to the second and is the identity off a compact subset of any
neighborhood of the segments between the moving parts. -/
theorem arc_extension_of_common_direction {α β : Λ × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α)
    (sβ : ContDiff ℝ ∞ β) {C : Set Λ} (compact : IsCompact C) {S : ℝ} (hS : 1≤S)
    (direction : ∀ θ∈C, ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      0<l (fderiv ℝ α (θ,s) (0,1)) ∧ 0<l (fderiv ℝ β (θ,s) (0,1)))
    (ends : ∀ θ∈C, ∀ s∈Icc (-S) S, 1 < |s| → α (θ,s)=β (θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1, (θ,(1-τ) • α (θ,s)+τ • β (θ,s))∈N) :
    ∃ (D : (Λ × ℝ × ℝ) ≃ₘ[ℝ] (Λ × ℝ × ℝ)) (K : Set (Λ × ℝ × ℝ)), IsCompact K ∧ K⊆N ∧
      (∀ x, x∉K → D x=x) ∧ (∀ x, (D x).1=x.1) ∧
      ∀ θ∈C, ∀ s∈Icc (-S) S, D (θ,α (θ,s))=(θ,β (θ,s)) := by
  have step (τ : ℝ) (hτ : τ∈Icc (0:ℝ) 1) (θ : Λ) (hθ : θ∈C) :=
    segment_isotopy sα sβ (direction θ hθ) (ends θ hθ) hτ
  obtain ⟨D,K,compactK,sub,off,fiber,carry⟩ := arc_isotopy_extension (smooth_segment sα sβ)
    compact hS (fun τ hτ θ hθ => (step τ hτ θ hθ).1) (fun τ hτ θ hθ => (step τ hτ θ hθ).2.1)
    (fun τ hτ θ hθ => (step τ hτ θ hθ).2.2) openN track
  refine ⟨D,K,compactK,sub,off,fiber,fun θ hθ s hs => ?_⟩
  have h := carry θ hθ s hs
  rwa [segment_zero,segment_one] at h

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
