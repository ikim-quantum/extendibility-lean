import ExtendibilityPaper.SectionNine.BridgeCapRimArcPlane
import ExtendibilityPaper.SectionNine.BridgeCapRimArcBody
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Arcs in the transverse half-planes of an axis.

The ambient space is the product of an axis with a transverse inner product
space. The transverse half-plane of a unit direction `θ` consists of the
points `(a,ρ • θ)` with `ρ > 0`, with coordinates `(a,ρ)`. A diffeomorphism
of the product of the direction space with the plane which preserves each
plane, and is the identity off a compact set on which `ρ > 0`, is lifted to
a diffeomorphism of the ambient space acting in every half-plane by the
corresponding plane map. It is the identity near the axis.

An admissible rounding by arcs is described half-plane by half-plane. In
every half-plane the frontier of the slice of the body inside an open
window lies on an arc of a smooth family, and the arc lies in the slice.
Given a smooth isotopy of regular embedded arcs from the arcs of a first
body to the arcs of a second, fixed in the two end collars, and given that
the two bodies agree off a compact subset of the window, the lifted
diffeomorphism carries the first body onto the second. The designated side
is not an extra hypothesis: it is forced by agreement off the window,
provided the first arc encloses nothing. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Classical
local notation "P" => ℝ × E
local notation "T" => E × ℝ × ℝ

/-- The unit direction of a transverse vector. -/
def dir (x : E) : E := ‖x‖⁻¹ • x

theorem norm_dir {x : E} (hx : x≠0) : ‖dir x‖=1 := by
  rw [dir,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem norm_smul_dir (x : E) : ‖x‖ • dir x=x := by
  by_cases hx : x=0
  · rw [hx,norm_zero,zero_smul]
  · rw [dir,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem norm_scaled {θ : E} (hθ : ‖θ‖=1) {ρ : ℝ} (hρ : 0<ρ) : ‖ρ • θ‖=ρ := by
  rw [norm_smul,Real.norm_of_nonneg hρ.le,hθ,mul_one]

theorem dir_scaled {θ : E} (hθ : ‖θ‖=1) {ρ : ℝ} (hρ : 0<ρ) : dir (ρ • θ)=θ := by
  rw [dir,norm_scaled hθ hρ,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]

theorem scaled_ne {θ : E} (hθ : ‖θ‖=1) {ρ : ℝ} (hρ : 0<ρ) : ρ • θ≠0 := by
  intro zero
  have h := norm_scaled hθ hρ
  rw [zero,norm_zero] at h
  exact hρ.ne h

/-- The map of the ambient product acting in each transverse half-plane by
the plane map of its direction, and fixing the axis. -/
def polarMap (D : T → T) (p : P) : P :=
  if p.2=0 then p else ((D (dir p.2,p.1,‖p.2‖)).2.1,(D (dir p.2,p.1,‖p.2‖)).2.2 • dir p.2)

theorem polarMap_zero (D : T → T) (t : ℝ) : polarMap D (t,(0:E))=(t,0) := by
  change (if (0:E)=0 then _ else _)=_
  rw [ite_eq_left rfl]

theorem polarMap_ne (D : T → T) (t : ℝ) {x : E} (hx : x≠0) :
    polarMap D (t,x)=((D (dir x,t,‖x‖)).2.1,(D (dir x,t,‖x‖)).2.2 • dir x) := by
  change (if x=0 then _ else _)=_
  rw [ite_eq_right hx]

theorem polarMap_scaled (D : T → T) {θ : E} (hθ : ‖θ‖=1) (a : ℝ) {ρ : ℝ} (hρ : 0<ρ) :
    polarMap D (a,ρ • θ)=((D (θ,a,ρ)).2.1,(D (θ,a,ρ)).2.2 • θ) := by
  rw [polarMap_ne D a (scaled_ne hθ hρ),dir_scaled hθ hρ,norm_scaled hθ hρ]

theorem polarMap_fixed (D : T → T) {t : ℝ} {x : E} (hx : x≠0)
    (fixed : D (dir x,t,‖x‖)=(dir x,t,‖x‖)) : polarMap D (t,x)=(t,x) := by
  rw [polarMap_ne D t hx,fixed]
  exact Prod.ext rfl (norm_smul_dir x)

theorem polarMap_leftInverse {D D' : T → T} (inv : ∀ q, D' (D q)=q)
    (fiber : ∀ q, (D q).1=q.1) (positive : ∀ q : T, 0<q.2.2 → 0<(D q).2.2) (p : P) :
    polarMap D' (polarMap D p)=p := by
  obtain ⟨t,x⟩ := p
  by_cases hx : x=0
  · subst hx
    rw [polarMap_zero,polarMap_zero]
  · have unit := norm_dir hx
    have pos : 0<(D (dir x,t,‖x‖)).2.2 := positive (dir x,t,‖x‖) (norm_pos_iff.mpr hx)
    rw [polarMap_ne D t hx,polarMap_scaled D' unit _ pos]
    have eta : ((dir x,(D (dir x,t,‖x‖)).2.1,(D (dir x,t,‖x‖)).2.2) : T)=D (dir x,t,‖x‖) :=
      Prod.ext (fiber (dir x,t,‖x‖)).symm rfl
    rw [eta,inv]
    exact Prod.ext rfl (norm_smul_dir x)

theorem smooth_polarMap {D : T → T} (smooth : ContDiff ℝ ∞ D) {η : ℝ} (hη : 0<η)
    (core : ∀ q : T, q.2.2<η → D q=q) : ContDiff ℝ ∞ (polarMap D) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  by_cases hx : ‖x‖<η
  · have nb : {p : P | ‖p.2‖<η}∈𝓝 ((t,x) : P) :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [nb] with p hp
    obtain ⟨t',x'⟩ := p
    by_cases zero : x'=0
    · subst zero
      exact polarMap_zero D t'
    · exact polarMap_fixed D zero (core (dir x',t',‖x'‖) hp)
  · have nz : x≠0 := by
      rintro rfl
      exact hx (by rw [norm_zero]; exact hη)
    have nb : {p : P | p.2≠0}∈𝓝 ((t,x) : P) :=
      (isOpen_compl_singleton.preimage continuous_snd).mem_nhds nz
    have sn : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖) (t,x) :=
      (contDiffAt_norm ℝ nz).comp (t,x) contDiffAt_snd
    have sd : ContDiffAt ℝ ∞ (fun p : P => dir p.2) (t,x) :=
      (sn.inv (norm_ne_zero_iff.mpr nz)).smul contDiffAt_snd
    have sq : ContDiffAt ℝ ∞ (fun p : P => D (dir p.2,p.1,‖p.2‖)) (t,x) :=
      smooth.contDiffAt.comp (t,x) (sd.prodMk (contDiffAt_fst.prodMk sn))
    have formula : ContDiffAt ℝ ∞ (fun p : P =>
        (((D (dir p.2,p.1,‖p.2‖)).2.1,(D (dir p.2,p.1,‖p.2‖)).2.2 • dir p.2) : P)) (t,x) :=
      sq.snd.fst.prodMk (sq.snd.snd.smul sd)
    apply formula.congr_of_eventuallyEq
    filter_upwards [nb] with p hp
    exact polarMap_ne D p.1 hp

theorem fiber_symm (D : T ≃ₘ[ℝ] T) (fiber : ∀ q, (D q).1=q.1) (q : T) : (D.symm q).1=q.1 := by
  have h := fiber (D.symm q)
  rw [D.apply_symm_apply] at h
  exact h.symm

/-- Lift of a plane-preserving diffeomorphism supported in the open
half-planes to the ambient product. -/
theorem polar_lift (D : T ≃ₘ[ℝ] T) {K : Set T} (compact : IsCompact K)
    (off : ∀ q, q∉K → D q=q) (fiber : ∀ q, (D q).1=q.1) (positive : ∀ q∈K, 0<q.2.2) :
    ∃ Θ : P ≃ₘ[ℝ] P, (∀ p, Θ p=polarMap D p) ∧ (∀ p, Θ.symm p=polarMap D.symm p) ∧
      (∀ q : T, 0<q.2.2 → 0<(D.symm q).2.2) ∧
      ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x) := by
  have preserve := RimIsotopy.supported_mem_iff D off
  have offS (q : T) (hq : q∉K) : D.symm q=q := by
    have h := D.symm_apply_apply q
    rwa [off q hq] at h
  have preserveS (q : T) : D.symm q∈K ↔ q∈K := by
    have h := preserve (D.symm q)
    rw [D.apply_symm_apply] at h
    exact h.symm
  have posD (q : T) (hq : 0<q.2.2) : 0<(D q).2.2 := by
    by_cases mem : q∈K
    · exact positive _ ((preserve q).mpr mem)
    · rwa [off q mem]
  have posS (q : T) (hq : 0<q.2.2) : 0<(D.symm q).2.2 := by
    by_cases mem : q∈K
    · exact positive _ ((preserveS q).mpr mem)
    · rwa [offS q mem]
  have clearance : ∃ η : ℝ, 0<η ∧ ∀ q∈K, η≤q.2.2 := by
    rcases K.eq_empty_or_nonempty with rfl|nonempty
    · exact ⟨1,one_pos,fun q hq => (notMem_empty q hq).elim⟩
    · obtain ⟨q₀,h₀,least⟩ := compact.exists_isMinOn nonempty
        (continuous_snd.snd : Continuous fun q : T => q.2.2).continuousOn
      exact ⟨q₀.2.2,positive q₀ h₀,fun q hq => least hq⟩
  obtain ⟨η,hη,clear⟩ := clearance
  have core (q : T) (hq : q.2.2<η) : D q=q := off q fun mem => (not_lt.mpr (clear q mem)) hq
  have coreS (q : T) (hq : q.2.2<η) : D.symm q=q :=
    offS q fun mem => (not_lt.mpr (clear q mem)) hq
  let Θ : P ≃ₘ[ℝ] P :=
    { toFun := polarMap D
      invFun := polarMap D.symm
      left_inv := polarMap_leftInverse D.symm_apply_apply fiber posD
      right_inv := polarMap_leftInverse D.apply_symm_apply (fiber_symm D fiber) posS
      contMDiff_toFun := (smooth_polarMap D.contDiff hη core).contMDiff
      contMDiff_invFun := (smooth_polarMap D.symm.contDiff hη coreS).contMDiff }
  refine ⟨Θ,fun _ => rfl,fun _ => rfl,posS,η/2,half_pos hη,fun t x near => ?_⟩
  change polarMap D (t,x)=(t,x)
  by_cases zero : x=0
  · subst zero
    exact polarMap_zero D t
  · exact polarMap_fixed D zero (core (dir x,t,‖x‖) (by change ‖x‖<η; linarith))

/-- The slice of a body in the open transverse half-plane of a direction,
in the coordinates of that half-plane. -/
def slice (Ω : Set P) (θ : E) : Set (ℝ × ℝ) := {q | 0<q.2 ∧ (q.1,q.2 • θ)∈Ω}

/-- The plane map of a plane-preserving diffeomorphism. -/
def fiberHomeomorph (D : T ≃ₘ[ℝ] T) (fiber : ∀ q, (D q).1=q.1) (θ : E) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (D (θ,q)).2
  invFun q := (D.symm (θ,q)).2
  left_inv q := by
    have eta : ((θ,(D (θ,q)).2) : T)=D (θ,q) := Prod.ext (fiber (θ,q)).symm rfl
    change (D.symm (θ,(D (θ,q)).2)).2=q
    rw [eta,D.symm_apply_apply]
  right_inv q := by
    have eta : ((θ,(D.symm (θ,q)).2) : T)=D.symm (θ,q) :=
      Prod.ext (fiber_symm D fiber (θ,q)).symm rfl
    change (D (θ,(D.symm (θ,q)).2)).2=q
    rw [eta,D.apply_symm_apply]
  continuous_toFun := (D.continuous.comp (continuous_const.prodMk continuous_id)).snd
  continuous_invFun := (D.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Correction of a rim rounding from an isotopy of arcs. In every
transverse half-plane the slices of the two bodies have their frontier in
the window `N` on the arcs at times zero and one, and contain these arcs,
which therefore lie in the open half-planes.
The arcs form a smooth isotopy of regular embedded arcs, fixed in the two
end collars, with moving parts in `N`. The bodies agree off a compact
subset of `N`, and the first arc encloses nothing. Then a diffeomorphism of
the ambient product carries the first body onto the second. It is the
identity near the axis and at every point whose half-plane coordinates lie
off a compact subset of `N`. -/
theorem arc_rounding_correction {γ : ℝ × E × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {S : ℝ}
    (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, 1 < |s| →
      γ (τ,θ,s)=γ (0,θ,s))
    {N : Set T} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N)
    (positive : ∀ q∈N, 0<q.2.2) {Ω₀ Ω₁ : Set P} {F : Set T} (compactF : IsCompact F)
    (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, γ (0,θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, γ (1,θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (0,θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (1,θ,s)∈slice Ω₁ θ)
    (escape : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, q∉(fun s => γ (0,θ,s)) '' Icc (-S) S →
      ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧
        Disjoint R ((fun s => γ (0,θ,s)) '' Icc (-S) S) ∧ ¬ Bornology.IsBounded R) :
    ∃ (Θ : P ≃ₘ[ℝ] P) (K : Set T), Θ '' Ω₀=Ω₁ ∧ IsCompact K ∧ K⊆N ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ (t : ℝ) (x : E), x≠0 → (dir x,t,‖x‖)∉K → Θ (t,x)=(t,x) := by
  have unit {θ : E} (hθ : θ∈sphere (0:E) 1) : ‖θ‖=1 := mem_sphere_zero_iff_norm.mp hθ
  obtain ⟨D,K,compactK,KN,off,fiber,carry⟩ := arc_isotopy_extension smooth (isCompact_sphere (0:E) 1)
    hS (fun τ hτ θ hθ => embedded τ hτ θ (unit hθ)) (fun τ hτ θ hθ => regular τ hτ θ (unit hθ))
    (fun τ hτ θ hθ => ends τ hτ θ (unit hθ)) openN (fun τ hτ θ hθ => track τ hτ θ (unit hθ))
  obtain ⟨Θ,app,appS,posS,η,hη,axis⟩ := polar_lift D compactK off fiber
    (fun q hq => positive q (KN hq))
  refine ⟨Θ,K,?_,compactK,KN,⟨η,hη,axis⟩,fun t x hx out => ?_⟩
  swap
  · rw [app]
    exact polarMap_fixed D hx (off _ out)
  have plane (θ : E) (hθ : ‖θ‖=1) :
      fiberHomeomorph D fiber θ '' slice Ω₀ θ=slice Ω₁ θ := by
    have hC : θ∈sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr hθ
    apply body_matching (fiberHomeomorph D fiber θ)
      (K:=Prod.snd '' (K ∩ Prod.fst ⁻¹' {θ})) (F:=Prod.snd '' (F ∩ Prod.fst ⁻¹' {θ}))
      (N:={q : ℝ × ℝ | ((θ,q) : T)∈N}) (Γ₀:=(fun s => γ (0,θ,s)) '' Icc (-S) S)
      (Γ₁:=(fun s => γ (1,θ,s)) '' Icc (-S) S)
    · exact (compactK.inter_right (isClosed_singleton.preimage continuous_fst)).image
        continuous_snd
    · exact (compactF.inter_right (isClosed_singleton.preimage continuous_fst)).image
        continuous_snd
    · rintro _ ⟨q,⟨hq,hθ'⟩,rfl⟩
      have eq : q.1=θ := hθ'
      have mem : ((q.1,q.2) : T)∈N := KN hq
      rwa [eq] at mem
    · rintro _ ⟨q,⟨hq,hθ'⟩,rfl⟩
      have eq : q.1=θ := hθ'
      have mem : ((q.1,q.2) : T)∈N := FN hq
      rwa [eq] at mem
    · intro q hq
      have out : ((θ,q) : T)∉K := fun h => hq ⟨(θ,q),⟨h,rfl⟩,rfl⟩
      change (D (θ,q)).2=q
      rw [off _ out]
    · intro q hq
      exact and_congr_right fun h => agree θ hθ q h.le fun hF => hq ⟨(θ,q),⟨hF,rfl⟩,rfl⟩
    · ext q
      constructor
      · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
        exact ⟨s,hs,(congrArg Prod.snd (carry θ hC s hs)).symm⟩
      · rintro ⟨s,hs,rfl⟩
        exact ⟨_,⟨s,hs,rfl⟩,congrArg Prod.snd (carry θ hC s hs)⟩
    · intro q hq fr
      obtain ⟨s,hs,eq⟩ := front₀ θ hθ q hq fr
      exact ⟨s,hs,eq⟩
    · intro q hq fr
      obtain ⟨s,hs,eq⟩ := front₁ θ hθ q hq fr
      exact ⟨s,hs,eq⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact in₀ θ hθ s hs
    · rintro _ ⟨s,hs,rfl⟩
      exact in₁ θ hθ s hs
    · exact escape θ hθ
  have symmIff (p : P) : p∈Ω₁ ↔ Θ.symm p∈Ω₀ := by
    obtain ⟨t,x⟩ := p
    by_cases hx : x=0
    · subst hx
      have fixed : Θ.symm (t,(0:E))=(t,0) := by
        rw [appS]
        exact polarMap_zero _ t
      rw [fixed]
      obtain ⟨θ₀,hθ₀⟩ := exists_norm_eq E zero_le_one
      have h := agree θ₀ hθ₀ (t,0) le_rfl fun hF => lt_irrefl (0:ℝ) (positive _ (FN hF))
      rwa [zero_smul] at h
    · have hθ := norm_dir hx
      have hρ : 0<‖x‖ := norm_pos_iff.mpr hx
      have mem₁ : ((t,x) : P)∈Ω₁ ↔ ((t,‖x‖) : ℝ × ℝ)∈slice Ω₁ (dir x) := by
        change _ ↔ 0<‖x‖ ∧ ((t,‖x‖ • dir x) : P)∈Ω₁
        rw [norm_smul_dir]
        exact ⟨fun h => ⟨hρ,h⟩,fun h => h.2⟩
      have image : ((t,‖x‖) : ℝ × ℝ)∈fiberHomeomorph D fiber (dir x) '' slice Ω₀ (dir x) ↔
          (fiberHomeomorph D fiber (dir x)).symm (t,‖x‖)∈slice Ω₀ (dir x) := by
        constructor
        · rintro ⟨y,hy,eq⟩
          rw [←eq,Homeomorph.symm_apply_apply]
          exact hy
        · intro h
          exact ⟨_,h,Homeomorph.apply_symm_apply _ _⟩
      have value : Θ.symm (t,x)=
          ((D.symm (dir x,t,‖x‖)).2.1,(D.symm (dir x,t,‖x‖)).2.2 • dir x) := by
        rw [appS]
        exact polarMap_ne D.symm t hx
      rw [mem₁,←plane (dir x) hθ,image,value]
      exact ⟨fun h => h.2,fun h => ⟨posS (dir x,t,‖x‖) hρ,h⟩⟩
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [symmIff,Θ.symm_apply_apply]
    exact hy
  · intro hp
    exact ⟨Θ.symm p,(symmIff p).mp hp,Θ.apply_symm_apply p⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
