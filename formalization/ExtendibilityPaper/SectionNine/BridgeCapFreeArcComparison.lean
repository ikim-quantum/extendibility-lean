import ExtendibilityPaper.SectionNine.BridgeCapRimArcRounding
import ExtendibilityPaper.SectionNine.BridgeCapFreeArcBridge

/-! Rim roundings compared without an isotopy.

`arc_rounding_correction` and `disk_of_arc_isotopy` use the isotopy of arcs
only through the plane-preserving diffeomorphism which it produces. They
are restated here for two arc families which are linked, that is, related
by any plane-preserving diffeomorphism supported in a compact subset of the
window. The first arcs are regular embedded arcs, and nothing else is
assumed about them, since every such arc encloses nothing.

Linked families can be composed, so a rounding may be reached from another
one in several steps of different kinds, with no body in between. As one
case, two roundings whose arcs are each transverse to their own direction
in every transverse half-plane are compared with both end collars fixed,
no isotopy and no common direction being given.

This does not compare two arbitrary regular embedded arcs with both end
collars fixed. That statement needs that such arcs are isotopic with fixed
ends, in families over the directions of the half-planes, and it is not
proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace

namespace RimArc

/-- An arc of a smooth family which is injective with nonvanishing
velocity on the compact interval encloses nothing. -/
theorem escapes_of_regular_plane_arc {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) (θ : Λ) {a b : ℝ}
    (embedded : InjOn (fun s => α (θ,s)) (Icc a b))
    (regular : ∀ s∈Icc a b, fderiv ℝ α (θ,s) (0,1)≠0) :
    Escapes ((fun s => α (θ,s)) '' Icc a b) := by
  have curve : ContDiff ℝ ∞ (fun s => α (θ,s)) :=
    smooth.comp (contDiff_const.prodMk contDiff_id)
  apply escapes_of_regular_arc curve embedded
  intro s hs
  rw [(hasDerivAt_plain smooth θ s).deriv]
  exact regular s hs

/-- An arc with positive derivative along a functional is a regular
embedded arc. -/
theorem regular_of_direction {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {α : Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ α) {S : ℝ} (θ : Λ)
    (direction : ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S, 0<l (fderiv ℝ α (θ,s) (0,1))) :
    InjOn (fun s => α (θ,s)) (Icc (-S) S) ∧ ∀ s∈Icc (-S) S, fderiv ℝ α (θ,s) (0,1)≠0 := by
  obtain ⟨l,hl⟩ := direction
  constructor
  · intro u hu v hv eq
    have same : α (θ,u)=α (θ,v) := eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := lt_of_direction smooth θ l hl hu hv lt
      rw [same,sub_self,map_zero] at h
      exact lt_irrefl _ h
    · have h := lt_of_direction smooth θ l hl hv hu gt
      rw [same,sub_self,map_zero] at h
      exact lt_irrefl _ h
  · intro s hs zero
    have h := hl s hs
    rw [zero,map_zero] at h
    exact lt_irrefl _ h

section Polar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Classical
local notation "P" => ℝ × E
local notation "T" => E × ℝ × ℝ
variable [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] in
/-- Correction of a rim rounding from linked arcs. In every transverse
half-plane the slices of the two bodies have their frontier in the window
`N` on the arcs of `α` and of `β`, and contain these arcs. The two arc
families are linked in `N`, the bodies agree off a compact subset of `N`,
and the arcs of `α` enclose nothing. Then a diffeomorphism of the ambient
product carries the first body onto the second. It is the identity near
the axis and at every point whose half-plane coordinates lie off a compact
subset of `N`. No isotopy of arcs is given. -/
theorem rounding_correction_of_linked {α β : E × ℝ → ℝ × ℝ} {S : ℝ} {N : Set T}
    (linked : ArcLinked (sphere (0:E) 1) (Icc (-S) S) N α β)
    (positive : ∀ q∈N, 0<q.2.2) {Ω₀ Ω₁ : Set P} {F : Set T} (compactF : IsCompact F)
    (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, α (θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, β (θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, α (θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, β (θ,s)∈slice Ω₁ θ)
    (escape : ∀ θ : E, ‖θ‖=1 → Escapes ((fun s => α (θ,s)) '' Icc (-S) S)) :
    ∃ (Θ : P ≃ₘ[ℝ] P) (K : Set T), Θ '' Ω₀=Ω₁ ∧ IsCompact K ∧ K⊆N ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ (t : ℝ) (x : E), x≠0 → (dir x,t,‖x‖)∉K → Θ (t,x)=(t,x) := by
  obtain ⟨D,K,compactK,KN,off,fiber,carry⟩ := linked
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
      (N:={q : ℝ × ℝ | ((θ,q) : T)∈N}) (Γ₀:=(fun s => α (θ,s)) '' Icc (-S) S)
      (Γ₁:=(fun s => β (θ,s)) '' Icc (-S) S)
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

end Polar

variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)
local notation "T" => Ambient m × ℝ × ℝ
variable [NeZero m]

/-- The original-to-corrected implication from linked arcs. The first body
is a boundary-local rounding in the fixed coordinates, bounded in the
window of every transverse half-plane by a regular embedded arc of `α`.
The second body is bounded there by the arc of `β`, and the two arc
families are linked in the window, which lies inside the two seam bands.
Then the conclusion of `disk_of_arc_isotopy` holds. No isotopy of arcs is
given, and nothing is assumed about the arcs of `α` beyond regularity and
embeddedness. -/
theorem disk_of_arc_linked (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ} (hd : 0<δ)
    (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω₀)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x)
    {α β : E × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) {S : ℝ}
    (embedded : ∀ θ : E, ‖θ‖=1 → InjOn (fun s => α (θ,s)) (Icc (-S) S))
    (regular : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, fderiv ℝ α (θ,s) (0,1)≠0)
    {N : Set T} (linked : ArcLinked (sphere (0:E) 1) (Icc (-S) S) N α β)
    (positive : ∀ q∈N, 0<q.2.2) (inBand : ∀ q∈N, abs (|q.2.1|-3)<δ)
    {F : Set T} (compactF : IsCompact F) (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, α (θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, β (θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, α (θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, β (θ,s)∈slice Ω₁ θ) :
    (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
    IsCompact Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₁ ↔ (t,x)∈handleBody m)) ∧
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier Ω₁ → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Ω₁ ↔ φ z≤0)) ∧
        0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2)) := by
  obtain ⟨Θ,K,image,-,KN,⟨η,hη,axis⟩,fixed⟩ := rounding_correction_of_linked linked positive
    compactF FN agree front₀ front₁ in₀ in₁
    fun θ hθ => escapes_of_regular_plane_arc sα θ (embedded θ hθ) (regular θ hθ)
  subst image
  have band (t : ℝ) (x : E) (far : δ≤abs (|t|-3)) : Θ (t,x)=(t,x) := by
    by_cases zero : x=0
    · subst zero
      exact axis t 0 (by rw [norm_zero]; exact hη.le)
    · exact fixed t x zero fun mem => (not_lt.mpr far) (inBand _ (KN mem))
  refine ⟨disk_of_supported_image Θ rfl band ⟨η,hη,axis⟩
    (disk_of_boundary_local_rounding Ω₀ compact hd small outside center boundary),
    compact.image Θ.continuous,fun t x far => ?_,Θ,rfl,band,⟨η,hη,axis⟩,
    corrected_boundary_of_image Θ hd band boundary⟩
  rw [←outside t x far]
  constructor
  · rintro ⟨y,hy,eq⟩
    have same : y=(t,x) := Θ.injective (eq.trans (band t x far).symm)
    exact same ▸ hy
  · intro h
    exact ⟨(t,x),h,band t x far⟩

/-- The original-to-corrected implication for arcs transverse to their own
directions. The first body is a boundary-local rounding whose slices are
bounded in the window by the arcs `α`, and the slices of the second body
are bounded by the arcs `β`. The arcs agree in the end collars
`c ≤ |s| ≤ S`. In every transverse half-plane the arc of `α` is transverse
to the level lines of some functional, and the arc of `β` to those of
another one. The two functionals are not related, are not oriented, and may
depend on the half-plane in any way. Then the conclusion of
`disk_of_arc_isotopy` holds. No isotopy, no common direction and no escape
hypothesis is given. The window contains the segments from the first arcs
to their bridges and from the bridges to the second arcs. -/
theorem disk_of_transverse_arcs (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ} (hd : 0<δ)
    (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω₀)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x)
    {α β : E × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β) {S : ℝ} (hS : 1≤S)
    {c : ℝ} (pos : 0<c) (hc : c<1)
    (transα : ∀ θ : E, ‖θ‖=1 → ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      l (fderiv ℝ α (θ,s) (0,1))≠0)
    (transβ : ∀ θ : E, ‖θ‖=1 → ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      l (fderiv ℝ β (θ,s) (0,1))≠0)
    (ends : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, c≤|s| → α (θ,s)=β (θ,s))
    {N : Set T} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1,
      (θ,(1-τ) • α (θ,s)+τ • bridge c α (θ,s))∈N ∧
      (θ,(1-τ) • bridge c α (θ,s)+τ • β (θ,s))∈N)
    (positive : ∀ q∈N, 0<q.2.2) (inBand : ∀ q∈N, abs (|q.2.1|-3)<δ)
    {F : Set T} (compactF : IsCompact F) (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, α (θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, β (θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, α (θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, β (θ,s)∈slice Ω₁ θ) :
    (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
    IsCompact Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₁ ↔ (t,x)∈handleBody m)) ∧
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier Ω₁ → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Ω₁ ↔ φ z≤0)) ∧
        0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2)) := by
  have unit {θ : E} (hθ : θ∈sphere (0:E) 1) : ‖θ‖=1 := mem_sphere_zero_iff_norm.mp hθ
  have linked : ArcLinked (sphere (0:E) 1) (Icc (-S) S) N α β :=
    ArcLinked.of_transverse sα sβ (isCompact_sphere (0:E) 1) hS pos hc
      (fun θ hθ => transα θ (unit hθ)) (fun θ hθ => transβ θ (unit hθ))
      (fun θ hθ => ends θ (unit hθ)) openN (fun τ hτ θ hθ => track τ hτ θ (unit hθ))
  have reg (θ : E) (hθ : ‖θ‖=1) :=
    regular_of_direction sα θ (exists_direction_of_transverse sα θ (transα θ hθ))
  exact disk_of_arc_linked Ω₀ Ω₁ compact hd small outside center boundary sα
    (fun θ hθ => (reg θ hθ).1) (fun θ hθ => (reg θ hθ).2) linked positive inBand compactF FN
    agree front₀ front₁ in₀ in₁

end RimArc
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
