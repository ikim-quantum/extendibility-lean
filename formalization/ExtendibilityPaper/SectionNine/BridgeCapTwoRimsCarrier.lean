import ExtendibilityPaper.SectionNine.BridgeCapRimArcPolar

/-! Correction of a body from a plane-preserving carrier.

`arc_rounding_correction` treats one arc in every transverse half-plane and
produces its own plane maps. Here the plane-preserving diffeomorphism is
given, with its compact support in a window on which the radius is positive,
and the curves bounding the two bodies in the window are arbitrary sets in
each half-plane, for instance unions of several arcs. If the plane maps
carry the first curves onto the second, the bodies agree off a compact
subset of the window, and the first curve of every half-plane encloses
nothing, then the lift of the carrier to the ambient space carries the
first body onto the second. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
local notation "P" => ℝ × E
local notation "T" => E × ℝ × ℝ

/-- Lift of a carrier to a correction of bodies. -/
theorem rounding_correction_of_carrier (D : T ≃ₘ[ℝ] T) {K N F : Set T} (compactK : IsCompact K)
    (KN : K⊆N) (off : ∀ x, x∉K → D x=x) (fiber : ∀ x, (D x).1=x.1)
    (positive : ∀ q∈N, 0<q.2.2) {Ω₀ Ω₁ : Set P} (compactF : IsCompact F) (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    {Γ₀ Γ₁ : E → Set (ℝ × ℝ)}
    (carry : ∀ θ : E, ‖θ‖=1 → (fun q : ℝ × ℝ => (D (θ,q)).2) '' Γ₀ θ=Γ₁ θ)
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) → q∈Γ₀ θ)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) → q∈Γ₁ θ)
    (in₀ : ∀ θ : E, ‖θ‖=1 → Γ₀ θ⊆slice Ω₀ θ) (in₁ : ∀ θ : E, ‖θ‖=1 → Γ₁ θ⊆slice Ω₁ θ)
    (escape : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, q∉Γ₀ θ →
      ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧ Disjoint R (Γ₀ θ) ∧
        ¬ Bornology.IsBounded R) :
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω₁ ∧ (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ (t : ℝ) (x : E), x≠0 → (dir x,t,‖x‖)∉K → Θ (t,x)=(t,x) := by
  obtain ⟨Θ,app,appS,posS,η,hη,axis⟩ := polar_lift D compactK off fiber
    (fun q hq => positive q (KN hq))
  refine ⟨Θ,?_,⟨η,hη,axis⟩,fun t x hx out => ?_⟩
  swap
  · rw [app]
    exact polarMap_fixed D hx (off _ out)
  have plane (θ : E) (hθ : ‖θ‖=1) :
      fiberHomeomorph D fiber θ '' slice Ω₀ θ=slice Ω₁ θ := by
    apply body_matching (fiberHomeomorph D fiber θ)
      (K:=Prod.snd '' (K ∩ Prod.fst ⁻¹' {θ})) (F:=Prod.snd '' (F ∩ Prod.fst ⁻¹' {θ}))
      (N:={q : ℝ × ℝ | ((θ,q) : T)∈N}) (Γ₀:=Γ₀ θ) (Γ₁:=Γ₁ θ)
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
    · exact carry θ hθ
    · exact front₀ θ hθ
    · exact front₁ θ hθ
    · exact in₀ θ hθ
    · exact in₁ θ hθ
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
