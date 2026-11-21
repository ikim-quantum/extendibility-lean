import ExtendibilityPaper.SectionNine.BridgeCapRimArcPlane

/-! The ambient deformation following an isotopy of arcs.

`arc_isotopy_extension` carries the arcs at time zero to the arcs at time
one. Applied with the time of the isotopy as an additional parameter of the
family, over the compact set of times in the unit interval, it gives one
diffeomorphism of the product of the time axis, the parameter space and the
plane, preserving the time and the parameter. Its restriction to each time
is a diffeomorphism of the planes carrying the arcs at time zero to the
arcs at that time, and these depend smoothly on the time together with
their inverses. After composition with the inverse of the restriction to
time zero the deformation starts at the identity. Every time acts as the
identity off one compact subset of the given neighborhood of the moving
parts. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The isotopy run up to a variable time, as an isotopy of a family with
the final time as an additional parameter. -/
def timed (γ : ℝ × Λ × ℝ → ℝ × ℝ) (q : ℝ × (ℝ × Λ) × ℝ) : ℝ × ℝ :=
  γ (q.1*q.2.1.1,q.2.1.2,q.2.2)

omit [FiniteDimensional ℝ Λ] in
theorem smooth_timed {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (timed γ) :=
  smooth.comp ((contDiff_fst.mul contDiff_snd.fst.fst).prodMk
    (contDiff_snd.fst.snd.prodMk contDiff_snd.snd))

omit [FiniteDimensional ℝ Λ] in
theorem velocity_timed {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) (τ u : ℝ) (θ : Λ)
    (s : ℝ) : velocity (timed γ) (τ,(u,θ),s)=velocity γ (τ*u,θ,s) :=
  (hasDerivAt_arc (smooth_timed smooth) τ (u,θ) s).unique (hasDerivAt_arc smooth (τ*u) θ s)

/-- The supported ambient deformation of a family of regular embedded arcs,
fixed in the two end collars. A single diffeomorphism of the product of the
time axis, the parameter space and the plane preserves time and parameter,
is the identity at time zero, carries the arc at time zero to the arc at
every time `u` of the unit interval, and at every time is the identity off
one compact subset `K` of the neighborhood `N` of the moving parts. -/
theorem arc_ambient_deformation {γ : ℝ × Λ × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {C : Set Λ}
    (compact : IsCompact C) {S : ℝ} (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, 1 < |s| → γ (τ,θ,s)=γ (0,θ,s))
    {N : Set (Λ × ℝ × ℝ)} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N) :
    ∃ (Φ : ((ℝ × Λ) × ℝ × ℝ) ≃ₘ[ℝ] ((ℝ × Λ) × ℝ × ℝ)) (K : Set (Λ × ℝ × ℝ)),
      IsCompact K ∧ K⊆N ∧ (∀ x, (Φ x).1=x.1) ∧
      (∀ (u : ℝ) (θ : Λ) (q : ℝ × ℝ), (θ,q)∉K → Φ ((u,θ),q)=((u,θ),q)) ∧
      (∀ (θ : Λ) (q : ℝ × ℝ), Φ ((0,θ),q)=((0,θ),q)) ∧
      ∀ u∈Icc (0:ℝ) 1, ∀ θ∈C, ∀ s∈Icc (-S) S, Φ ((u,θ),γ (0,θ,s))=((u,θ),γ (u,θ,s)) := by
  have inside {τ u : ℝ} (hτ : τ∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) : τ*u∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hτ.1 hu.1,(mul_le_mul hτ.2 hu.2 hu.1 zero_le_one).trans (by norm_num)⟩
  let proj (x : (ℝ × Λ) × ℝ × ℝ) : Λ × ℝ × ℝ := (x.1.2,x.2)
  have cproj : Continuous proj := continuous_fst.snd.prodMk continuous_snd
  obtain ⟨D,K',compactK,sub,off,fiber,carry⟩ := arc_isotopy_extension (smooth_timed smooth)
    (C:=Icc (0:ℝ) 1 ×ˢ C) (isCompact_Icc.prod compact) hS
    (by
      rintro τ hτ ⟨u,θ⟩ ⟨hu,hθ⟩
      exact embedded (τ*u) (inside hτ hu) θ hθ)
    (by
      rintro τ hτ ⟨u,θ⟩ ⟨hu,hθ⟩ s hs
      rw [velocity_timed smooth]
      exact regular (τ*u) (inside hτ hu) θ hθ s hs)
    (by
      rintro τ hτ ⟨u,θ⟩ ⟨hu,hθ⟩ s hs far
      change γ (τ*u,θ,s)=γ (0*u,θ,s)
      rw [zero_mul]
      exact ends (τ*u) (inside hτ hu) θ hθ s hs far)
    (N:=proj ⁻¹' N) (openN.preimage cproj)
    (by
      rintro τ hτ ⟨u,θ⟩ ⟨hu,hθ⟩ s hs
      exact track (τ*u) (inside hτ hu) θ hθ s hs)
  have offS (x : (ℝ × Λ) × ℝ × ℝ) (hx : x∉K') : D.symm x=x := by
    have h := D.symm_apply_apply x
    rwa [off x hx] at h
  have fiberS (x : (ℝ × Λ) × ℝ × ℝ) : (D.symm x).1=x.1 := by
    have h := fiber (D.symm x)
    rw [D.apply_symm_apply] at h
    exact h.symm
  have etaD (p : ℝ × Λ) (q : ℝ × ℝ) : ((p,(D (p,q)).2) : (ℝ × Λ) × ℝ × ℝ)=D (p,q) :=
    Prod.ext (fiber (p,q)).symm rfl
  have etaS (p : ℝ × Λ) (q : ℝ × ℝ) : ((p,(D.symm (p,q)).2) : (ℝ × Λ) × ℝ × ℝ)=D.symm (p,q) :=
    Prod.ext (fiberS (p,q)).symm rfl
  have base : ContDiff ℝ ∞ (fun x : (ℝ × Λ) × ℝ × ℝ => (((0:ℝ),x.1.2),x.2)) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  let R : ((ℝ × Λ) × ℝ × ℝ) ≃ₘ[ℝ] ((ℝ × Λ) × ℝ × ℝ) :=
    { toFun := fun x => (x.1,(D ((0,x.1.2),x.2)).2)
      invFun := fun x => (x.1,(D.symm ((0,x.1.2),x.2)).2)
      left_inv := fun x => by
        change (x.1,(D.symm ((0,x.1.2),(D ((0,x.1.2),x.2)).2)).2)=x
        rw [etaD,D.symm_apply_apply]
      right_inv := fun x => by
        change (x.1,(D ((0,x.1.2),(D.symm ((0,x.1.2),x.2)).2)).2)=x
        rw [etaS,D.apply_symm_apply]
      contMDiff_toFun := (contDiff_fst.prodMk (D.contDiff.comp base).snd).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (D.symm.contDiff.comp base).snd).contMDiff }
  have Rsymm (x : (ℝ × Λ) × ℝ × ℝ) : R.symm x=(x.1,(D.symm ((0,x.1.2),x.2)).2) := rfl
  have value (u : ℝ) (θ : Λ) (q : ℝ × ℝ) :
      (R.symm.trans D) ((u,θ),q)=D ((u,θ),(D.symm ((0,θ),q)).2) := rfl
  refine ⟨R.symm.trans D,proj '' K',compactK.image cproj,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact sub hx
  · rintro ⟨⟨u,θ⟩,q⟩
    rw [value,fiber]
  · intro u θ q out
    have away (v : ℝ) : (((v,θ),q) : (ℝ × Λ) × ℝ × ℝ)∉K' := fun h => out ⟨_,h,rfl⟩
    rw [value,offS _ (away 0),off _ (away u)]
  · intro θ q
    rw [value,etaS,D.apply_symm_apply]
  · intro u hu θ hθ s hs
    have zeroIn : (0:ℝ)∈Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have start := carry (0,θ) ⟨zeroIn,hθ⟩ s hs
    have fixed : D ((0,θ),γ (0,θ,s))=((0,θ),γ (0,θ,s)) := by
      have h : D ((0,θ),γ (0*0,θ,s))=((0,θ),γ (1*0,θ,s)) := start
      rwa [zero_mul,mul_zero] at h
    have back : D.symm ((0,θ),γ (0,θ,s))=((0,θ),γ (0,θ,s)) := by
      have h := D.symm_apply_apply ((0,θ),γ (0,θ,s))
      rwa [fixed] at h
    have move : D ((u,θ),γ (0*u,θ,s))=((u,θ),γ (1*u,θ,s)) := carry (u,θ) ⟨hu,hθ⟩ s hs
    rw [zero_mul,one_mul] at move
    rw [value,back]
    exact move

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
