import ExtendibilityPaper.SectionTen.SphericalCompletion
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Quantum.FiniteSystemRecovery

/-! Entropy and reconstruction on finite-site partitions, and the cap
supported on the exterior of nested LTQO regions. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Matrix LocalPurifiabilityEntropy MarkovTensor

variable {Ω ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W A B C V : Finset Ω}

private abbrev entOn (ρ : QState (Basis H W)) {S : Finset Ω} (h : S ⊆ W) :=
  entropy (restrictState h ρ)

private theorem complementary_entropies (ψ : QState (Basis H W)) (hp : IsPure ψ)
    (hd : Disjoint A B) (hw : A ∪ B = W) (ha : A ⊆ W) (hb : B ⊆ W) :
    entOn ψ ha = entOn ψ hb := by
  subst W
  let s := (QChannel.reindex (unionSplit hd)).mapState ψ
  have h := (hp.relabel (unionSplit hd)).entropy_complementary
  have he : discardLeftChannel.mapState s = (QChannel.traceLeft _ _).mapState s :=
    QState.ext (QChannel.traceLeft_apply s.val).symm
  change entropy (discardRightChannel.mapState s) = entropy (discardLeftChannel.mapState s) at h
  rw [he] at h
  rw [entOn, entOn, restrictState_union_left hd, restrictState_union_right hd]
  exact h

private theorem purifiable_iff_entropies (hd : Disjoint V A) (hVA : V ∪ A ⊆ W)
    (ψ : QState (Basis H W)) :
    LocallyPurifiable ((QChannel.reindex (unionSplit hd)).mapState (restrictState hVA ψ)) ↔
      entOn ψ hVA + entOn ψ (Finset.subset_union_right.trans hVA) =
        entOn ψ (Finset.subset_union_left.trans hVA) := by
  rw [locallyPurifiable_iff_a0]
  unfold a0Defect purifiabilityMarginal
  rw [← restrictState_union_right hd, ← restrictState_union_left hd, restrictState_trans,
    restrictState_trans, sub_eq_zero]
  exact congrArg (fun q => q + _ = _) (entropy_relabel (unionSplit hd) (restrictState hVA ψ))
    |> Iff.of_eq

private theorem ltqo_entropies [Fintype ι] (K : LocalHamiltonian H ι)
    {Z S D : Finset Ω} (hd : Disjoint D S) (hZ : D ∪ S = Z)
    (hSZ : S ⊆ Z) (hzW : Z ⊆ W) (hdW : D ⊆ W) (ψ : QState (Basis H W))
    (ltq : K.LTQO hSZ) (hz : K.ZeroEnergy (restrictState hzW ψ)) :
    entOn ψ hzW + entOn ψ (hSZ.trans hzW) = entOn ψ hdW := by
  subst Z
  exact (purifiable_iff_entropies hd hzW ψ).mp
    (LocalHamiltonian.LTQO.locallyPurifiable K hd ltq _ hz)

private theorem fixed_of_entropies {Z S D : Finset Ω} (hd : Disjoint D S) (hZ : D ∪ S = Z)
    (hZW : Z ⊆ W) (hSW : S ⊆ W) (hDW : D ⊆ W) (hSZ : S ⊆ Z)
    (ψ : QState (Basis H W))
    (he : entOn ψ hZW + entOn ψ hSW = entOn ψ hDW)
    {τ : QState (Basis H Z)} (hs : τ.SupportedBy (restrictState hZW ψ)) :
    restrictState hSZ τ = restrictState hSW ψ := by
  subst Z
  have hp := (purifiable_iff_entropies hd hZW ψ).mpr he
  have h := (locallyPurifiable_iff_fixedSupportedMarginal _).mp hp _
    (LocalHamiltonian.supported_map (QChannel.reindex (unionSplit hd)) hs)
  rw [← restrictState_trans hZW hSZ, restrictState_union_right hd, restrictState_union_right hd]
  exact h

private theorem unique_of_overlapping_marginals {L S R : Finset Ω}
    (hSR : Disjoint S R) (hL : Disjoint L (S ∪ R)) (hw : L ∪ (S ∪ R) = W)
    (hSRW : S ∪ R ⊆ W) (hLSW : L ∪ S ⊆ W) (hRW : R ⊆ W) (hSW : S ⊆ W)
    (ψ ρ : QState (Basis H W))
    (he : entOn ψ hSRW + entOn ψ hRW = entOn ψ hSW)
    (hm : restrictState hSRW ρ = restrictState hSRW ψ)
    (hi : restrictState hLSW ρ = restrictState hLSW ψ) : ρ = ψ := by
  subst W
  let e := unionSplit (H := H) hSR
  let g := unionSplit (H := H) hL
  let lift (τ : QState (Basis H (L ∪ (S ∪ R)))) :=
    ((QChannel.reindex e).ancilla (Basis H L)).mapState ((QChannel.reindex g).mapState τ)
  have marg (τ : QState (Basis H (L ∪ (S ∪ R)))) :
      partialTraceLeft (lift τ).val = ((QChannel.reindex e).mapState (restrictState hSRW τ)).val := by
    change partialTraceLeft (((QChannel.reindex e).ancilla _).toLinearMap _) = _
    rw [ancilla_traceLeft]
    exact congrArg (QChannel.reindex e).toLinearMap (restriction_union_right hL τ.val).symm
  have hq : (QChannel.traceRight (Basis H S) (Basis H R)).comp (QChannel.reindex e) =
      restriction (H := H) (Finset.subset_union_left : S ⊆ S ∪ R) := by
    apply QChannel.ext
    apply LinearMap.ext
    intro Z
    exact (restriction_union_left hSR Z).symm
  have observe (τ : QState (Basis H (L ∪ (S ∪ R)))) :
      ((QChannel.traceRight (Basis H S) (Basis H R)).ancilla (Basis H L)).mapState (lift τ) =
        (QChannel.reindex (unionSplit (hL.mono_right Finset.subset_union_left))).mapState
          (restrictState hLSW τ) := by
    dsimp only [lift]
    rw [← QChannel.mapState_ancilla_comp, hq]
    exact QState.ext (restriction_union_subregion hL Finset.subset_union_left τ.val).symm
  have hp := (purifiable_iff_entropies hSR hSRW ψ).mpr he
  have out := LocallyRecoverable.outputs_eq hp (lift ρ) (lift ψ)
    ((marg ρ).trans (congrArg (fun s => ((QChannel.reindex e).mapState s).val) hm)) (marg ψ)
    (by rw [observe, observe, hi])
  have eqLift : lift ρ = lift ψ := by
    apply QState.ext
    simpa only [QChannel.mapState, QChannel.ancilla, QChannel.id, idTensorMapLM_id,
      LinearMap.id_apply] using congrArg QState.val out
  have eqG := congrArg (((QChannel.reindex e.symm).ancilla (Basis H L)).mapState) eqLift
  have gg : (QChannel.reindex g).mapState ρ = (QChannel.reindex g).mapState ψ := by
    simpa only [lift, QChannel.reindex_ancilla_symm_mapState] using eqG
  exact QState.ext (reindex_injective _ (congrArg QState.val gg))

private theorem agree_region_congr {U V W : Finset Ω} (h : U = V) {hu : U ⊆ W} {hv : V ⊆ W}
    {ρ τ : QState (Basis H W)} (he : restrictState hu ρ = restrictState hu τ) :
    restrictState hv ρ = restrictState hv τ := by
  subst V
  exact he

local macro "region_sets" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_union, Finset.mem_sdiff] at * <;> grind))

/-- Finite-region version of `prop:nested_ltqo_sphere_completion`. Choose
a finite exterior `B` purifying a ground state on the third nested region
`A`. The new cap is the support projection of the exterior marginal of
that purification. Three nested LTQO tests suffice once that reference is
chosen; the fourth test in the paper fixes its physical marginal. -/
theorem nested_ltqo_spherical_completion [Fintype ι] (K : LocalHamiltonian H ι)
    {A₀ A₁ A₂ A B : Finset Ω} (hd : Disjoint B A)
    (h₀ : A₀ ⊆ A₁) (h₁ : A₁ ⊆ A₂) (h₂ : A₂ ⊆ A)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (ψ : QState (Basis H (B ∪ A))) (hp : IsPure ψ)
    (hz : K.ZeroEnergy (restrictState Finset.subset_union_right ψ)) :
    ∃ c : K.SphericalCompletion A B (A \ A₀),
      (K.addCap A (B ∪ (A \ A₀)) c.cap c.cap_projection).ZeroEnergy ψ ∧
      (K.addCap A (B ∪ (A \ A₀)) c.cap c.cap_projection).LTQO
        (show B ∪ (A \ A₁) ⊆ B ∪ (A \ A₀) by region_sets) := by
  let out (I : Finset Ω) := B ∪ (A \ I)
  have allout (I : Finset Ω) : out I ⊆ B ∪ A := by dsimp [out]; region_sets
  have dual (I J : Finset Ω) (hIJ : I ⊆ J) (hJA : J ⊆ A) (hq : K.LTQO hIJ) :
      entOn ψ (allout I) + entOn ψ (allout J) =
        entOn ψ (show J \ I ⊆ B ∪ A by region_sets) := by
    have hJW : J ⊆ B ∪ A := by region_sets
    have hIW := hIJ.trans hJW
    have hzJ : K.ZeroEnergy (restrictState hJW ψ) := by
      simpa only [restrictState_trans] using LocalHamiltonian.ZeroEnergy.restrict K hz hJA
    have eqn := ltqo_entropies K (D := J \ I) (by region_sets) (by region_sets)
      hIJ hJW (by region_sets) ψ hq hzJ
    have eI := complementary_entropies ψ hp (A := I) (B := out I)
      (by dsimp [out]; region_sets) (by dsimp [out]; region_sets) hIW (allout I)
    have eJ := complementary_entropies ψ hp (A := J) (B := out J)
      (by dsimp [out]; region_sets) (by dsimp [out]; region_sets) hJW (allout J)
    rw [← eI, ← eJ, add_comm]
    exact eqn
  let ω := restrictState (allout A₀) ψ
  let P := ω.positive.supportProj
  have hP : IsStarProjection P :=
    isStarProjection_iff'.mpr ⟨ω.positive.supportProj_idem, ω.positive.supportProj_isHermitian.eq⟩
  have fixed (τ : QState (Basis H (out A₀))) (hs : τ.SupportedBy ω) :
      restrictState (show out A₁ ⊆ out A₀ by dsimp [out]; region_sets) τ =
        restrictState (allout A₁) ψ :=
    fixed_of_entropies (D := A₁ \ A₀) (by dsimp [out]; region_sets)
      (by dsimp [out]; region_sets) (allout A₀) (allout A₁) (by region_sets)
      (by dsimp [out]; region_sets) ψ (dual _ _ h₀ (h₁.trans h₂) q₀) hs
  have hzψ : (K.addCap A (out A₀) P hP).ZeroEnergy ψ :=
    (K.addCap_zeroEnergy_iff Finset.subset_union_right (allout A₀) P hP ψ).mpr
      ⟨hz, ω.positive.supportProj_mul_self⟩
  have unique (ρ : QState (Basis H (B ∪ A))) (hρ : (K.addCap A (out A₀) P hP).ZeroEnergy ρ) :
      ρ = ψ := by
    obtain ⟨hK, hcap⟩ :=
      (K.addCap_zeroEnergy_iff Finset.subset_union_right (allout A₀) P hP ρ).mp hρ
    have hf := fixed (restrictState (allout A₀) ρ) hcap
    rw [restrictState_trans] at hf
    have hext : A₂ \ A₁ ∪ out A₂ = out A₁ := by dsimp [out]; region_sets
    have hinner : A₁ ∪ (A₂ \ A₁) = A₂ := by region_sets
    apply unique_of_overlapping_marginals (L := A₁) (S := A₂ \ A₁) (R := out A₂)
      (by dsimp [out]; region_sets) (by dsimp [out]; region_sets)
      (by dsimp [out]; region_sets) (by dsimp [out]; region_sets) (by region_sets)
      (allout A₂) (by region_sets) ψ ρ
    · simpa only [hext] using dual _ _ h₁ h₂ q₁
    · exact agree_region_congr hext.symm hf
    · have hi := q₂ _ _ hK hz
      rw [restrictState_trans, restrictState_trans] at hi
      exact agree_region_congr hinner.symm hi
  let c : K.SphericalCompletion A B (A \ A₀) :=
    ⟨hd, Finset.sdiff_subset, P, hP, ψ, hzψ, unique⟩
  refine ⟨c, hzψ, ?_⟩
  intro ρ τ hρ hτ
  have supported (σ : QState (Basis H (out A₀))) (hs : (K.addCap A (out A₀) P hP).ZeroEnergy σ) :
      σ.SupportedBy ω := by
    have hh := hs none (Finset.Subset.refl (out A₀))
    change P * (restrictState (Finset.Subset.refl (out A₀)) σ).val =
        (restrictState (Finset.Subset.refl (out A₀)) σ).val at hh
    change P * σ.val = σ.val
    rw [restrictState_self] at hh
    exact hh
  exact (fixed ρ (supported ρ hρ)).trans (fixed τ (supported τ hτ)).symm

end ExtendibilityPaper.SectionTen
