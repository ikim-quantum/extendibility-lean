import ExtendibilityPaper.SectionTen.PurificationChoice

/-! The two complementary-region implications in Section 10. The radii in
the manuscript supply the finite-set inclusions and local-term cover used
here. The exterior of the collar is an actual physical register. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Matrix LocalPurifiabilityEntropy

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)
variable {Y O M C W X : Finset Ω}

private abbrev keepExterior {S T : Finset Ω} (Y : Finset Ω) (h : S ⊆ T) :
    Y ∪ S ⊆ Y ∪ T := Finset.union_subset_union (Finset.Subset.refl Y) h

private abbrev separate {Y S : Finset Ω} (hd : Disjoint Y S)
    (ρ : QState (Basis H (Y ∪ S))) : QState (Basis H Y × Basis H S) :=
  (QChannel.reindex (unionSplit hd)).mapState ρ

private theorem separate_injective {Y S : Finset Ω} (hd : Disjoint Y S) :
    Function.Injective (separate (H := H) hd) := by
  intro ρ τ h
  exact QState.ext (reindex_injective _ (congrArg QState.val h))

private theorem separate_restrict {S T : Finset Ω} (hd : Disjoint Y T) (h : S ⊆ T)
    (ρ : QState (Basis H (Y ∪ T))) :
    separate (hd.mono_right h) (restrictState (keepExterior Y h) ρ) =
      readWith (Basis H Y) h (separate hd ρ) :=
  QState.ext (restriction_union_subregion hd h ρ.val)

/-- Express the spherical test in site coordinates when its purifying
system is a physical exterior `Y`. -/
theorem sphericalAt_iff_exterior (hd : Disjoint Y W) (hOC : O ⊆ C)
    (hMC : M ⊆ C) (hCW : C ⊆ W) (ψ : QState (Basis H (Y ∪ W))) :
    SphericalAt K hOC hMC hCW (separate hd ψ) ↔
      ∀ σ : QState (Basis H (Y ∪ C)),
        K.ZeroEnergy (restrictState Finset.subset_union_right σ) →
        restrictState (keepExterior Y hOC) σ = restrictState (keepExterior Y (hOC.trans hCW)) ψ →
        restrictState (keepExterior Y hMC) σ = restrictState (keepExterior Y (hMC.trans hCW)) ψ := by
  have hc := hd.mono_right hCW
  constructor
  · intro h σ hz he
    have hz' := (restrictState_union_right hc σ) ▸ hz
    apply separate_injective (H := H) (hc.mono_right hMC)
    rw [separate_restrict hc hMC, separate_restrict hd (hMC.trans hCW)]
    apply h (separate hc σ) hz'
    rw [← separate_restrict hc hOC, ← separate_restrict hd (hOC.trans hCW), he]
  · intro h σ hz he
    let τ := (QChannel.reindex (unionSplit (H := H) hc).symm).mapState σ
    have ht : separate hc τ = σ := QState.ext (reindex_inverse_apply _ σ.val)
    have hz' : K.ZeroEnergy (restrictState Finset.subset_union_right τ) := by
      rw [restrictState_union_right hc]
      change K.ZeroEnergy ((QChannel.traceLeft _ _).mapState (separate hc τ))
      rwa [ht]
    have he' : restrictState (keepExterior Y hOC) τ =
        restrictState (keepExterior Y (hOC.trans hCW)) ψ := by
      apply separate_injective (H := H) (hc.mono_right hOC)
      rwa [separate_restrict hc hOC, separate_restrict hd (hOC.trans hCW), ht]
    rw [← ht, ← separate_restrict hc hMC, ← separate_restrict hd (hMC.trans hCW), h τ hz' he']

/-- Lemma `lemma:ltqo_to_sltqo`. The range bound in the paper guarantees
that every term in the exterior union is supported in one of the two
overlapping windows. -/
theorem ltqo_to_sphericalLTQO_nontrivial (hd : Disjoint Y W) (hOM : O ⊆ M)
    (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X) (hX : X ⊆ Y ∪ W)
    (ψ : QState (Basis H (Y ∪ W))) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ)
    (hin : K.LTQO hWX) (hout : K.LTQO (keepExterior Y hMC))
    (cover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ Y ∪ C → K.support i ⊆ C ∨ K.support i ⊆ Y ∪ O) :
    SphericalLTQO K hOM hMC hCW hWX := by
  have hOC := hOM.trans hMC
  have hψ : SphericalAt K hOC hMC hCW (separate hd ψ) := by
    apply (sphericalAt_iff_exterior K hd hOC hMC hCW ψ).mpr
    intro σ hσ he
    have hzO := LocalHamiltonian.ZeroEnergy.restrict K hz (keepExterior Y (hOC.trans hCW))
    rw [← he] at hzO
    have hzσ := K.zeroEnergy_of_cover_nontrivial Finset.subset_union_right (keepExterior Y hOC) cover hσ hzO
    have hm := hout σ (restrictState (keepExterior Y hCW) ψ) hzσ
      (LocalHamiltonian.ZeroEnergy.restrict K hz _)
    simpa only [restrictState_trans] using hm
  intro ρ hρ Z _ _ φ hφ hmφ
  apply SphericalAt.of_purification K hψ (hp.relabel _) hφ
  have hstate : (QChannel.traceLeft (Basis H Y) (Basis H W)).mapState (separate hd ψ) =
      (QChannel.traceLeft Z (Basis H W)).mapState φ := by
    rw [← restrictState_union_right hd, hmφ]
    simpa only [restrictState_trans] using
      hin (restrictState hX ψ) ρ (LocalHamiltonian.ZeroEnergy.restrict K hz hX) hρ
  simpa only [QChannel.mapState, QChannel.traceLeft_apply] using congrArg QState.val hstate

theorem ltqo_to_sphericalLTQO (hd : Disjoint Y W) (hOM : O ⊆ M)
    (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X) (hX : X ⊆ Y ∪ W)
    (ψ : QState (Basis H (Y ∪ W))) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ)
    (hin : K.LTQO hWX) (hout : K.LTQO (keepExterior Y hMC))
    (cover : ∀ i, K.support i ⊆ Y ∪ C → K.support i ⊆ C ∨ K.support i ⊆ Y ∪ O) :
    SphericalLTQO K hOM hMC hCW hWX :=
  ltqo_to_sphericalLTQO_nontrivial K hd hOM hMC hCW hWX hX ψ hp hz hin hout (fun i _ => cover i)

/-- Lemma `lemma:sltqo_to_larger_ltqo`. The smaller exterior LTQO may
use any ground-state window `V` lying between `Y ∪ O` and `Y ∪ C`. -/
theorem sphericalLTQO_to_larger_ltqo {V : Finset Ω} (hd : Disjoint Y W)
    (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X)
    (hX : X ⊆ Y ∪ W) (hOV : Y ∪ O ⊆ V) (hV : V ⊆ Y ∪ C)
    (ψ : QState (Basis H (Y ∪ W))) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ)
    (hs : SphericalLTQO K hOM hMC hCW hWX) (ho : K.LTQO hOV) :
    K.LTQO (keepExterior Y hMC) := by
  have hm : (QChannel.traceLeft (Basis H Y) (Basis H W)).mapState (separate hd ψ) =
      restrictState hWX (restrictState hX ψ) := by
    rw [← restrictState_union_right hd, restrictState_trans]
  have hψ := hs (restrictState hX ψ) (LocalHamiltonian.ZeroEnergy.restrict K hz hX)
    (Basis H Y) (separate hd ψ) (hp.relabel _) hm
  have test := (sphericalAt_iff_exterior K hd (hOM.trans hMC) hMC hCW ψ).mp hψ
  have fixed (σ : QState (Basis H (Y ∪ C))) (hσ : K.ZeroEnergy σ) :
      restrictState (keepExterior Y hMC) σ =
        restrictState (keepExterior Y (hMC.trans hCW)) ψ := by
    apply test σ (LocalHamiltonian.ZeroEnergy.restrict K hσ _)
    have hVψ := hV.trans (keepExterior Y hCW)
    simpa only [restrictState_trans] using ho (restrictState hV σ) (restrictState hVψ ψ)
      (LocalHamiltonian.ZeroEnergy.restrict K hσ hV) (LocalHamiltonian.ZeroEnergy.restrict K hz hVψ)
  intro ρ τ hρ hτ
  exact (fixed ρ hρ).trans (fixed τ hτ).symm

end ExtendibilityPaper.SectionTen
