import ExtendibilityPaper.SectionTen.SphericalLTQO
import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-! Independence of spherical LTQO from the dimension and choice of
purifying system, including nonminimal purifications. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem LocalPurifiabilityEntropy MarkovTensor PureReferenceRecovery

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)
variable {O M C W : Finset Ω} {hOC : O ⊆ C} {hMC : M ⊆ C} {hCW : C ⊆ W}
variable {Y Z T : Type u} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
variable [Fintype T] [DecidableEq T]

private theorem traceLeft_on_purifier (F : QChannel Y Z) (σ : QState (Y × T)) :
    (QChannel.traceLeft Z T).mapState ((amplifyLeft F).mapState σ) =
      (QChannel.traceLeft Y T).mapState σ := by
  apply QState.ext
  change (QChannel.traceLeft Z T).toLinearMap _ = (QChannel.traceLeft Y T).toLinearMap _
  simp only [QChannel.traceLeft_apply]
  ext i j
  exact F.cptp.trace_map (fun a b => σ.val (a, i) (b, j))

/-- The test for one pure extension of the physical state implies it for any
other. An outer-shell match also fixes the candidate's purifier marginal,
so the candidate is a physical-channel image of the second purification. -/
theorem SphericalAt.of_purification {ψ : QState (Y × Basis H W)}
    {φ : QState (Z × Basis H W)} (h : SphericalAt K hOC hMC hCW ψ)
    (hp : IsPure ψ) (hq : IsPure φ)
    (hm : partialTraceLeft ψ.val = partialTraceLeft φ.val) :
    SphericalAt K hOC hMC hCW φ := by
  obtain ⟨F, hF⟩ := exists_left_channel_between_purifications φ ψ hq hp hm.symm
  obtain ⟨G, hG⟩ := exists_left_channel_between_purifications ψ φ hp hq hm
  intro σ hσ he
  have hmσ : partialTraceRight φ.val = partialTraceRight σ.val :=
    (ancilla_traceRight (restriction (hOC.trans hCW)) φ.val).symm.trans
      ((congrArg (fun s : QState (Z × Basis H O) => partialTraceRight s.val) he.symm).trans
        (ancilla_traceRight (restriction hOC) σ.val))
  obtain ⟨D, hD⟩ := ImmersedStateRecovery.exists_channel_of_pure_extension φ σ hq hmσ
  have hfix : (amplifyLeft G).mapState ((amplifyLeft F).mapState σ) = σ := by
    rw [← hD, ← ancilla_amplifyLeft, ← ancilla_amplifyLeft, hF, hG]
  have hO : readWith Y hOC ((amplifyLeft F).mapState σ) =
      readWith Y (hOC.trans hCW) ψ := by
    rw [← hF]
    simpa only [readWith, ancilla_amplifyLeft] using
      congrArg (fun s : QState (Z × Basis H O) => (amplifyLeft F).mapState s) he
  have hM := h ((amplifyLeft F).mapState σ) (by rwa [traceLeft_on_purifier]) hO
  calc
    _ = readWith Z hMC ((amplifyLeft G).mapState ((amplifyLeft F).mapState σ)) := by rw [hfix]
    _ = (amplifyLeft G).mapState (readWith Y hMC ((amplifyLeft F).mapState σ)) :=
      ancilla_amplifyLeft _ _ _
    _ = (amplifyLeft G).mapState (readWith Y (hMC.trans hCW) ψ) := by rw [hM]
    _ = readWith Z (hMC.trans hCW) ((amplifyLeft G).mapState ψ) :=
      (ancilla_amplifyLeft _ _ _).symm
    _ = _ := by rw [hG]

end ExtendibilityPaper.SectionTen
