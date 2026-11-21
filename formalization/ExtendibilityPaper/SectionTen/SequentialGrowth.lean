import ExtendibilityPaper.SectionTen.SphericalCompletion
import ExtendibilityPaper.SectionTen.ProjectorRecovery
import QICLean.Algebra.PositiveSemidefiniteNormalization

/-! Finite-window ground projectors and the chain of support inclusions
in Lemma 10.17. All inclusions use physical partial traces. -/
noncomputable section
open Matrix ExtendibilityPaper.FiniteSystem
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionTen
namespace LocalHamiltonian

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)

/-- The projector onto the kernel of the sum of local penalties. -/
def groundProjector (W : Finset Ω) : Operator (Basis H W) :=
  1 - (K.operatorOn_positive W).supportProj

theorem groundProjector_fixes_iff {W : Finset Ω} (ρ : QState (Basis H W)) :
    K.groundProjector W * ρ.val = ρ.val ↔ K.ZeroEnergy ρ := by
  let d := K.operatorOn_positive W
  rw [K.zeroEnergy_iff_operator_fixes]
  have h : K.operatorOn W * K.groundProjector W = 0 := by
    change _ * (1 - d.supportProj) = 0
    rw [mul_sub, mul_one, d.mul_supportProj_self, sub_self]
  constructor
  · intro hs
    calc _ = K.operatorOn W * (K.groundProjector W * ρ.val) := by rw [hs]
         _ = 0 := by rw [← mul_assoc, h, zero_mul]
  · intro hs
    change (1 - d.isHermitian.supportProj) * ρ.val = ρ.val
    rw [sub_mul, one_mul, ← d.supportInv_mul_self, mul_assoc, hs, mul_zero, sub_zero]

/-- A normalized projector onto the full local ground space. The existence
of a local ground state ensures the normalizing trace is nonzero. -/
structure GroundReference (W : Finset Ω) where
  state : QState (Basis H W)
  support_eq : state.positive.supportProj = K.groundProjector W
  normalized : ((K.groundProjector W).trace.re : ℂ) • state.val = K.groundProjector W

theorem groundReference_exists {W : Finset Ω} (ρ : QState (Basis H W)) (hz : K.ZeroEnergy ρ) :
    Nonempty (K.GroundReference W) := by
  classical
  let P := K.groundProjector W
  let h := (K.operatorOn_positive W).isHermitian
  have hH : P.IsHermitian := h.one_sub_supportProj_isHermitian
  have hId : P * P = P := h.one_sub_supportProj_idem
  have hpos : P.PosSemidef := by
    simpa only [hH.eq, hId] using posSemidef_conjTranspose_mul_self P
  have hbase : Nonempty (Basis H W) := by
    by_contra! he
    have ht := ρ.trace_one
    simp [Matrix.trace] at ht
  let x := Classical.choice hbase
  let η : QState (Basis H W) := ⟨normalizePosSemidef x P, normalizePosSemidef_posSemidef x hpos,
      normalizePosSemidef_trace x hpos⟩
  have hnorm : (P.trace.re : ℂ) • η.val = P := trace_re_smul_normalizePosSemidef x hpos
  have hne : P.trace.re ≠ 0 := by
    intro he
    have hP : P = 0 := by simpa [he] using hnorm.symm
    have hfix : P * ρ.val = ρ.val := (K.groundProjector_fixes_iff ρ).mpr hz
    rw [hP, zero_mul] at hfix
    have ht := ρ.trace_one
    simp [← hfix] at ht
  have hPη : P * η.val = η.val := by
    change P * normalizePosSemidef x P = normalizePosSemidef x P
    simp [normalizePosSemidef, hne, hId]
  obtain ⟨Z, hZ⟩ := η.positive.exists_supportProj_eq_mul
  have hl : P * η.positive.supportProj = η.positive.supportProj := by
    rw [hZ, ← mul_assoc, hPη]
  have hr : η.positive.supportProj * P = P := by
    calc _ = η.positive.supportProj * ((P.trace.re : ℂ) • η.val) := by rw [hnorm]
         _ = P := by rw [Matrix.mul_smul, η.positive.supportProj_mul_self, hnorm]
  have ha := congrArg Matrix.conjTranspose hl
  rw [Matrix.conjTranspose_mul, hH.eq, η.positive.supportProj_isHermitian.eq, hr] at ha
  exact ⟨⟨η, ha.symm, hnorm⟩⟩

theorem GroundReference.supported_iff {W : Finset Ω} (g : K.GroundReference W)
    (τ : QState (Basis H W)) : τ.SupportedBy g.state ↔ K.ZeroEnergy τ := by
  unfold QState.SupportedBy
  rw [g.support_eq, K.groundProjector_fixes_iff]

theorem GroundReference.zeroEnergy {W : Finset Ω} (g : K.GroundReference W) :
    K.ZeroEnergy g.state :=
  (g.supported_iff K _).mp g.state.positive.supportProj_mul_self

/-- The support assumption on the two reduced ground projectors implies the
input support condition for recovery from B into the entire right patch. -/
theorem growth_support_chain {B small large X patch : Finset Ω}
    (hB : B ⊆ small) (hsX : small ⊆ X) (hBl : B ⊆ patch) (hpl : patch ⊆ large)
    (gs : K.GroundReference small) (gl : K.GroundReference large) (gp : K.GroundReference patch)
    (eqSupp : (restrictState hB gs.state).positive.supportProj =
      (restrictState (hBl.trans hpl) gl.state).positive.supportProj)
    (ρ : QState (Basis H X)) (hz : K.ZeroEnergy ρ) :
    (restrictState (hB.trans hsX) ρ).SupportedBy (restrictState hBl gp.state) := by
  have hs := (gs.supported_iff K _).mpr (hz.restrict K hsX)
  have h₁ := supported_map (restriction (H := H) hB) hs
  change (restrictState hB (restrictState hsX ρ)).SupportedBy (restrictState hB gs.state) at h₁
  rw [restrictState_trans] at h₁
  have hp := (gp.supported_iff K _).mpr ((gl.zeroEnergy K).restrict K hpl)
  have h₂ := supported_map (restriction (H := H) hBl) hp
  change (restrictState hBl (restrictState hpl gl.state)).SupportedBy (restrictState hBl gp.state) at h₂
  rw [restrictState_trans] at h₂
  unfold QState.SupportedBy at h₁ ⊢
  rw [eqSupp] at h₁
  calc _ = (restrictState hBl gp.state).positive.supportProj *
         ((restrictState (hBl.trans hpl) gl.state).positive.supportProj *
           (restrictState (hB.trans hsX) ρ).val) := by rw [h₁]
       _ = _ := by rw [← mul_assoc, h₂.supportProj_left, h₁]

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
