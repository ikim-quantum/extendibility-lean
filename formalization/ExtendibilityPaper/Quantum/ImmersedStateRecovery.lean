import ExtendibilityPaper.Quantum.LocalExtendibility
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy
import QICLean.Channel.SupportCompletion

/-!
# Recovery channels and positive doubled states

The finite-dimensional channel construction works on the actual support of
an arbitrary purification and completes the channel on its orthogonal
complement. No inverse of a possibly singular density matrix is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ExtendibilityPaper.LocalPurifiabilityEntropy
open scoped Matrix ComplexOrder Kronecker

namespace ExtendibilityPaper.ImmersedStateRecovery

variable {A I J : Type*}
variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J]

/-- Complete a supported single-Kraus map to an actual channel on the full
input matrix algebra. The chosen fallback state is used only on the kernel. -/
def completedChannel (V : Matrix J I ℂ) (P : Operator I)
    (hP : P.IsHermitian ∧ P * P = P) (hV : Vᴴ * V = P) (τ : QState J) : QChannel I J where
  toLinearMap := supportCompletion (singleKrausMap V) P τ.val
  cptp := by
    apply supportCompletion_isKrausCPTP
    · exact singleKrausMap_isKrausCP V
    · exact hP.1
    · exact hP.2
    · intro X
      change trace (V * X * Vᴴ) = trace (P * X)
      rw [trace_mul_cycle, hV]
    · exact τ.positive
    · exact τ.trace_one

theorem completedChannel_supported (V : Matrix J I ℂ) (P : Operator I)
    (hP : P.IsHermitian ∧ P * P = P) (hV : Vᴴ * V = P) (τ : QState J)
    (X : Operator I) (hX : P * X * P = X) :
    (completedChannel V P hP hV τ).toLinearMap X = V * X * Vᴴ :=
  supportCompletion_apply_of_supported _ P τ.val X hP.1 hP.2 hX

/-- A vector is stored with its purifying coordinate as the row index. -/
def coefficient (ψ : A × I → ℂ) : Matrix I A ℂ := fun i a => ψ (a,i)

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem coefficient_gram (ψ : A × I → ℂ) :
    (coefficient ψ)ᴴ * coefficient ψ =
      (partialTraceRight (vecMulVec ψ (star ψ)))ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coefficient,
    partialTraceRight_apply, Matrix.transpose_apply, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

omit [Fintype A] [DecidableEq A] in
/-- Supported block equality transports the entire pure state, retaining its
arbitrary reference factor. -/
theorem completedChannel_pure (ψ : A × I → ℂ) (φ : A × J → ℂ)
    (V : Matrix J I ℂ) (P : Operator I)
    (hP : P.IsHermitian ∧ P * P = P) (hV : Vᴴ * V = P) (τ : QState J)
    (hψ : P * coefficient ψ = coefficient ψ)
    (hφ : V * coefficient ψ = coefficient φ) :
    idTensorMap (completedChannel V P hP hV τ).toLinearMap (vecMulVec ψ (star ψ)) =
      vecMulVec φ (star φ) := by
  have hblock (a b : A) :
      P * bipartiteBlock (vecMulVec ψ (star ψ)) a b * P =
        bipartiteBlock (vecMulVec ψ (star ψ)) a b := by
    change P * vecMulVec (fun i => ψ (a,i)) (star (fun i => ψ (b,i))) * P =
      vecMulVec (fun i => ψ (a,i)) (star (fun i => ψ (b,i)))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    apply congrArg₂ vecMulVec
    · funext i
      exact congrFun (congrFun hψ i) a
    · funext j
      have hPij (i j : I) : star (P j i) = P i j := congrFun (congrFun hP.1.eq i) j
      simpa only [Matrix.mul_apply, coefficient, star_sum, star_mul, Pi.star_apply,
        Matrix.vecMul, dotProduct, hPij, mul_comm] using
        congrArg star (congrFun (congrFun hψ j) b)
  ext ⟨a,i⟩ ⟨b,j⟩
  change (completedChannel V P hP hV τ).toLinearMap
    (bipartiteBlock (vecMulVec ψ (star ψ)) a b) i j = _
  rw [completedChannel_supported V P hP hV τ _ (hblock a b)]
  have he : V * vecMulVec (fun i => ψ (a,i)) (star (fun i => ψ (b,i))) * Vᴴ =
      vecMulVec (fun i => φ (a,i)) (star (fun i => φ (b,i))) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    apply congrArg₂ vecMulVec
    · funext i
      exact congrFun (congrFun hφ i) a
    · funext j
      simpa only [Matrix.mul_apply, coefficient, star_sum, star_mul, Pi.star_apply,
        Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm] using
        congrArg star (congrFun (congrFun hφ j) b)
  exact congrFun (congrFun he i) j

omit [DecidableEq A] [DecidableEq J] in
/-- Equality of the reference Gram matrices gives a partial isometry on the
actual input support, even when either coefficient matrix is singular. -/
theorem exists_partialIsometry_of_gram_eq (X : Matrix I A ℂ) (Y : Matrix J A ℂ)
    (hgram : Xᴴ * X = Yᴴ * Y) :
    ∃ V : Matrix J I ℂ,
      Vᴴ * V = (isHermitian_mul_conjTranspose_self X).supportProj ∧ V * X = Y := by
  let hXX := posSemidef_self_mul_conjTranspose X
  let P := (isHermitian_mul_conjTranspose_self X).supportProj
  let K := hXX.supportInv
  let V := Y * Xᴴ * K
  have hKH : Kᴴ = K := hXX.supportInv_isHermitian.eq
  have hKP : K * (X * Xᴴ) = P := hXX.supportInv_mul_self
  have hPK : (X * Xᴴ) * K = P := hXX.self_mul_supportInv
  have hPX : P * X = X := supportProj_mul_conjTranspose_mul_self X
  have hVY : Vᴴ * Y = X := by
    calc
      _ = K * X * (Yᴴ * Y) := by
        simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, hKH, Matrix.mul_assoc]
      _ = K * X * (Xᴴ * X) := by rw [← hgram]
      _ = (K * (X * Xᴴ)) * X := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hKP, hPX]
  have hYV : Yᴴ * V = Xᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hVY
  have hVV : Vᴴ * V = P := by
    calc
      _ = (Vᴴ * Y) * Xᴴ * K := by simp only [V, Matrix.mul_assoc]
      _ = P := by rw [hVY, hPK]
  have hzero : (Y - V * X)ᴴ * (Y - V * X) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, hYV]
    rw [Matrix.mul_assoc Xᴴ Vᴴ Y, hVY, Matrix.mul_assoc Xᴴ Vᴴ V, hVV,
      Matrix.mul_assoc Xᴴ P X, hPX, ← hgram]
    abel
  have hVX : V * X = Y := (sub_eq_zero.mp
    (Matrix.conjTranspose_mul_self_eq_zero.mp hzero)).symm
  exact ⟨V, hVV, hVX⟩

/-- Any two purifications of the same marginal are related by an actual
channel on the purifying factor. Neither purification must be minimal. -/
theorem exists_channel_between_purifications (σ : QState (A × I))
    (τ : QState (A × J)) (hσ : IsPure σ) (hτ : IsPure τ)
    (hm : partialTraceRight σ.val = partialTraceRight τ.val) :
    ∃ Φ : QChannel I J, (Φ.ancilla A).mapState σ = τ := by
  obtain ⟨ψ, hψ⟩ := hσ
  obtain ⟨φ, hφ⟩ := hτ
  have hg : (coefficient ψ)ᴴ * coefficient ψ =
      (coefficient φ)ᴴ * coefficient φ := by
    rw [coefficient_gram, coefficient_gram, ← hψ, ← hφ, hm]
  obtain ⟨V, hV, hVX⟩ := exists_partialIsometry_of_gram_eq _ _ hg
  let P := (isHermitian_mul_conjTranspose_self (coefficient ψ)).supportProj
  have hP : P.IsHermitian ∧ P * P = P :=
    ⟨IsHermitian.supportProj_isHermitian _, IsHermitian.supportProj_idem _⟩
  let Φ := completedChannel V P hP hV ((QChannel.traceLeft A J).mapState τ)
  refine ⟨Φ, QState.ext ?_⟩
  change idTensorMap Φ.toLinearMap σ.val = τ.val
  rw [hψ, hφ]
  exact completedChannel_pure ψ φ V P hP hV _
    (supportProj_mul_conjTranspose_mul_self _) hVX

/-- Purify a bipartite state while keeping its first factor in place. -/
def rightPurification (τ : QState (A × J)) : QState (A × (J × (A × J))) :=
  MarkovTensor.relabel ((Equiv.prodComm (A × J) (A × J)).trans
    (Equiv.prodAssoc A J (A × J))) τ.purification

theorem rightPurification_isPure (τ : QState (A × J)) :
    IsPure (rightPurification τ) := by
  apply IsPure.relabel
  exact ⟨purificationVector (τ.positive.isHermitian.cfc Real.sqrt), rfl⟩

theorem rightPurification_marginal (τ : QState (A × J)) :
    ((QChannel.traceRight J (A × J)).ancilla A).mapState (rightPurification τ) = τ := by
  apply QState.ext
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (canonicalPurification_marginal τ) (a,i)) (b,j)

theorem rightPurification_leftMarginal (τ : QState (A × J)) :
    partialTraceRight (rightPurification τ).val = partialTraceRight τ.val := by
  have hm := congrArg QState.val (rightPurification_marginal τ)
  change idTensorMap (QChannel.traceRight J (A × J)).toLinearMap
    (rightPurification τ).val = τ.val at hm
  ext a b
  change (∑ p : J × (A × J), (rightPurification τ).val (a,p) (b,p)) = _
  rw [Fintype.sum_prod_type]
  change (∑ j : J, (idTensorMap (QChannel.traceRight J (A × J)).toLinearMap
    (rightPurification τ).val) (a,j) (b,j)) = _
  rw [hm]
  rfl

/-- Every positive extension of a marginal can be obtained by a channel on
any purifying system of that marginal. This includes singular marginals. -/
theorem exists_channel_of_pure_extension (σ : QState (A × I))
    (τ : QState (A × J)) (hσ : IsPure σ)
    (hm : partialTraceRight σ.val = partialTraceRight τ.val) :
    ∃ Φ : QChannel I J, (Φ.ancilla A).mapState σ = τ := by
  obtain ⟨Ψ, hΨ⟩ := exists_channel_between_purifications σ (rightPurification τ)
    hσ (rightPurification_isPure τ) (hm.trans (rightPurification_leftMarginal τ).symm)
  refine ⟨(QChannel.traceRight J (A × J)).comp Ψ, ?_⟩
  apply QState.ext
  change idTensorMapLM ((QChannel.traceRight J (A × J)).toLinearMap.comp Ψ.toLinearMap)
    σ.val = τ.val
  rw [idTensorMapLM_comp, LinearMap.comp_apply]
  change ((QChannel.traceRight J (A × J)).ancilla A).toLinearMap
    ((Ψ.ancilla A).mapState σ).val = _
  rw [hΨ]
  exact congrArg QState.val (rightPurification_marginal τ)

variable {B C D E : Type*}
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [Fintype A] [DecidableEq A] in
/-- A trace-preserving channel on the second factor preserves the first marginal. -/
theorem partialTraceRight_ancilla (Φ : QChannel I J) (X : Operator (A × I)) :
    partialTraceRight (idTensorMap Φ.toLinearMap X) = partialTraceRight X := by
  ext a b
  exact Φ.cptp.trace_map (bipartiteBlock X a b)

/-- Recovery after an arbitrary readout of the reference is equivalent to a
positive compatible extension before that readout. -/
theorem recovery_iff_compatible_extension (σ : QState (A × I)) (hσ : IsPure σ)
    (T : QChannel A B) (θ : QState (B × J)) :
    (∃ Φ : QChannel I J, (Φ.ancilla B).mapState
      ((MarkovTensor.amplifyLeft T).mapState σ) = θ) ↔
    ∃ τ : QState (A × J), partialTraceRight τ.val = partialTraceRight σ.val ∧
      (MarkovTensor.amplifyLeft T).mapState τ = θ := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨(Φ.ancilla A).mapState σ, partialTraceRight_ancilla Φ σ.val, ?_⟩
    apply QState.ext
    rw [← congrArg QState.val hΦ]
    exact (MarkovTensor.interchange T.toLinearMap Φ.toLinearMap σ.val).symm
  · rintro ⟨τ, hm, hτ⟩
    obtain ⟨Φ, hΦ⟩ := exists_channel_of_pure_extension σ τ hσ hm.symm
    refine ⟨Φ, ?_⟩
    rw [← hτ, ← hΦ]
    apply QState.ext
    exact MarkovTensor.interchange T.toLinearMap Φ.toLinearMap σ.val

/-- Regroup ABCDE as ACD together with BE. -/
def groupABCDE : (A × (B × (C × (D × E)))) ≃ ((A × (C × D)) × (B × E)) where
  toFun x := ((x.1,(x.2.2.1,x.2.2.2.1)),(x.2.1,x.2.2.2.2))
  invFun x := (x.1.1,(x.2.1,(x.1.2.1,(x.1.2.2,x.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keep the two C occurrences distinct while regrouping ABC₁C₂D as AC₂D,BC₁. -/
def groupDoubled : (A × (B × (C × (C × D)))) ≃ ((A × (C × D)) × (B × C)) where
  toFun x := ((x.1,(x.2.2.2.1,x.2.2.2.2)),(x.2.1,x.2.2.1))
  invFun x := (x.1.1,(x.2.1,(x.2.2,(x.1.2.1,x.1.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ABC₁ marginal of a doubled state, as a literal partial-trace channel. -/
def doubledABC : QChannel (A × (B × (C × (C × D)))) (A × (B × C)) :=
  (MarkovTensor.amplifyLeft (QChannel.traceRight A (C × D))).comp
    (QChannel.reindex groupDoubled)

/-- The AC₂D marginal of a doubled state. -/
def doubledACD : QChannel (A × (B × (C × (C × D)))) (A × (C × D)) :=
  (QChannel.traceRight (A × (C × D)) (B × C)).comp
    (QChannel.reindex groupDoubled)

/-- The ACD marginal of the original ABCDE state. -/
def originalACD : QChannel (A × (B × (C × (D × E)))) (A × (C × D)) :=
  (QChannel.traceRight (A × (C × D)) (B × E)).comp
    (QChannel.reindex groupABCDE)

/-- Explicit ABC₁ readout: both C occurrences remain separately indexed. -/
theorem doubledABC_apply (X : Operator (A × (B × (C × (C × D)))))
    (a a' : A) (b b' : B) (c₁ c₁' : C) :
    doubledABC.toLinearMap X (a,b,c₁) (a',b',c₁') =
      ∑ c₂ : C, ∑ d : D, X (a,b,c₁,c₂,d) (a',b',c₁',c₂,d) := by
  simp [doubledABC, QChannel.comp, MarkovTensor.amplifyLeft,
    QChannel.traceRight, QChannel.reindex, tensorMapIdLM_apply, tensorMapId_apply,
    partialTraceRightLM, partialTraceRight_apply, groupDoubled,
    equivReindexMap, Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]

theorem doubledACD_apply (X : Operator (A × (B × (C × (C × D)))))
    (a a' : A) (c₂ c₂' : C) (d d' : D) :
    doubledACD.toLinearMap X (a,c₂,d) (a',c₂',d') =
      ∑ b : B, ∑ c₁ : C, X (a,b,c₁,c₂,d) (a',b,c₁,c₂',d') := by
  simp [doubledACD, QChannel.comp, QChannel.traceRight, QChannel.reindex,
    partialTraceRightLM, partialTraceRight_apply, groupDoubled,
    equivReindexMap, Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]

theorem originalACD_apply (X : Operator (A × (B × (C × (D × E)))))
    (a a' : A) (c c' : C) (d d' : D) :
    originalACD.toLinearMap X (a,c,d) (a',c',d') =
      ∑ b : B, ∑ e : E, X (a,b,c,d,e) (a',b,c',d',e) := by
  simp [originalACD, QChannel.comp, QChannel.traceRight, QChannel.reindex,
    partialTraceRightLM, partialTraceRight_apply, groupABCDE,
    equivReindexMap, Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]

theorem groupABCDE_readBE (σ : QState (A × (B × (C × (D × E))))) :
    (MarkovTensor.amplifyLeft (QChannel.traceRight A (C × D))).mapState
      (MarkovTensor.relabel groupABCDE σ) = (readBE.ancilla A).mapState σ := by
  apply QState.ext
  ext ⟨a,b,e⟩ ⟨a',b',e'⟩
  simp [MarkovTensor.amplifyLeft, QChannel.traceRight, QChannel.mapState,
    tensorMapIdLM_apply, tensorMapId_apply, partialTraceRight_apply,
    MarkovTensor.relabel, QChannel.ancilla, readBE, QChannel.comp,
    QChannel.traceLeft_apply, idTensorMapLM_apply, idTensorMap_apply,
    bipartiteBlock_apply, Fintype.sum_prod_type, groupABCDE,
    equivReindexMap, Matrix.reindex_apply, Matrix.submatrix_apply,
    partialTraceRightLM, partialTraceLeft_apply]
  exact Finset.sum_comm

/-- Manuscript Theorem `thm:immersion1`: BE→BC recovery is equivalent to a
normalized positive state on ABC₁C₂D with the prescribed ABC₁ and AC₂D marginals. -/
theorem recovery_iff_doubled (σ : QState (A × (B × (C × (D × E)))))
    (hσ : IsPure σ) :
    (∃ Φ : QChannel (B × E) (B × C),
      (Φ.ancilla A).mapState ((readBE.ancilla A).mapState σ) =
        (readBC.ancilla A).mapState σ) ↔
    ∃ ρ : QState (A × (B × (C × (C × D)))),
      doubledABC.mapState ρ = (readBC.ancilla A).mapState σ ∧
      doubledACD.mapState ρ = originalACD.mapState σ := by
  have hg := recovery_iff_compatible_extension (MarkovTensor.relabel groupABCDE σ)
    (hσ.relabel groupABCDE) (QChannel.traceRight A (C × D))
    ((readBC.ancilla A).mapState σ)
  rw [groupABCDE_readBE] at hg
  constructor
  · intro h
    obtain ⟨τ, hm, hτ⟩ := hg.mp h
    let ρ := MarkovTensor.relabel groupDoubled.symm τ
    have hρ : MarkovTensor.relabel groupDoubled ρ = τ := by
      apply QState.ext
      ext x y
      rfl
    refine ⟨ρ, ?_, ?_⟩
    · change (MarkovTensor.amplifyLeft (QChannel.traceRight A (C × D))).mapState
        (MarkovTensor.relabel groupDoubled ρ) = _
      rw [hρ]
      exact hτ
    · apply QState.ext
      change partialTraceRight (MarkovTensor.relabel groupDoubled ρ).val =
        partialTraceRight (MarkovTensor.relabel groupABCDE σ).val
      rw [hρ]
      exact hm
  · rintro ⟨ρ, hABC, hACD⟩
    apply hg.mpr
    refine ⟨MarkovTensor.relabel groupDoubled ρ, ?_, hABC⟩
    exact congrArg QState.val hACD

/-- The purification-test definition of local extendibility has the same
positive doubled-state characterization. -/
theorem locallyExtendible_iff_doubled (σ : QState (B × (C × (D × E)))) :
    LocallyExtendible σ ↔
    ∃ ρ : QState ((B × (C × (D × E))) × (B × (C × (C × D)))),
      doubledABC.mapState ρ = (readBC.ancilla (B × (C × (D × E)))).mapState σ.purification ∧
      doubledACD.mapState ρ = originalACD.mapState σ.purification := by
  rw [← recovery_iff_doubled σ.purification
    ⟨purificationVector (σ.positive.isHermitian.cfc Real.sqrt), rfl⟩]
  apply exists_congr
  intro Φ
  change (idTensorMapLM (Φ.toLinearMap.comp readBE.toLinearMap)
    (canonicalPurification σ) = idTensorMapLM readBC.toLinearMap (canonicalPurification σ)) ↔ _
  rw [idTensorMapLM_comp]
  constructor
  · intro h
    exact QState.ext h
  · intro h
    exact congrArg QState.val h

end ExtendibilityPaper.ImmersedStateRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedStateRecovery.completedChannel_pure,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_partialIsometry_of_gram_eq,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_channel_between_purifications,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_channel_of_pure_extension,
      ``ExtendibilityPaper.ImmersedStateRecovery.recovery_iff_compatible_extension,
      ``ExtendibilityPaper.ImmersedStateRecovery.doubledABC_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.doubledACD_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.originalACD_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.recovery_iff_doubled,
      ``ExtendibilityPaper.ImmersedStateRecovery.locallyExtendible_iff_doubled] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
