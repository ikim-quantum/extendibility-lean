import ExtendibilityPaper.SectionTen.UnboundedComplementTower
import ExtendibilityPaper.Quantum.ImmersedStateRecovery
import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-! The exterior of a finite region in a pure state of an unbounded system
is a purifying system of that region. At every finite level the exterior
state is mixed and the statements below fail. They hold for the whole
family: an operator on the region invisible from the exterior vanishes on
the support of the region, and every extension of the exterior family by an
ancilla arises from a channel on the region. Each proof lifts finite data to
operators on an ancilla, takes a compatible limit and applies purity. -/

noncomputable section
universe u v
namespace ExtendibilityPaper.SectionTen
open Matrix LocalPurifiabilityEntropy
open scoped ComplexOrder MatrixOrder

variable {W : Type u} [Fintype W] [DecidableEq W]

theorem sum_rotate {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_rotate4 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  (Finset.sum_congr rfl fun _ _ => sum_rotate _).trans Finset.sum_comm

/-- The partial trace over an ancilla, as a block map. -/
def ancillaTrace {A S : Type*} [Fintype A] (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    Matrix (W × S) (W × S) ℂ :=
  blockMap (J := A) (fun _ _ _ => 1) (fun w _ a => (a, w)) (fun _ w' a => (a, w')) X

omit [Fintype W] [DecidableEq W] in
theorem ancillaTrace_eq_sum {A S : Type*} [Fintype A]
    (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    ancillaTrace X = ∑ a, ancillaBlock a a X := by
  ext x y
  simp [ancillaTrace, blockMap, Matrix.sum_apply]

omit [DecidableEq W] in
theorem trace_ancillaTrace {A S : Type*} [Fintype A] [Fintype S]
    (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) : (ancillaTrace X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ancillaTrace, blockMap, Fintype.sum_prod_type,
    one_mul]
  exact sum_rotate fun w s a => X ((a, w), s) ((a, w), s)

/-- Lift a kernel on an ancilla and the internal index of a factorization
`ρ = U Uᴴ` to an operator on the ancilla, a copy of `W`, and the system. -/
def kernelLift {A R S : Type*} [Fintype R] (U : Matrix (W × S) R ℂ)
    (κ : Matrix (A × R) (A × R) ℂ) : Matrix ((A × W) × S) ((A × W) × S) ℂ :=
  Matrix.of fun x y => ∑ r, ∑ r', U (x.1.2, x.2) r * κ (x.1.1, r) (y.1.1, r') *
    star (U (y.1.2, y.2) r')

omit [Fintype W] [DecidableEq W] in
theorem kernelLift_apply {A R S : Type*} [Fintype R] (U : Matrix (W × S) R ℂ)
    (κ : Matrix (A × R) (A × R) ℂ) (a a' : A) (w w' : W) (s s' : S) :
    kernelLift U κ ((a, w), s) ((a', w'), s') =
      ∑ r, ∑ r', U (w, s) r * κ (a, r) (a', r') * star (U (w', s') r') := rfl

omit [DecidableEq W] in
theorem posSemidef_kernelLift {A R S : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    [Fintype S] (U : Matrix (W × S) R ℂ) {κ : Matrix (A × R) (A × R) ℂ}
    (hκ : κ.PosSemidef) : (kernelLift U κ).PosSemidef := by
  let V : Matrix ((A × W) × S) (A × R) ℂ :=
    Matrix.of fun x k => if x.1.1 = k.1 then U (x.1.2, x.2) k.2 else 0
  have h := hκ.mul_mul_conjTranspose_same V
  have he : V * κ * Vᴴ = kernelLift U κ := by
    ext ⟨⟨a, w⟩, s⟩ ⟨⟨a', w'⟩, s'⟩
    rw [Matrix.mul_apply, kernelLift_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V,
      Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    exact Finset.sum_comm
  rwa [he] at h

omit [Fintype W] [DecidableEq W] in
theorem ancillaTrace_kernelLift_one {A R S : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    [DecidableEq R] (U : Matrix (W × S) R ℂ) :
    ancillaTrace (kernelLift U (1 : Matrix (A × R) (A × R) ℂ)) =
      ((Fintype.card A : ℝ) : ℂ) • (U * Uᴴ) := by
  ext ⟨w, s⟩ ⟨w', s'⟩
  simp [ancillaTrace, blockMap, kernelLift, Matrix.one_apply, Matrix.mul_apply]

omit [Fintype W] [DecidableEq W] in
theorem kernelLift_sub {A R S : Type*} [Fintype R] (U : Matrix (W × S) R ℂ)
    (κ κ' : Matrix (A × R) (A × R) ℂ) :
    kernelLift U (κ - κ') = kernelLift U κ - kernelLift U κ' := by
  ext ⟨⟨a, w⟩, s⟩ ⟨⟨a', w'⟩, s'⟩
  simp [kernelLift, mul_sub, sub_mul, Finset.sum_sub_distrib]

omit [Fintype W] [DecidableEq W] in
theorem ancillaTrace_sub {A S : Type*} [Fintype A]
    (X Y : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    ancillaTrace (X - Y) = ancillaTrace X - ancillaTrace Y := by
  ext x y
  simp [ancillaTrace, blockMap, Finset.sum_sub_distrib]

/-- A kernel below the identity lifts to an operator whose partial trace over
the ancilla is dominated by the state. -/
theorem kernelLift_dominated {A R S : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    [DecidableEq R] [Fintype S] [DecidableEq S] (U : Matrix (W × S) R ℂ)
    {κ : Matrix (A × R) (A × R) ℂ} (hκ : (1 - κ).PosSemidef) :
    (((Fintype.card A : ℝ) : ℂ) • (U * Uᴴ) - ancillaTrace (kernelLift U κ)).PosSemidef := by
  rw [← ancillaTrace_kernelLift_one (A := A), ← ancillaTrace_sub, ← kernelLift_sub,
    ancillaTrace_eq_sum]
  exact Matrix.posSemidef_sum _ fun a _ =>
    posSemidef_ancillaBlock a (posSemidef_kernelLift U hκ)

/-- An operator on `W` that is invisible in `ρ = U Uᴴ` from the system `S`
gives a positive lift that fixes `ρ` and annihilates the operator. -/
theorem exists_mirror_lift {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] (U : Matrix (W × S) R ℂ) (M : Matrix W W ℂ)
    (hM : ∀ s s' : S, ∑ w, ∑ w', M w' w * (U * Uᴴ) (w, s) (w', s') = 0) :
    ∃ X : Matrix ((W × W) × S) ((W × W) × S) ℂ, X.PosSemidef ∧
      (((Fintype.card W : ℝ) : ℂ) • (U * Uᴴ) - ancillaTrace X).PosSemidef ∧
      blockMap (J := W) (fun _ _ _ => 1) (fun _ _ v => (v, v)) (fun v' w' _ => (v', w')) X =
        U * Uᴴ ∧
      blockMap (J := W × W) (fun _ _ k => M k.1 k.2) (fun _ _ k => (k.1, k.2))
        (fun v' w' _ => (v', w')) X = 0 := by
  classical
  let U' : Matrix (W × R) S ℂ := Matrix.of fun x s => U (x.1, s) x.2
  let Mr : Matrix (W × R) (W × R) ℂ :=
    Matrix.of fun x y => if x.2 = y.2 then M x.1 y.1 else 0
  have hUM : U'ᴴ * Mr * U' = 0 := by
    ext s' s
    have h := hM s s'
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U', Mr,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.zero_apply, Finset.mul_sum, Finset.sum_mul] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hA : (U' * U'ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U'
  obtain ⟨P, hPdef⟩ : ∃ P, P = hA.supportProj := ⟨_, rfl⟩
  have hPh : Pᴴ = P := hPdef ▸ hA.supportProj_isHermitian
  have hPP : P * P = P := hPdef ▸ hA.supportProj_idem
  have h1 : P * (U' * U'ᴴ) = U' * U'ᴴ := hPdef ▸ hA.supportProj_mul_self
  have hPU : P * U' = U' := by
    have h2 : (P * U' - U') * U'ᴴ = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, h1, sub_self]
    have h0 : (P * U' - U') * (P * U' - U')ᴴ = 0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh, Matrix.mul_sub,
        ← Matrix.mul_assoc, h2, Matrix.zero_mul, sub_self]
    exact sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp h0)
  have hPMU : P * Mr * U' = 0 := by
    obtain ⟨Wm, hWm⟩ := hA.exists_supportProj_eq_mul
    have hP' : P = Wmᴴ * (U' * U'ᴴ) := by
      have h3 := congrArg Matrix.conjTranspose (hPdef.trans hWm)
      rw [hPh] at h3
      simpa [Matrix.conjTranspose_mul] using h3
    calc P * Mr * U' = Wmᴴ * U' * (U'ᴴ * Mr * U') := by
          rw [hP']; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUM, Matrix.mul_zero]
  have hPpsd : P.PosSemidef := by
    have h4 : P = Pᴴ * P := by rw [hPh, hPP]
    rw [h4]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have hQpsd : (1 - P).PosSemidef := by
    have h4 : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, sub_zero]
    rw [h4]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have key1 : ∀ (v' : W) (r' : R) (g : S), ∑ v, ∑ r, P (v', r') (v, r) * U (v, g) r =
      U (v', g) r' := by
    intro v' r' g
    have h5 := congrFun (congrFun hPU (v', r')) g
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, U', Matrix.of_apply] using h5
  have key2 : ∀ (v' : W) (r' : R) (g : S),
      ∑ v'', ∑ v, ∑ r, P (v', r') (v, r) * M v v'' * U (v'', g) r = 0 := by
    intro v' r' g
    have h5 := congrFun (congrFun hPMU (v', r')) g
    rw [Matrix.mul_apply] at h5
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, U', Mr, Matrix.of_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.zero_apply, Finset.sum_mul] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun v'' _ => Finset.sum_comm
  refine ⟨kernelLift U Pᵀ, posSemidef_kernelLift U hPpsd.transpose, ?_, ?_, ?_⟩
  · refine kernelLift_dominated U ?_
    have h6 : (1 : Matrix (W × R) (W × R) ℂ) - Pᵀ = (1 - P)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [h6]
    exact hQpsd.transpose
  · ext ⟨v', g⟩ ⟨w', g'⟩
    rw [blockMap_apply, Matrix.mul_apply]
    simp only [one_mul, kernelLift_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [sum_rotate]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← key1 v' r' g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · ext ⟨v', g⟩ ⟨w', g'⟩
    rw [blockMap_apply, Matrix.zero_apply, Fintype.sum_prod_type]
    simp only [kernelLift_apply, Matrix.transpose_apply, Finset.mul_sum]
    have h7 : ∀ r' : R, ∑ v, ∑ v'', ∑ r, M v v'' * (U (v'', g) r * P (v', r') (v, r) *
        star (U (w', g') r')) = 0 := by
      intro r'
      have h8 := congrArg (· * star (U (w', g') r')) (key2 v' r' g)
      simp only [zero_mul, Finset.sum_mul] at h8
      rw [← h8, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v'' _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun r _ => ?_
      ring
    calc ∑ v, ∑ v'', ∑ r, ∑ r', M v v'' * (U (v'', g) r * P (v', r') (v, r) *
          star (U (w', g') r'))
        = ∑ r', ∑ v, ∑ v'', ∑ r, M v v'' * (U (v'', g) r * P (v', r') (v, r) *
          star (U (w', g') r')) := by
          exact sum_rotate4 _
      _ = 0 := by simp only [h7, Finset.sum_const_zero]


omit [DecidableEq W] in
/-- The ancilla factor of a product with a normalized operator is positive. -/
theorem posSemidef_of_product {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    [DecidableEq S] {X : Matrix ((A × W) × S) ((A × W) × S) ℂ} (hX : X.PosSemidef)
    {ρ : Matrix (W × S) (W × S) ℂ} (hρ : ρ.trace = 1) {τ : Matrix A A ℂ}
    (h : ∀ (a a' : A) (x y : W × S), X ((a, x.1), x.2) ((a', y.1), y.2) = τ a a' * ρ x y) :
    τ.PosSemidef := by
  have hp := (hX.submatrix (fun z : A × (W × S) => ((z.1, z.2.1), z.2.2))).partialTraceRight
  have he : (X.submatrix (fun z : A × (W × S) => ((z.1, z.2.1), z.2.2))
      (fun z : A × (W × S) => ((z.1, z.2.1), z.2.2))).partialTraceRight = τ := by
    ext a a'
    simp only [partialTraceRight_apply, Matrix.submatrix_apply, h]
    rw [← Finset.mul_sum]
    have ht : ∑ k, ρ k k = 1 := hρ
    rw [ht, mul_one]
  rwa [he] at hp

variable {I : Type v} [Preorder I] {G : I → Type u}
variable [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

theorem Tower.compatible_zero {T : Tower I G} {K : Type*} [Fintype K] [DecidableEq K] :
    T.Compatible fun i => (0 : Operator (K × G i)) := by
  intro i j h
  exact map_zero (idTensorMapLM (δ := K) (T.res h).toLinearMap)

variable [IsDirected I (· ≤ ·)] [Nonempty I]

/-- In a pure family, an operator on `W` whose expectation against every
exterior operator vanishes is annihilated by the marginal on `W` from both
sides. -/
theorem Tower.Pure.sandwich_eq_zero {T : Tower I G} {ψ : ∀ i, QState (W × G i)}
    (hpure : T.Pure ψ) (hψ : T.Compatible fun i => (ψ i).val) (M : Matrix W W ℂ)
    (hM : ∀ (i : I) (g g' : G i), ∑ w, ∑ w', M w' w * (ψ i).val (w, g) (w', g') = 0) (i : I) :
    (ψ i).val.partialTraceRight * M * (ψ i).val.partialTraceRight = 0 := by
  classical
  have hfin : ∀ j : I, ∃ X : Operator ((W × W) × G j), X.PosSemidef ∧
      (((Fintype.card W : ℝ) : ℂ) • (ψ j).val - ancillaTrace X).PosSemidef ∧
      blockMap (J := W) (fun _ _ _ => 1) (fun _ _ v => (v, v)) (fun v' w' _ => (v', w')) X =
        (ψ j).val ∧
      blockMap (J := W × W) (fun _ _ k => M k.1 k.2) (fun _ _ k => (k.1, k.2))
        (fun v' w' _ => (v', w')) X = 0 := by
    intro j
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ψ j).positive.nonneg
    have hU : (ψ j).val = Bᴴ * Bᴴᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hB
    have h := exists_mirror_lift Bᴴ M (by intro s s'; rw [← hU]; exact hM j s s')
    rwa [← hU] at h
  choose Ξ hΞpsd hΞdom hΞ1 hΞ2 using hfin
  have htr : ∀ j, (Ξ j).trace.re ≤ (Fintype.card W : ℝ) := by
    intro j
    have h0 := (hΞdom j).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_ancillaTrace, (ψ j).trace_one] at h0
    have h1 := (Complex.nonneg_iff.mp h0).1
    simpa using h1
  obtain ⟨L, hLc, hLcl⟩ := T.exists_limit Ξ hΞpsd _ htr
  have hLpsd := Tower.limit_posSemidef hLcl hΞpsd
  have hL1 := Tower.limit_blockMap_eq hLcl _ _ _ hψ hΞ1
  have hL2 := Tower.limit_blockMap_eq hLcl _ _ _ Tower.compatible_zero hΞ2
  have hLdom := Tower.limit_blockMap_le hLcl (J := W) (fun _ _ _ => 1) (fun w _ a => (a, w))
    (fun _ w' a => (a, w')) (hψ.smul _) hΞdom
  obtain ⟨τ, hτ⟩ := hpure.eq_product L hLc hLpsd (Fintype.card W) (fun i => by
    rw [← ancillaTrace_eq_sum]; exact hLdom i)
  have hτpsd : τ.PosSemidef := posSemidef_of_product (hLpsd i) (ψ i).trace_one (hτ i)
  have e1 : τᵀ * (ψ i).val.partialTraceRight = (ψ i).val.partialTraceRight := by
    ext v' w'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, partialTraceRight_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h := congrFun (congrFun (hL1 i) (v', g)) (w', g)
    rw [blockMap_apply] at h
    simp only [one_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun v _ => (hτ i v v' (v, g) (w', g)).symm
  have e2 : τᵀ * M * (ψ i).val.partialTraceRight = 0 := by
    ext v' w'
    have key : ∀ g : G i,
        ∑ v, ∑ v'', τ v v' * M v v'' * (ψ i).val (v'', g) (w', g) = 0 := by
      intro g
      have h := congrFun (congrFun (hL2 i) (v', g)) (w', g)
      rw [blockMap_apply, Fintype.sum_prod_type, Matrix.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v'' _ => ?_
      rw [hτ i v v' (v'', g) (w', g)]
      ring
    calc (τᵀ * M * (ψ i).val.partialTraceRight) v' w'
        = ∑ v'', (∑ v, τ v v' * M v v'') * ∑ g, (ψ i).val (v'', g) (w', g) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, partialTraceRight_apply]
      _ = ∑ v'', ∑ v, ∑ g, τ v v' * M v v'' * (ψ i).val (v'', g) (w', g) := by
          refine Finset.sum_congr rfl fun v'' _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      _ = ∑ g, ∑ v'', ∑ v, τ v v' * M v v'' * (ψ i).val (v'', g) (w', g) := sum_rotate _
      _ = 0 := Finset.sum_eq_zero fun g _ => by rw [Finset.sum_comm]; exact key g
  have hτh : (τᵀ)ᴴ = τᵀ := hτpsd.transpose.isHermitian
  have hPh : ((ψ i).val.partialTraceRight)ᴴ = (ψ i).val.partialTraceRight :=
    ((ψ i).positive.partialTraceRight).isHermitian
  have e1' : (ψ i).val.partialTraceRight * τᵀ = (ψ i).val.partialTraceRight := by
    have h := congrArg Matrix.conjTranspose e1
    rwa [Matrix.conjTranspose_mul, hτh, hPh] at h
  have e3 : (ψ i).val.partialTraceRight * M * (ψ i).val.partialTraceRight =
      (ψ i).val.partialTraceRight * τᵀ * M * (ψ i).val.partialTraceRight := by rw [e1']
  rw [e3, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc τᵀ, e2, Matrix.mul_zero]


omit [IsDirected I (· ≤ ·)] [Nonempty I] in
/-- An extension of the marginal on `S` of `ρ = U Uᴴ` by an ancilla `E`
lifts to a positive operator whose partial trace over `E` is `1 ⊗ ρ` and
which returns the extension when the copy of `W` is contracted with `W`. -/
theorem exists_extension_lift {E R S : Type*} [Fintype E] [DecidableEq E] [Fintype R]
    [DecidableEq R] [Fintype S] [DecidableEq S] (U : Matrix (W × S) R ℂ)
    (hU : (U * Uᴴ).trace = 1) (θ : QState (E × S))
    (hm : θ.val.partialTraceLeft = (U * Uᴴ).partialTraceLeft) :
    ∃ X : Matrix (((E × W) × W) × S) (((E × W) × W) × S) ℂ, X.PosSemidef ∧
      (∀ v v' : W, blockMap (J := E) (fun _ _ _ => 1) (fun w _ e => ((e, v), w))
        (fun _ w' e => ((e, v'), w')) X = (if v = v' then (1 : ℂ) else 0) • (U * Uᴴ)) ∧
      blockMap (K' := E) (J := W × W) (fun _ _ _ => 1) (fun e _ k => ((e, k.1), k.1))
        (fun _ e' k => ((e', k.2), k.2)) X = θ.val := by
  classical
  let u : S × (W × R) → ℂ := fun x => U (x.2.1, x.1) x.2.2
  have hutr : (vecMulVec u (star u)).trace = 1 := by
    rw [← hU]
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, u, Pi.star_apply]
    exact Finset.sum_comm
  let pst : QState (S × (W × R)) := ⟨vecMulVec u (star u), posSemidef_vecMulVec_self_star u, hutr⟩
  let θ' : QState (S × E) := MarkovTensor.relabel (Equiv.prodComm E S) θ
  have hm' : partialTraceRight pst.val = partialTraceRight θ'.val := by
    ext s s'
    have h := congrFun (congrFun hm s) s'
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [partialTraceRight_apply, pst, θ', vecMulVec_apply, Fintype.sum_prod_type, u,
      Pi.star_apply, MarkovTensor.relabel_val, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact h.symm
  obtain ⟨Φ, hΦ⟩ := ImmersedStateRecovery.exists_channel_of_pure_extension pst θ' ⟨u, rfl⟩ hm'
  let Jc : W × R → W × R → E → E → ℂ := fun x y e e' => Φ.toLinearMap (Matrix.single x y 1) e e'
  have hθ : ∀ (e e' : E) (s s' : S), θ.val (e, s) (e', s') =
      ∑ x, ∑ y, u (s, x) * star (u (s', y)) * Jc x y e e' := by
    intro e e' s s'
    have h := congrFun (congrFun (congrArg QState.val hΦ) (s, e)) (s', e')
    change Φ.toLinearMap (bipartiteBlock pst.val s s') e e' = θ.val (e, s) (e', s') at h
    rw [← h]
    have hb : bipartiteBlock pst.val s s' =
        ∑ x, ∑ y, (u (s, x) * star (u (s', y))) • Matrix.single x y (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (bipartiteBlock pst.val s s')]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [hb]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Jc]
  let κ : Matrix ((E × W) × R) ((E × W) × R) ℂ :=
    Matrix.of fun x y => Jc (x.1.2, x.2) (y.1.2, y.2) x.1.1 y.1.1
  have hκ : κ.PosSemidef := by
    let δ : (W × R) × (W × R) → ℂ := fun x => if x.1 = x.2 then 1 else 0
    have hc := (Φ.ancilla (W × R)).cptp.map_posSemidef (posSemidef_vecMulVec_self_star δ)
    have hs := hc.submatrix (fun x : (E × W) × R => ((x.1.2, x.2), x.1.1))
    have he : ((Φ.ancilla (W × R)).toLinearMap (vecMulVec δ (star δ))).submatrix
        (fun x : (E × W) × R => ((x.1.2, x.2), x.1.1))
        (fun x : (E × W) × R => ((x.1.2, x.2), x.1.1)) = κ := by
      ext x y
      change Φ.toLinearMap (bipartiteBlock (vecMulVec δ (star δ)) (x.1.2, x.2) (y.1.2, y.2))
        x.1.1 y.1.1 = Φ.toLinearMap (Matrix.single (x.1.2, x.2) (y.1.2, y.2) 1) x.1.1 y.1.1
      have hb : bipartiteBlock (vecMulVec δ (star δ)) (x.1.2, x.2) (y.1.2, y.2) =
          Matrix.single (x.1.2, x.2) (y.1.2, y.2) 1 := by
        ext a b
        simp only [bipartiteBlock_apply, vecMulVec_apply, Pi.star_apply, δ, Matrix.single_apply]
        by_cases h1 : (x.1.2, x.2) = a <;> by_cases h2 : (y.1.2, y.2) = b <;> simp [h1, h2]
      rw [hb]
    rwa [he] at hs
  have hJtr : ∀ x y : W × R, ∑ e, Jc x y e e = if x = y then 1 else 0 := by
    intro x y
    have h := Φ.cptp.trace_map (Matrix.single x y (1 : ℂ))
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.trace_single_eq_same] at h
      simpa [Matrix.trace, Jc] using h
    · rw [Matrix.trace_single_eq_of_ne _ _ _ hxy] at h
      simpa [Matrix.trace, Jc, hxy] using h
  refine ⟨kernelLift U κ, posSemidef_kernelLift U hκ, ?_, ?_⟩
  · intro v v'
    ext ⟨w, s⟩ ⟨w', s'⟩
    rw [blockMap_apply]
    simp only [one_mul, kernelLift_apply, κ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← sum_rotate (fun r r' e => U (w, s) r * Jc (v, r) (v', r') e e * star (U (w', s') r'))]
    have h1 : ∀ r r' : R, ∑ e, U (w, s) r * Jc (v, r) (v', r') e e * star (U (w', s') r') =
        U (w, s) r * (if (v, r) = (v', r') then 1 else 0) * star (U (w', s') r') := by
      intro r r'
      rw [← hJtr, Finset.mul_sum, Finset.sum_mul]
    simp only [h1]
    by_cases hv : v = v'
    · subst hv
      simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, hv]
  · ext ⟨e, s⟩ ⟨e', s'⟩
    rw [blockMap_apply, Fintype.sum_prod_type, hθ]
    simp only [one_mul, kernelLift_apply, κ, Matrix.of_apply, Fintype.sum_prod_type, u]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v' _ =>
      Finset.sum_congr rfl fun r' _ => ?_
    ring


/-- Every compatible extension of the exterior marginals of a pure family by
an ancilla is the image of the family under a completely positive
trace-preserving map on `W`, given here by its Choi matrix. -/
theorem Tower.Pure.exists_choi {T : Tower I G} {ψ : ∀ i, QState (W × G i)}
    (hpure : T.Pure ψ) (hψ : T.Compatible fun i => (ψ i).val)
    {E : Type u} [Fintype E] [DecidableEq E] (θ : ∀ i, QState (E × G i))
    (hθ : T.Compatible fun i => (θ i).val)
    (hm : ∀ i, (θ i).val.partialTraceLeft = (ψ i).val.partialTraceLeft) :
    ∃ τ : Matrix (E × W) (E × W) ℂ, τ.PosSemidef ∧
      (∀ v v' : W, ∑ e, τ (e, v) (e, v') = if v = v' then 1 else 0) ∧
      ∀ (i : I) (e e' : E) (g g' : G i), (θ i).val (e, g) (e', g') =
        ∑ v, ∑ v', τ (e, v) (e', v') * (ψ i).val (v, g) (v', g') := by
  classical
  have hfin : ∀ j : I, ∃ X : Operator (((E × W) × W) × G j), X.PosSemidef ∧
      (∀ v v' : W, blockMap (J := E) (fun _ _ _ => 1) (fun w _ e => ((e, v), w))
        (fun _ w' e => ((e, v'), w')) X = (if v = v' then (1 : ℂ) else 0) • (ψ j).val) ∧
      blockMap (K' := E) (J := W × W) (fun _ _ _ => 1) (fun e _ k => ((e, k.1), k.1))
        (fun _ e' k => ((e', k.2), k.2)) X = (θ j).val := by
    intro j
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ψ j).positive.nonneg
    have hU : (ψ j).val = Bᴴ * Bᴴᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hB
    have h := exists_extension_lift Bᴴ (by rw [← hU]; exact (ψ j).trace_one) (θ j)
      (by rw [← hU]; exact hm j)
    rwa [← hU] at h
  choose Ξ hΞpsd hΞT hΞL using hfin
  have hdiag : ∀ (i : I) (X : Operator (((E × W) × W) × G i)),
      (∀ v v' : W, blockMap (J := E) (fun _ _ _ => 1) (fun w _ e => ((e, v), w))
        (fun _ w' e => ((e, v'), w')) X = (if v = v' then (1 : ℂ) else 0) • (ψ i).val) →
      ancillaTrace X = ((Fintype.card W : ℝ) : ℂ) • (ψ i).val := by
    intro i X hX
    have h1 : ancillaTrace X = ∑ v : W, blockMap (J := E) (fun _ _ _ => 1)
        (fun w _ e => ((e, v), w)) (fun _ w' e => ((e, v), w')) X := by
      ext x y
      simp only [ancillaTrace, blockMap, Fintype.sum_prod_type, Matrix.sum_apply]
      exact Finset.sum_comm
    rw [h1]
    simp only [hX, ite_true, one_smul, Finset.sum_const, Finset.card_univ]
    rw [Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
  have htr : ∀ j, (Ξ j).trace.re ≤ (Fintype.card W : ℝ) := by
    intro j
    rw [← trace_ancillaTrace, hdiag j (Ξ j) (hΞT j), Matrix.trace_smul, (ψ j).trace_one]
    simp
  obtain ⟨L, hLc, hLcl⟩ := T.exists_limit Ξ hΞpsd _ htr
  have hLpsd := Tower.limit_posSemidef hLcl hΞpsd
  have hLT : ∀ (v v' : W) (i : I), blockMap (J := E) (fun _ _ _ => 1)
      (fun w _ e => ((e, v), w)) (fun _ w' e => ((e, v'), w')) (L i) =
      (if v = v' then (1 : ℂ) else 0) • (ψ i).val := fun v v' =>
    Tower.limit_blockMap_eq hLcl _ _ _ (hψ.smul _) (fun j => hΞT j v v')
  have hLL := Tower.limit_blockMap_eq hLcl _ _ _ hθ hΞL
  obtain ⟨τ, hτ⟩ := hpure.eq_product L hLc hLpsd (Fintype.card W) (fun i => by
    rw [← ancillaTrace_eq_sum, hdiag i (L i) (fun v v' => hLT v v' i), sub_self]
    exact Matrix.PosSemidef.zero)
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨τ, posSemidef_of_product (hLpsd i0) (ψ i0).trace_one (hτ i0), ?_, ?_⟩
  · intro v v'
    have hx : ∀ x : W × G i0, (∑ e, τ (e, v) (e, v')) * (ψ i0).val x x =
        (if v = v' then (1 : ℂ) else 0) * (ψ i0).val x x := by
      rintro ⟨w, g⟩
      have h := congrFun (congrFun (hLT v v' i0) (w, g)) (w, g)
      rw [blockMap_apply] at h
      simp only [one_mul, Matrix.smul_apply, smul_eq_mul] at h
      rw [← h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => (hτ i0 (e, v) (e, v') (w, g) (w, g)).symm
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hx x
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    have ht : ∑ x, (ψ i0).val x x = 1 := (ψ i0).trace_one
    rwa [ht, mul_one, mul_one] at hs
  · intro i e e' g g'
    have h := congrFun (congrFun (hLL i) (e, g)) (e', g')
    rw [blockMap_apply, Fintype.sum_prod_type] at h
    simp only [one_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ =>
      hτ i (e, v) (e', v') (v, g) (v', g')

/-- The linear map with a given Choi matrix. -/
def choiMap {E : Type*} [Fintype E] (τ : Matrix (E × W) (E × W) ℂ) :
    Operator W →ₗ[ℂ] Operator E where
  toFun X := Matrix.of fun e e' => ∑ v, ∑ v', τ (e, v) (e', v') * X v v'
  map_add' X Y := by
    ext e e'
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext e e'
    simp [Finset.mul_sum, mul_left_comm]

omit [DecidableEq W] in
theorem choiMap_apply {E : Type*} [Fintype E] (τ : Matrix (E × W) (E × W) ℂ)
    (X : Operator W) (e e' : E) :
    choiMap τ X e e' = ∑ v, ∑ v', τ (e, v) (e', v') * X v v' := rfl

/-- A positive Choi matrix with identity partial trace gives a channel. -/
theorem choiMap_isKrausCPTP {E : Type*} [Fintype E] [DecidableEq E]
    {τ : Matrix (E × W) (E × W) ℂ} (hτ : τ.PosSemidef)
    (htr : ∀ v v' : W, ∑ e, τ (e, v) (e, v') = if v = v' then 1 else 0) :
    IsKrausCPTP (choiMap τ) := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.nonneg
  have hBτ : ∀ x y : E × W, τ x y = ∑ k, star (B k x) * B k y := by
    intro x y
    rw [hB, Matrix.mul_apply]
    rfl
  let en := Fintype.equivFin (E × W)
  let A : Fin (Fintype.card (E × W)) → Matrix E W ℂ :=
    fun k => Matrix.of fun x v => star (B (en.symm k) (x, v))
  refine ⟨_, A, ?_, ?_⟩
  · intro X
    ext x x'
    rw [choiMap_apply, Matrix.sum_apply]
    rw [← Equiv.sum_comp en fun k => (A k * X * (A k)ᴴ) x x']
    simp only [A, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_star, hBτ, Finset.sum_mul]
    rw [sum_rotate]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  · ext v v'
    rw [Matrix.sum_apply]
    rw [← Equiv.sum_comp en fun k => ((A k)ᴴ * A k) v v']
    simp only [A, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_star]
    have h := htr v' v
    simp only [hBτ] at h
    rw [Finset.sum_comm, Matrix.one_apply]
    rw [show (∑ x, ∑ k, B k (x, v) * star (B k (x, v'))) =
      ∑ x, ∑ k, star (B k (x, v')) * B k (x, v) from
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => mul_comm _ _, h]
    simp [eq_comm]

/-- Every compatible extension of the exterior marginals of a pure family by
an ancilla is obtained from the family by a channel on `W`. -/
theorem Tower.Pure.exists_channel_of_extension {T : Tower I G} {ψ : ∀ i, QState (W × G i)}
    (hpure : T.Pure ψ) (hψ : T.Compatible fun i => (ψ i).val)
    {E : Type u} [Fintype E] [DecidableEq E] (θ : ∀ i, QState (E × G i))
    (hθ : T.Compatible fun i => (θ i).val)
    (hm : ∀ i, (θ i).val.partialTraceLeft = (ψ i).val.partialTraceLeft) :
    ∃ Φ : QChannel W E, ∀ i, θ i = (MarkovTensor.amplifyLeft Φ).mapState (ψ i) := by
  obtain ⟨τ, hτ, htr, h⟩ := hpure.exists_choi hψ θ hθ hm
  refine ⟨⟨choiMap τ, choiMap_isKrausCPTP hτ htr⟩, fun i => QState.ext ?_⟩
  ext ⟨e, g⟩ ⟨e', g'⟩
  rw [h]
  rfl

/-- Two channels on `W` with the same action on a pure family have the same
action on every finite purification of the marginal on `W`. -/
theorem Tower.Pure.channel_eq_on_purification {T : Tower I G} {ψ : ∀ i, QState (W × G i)}
    (hpure : T.Pure ψ) (hψ : T.Compatible fun i => (ψ i).val)
    {B : Type*} [Fintype B] [DecidableEq B] (Φ₁ Φ₂ : QChannel W B)
    (h : ∀ i, (MarkovTensor.amplifyLeft Φ₁).mapState (ψ i) =
      (MarkovTensor.amplifyLeft Φ₂).mapState (ψ i))
    {Z : Type*} [Fintype Z] [DecidableEq Z] (φ : QState (Z × W)) (hφ : IsPure φ) (i : I)
    (hmarg : φ.val.partialTraceLeft = (ψ i).val.partialTraceRight) :
    (Φ₁.ancilla Z).mapState φ = (Φ₂.ancilla Z).mapState φ := by
  classical
  obtain ⟨a, ha⟩ := hφ
  apply QState.ext
  ext ⟨z, b⟩ ⟨z', b'⟩
  change Φ₁.toLinearMap (bipartiteBlock φ.val z z') b b' =
    Φ₂.toLinearMap (bipartiteBlock φ.val z z') b b'
  let D : Matrix W W ℂ := Matrix.of fun w w' =>
    Φ₁.toLinearMap (Matrix.single w w' 1) b b' - Φ₂.toLinearMap (Matrix.single w w' 1) b b'
  have hlin : ∀ (Φ : QChannel W B) (X : Operator W), Φ.toLinearMap X b b' =
      ∑ w, ∑ w', X w w' * Φ.toLinearMap (Matrix.single w w' 1) b b' := by
    intro Φ X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    have hs : Matrix.single w w' (X w w') = X w w' • Matrix.single w w' (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul]
    rfl
  have hdiff : ∀ X : Operator W, Φ₁.toLinearMap X b b' - Φ₂.toLinearMap X b b' =
      ∑ w, ∑ w', X w w' * D w w' := by
    intro X
    rw [hlin Φ₁, hlin Φ₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w' _ => by simp [D, mul_sub]
  have hM : ∀ (j : I) (g g' : G j), ∑ w, ∑ w', Dᵀ w' w * (ψ j).val (w, g) (w', g') = 0 := by
    intro j g g'
    have h1 := congrFun (congrFun (congrArg QState.val (h j)) (b, g)) (b', g')
    change Φ₁.toLinearMap (bipartiteSlice (ψ j).val g g') b b' =
      Φ₂.toLinearMap (bipartiteSlice (ψ j).val g g') b b' at h1
    have h2 := hdiff (bipartiteSlice (ψ j).val g g')
    rw [h1, sub_self] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => by
      simp [mul_comm]
  have hs := hpure.sandwich_eq_zero hψ Dᵀ hM i
  rw [← hmarg] at hs
  let Am : Matrix Z W ℂ := Matrix.of fun z w => a (z, w)
  have hPL : φ.val.partialTraceLeft = (Amᴴ * Am)ᵀ := by
    ext w w'
    simp [partialTraceLeft_apply, ha, vecMulVec_apply, Matrix.mul_apply, Am, mul_comm]
  have h3 : Amᴴ * Am * D * (Amᴴ * Am) = 0 := by
    have h4 := congrArg Matrix.transpose hs
    rw [hPL] at h4
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h4
  have h5 : Am * D * Amᴴ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    calc ((Am * D * Amᴴ)ᴴ * (Am * D * Amᴴ)).trace
        = (Am * (Dᴴ * Amᴴ * (Am * D * Amᴴ))).trace := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Dᴴ * Amᴴ * (Am * D * Amᴴ) * Am).trace := Matrix.trace_mul_comm _ _
      _ = (Dᴴ * (Amᴴ * Am * D * (Amᴴ * Am))).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h3, Matrix.mul_zero, Matrix.trace_zero]
  have h6 := hdiff (bipartiteBlock φ.val z z')
  have h7 : ∑ w, ∑ w', bipartiteBlock φ.val z z' w w' * D w w' = (Am * D * Amᴴ) z z' := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Am, Matrix.of_apply,
      bipartiteBlock_apply, ha, vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [h7, h5, Matrix.zero_apply] at h6
  exact sub_eq_zero.mp h6

end ExtendibilityPaper.SectionTen
