import ExtendibilityPaper.SectionTen.GlobalGroundCompact

/-! A nonempty frustration-free ground space on an infinite spin system
contains a global state that is pure among all global states. -/
noncomputable section
open Set Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionTen
open FiniteSystem
universe u
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι : Type*}

private theorem fixes_iff_zero_penalty {A : Type*} [Fintype A] [DecidableEq A]
    {q : Operator A} (proj : IsStarProjection q) (ρ : QState A) :
    q * ρ.val = ρ.val ↔ energy (1-q) ρ = 0 := by
  rw [energy_zero_iff_mul_zero _ (LocalHamiltonian.penalty_positive proj),sub_mul,one_mul,
    sub_eq_zero,eq_comm]

/-- The global zero-energy states form a face. In a nontrivial convex
decomposition of a ground state, both summands minimize each local penalty. -/
theorem zeroEnergy_of_global_mixture (K : LocalHamiltonian H ι)
    {ψ ψ₁ ψ₂ : GlobalState H} (ground : ψ.ZeroEnergy K) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (mix : ∀ s, (ψ.state s).val =
      (t : ℂ) • (ψ₁.state s).val + ((1-t : ℝ) : ℂ) • (ψ₂.state s).val) :
    ψ₁.ZeroEnergy K ∧ ψ₂.ZeroEnergy K := by
  have fix (i : ι) : K.Q i * (ψ.state (K.support i)).val = (ψ.state (K.support i)).val := by
    have h := ground (K.support i) i (Finset.Subset.refl _)
    rwa [ψ.consistent] at h
  have each (i : ι) :
      energy (1-K.Q i) (ψ₁.state (K.support i)) = 0 ∧
      energy (1-K.Q i) (ψ₂.state (K.support i)) = 0 := by
    have orig := (fixes_iff_zero_penalty (K.projection i) _).mp (fix i)
    have positive (ρ : QState (Basis H (K.support i))) :
        0 ≤ energy (1-K.Q i) ρ := (Complex.nonneg_iff.mp ((K.term_positive i).trace_mul_nonneg ρ.positive)).1
    have split :
        t * energy (1-K.Q i) (ψ₁.state (K.support i)) +
        (1-t) * energy (1-K.Q i) (ψ₂.state (K.support i)) = 0 := by
      unfold energy at *
      rw [mix, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul,Matrix.trace_smul] at orig
      simpa [smul_eq_mul, Complex.mul_re] using orig
    obtain ⟨left,right⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ht.le (positive _)) (mul_nonneg (sub_pos.mpr ht').le (positive _))).mp split
    exact ⟨(mul_eq_zero.mp left).resolve_left ht.ne',
      (mul_eq_zero.mp right).resolve_left (sub_pos.mpr ht').ne'⟩
  constructor
  · intro s i hi
    rw [ψ₁.consistent]
    exact (fixes_iff_zero_penalty (K.projection i) _).mpr (each i).1
  · intro s i hi
    rw [ψ₂.consistent]
    exact (fixes_iff_zero_penalty (K.projection i) _).mpr (each i).2

/-- A single zero-energy global state suffices for the pure reference in
the two complementary LTQO lemmas, with the full infinite exterior. -/
theorem exists_global_pure_zeroEnergy (K : LocalHamiltonian H ι)
    {σ : GlobalState H} (ground : σ.ZeroEnergy K) :
    ∃ ψ : GlobalState H, ψ.IsPure ∧ ψ.ZeroEnergy K := by
  have nonempty : (groundCoordinates K).Nonempty :=
    ⟨_,(mem_groundCoordinates_iff K _).mpr ⟨σ,ground,fun _ => rfl⟩⟩
  letI : LocallyConvexSpace ℝ ((s : Finset Ω) → Operator (Basis H s)) := by
    change LocallyConvexSpace ℝ ((s : Finset Ω) → Basis H s → Basis H s → ℂ)
    infer_instance
  obtain ⟨x,hx⟩ := (isCompact_groundCoordinates K).extremePoints_nonempty nonempty
  obtain ⟨inside,extreme⟩ := mem_extremePoints_iff_left.mp hx
  obtain ⟨ψ,hψ,coord⟩ := (mem_groundCoordinates_iff K _).mp inside
  refine ⟨ψ,?_,hψ⟩
  intro ψ₁ ψ₂ t ht ht' mix
  obtain ⟨h₁,h₂⟩ := zeroEnergy_of_global_mixture K hψ ht ht' mix
  let m (τ : GlobalState H) := fun s => (τ.state s).val
  have mem (τ : GlobalState H) (hτ : τ.ZeroEnergy K) : m τ ∈ groundCoordinates K :=
    (mem_groundCoordinates_iff K _).mpr ⟨τ,hτ,fun _ => rfl⟩
  have line : x ∈ openSegment ℝ (m ψ₁) (m ψ₂) := by
    refine ⟨t,1-t,ht,sub_pos.mpr ht',by ring,?_⟩
    funext s
    rw [←coord s,mix]
    ext i j
    simp [m,Complex.real_smul]
  have same := extreme _ (mem ψ₁ h₁) _ (mem ψ₂ h₂) line
  exact GlobalState.ext fun s => QState.ext ((congrFun same s).trans (coord s).symm)

end ExtendibilityPaper.SectionTen
#print axioms ExtendibilityPaper.SectionTen.exists_global_pure_zeroEnergy
