import ExtendibilityPaper.SectionTen.UnboundedComplementStates
import ExtendibilityPaper.SectionTen.UnboundedComplementPurifier

/-! Pure states of an unbounded spin system and the tower of finite parts
of the exterior of a finite window.

A global state is pure when it is an extreme point of the convex set of
global states. For compatible families of finite density matrices this is
the usual notion for states of the quasi-local algebra. No finite marginal
of a pure state of an unbounded system needs to be pure. -/

noncomputable section
universe u
namespace ExtendibilityPaper
open FiniteSystem Matrix
open scoped ComplexOrder

variable {Ω : Type u} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- A global state is pure when it is not a proper mixture of two different
global states. -/
def GlobalState.IsPure (ψ : GlobalState H) : Prop :=
  ∀ (ψ₁ ψ₂ : GlobalState H) (t : ℝ), 0 < t → t < 1 →
    (∀ s, (ψ.state s).val =
      (t : ℂ) • (ψ₁.state s).val + ((1 - t : ℝ) : ℂ) • (ψ₂.state s).val) →
    ψ₁ = ψ

/-- A positive compatible family dominated by a pure state is a multiple of
that state. -/
theorem GlobalState.IsPure.eq_smul_of_dominated {ψ : GlobalState H} (hψ : ψ.IsPure)
    (θ : ∀ s : Finset Ω, Operator (Basis H s)) (hpsd : ∀ s, (θ s).PosSemidef)
    (hc : ∀ {s t : Finset Ω} (h : t ⊆ s), (restriction h).toLinearMap (θ s) = θ t)
    (N : ℝ) (hdom : ∀ s, ((N : ℂ) • (ψ.state s).val - θ s).PosSemidef) :
    ∃ c : ℂ, ∀ s, θ s = c • (ψ.state s).val := by
  have htr : ∀ s, (θ s).trace = (θ ∅).trace := fun s => by
    rw [← hc (Finset.empty_subset s)]
    exact ((restriction (Finset.empty_subset s)).cptp.trace_map (θ s)).symm
  obtain ⟨t0, ht0, hT⟩ : ∃ t0 : ℝ, 0 ≤ t0 ∧ (θ ∅).trace = (t0 : ℂ) := by
    have h := (hpsd ∅).trace_nonneg
    refine ⟨(θ ∅).trace.re, (Complex.nonneg_iff.mp h).1, ?_⟩
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h).2.symm)
  have hN : t0 ≤ N := by
    have h := (hdom ∅).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, (ψ.state ∅).trace_one, hT] at h
    have h' := (Complex.nonneg_iff.mp h).1
    simpa using h'
  rcases ht0.eq_or_lt with h0 | h0
  · refine ⟨0, fun s => ?_⟩
    rw [zero_smul]
    exact (hpsd s).trace_eq_zero_iff.mp (by rw [htr s, hT, ← h0]; simp)
  rcases hN.eq_or_lt with h1 | h1
  · refine ⟨N, fun s => ?_⟩
    have hz : ((N : ℂ) • (ψ.state s).val - θ s).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, (ψ.state s).trace_one, htr s, hT, h1]
      simp
    exact (sub_eq_zero.mp ((hdom s).trace_eq_zero_iff.mp hz)).symm
  have hNpos : 0 < N := h0.trans h1
  have hd : 0 < N - t0 := sub_pos.mpr h1
  let ψ₁ : GlobalState H :=
    { state := fun s => ⟨((1 / t0 : ℝ) : ℂ) • θ s,
        (hpsd s).smul (Complex.zero_le_real.mpr (by positivity)), by
          rw [Matrix.trace_smul, htr s, hT, smul_eq_mul, ← Complex.ofReal_mul,
            one_div_mul_cancel h0.ne', Complex.ofReal_one]⟩
      consistent := fun {s t} h => by
        apply QState.ext
        change (restriction h).toLinearMap (((1 / t0 : ℝ) : ℂ) • θ s) =
          ((1 / t0 : ℝ) : ℂ) • θ t
        rw [map_smul, hc h] }
  let ψ₂ : GlobalState H :=
    { state := fun s => ⟨((1 / (N - t0) : ℝ) : ℂ) • ((N : ℂ) • (ψ.state s).val - θ s),
        (hdom s).smul (Complex.zero_le_real.mpr (by positivity)), by
          rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, (ψ.state s).trace_one,
            htr s, hT, smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, one_div_mul_cancel hd.ne', Complex.ofReal_one]⟩
      consistent := fun {s t} h => by
        apply QState.ext
        change (restriction h).toLinearMap
          (((1 / (N - t0) : ℝ) : ℂ) • ((N : ℂ) • (ψ.state s).val - θ s)) =
          ((1 / (N - t0) : ℝ) : ℂ) • ((N : ℂ) • (ψ.state t).val - θ t)
        have hs : (restriction h).toLinearMap (ψ.state s).val = (ψ.state t).val :=
          congrArg QState.val (ψ.consistent h)
        rw [map_smul, map_sub, map_smul, hc h, hs] }
  have hconv : ∀ s, (ψ.state s).val =
      ((t0 / N : ℝ) : ℂ) • (ψ₁.state s).val + ((1 - t0 / N : ℝ) : ℂ) • (ψ₂.state s).val := by
    intro s
    have ht0c : (t0 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hdc : (N : ℂ) - t0 ≠ 0 := by exact_mod_cast hd.ne'
    ext x y
    simp only [ψ₁, ψ₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h := hψ ψ₁ ψ₂ (t0 / N) (div_pos h0 hNpos) ((div_lt_one hNpos).mpr h1) hconv
  refine ⟨t0, fun s => ?_⟩
  have hs : ((1 / t0 : ℝ) : ℂ) • θ s = (ψ.state s).val :=
    congrArg (fun χ : GlobalState H => (χ.state s).val) h
  rw [← hs, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel h0.ne', Complex.ofReal_one,
    one_smul]

/-- Purity is equivalent to the domination property: the definition is the
usual one for states of the quasi-local algebra. -/
theorem GlobalState.isPure_iff_dominated (ψ : GlobalState H) :
    ψ.IsPure ↔ ∀ θ : ∀ s : Finset Ω, Operator (Basis H s), (∀ s, (θ s).PosSemidef) →
      (∀ {s t : Finset Ω} (h : t ⊆ s), (restriction h).toLinearMap (θ s) = θ t) →
      ∀ N : ℝ, (∀ s, ((N : ℂ) • (ψ.state s).val - θ s).PosSemidef) →
      ∃ c : ℂ, ∀ s, θ s = c • (ψ.state s).val := by
  constructor
  · intro h θ hpsd hc N hdom
    exact h.eq_smul_of_dominated θ hpsd hc N hdom
  · intro h ψ₁ ψ₂ t ht0 ht1 hconv
    obtain ⟨c, hc⟩ := h (fun s => (t : ℂ) • (ψ₁.state s).val)
      (fun s => (ψ₁.state s).positive.smul (Complex.zero_le_real.mpr ht0.le))
      (fun {s t'} h' => by
        have hs : (restriction h').toLinearMap (ψ₁.state s).val = (ψ₁.state t').val :=
          congrArg QState.val (ψ₁.consistent h')
        rw [map_smul, hs]) 1
      (fun s => by
        have he : ((1 : ℝ) : ℂ) • (ψ.state s).val - (t : ℂ) • (ψ₁.state s).val =
            ((1 - t : ℝ) : ℂ) • (ψ₂.state s).val := by
          rw [hconv s, Complex.ofReal_one, one_smul, add_sub_cancel_left]
        rw [he]
        exact (ψ₂.state s).positive.smul (Complex.zero_le_real.mpr (sub_pos.mpr ht1).le))
    have hct : (t : ℂ) = c := by
      have h1 := congrArg Matrix.trace (hc ∅)
      rwa [Matrix.trace_smul, Matrix.trace_smul, (ψ₁.state ∅).trace_one, (ψ.state ∅).trace_one,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have ht : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    apply GlobalState.ext
    intro s
    apply QState.ext
    have h2 := hc s
    rw [← hct] at h2
    exact smul_right_injective _ ht h2

namespace SectionTen

/-- The finite sets of sites outside a finite window. -/
abbrev ExteriorIndex (W : Finset Ω) := {F : Finset Ω // Disjoint W F}

instance (W : Finset Ω) : Nonempty (ExteriorIndex W) :=
  ⟨⟨∅, Finset.disjoint_empty_right W⟩⟩

instance (W : Finset Ω) : IsDirected (ExteriorIndex W) (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.1 ∪ b.1, Finset.disjoint_union_right.mpr ⟨a.2, b.2⟩⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩⟩

variable (H) in
/-- The finite parts of the exterior of a window with the physical
restrictions between them. -/
def exteriorTower (W : Finset Ω) : Tower (ExteriorIndex W) (fun F => Basis H F.1) where
  res h := restriction h
  res_comp hij hjk X := restriction_comp hjk hij X

/-- The density matrix of a global state on the window and a finite part of
its exterior, with the two tensor factors separated. -/
def windowState (ψ : GlobalState H) (W : Finset Ω) (F : ExteriorIndex W) :
    QState (Basis H W × Basis H F.1) :=
  (QChannel.reindex (unionSplit F.2)).mapState (ψ.state (W ∪ F.1))

theorem windowState_compatible (ψ : GlobalState H) (W : Finset Ω) :
    (exteriorTower H W).Compatible fun F => (windowState ψ W F).val := by
  intro F F' h
  have hc : (restriction (Finset.union_subset_union (Finset.Subset.refl W) h)).toLinearMap
      (ψ.state (W ∪ F'.1)).val = (ψ.state (W ∪ F.1)).val :=
    congrArg QState.val (ψ.consistent (Finset.union_subset_union (Finset.Subset.refl W) h))
  have hr := restriction_union_subregion F'.2 h (ψ.state (W ∪ F'.1)).val
  rw [hc] at hr
  exact hr.symm

/-- Purity of a global state, expressed on the window and the finite parts
of its exterior. -/
theorem exteriorTower_pure {ψ : GlobalState H} (hψ : ψ.IsPure) (W : Finset Ω) :
    (exteriorTower H W).Pure (windowState ψ W) := by
  intro θ N hpsd hc hdom
  classical
  have hd : ∀ s : Finset Ω, Disjoint W (s \ W) := fun s => Finset.disjoint_sdiff
  have hsub : ∀ s : Finset Ω, s ⊆ W ∪ s \ W := fun s x hx => by
    by_cases hW : x ∈ W
    · exact Finset.mem_union_left _ hW
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hW⟩)
  have hjoin : ∀ (F F' : ExteriorIndex W) (h : F ≤ F')
      (X : Operator (Basis H W × Basis H F'.1)),
      (QChannel.reindex (unionSplit F.2).symm).toLinearMap
        (((restriction h).ancilla (Basis H W)).toLinearMap X) =
      (restriction (Finset.union_subset_union (Finset.Subset.refl W) h)).toLinearMap
        ((QChannel.reindex (unionSplit F'.2).symm).toLinearMap X) := by
    intro F F' h X
    apply reindex_injective (unionSplit (H := H) F.2)
    rw [reindex_inverse_apply]
    have hr := restriction_union_subregion F'.2 h
      ((QChannel.reindex (unionSplit F'.2).symm).toLinearMap X)
    rw [reindex_inverse_apply] at hr
    exact hr.symm
  let Θ : ∀ s : Finset Ω, Operator (Basis H s) := fun s =>
    (restriction (hsub s)).toLinearMap
      ((QChannel.reindex (unionSplit (hd s)).symm).toLinearMap (θ ⟨s \ W, hd s⟩))
  have hΘpsd : ∀ s, (Θ s).PosSemidef := fun s =>
    (restriction (hsub s)).cptp.map_posSemidef
      ((QChannel.reindex (unionSplit (hd s)).symm).cptp.map_posSemidef (hpsd _))
  have hΘc : ∀ {s t : Finset Ω} (h : t ⊆ s), (restriction h).toLinearMap (Θ s) = Θ t := by
    intro s t h
    have hF : (⟨t \ W, hd t⟩ : ExteriorIndex W) ≤ ⟨s \ W, hd s⟩ :=
      Finset.sdiff_subset_sdiff h (Finset.Subset.refl W)
    have h1 : θ ⟨t \ W, hd t⟩ = ((restriction hF).ancilla (Basis H W)).toLinearMap
        (θ ⟨s \ W, hd s⟩) := (hc hF).symm
    change (restriction h).toLinearMap ((restriction (hsub s)).toLinearMap _) =
      (restriction (hsub t)).toLinearMap
        ((QChannel.reindex (unionSplit (hd t)).symm).toLinearMap (θ ⟨t \ W, hd t⟩))
    rw [h1, hjoin ⟨t \ W, hd t⟩ ⟨s \ W, hd s⟩ hF, restriction_comp, restriction_comp]
  have hΘdom : ∀ s, ((N : ℂ) • (ψ.state s).val - Θ s).PosSemidef := by
    intro s
    have h1 : (ψ.state s).val = (restriction (hsub s)).toLinearMap
        ((QChannel.reindex (unionSplit (hd s)).symm).toLinearMap
          (windowState ψ W ⟨s \ W, hd s⟩).val) := by
      have h2 : (QChannel.reindex (unionSplit (hd s)).symm).toLinearMap
          (windowState ψ W ⟨s \ W, hd s⟩).val = (ψ.state (W ∪ s \ W)).val := by
        have h3 := reindex_inverse_apply (unionSplit (H := H) (hd s)).symm
          (ψ.state (W ∪ s \ W)).val
        rw [Equiv.symm_symm] at h3
        exact h3
      rw [h2]
      exact (congrArg QState.val (ψ.consistent (hsub s))).symm
    rw [h1]
    change ((N : ℂ) • (restriction (hsub s)).toLinearMap _ -
      (restriction (hsub s)).toLinearMap _).PosSemidef
    rw [← map_smul, ← map_sub, ← map_smul, ← map_sub]
    exact (restriction (hsub s)).cptp.map_posSemidef
      ((QChannel.reindex (unionSplit (hd s)).symm).cptp.map_posSemidef (hdom _))
  obtain ⟨c, hcΘ⟩ := hψ.eq_smul_of_dominated Θ hΘpsd hΘc N hΘdom
  refine ⟨c, fun F => ?_⟩
  have hF : F ≤ (⟨(W ∪ F.1) \ W, hd _⟩ : ExteriorIndex W) := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,
      fun hW => Finset.disjoint_left.mp F.2 hW hx⟩
  have h1 : (QChannel.reindex (unionSplit F.2).symm).toLinearMap (θ F) = Θ (W ∪ F.1) := by
    rw [← hc hF]
    exact hjoin F _ hF _
  have h2 := congrArg (QChannel.reindex (unionSplit F.2)).toLinearMap
    (h1.trans (hcΘ (W ∪ F.1)))
  rw [reindex_inverse_apply, map_smul] at h2
  exact h2

end SectionTen
end ExtendibilityPaper
