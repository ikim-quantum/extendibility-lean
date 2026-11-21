import ExtendibilityPaper.Quantum.Marginals

/-!
# Finite spin systems and their physical restrictions

The basis of a finite region is the dependent product of its site bases.
Restriction is the actual partial trace after separating the retained and
discarded coordinates. No consistency equations are assumed as axioms.
-/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The tensor-product basis of a finite set of sites. -/
abbrev Basis (s : Finset Ω) := (i : s) → H i

variable {H} {s t u : Finset Ω}

/-- Combine a configuration on the retained sites with one on the discarded sites. -/
def paste (_h : t ⊆ s) (x : Basis H t) (z : Basis H (s \ t)) : Basis H s :=
  fun i => if hi : i.val ∈ t then x ⟨i.val, hi⟩
    else z ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩

/-- Separate the coordinates of a configuration into retained and discarded sites. -/
def split (h : t ⊆ s) : Basis H s ≃ Basis H t × Basis H (s \ t) where
  toFun x := (fun i => x ⟨i.val, h i.property⟩,
    fun i => x ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)
  invFun p := paste h p.1 p.2
  left_inv x := by
    funext i
    simp only [paste]
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [paste, i.property]
    · funext i
      simp [paste, (Finset.mem_sdiff.mp i.property).2]

/-- The CPTP map tracing out all sites outside the smaller region. -/
def restriction (h : t ⊆ s) : QChannel (Basis H s) (Basis H t) :=
  (QChannel.traceRight (Basis H t) (Basis H (s \ t))).comp
    (QChannel.reindex (split h))

/-- Restriction of a density matrix to a smaller finite region. -/
def restrictState (h : t ⊆ s) (ρ : QState (Basis H s)) : QState (Basis H t) :=
  (restriction h).mapState ρ

theorem restriction_apply (h : t ⊆ s) (X : Operator (Basis H s))
    (x y : Basis H t) :
    (restriction h).toLinearMap X x y =
      ∑ z : Basis H (s \ t), X (paste h x z) (paste h y z) := by
  rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
@[simp] theorem paste_self (x : Basis H s) (z : Basis H (s \ s)) :
    paste (Finset.Subset.refl s) x z = x := by
  funext i
  simp [paste, i.property]

@[simp] theorem restriction_self (X : Operator (Basis H s)) :
    (restriction (H := H) (Finset.Subset.refl s)).toLinearMap X = X := by
  ext x y
  simp [restriction_apply]

@[simp] theorem restrictState_self (ρ : QState (Basis H s)) :
    restrictState (Finset.Subset.refl s) ρ = ρ := by
  apply QState.ext
  exact restriction_self ρ.val

/-- The sites discarded by two nested restrictions form two disjoint groups. -/
def discardSplit (hts : t ⊆ s) (hut : u ⊆ t) :
    Basis H (s \ u) ≃ Basis H (t \ u) × Basis H (s \ t) where
  toFun z :=
    (fun i => z ⟨i.val, Finset.mem_sdiff.mpr
      ⟨hts (Finset.mem_sdiff.mp i.property).1, (Finset.mem_sdiff.mp i.property).2⟩⟩,
     fun i => z ⟨i.val, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp i.property).1,
        fun hui => (Finset.mem_sdiff.mp i.property).2 (hut hui)⟩⟩)
  invFun p := fun i => if hit : i.val ∈ t then
    p.1 ⟨i.val, Finset.mem_sdiff.mpr ⟨hit, (Finset.mem_sdiff.mp i.property).2⟩⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp i.property).1, hit⟩⟩
  left_inv z := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [(Finset.mem_sdiff.mp i.property).1]
    · funext i
      simp [(Finset.mem_sdiff.mp i.property).2]

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem paste_trans (hts : t ⊆ s) (hut : u ⊆ t) (x : Basis H u)
    (zt : Basis H (t \ u)) (zs : Basis H (s \ t)) :
    paste hts (paste hut x zt) zs =
      paste (hut.trans hts) x ((discardSplit hts hut).symm (zt, zs)) := by
  funext i
  by_cases hui : i.val ∈ u
  · simp [paste, hui, hut hui]
  · by_cases hit : i.val ∈ t
    · simp [paste, discardSplit, hui, hit]
    · simp [paste, discardSplit, hui, hit]

/-- Successive physical restrictions equal direct restriction. -/
theorem restriction_comp (hts : t ⊆ s) (hut : u ⊆ t)
    (X : Operator (Basis H s)) :
    (restriction hut).toLinearMap ((restriction hts).toLinearMap X) =
      (restriction (hut.trans hts)).toLinearMap X := by
  ext x y
  simp only [restriction_apply]
  simp_rw [paste_trans]
  simpa only [Fintype.sum_prod_type] using
    (Equiv.sum_comp (discardSplit (H := H) hts hut).symm
      (fun z => X (paste (hut.trans hts) x z) (paste (hut.trans hts) y z)))

@[simp] theorem restrictState_trans (hts : t ⊆ s) (hut : u ⊆ t)
    (ρ : QState (Basis H s)) :
    restrictState hut (restrictState hts ρ) = restrictState (hut.trans hts) ρ := by
  apply QState.ext
  exact restriction_comp hts hut ρ.val

theorem restriction_self_linearMap :
    (restriction (H := H) (Finset.Subset.refl s)).toLinearMap = LinearMap.id := by
  ext X x y
  exact congrFun (congrFun (restriction_self X) x) y

theorem restriction_comp_linearMap (hts : t ⊆ s) (hut : u ⊆ t) :
    ((restriction (H := H) hut).toLinearMap).comp (restriction hts).toLinearMap =
      (restriction (hut.trans hts)).toLinearMap := by
  ext X x y
  exact congrFun (congrFun (restriction_comp hts hut X) x) y

/-- The empty region has exactly one normalized state. -/
theorem empty_state_unique (ρ σ : QState (Basis H ∅)) : ρ = σ := by
  apply QState.ext
  ext i j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have hi : (default : Basis H ∅) = i := Subsingleton.elim _ _
  have hρ : ρ.val i i = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_unique, hi] using ρ.trace_one
  have hσ : σ.val i i = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_unique, hi] using σ.trace_one
  exact hρ.trans hσ.symm

/-- Restricting any two states to the empty region gives the same state. -/
theorem restrictState_empty_eq (ρ : QState (Basis H s)) (σ : QState (Basis H t)) :
    restrictState (Finset.empty_subset s) ρ = restrictState (Finset.empty_subset t) σ :=
  empty_state_unique _ _

end ExtendibilityPaper.FiniteSystem
