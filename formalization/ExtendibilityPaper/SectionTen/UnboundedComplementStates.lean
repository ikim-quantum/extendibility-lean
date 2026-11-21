import ExtendibilityPaper.SectionTen.ComplementaryLTQO
import ExtendibilityPaper.Quantum.GlobalState

/-! States, zero energy and LTQO on regions that may be unbounded, for
Lemmas `lemma:ltqo_to_sltqo` and `lemma:sltqo_to_larger_ltqo` of Section 10.

A state of a region `R : Set Ω` is a compatible family of finite density
matrices, one for every finite set of sites inside `R`. No Hilbert space of
the whole region and no extension of such a family beyond `R` is assumed.
Ground states of `H_R` are the families all of whose finite marginals are
fixed by every local projector supported in `R`. The LTQO condition on a
pair `A ⊆ R` compares two such families on every finite subset of `A`.

For a finite window `W` and `S ⊆ W`, the set `exterior W S` consists of `S`
together with every site outside `W`. In the manuscript `W = A^{+L}` and the
three exterior regions `A^{[L-ℓ,∞)}`, `A^{[ℓ,∞)}`, `A^{[0,∞)}` are
`exterior W O`, `exterior W M`, `exterior W C`.

This file proves both lemmas with the spherical test stated for the
purifying system used in the manuscript's proofs, namely the complement of
`W` in the global ground state. That form needs neither purity nor the
interior LTQO hypothesis. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Matrix
open scoped ComplexOrder

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- A state of a region that may contain infinitely many sites, given by
its density matrices on the finite sets of sites inside the region. -/
structure RegionState (H : Ω → Type u) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (R : Set Ω) where
  state : ∀ s : Finset Ω, (↑s : Set Ω) ⊆ R → QState (Basis H s)
  consistent : ∀ {s t : Finset Ω} (hs : (↑s : Set Ω) ⊆ R) (h : t ⊆ s),
    restrictState h (state s hs) = state t ((Finset.coe_subset.mpr h).trans hs)

namespace RegionState

variable {R R' : Set Ω}

theorem state_congr (ρ : RegionState H R) {s : Finset Ω} (h h' : (↑s : Set Ω) ⊆ R) :
    ρ.state s h = ρ.state s h' := rfl

/-- Forget the part of a state outside a smaller region. -/
def restrict (ρ : RegionState H R) (h : R' ⊆ R) : RegionState H R' where
  state s hs := ρ.state s (hs.trans h)
  consistent hs h' := ρ.consistent (hs.trans h) h'

/-- The states of a finite region are exactly its density matrices. -/
def ofState {W : Finset Ω} (ρ : QState (Basis H W)) : RegionState H (↑W : Set Ω) where
  state s hs := restrictState (Finset.coe_subset.mp hs) ρ
  consistent hs h := restrictState_trans (Finset.coe_subset.mp hs) h ρ

theorem ofState_state_self {W : Finset Ω} (ρ : QState (Basis H W)) :
    (ofState ρ).state W subset_rfl = ρ := restrictState_self ρ

end RegionState

/-- The part of a global state inside a region. -/
def _root_.ExtendibilityPaper.GlobalState.onRegion (ψ : GlobalState H) (R : Set Ω) :
    RegionState H R where
  state s _ := ψ.state s
  consistent _ h := ψ.consistent h

variable (K : LocalHamiltonian H ι)

/-- Zero energy on a region: every finite marginal is fixed by each local
projector supported in it. -/
def RegionState.ZeroEnergy {R : Set Ω} (ρ : RegionState H R) : Prop :=
  ∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ R), K.ZeroEnergy (ρ.state s hs)

/-- Zero energy of a global state. -/
def _root_.ExtendibilityPaper.GlobalState.ZeroEnergy (ψ : GlobalState H) : Prop :=
  ∀ s : Finset Ω, K.ZeroEnergy (ψ.state s)

/-- Zero energy only has to be tested on the supports of the local terms
inside the region. -/
theorem RegionState.zeroEnergy_iff_terms {R : Set Ω} (ρ : RegionState H R) :
    ρ.ZeroEnergy K ↔ ∀ (i : ι) (hi : (↑(K.support i) : Set Ω) ⊆ R),
      K.Q i * (ρ.state (K.support i) hi).val = (ρ.state (K.support i) hi).val := by
  constructor
  · intro h i hi
    simpa only [restrictState_self] using h (K.support i) hi i (Finset.Subset.refl _)
  · intro h s hs i hi
    rw [ρ.consistent hs hi]
    exact h i _

theorem _root_.ExtendibilityPaper.GlobalState.ZeroEnergy.onRegion {ψ : GlobalState H}
    (h : ψ.ZeroEnergy K) (R : Set Ω) : (ψ.onRegion R).ZeroEnergy K :=
  fun s _ => h s

theorem RegionState.ZeroEnergy.restrict {R R' : Set Ω} {ρ : RegionState H R}
    (h : ρ.ZeroEnergy K) (hR : R' ⊆ R) : (ρ.restrict hR).ZeroEnergy K :=
  fun s hs => h s (hs.trans hR)

/-- Definition `definition:ltqo` for regions that may be unbounded. Two
ground states of the Hamiltonian restricted to `R` have the same density
matrix on every finite set of sites of `A`. -/
def RegionLTQO {A R : Set Ω} (hAR : A ⊆ R) : Prop :=
  ∀ ρ τ : RegionState H R, ρ.ZeroEnergy K → τ.ZeroEnergy K →
    ∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ A),
      ρ.state s (hs.trans hAR) = τ.state s (hs.trans hAR)

/-- On finite regions the definition is the finite-window one. -/
theorem regionLTQO_coe_iff {A W : Finset Ω} (hAW : A ⊆ W) :
    RegionLTQO K (Finset.coe_subset.mpr hAW) ↔ K.LTQO hAW := by
  constructor
  · intro h ρ τ hρ hτ
    exact h (RegionState.ofState ρ) (RegionState.ofState τ)
      (fun _ _ => LocalHamiltonian.ZeroEnergy.restrict K hρ _)
      (fun _ _ => LocalHamiltonian.ZeroEnergy.restrict K hτ _) A subset_rfl
  · intro h ρ τ hρ hτ s hs
    have hsA : s ⊆ A := Finset.coe_subset.mp hs
    have hW : (↑W : Set Ω) ⊆ ↑W := subset_rfl
    have he := h (ρ.state W hW) (τ.state W hW) (hρ W hW) (hτ W hW)
    have hr := congrArg (restrictState (H := H) hsA) he
    simpa only [restrictState_trans, ρ.consistent hW (hsA.trans hAW),
      τ.consistent hW (hsA.trans hAW)] using hr

theorem RegionLTQO.mono {A R A' R' : Set Ω} {hAR : A ⊆ R} (h : RegionLTQO K hAR)
    (hA : A' ⊆ A) (hR : R ⊆ R') : RegionLTQO K ((hA.trans hAR).trans hR) := by
  intro ρ τ hρ hτ s hs
  exact h (ρ.restrict hR) (τ.restrict hR) (hρ.restrict K hR) (hτ.restrict K hR) s (hs.trans hA)

/-- The sites of `S` together with all sites outside the finite window `W`. -/
def exterior (W S : Finset Ω) : Set Ω := {x | x ∈ W → x ∈ S}

omit [DecidableEq Ω] in
theorem exterior_mono (W : Finset Ω) {S T : Finset Ω} (h : S ⊆ T) :
    exterior W S ⊆ exterior W T := fun _ hx hW => h (hx hW)

omit [DecidableEq Ω] in
theorem coe_subset_exterior (W S : Finset Ω) : (↑S : Set Ω) ⊆ exterior W S :=
  fun _ hx _ => hx

theorem coe_union_subset_exterior {W S F : Finset Ω} (hF : Disjoint W F) :
    (↑(S ∪ F) : Set Ω) ⊆ exterior W S := by
  intro x hx hW
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
  · exact h
  · exact (Finset.disjoint_left.mp hF hW h).elim

/-- A finite set of the exterior of `S` lies in `S` together with the part
of the set outside the window. -/
theorem subset_union_sdiff_of_exterior {W S s : Finset Ω}
    (hs : (↑s : Set Ω) ⊆ exterior W S) : s ⊆ S ∪ s \ W := by
  intro x hx
  by_cases hW : x ∈ W
  · exact Finset.mem_union_left _ (hs (Finset.mem_coe.mpr hx) hW)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hW⟩)

variable {O M C W : Finset Ω}

/-- The equality test `eq:sltqo_equality` with the purifying system of the
manuscript's proofs: the complement of the window `W` in a global state.
A candidate is a state of the collar `C` together with the whole exterior.
It has zero energy on the collar and agrees with the reference on the outer
shell `O` together with the exterior. The test asserts agreement on `M`
together with the exterior. Nothing is assumed about the candidate on `W`
outside the collar, where it is not defined. -/
def ExteriorSphericalAt (hOC : O ⊆ C) (hMC : M ⊆ C) (ψ : GlobalState H) : Prop :=
  ∀ θ : RegionState H (exterior W C),
    K.ZeroEnergy (θ.state C (coe_subset_exterior W C)) →
    (∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ exterior W O),
      θ.state s (hs.trans (exterior_mono W hOC)) = ψ.state s) →
    ∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ exterior W M),
      θ.state s (hs.trans (exterior_mono W hMC)) = ψ.state s

/-- Lemma `lemma:ltqo_to_sltqo` with the manuscript's purifying system. The
exterior may be unbounded. The hypotheses are a zero-energy global state,
LTQO for the unbounded pair `A^{[ℓ,∞)} ⊆ A^{[0,∞)}`, and the consequence of
the range bound: every nontrivial term in `A^{[0,∞)}` lies in the collar or
in `A^{[L-ℓ,∞)}`. -/
theorem exteriorSphericalAt_of_exterior_ltqo (hOC : O ⊆ C) (hMC : M ⊆ C)
    (ψ : GlobalState H) (hz : ψ.ZeroEnergy K)
    (hout : RegionLTQO K (exterior_mono W hMC))
    (cover : ∀ i, K.Q i ≠ 1 → (↑(K.support i) : Set Ω) ⊆ exterior W C →
      K.support i ⊆ C ∨ (↑(K.support i) : Set Ω) ⊆ exterior W O) :
    ExteriorSphericalAt (W := W) K hOC hMC ψ := by
  intro θ hC hO s hs
  have hθ : θ.ZeroEnergy K := by
    rw [RegionState.zeroEnergy_iff_terms]
    intro i hi
    by_cases hid : K.Q i = 1
    · rw [hid, one_mul]
    rcases cover i hid hi with h | h
    · have hc := hC i h
      rwa [θ.consistent (coe_subset_exterior W C) h] at hc
    · have hψ := hz (K.support i) i (Finset.Subset.refl _)
      rw [restrictState_self] at hψ
      have he := hO (K.support i) h
      rw [θ.state_congr _ hi] at he
      rwa [he]
  exact hout θ (ψ.onRegion _) hθ (hz.onRegion K _) s hs

/-- Lemma `lemma:sltqo_to_larger_ltqo` with the manuscript's purifying
system. The smaller exterior LTQO may use any region `V` between
`A^{[L-ℓ,∞)}` and `A^{[0,∞)}`. -/
theorem exterior_ltqo_of_exteriorSphericalAt (hOC : O ⊆ C) (hMC : M ⊆ C)
    {V : Set Ω} (hOV : exterior W O ⊆ V) (hVC : V ⊆ exterior W C)
    (ψ : GlobalState H) (hz : ψ.ZeroEnergy K)
    (hs : ExteriorSphericalAt (W := W) K hOC hMC ψ) (ho : RegionLTQO K hOV) :
    RegionLTQO K (exterior_mono W hMC) := by
  have fixed (τ : RegionState H (exterior W C)) (hτ : τ.ZeroEnergy K)
      (s : Finset Ω) (hsM : (↑s : Set Ω) ⊆ exterior W M) :
      τ.state s (hsM.trans (exterior_mono W hMC)) = ψ.state s :=
    hs τ (hτ C _) (fun t ht => ho (τ.restrict hVC) (ψ.onRegion V)
      (hτ.restrict K hVC) (hz.onRegion K V) t ht) s hsM
  intro ρ τ hρ hτ s hsM
  exact (fixed ρ hρ s hsM).trans (fixed τ hτ s hsM).symm

/-- Agreement with a global state on an exterior region can be tested on
the sets `S ∪ F` with `F` finite and disjoint from the window. -/
theorem agree_on_exterior_iff {S T : Finset Ω} (hST : S ⊆ T)
    (θ : RegionState H (exterior W T)) (ψ : GlobalState H) :
    (∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ exterior W S),
      θ.state s (hs.trans (exterior_mono W hST)) = ψ.state s) ↔
    ∀ (F : Finset Ω) (hF : Disjoint W F),
      θ.state (S ∪ F) ((coe_union_subset_exterior hF).trans (exterior_mono W hST)) =
        ψ.state (S ∪ F) := by
  constructor
  · intro h F hF
    exact h (S ∪ F) (coe_union_subset_exterior hF)
  · intro h s hs
    have hsub := subset_union_sdiff_of_exterior hs
    have hd : Disjoint W (s \ W) := Finset.disjoint_sdiff
    have he := congrArg (restrictState (H := H) hsub) (h (s \ W) hd)
    rwa [θ.consistent _ hsub, ψ.consistent hsub] at he

end ExtendibilityPaper.SectionTen
