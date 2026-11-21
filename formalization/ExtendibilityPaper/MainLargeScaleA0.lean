import ExtendibilityPaper.Quantum.A0FixedAnnulus
import ExtendibilityPaper.Quantum.GluedSource
import ExtendibilityPaper.Quantum.RoundFiniteAnnulusReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.Quantum.FiniteEmbeddedReferenceWindow

/-!
# Purifiability on larger scales (A0): finite-site reductions and the round outer-fixed step

Manuscript `thm:extend-A0` (`main.tex`, "Purifiability on
larger scales").  The proof has two annulus steps, both resting on
`cor:fixed-boundary-annulus` (uniqueness of the relative information convex set of an annulus
with a fixed collar), plus monotonicity:

1. *growing `C`* (`B'C' = BC`, `C^{+2r₂} ⊆ C'`): fixed collar `K = C ∖ C⁻` at the **inner**
   boundary of the annulus `X = C' ∖ C⁻`, ancilla `A C⁻`;
2. *shrinking `B`* ("the argument is basically the one above with the roles of the two
   boundaries exchanged"): `V ⊆ BC`, `C^{+2r₁} ⊆ V`, annulus `Z = Y ∖ V` with the **outer**
   boundary `∂Y` fixed and ancilla `A C`;
3. the general `(B', C')` follows by `LocallyPurifiable.enlarge_boundary` /
   `LocallyPurifiable.shrink_interior` (monotonicity, `Quantum/LocalPurifiability*.lean`).

The project's constructed round recovery (`RoundAnnulusRecovery`, `A0FixedAnnulus`) is the
**outer-fixed** one.  Hence this file proves step 2 for concentric round balls completely
(`round_shrink_A0` and variants), and reduces step 1 to the inner-fixed analogue of
that recovery (`a0_grow_step`, `a0_grow_step_region`), which is not in the project yet.

## Contents

* generic type-level calculus (`Dec`, `theta`, `marT`, `pairOf`, `locallyPurifiable_pairOf_iff`):
  purifiability of the `(T, U)` marginal of a pure state `ρ : U × X × (T × V)` is equivalent to
  the decoupling of `U` from `X × V`;
* finite-site layer (`pairState`, `regroupUW`, `regroupG`, `windowSplit`, `marT_windowSplit`,
  `marT_regroupG`, `pairOf_windowSplit`, `pair_iff_dec`, `traceLeft_groupLeft_regroupUW`,
  `traceLeft_groupLeft_regroupG`): the dictionary between physical restrictions to finite site
  sets and the tensor factorizations above;
* `a0_core`: the generic A0 step for a pure state `ρ'' : U × X × Basis w`
  (`A0FixedAnnulus.locallyPurifiable_of_paper_witFiber_subsingleton` read at the finite-site
  level);
* `a0_shrink_step` / `a0_shrink_step_region`: step 2, with spectator `U = Basis u` (the
  decoupled region `C`) and purifier `X`;
* `a0_grow_step` / `a0_grow_step_region`: step 1, with spectator `U = X0` (the purifier) and
  `X = Basis k` (`k = C⁻`).  The geometric input is exactly: `hΞ` (witness readout composed with
  the witness channel is the physical restriction to the annulus `x` followed by a coordinate
  change), `hcol` (same for the fixed collar), `hS` (fixed-boundary annulus uniqueness with
  ancilla `X0 × Basis k`) and `hmemW` (the actual window marginal is a consistent witness);
* `RegionPurifiable`, `regionPairState`: `(B, C)`-purifiability of a finite physical state
  (`def:loc_puri` applied to `σ|_{B ∪ C}`);
* `channel_eq_reindex_restriction`, `readout_channel_eq_reindex_restriction`: the dictionary
  `hΞ`, `hcol` for the actual finite references of `FiniteSelectedReference`;
* `RegionPurifiable.enlarge`, `RegionPurifiable.shrink_interior`: the monotonicity steps
  (`LocallyPurifiable.enlarge_boundary`, `.shrink_interior`) at the level of physical regions;
  `a0_general_assembly`: the manuscript's reduction of the general `(B', C')` to the two annulus
  steps (taken as hypotheses) plus monotonicity;
* `round_shrink_A0`, `round_shrink_A0_of_finiteSource`, `round_shrink_A0_of_guard`: the round
  instance of step 2.  For the terminal round shell of outer radius `L`, collar thickness `R`
  and width `2R`, microscopic extendibility of the finite state `σ` on the scheduled
  configurations at scale `r` (`r ≤ macroscopic · R`, `micro ≤ microscopic · r` from
  `MainScales`) and `C` any bounded region with `C ⊆ {dist ≤ L - 2R - 2r}`:
  `σ|_{B(L-R)}` is `(B(L-R) ∖ C, C)`-purifiable ⟹ `σ|_{B(L-2R)}` is `(B(L-2R) ∖ C, C)`-purifiable.
-/

noncomputable section
open Matrix ExtendibilityPaper ExtendibilityPaper.MarkovTensor ExtendibilityPaper.FiniteSystem
open ExtendibilityPaper.ImmersedConstraints
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper.A0LargeScale


section Generic


variable {U X T V D P Q P' Q' : Type*}
variable [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
variable [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
variable [Fintype P'] [DecidableEq P'] [Fintype Q'] [DecidableEq Q']

/-- A bipartite state is a product of its two marginals. -/
def Dec (ω : QState (P × Q)) : Prop :=
  ω.val = partialTraceRight ω.val ⊗ₖ partialTraceLeft ω.val

theorem Dec.relabel_prodCongr {ω : QState (P × Q)} (h : Dec ω) (e₁ : P ≃ P') (e₂ : Q ≃ Q') :
    Dec (relabel (Equiv.prodCongr e₁ e₂) ω) := by
  unfold Dec at h ⊢
  have hR : partialTraceRight (relabel (Equiv.prodCongr e₁ e₂) ω).val =
      (partialTraceRight ω.val).submatrix e₁.symm e₁.symm := by
    ext i j
    simp only [partialTraceRight_apply, relabel_val, submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply]
    exact Equiv.sum_comp e₂.symm (fun k => ω.val (e₁.symm i, k) (e₁.symm j, k))
  have hL : partialTraceLeft (relabel (Equiv.prodCongr e₁ e₂) ω).val =
      (partialTraceLeft ω.val).submatrix e₂.symm e₂.symm := by
    ext i j
    simp only [partialTraceLeft_apply, relabel_val, submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply]
    exact Equiv.sum_comp e₁.symm (fun k => ω.val (k, e₂.symm i) (k, e₂.symm j))
  rw [hR, hL]
  ext ⟨i, k⟩ ⟨j, l⟩
  have := congrFun (congrFun h (e₁.symm i, e₂.symm k)) (e₁.symm j, e₂.symm l)
  simpa [kroneckerMap_apply] using this

theorem Dec.relabel_prodCongr_iff (ω : QState (P × Q)) (e₁ : P ≃ P') (e₂ : Q ≃ Q') :
    Dec (relabel (Equiv.prodCongr e₁ e₂) ω) ↔ Dec ω := by
  refine ⟨fun h => ?_, fun h => h.relabel_prodCongr e₁ e₂⟩
  have := h.relabel_prodCongr e₁.symm e₂.symm
  have e : relabel (Equiv.prodCongr e₁.symm e₂.symm) (relabel (Equiv.prodCongr e₁ e₂) ω) = ω := by
    apply QState.ext
    ext ⟨i, k⟩ ⟨j, l⟩
    simp
  rwa [e] at this

theorem Dec.relabel_prodComm {ω : QState (P × Q)} (h : Dec ω) :
    Dec (relabel (Equiv.prodComm P Q) ω) := by
  unfold Dec at h ⊢
  have hR : partialTraceRight (relabel (Equiv.prodComm P Q) ω).val = partialTraceLeft ω.val := by
    ext i j
    simp [partialTraceRight_apply, partialTraceLeft_apply]
  have hL : partialTraceLeft (relabel (Equiv.prodComm P Q) ω).val = partialTraceRight ω.val := by
    ext i j
    simp [partialTraceRight_apply, partialTraceLeft_apply]
  rw [hR, hL]
  ext ⟨i, k⟩ ⟨j, l⟩
  have := congrFun (congrFun h (k, i)) (l, j)
  simp only [relabel_val, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, kroneckerMap_apply] at this ⊢
  rw [this, mul_comm]

theorem Dec.relabel_prodComm_iff (ω : QState (P × Q)) :
    Dec (relabel (Equiv.prodComm P Q) ω) ↔ Dec ω := by
  refine ⟨fun h => ?_, fun h => h.relabel_prodComm⟩
  have := h.relabel_prodComm
  have e : relabel (Equiv.prodComm Q P) (relabel (Equiv.prodComm P Q) ω) = ω := by
    apply QState.ext
    ext ⟨i, k⟩ ⟨j, l⟩
    simp
  rwa [e] at this

theorem discardLeft_val' {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ω : QState (P × Q)) (x x' : Q) :
    (discardLeftChannel.mapState ω).val x x' = ∑ a, ω.val (a, x) (a, x') := rfl

theorem discardRight_val' {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ω : QState (P × Q)) (x x' : P) :
    (discardRightChannel.mapState ω).val x x' = ∑ a, ω.val (x, a) (x', a) := rfl

/-- Reorder `U × X × (T × V)` into the Lean shape `A × B × (K × D)`. -/
def theta (e : V ≃ D) : (U × X × (T × V)) ≃ (U × T × (X × D)) where
  toFun z := (z.1, z.2.2.1, z.2.1, e z.2.2.2)
  invFun z := (z.1, z.2.2.1, z.2.1, e.symm z.2.2.2)
  left_inv z := by rcases z with ⟨a, x, t, v⟩; simp
  right_inv z := by rcases z with ⟨a, t, x, d⟩; simp

/-- Marginal discarding the middle `T` factor. -/
def marT (ρ : QState (U × X × (T × V))) : QState (U × X × V) :=
  (((QChannel.traceLeft T V).ancilla X).ancilla U).mapState ρ

theorem marT_val (ρ : QState (U × X × (T × V))) (a a' : U) (x x' : X) (v v' : V) :
    (marT ρ).val (a, x, v) (a', x', v') = ∑ t : T, ρ.val (a, x, t, v) (a', x', t, v') := by
  simp [marT, QChannel.mapState, QChannel.ancilla, QChannel.traceLeft_apply, partialTraceLeft_apply]

theorem marginalAC_theta (e : V ≃ D) (ρ : QState (U × X × (T × V))) :
    LocalPurifiabilityEntropy.marginalAC (relabel (theta e) ρ) =
      relabel (Equiv.prodCongr (Equiv.refl U) (Equiv.prodCongr (Equiv.refl X) e)) (marT ρ) := by
  apply QState.ext
  ext ⟨a, x, d⟩ ⟨a', x', d'⟩
  simp only [LocalPurifiabilityEntropy.marginalAC, discardLeft_val']
  simp [theta, LocalPurifiabilityEntropy.middleFirst]
  rw [marT_val]


/-- Reverse the order of the three tensor factors. -/
def swapAC {A B C : Type*} : (A × B × C) ≃ (C × B × A) where
  toFun z := (z.2.2, z.2.1, z.1)
  invFun z := (z.2.2, z.2.1, z.1)
  left_inv z := by rcases z with ⟨a, b, c⟩; rfl
  right_inv z := by rcases z with ⟨a, b, c⟩; rfl

theorem marginalAC_swapAC {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : QState (A × B × C)) :
    LocalPurifiabilityEntropy.marginalAC (relabel swapAC ψ) =
      relabel (Equiv.prodComm A C) (LocalPurifiabilityEntropy.marginalAC ψ) := by
  apply QState.ext
  ext ⟨c, a⟩ ⟨c', a'⟩
  simp only [LocalPurifiabilityEntropy.marginalAC, discardLeft_val']
  simp [swapAC, LocalPurifiabilityEntropy.middleFirst, discardLeft_val']

/-- The purification of the `(T, U)` marginal, in the purifier-first shape. -/
def purif (ρ : QState (U × X × (T × V))) : QState ((X × V) × T × U) :=
  relabel swapAC (relabel (theta (Equiv.refl V)) ρ)

/-- The `(T, U)` marginal of `ρ` (tracing out `X` and `V`). -/
def pairOf (ρ : QState (U × X × (T × V))) : QState (T × U) :=
  marginalBC (purif ρ)

theorem purif_isPure {ρ : QState (U × X × (T × V))} (h : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure (purif ρ) :=
  (h.relabel _).relabel _

/-- **Lemma R**: purifiability of the `(T, U)` marginal of a pure `ρ` is equivalent to the
decoupling of `U` from `X × V`. -/
theorem locallyPurifiable_pairOf_iff {ρ : QState (U × X × (T × V))}
    (h : LocalPurifiabilityEntropy.IsPure ρ) :
    LocallyPurifiable (pairOf ρ) ↔ Dec (marT ρ) := by
  rw [pairOf, locallyPurifiable_iff_product_of_purification _ (purif ρ) (purif_isPure h) rfl]
  change Dec (LocalPurifiabilityEntropy.marginalAC (purif ρ)) ↔ _
  rw [purif, marginalAC_swapAC, Dec.relabel_prodComm_iff, marginalAC_theta,
    Dec.relabel_prodCongr_iff]


end Generic

section Finite


variable {Ω : Type*} [hΩ : DecidableEq Ω] {Hb : Ω → Type*} [hFin : ∀ i, Fintype (Hb i)]
  [hDec : ∀ i, DecidableEq (Hb i)]
variable {s u w t v : Finset Ω}

theorem castSplit_symm_apply {S T U : Finset Ω} (h : S = T ∪ U) (hd : Disjoint T U)
    (x : Basis Hb T) (y : Basis Hb U) (i : Ω) (hi : i ∈ S) :
    (castSplit h hd).symm (x, y) ⟨i, hi⟩ =
      if hT : i ∈ T then x ⟨i, hT⟩ else y ⟨i, (Finset.mem_union.mp (h ▸ hi)).resolve_left hT⟩ := by
  subst h
  rfl

theorem assemble_eq (hs1 : s = u ∪ w) (huw : Disjoint u w) (hw : w = t ∪ v) (htv : Disjoint t v)
    (hs2 : s = (t ∪ u) ∪ v) (htu : Disjoint t u) (hv : Disjoint (t ∪ u) v)
    (a : Basis Hb u) (b : Basis Hb t) (c : Basis Hb v) :
    (castSplit hs1 huw).symm (a, (castSplit hw htv).symm (b, c)) =
      (castSplit hs2 hv).symm ((unionSplit htu).symm (b, a), c) := by
  funext ⟨i, hi⟩
  rw [castSplit_symm_apply, castSplit_symm_apply]
  by_cases hu : i ∈ u
  · have hnt : i ∉ t := fun ht => Finset.disjoint_left.mp htu ht hu
    simp [hu, hnt, unionSplit]
  · by_cases ht : i ∈ t
    · have hw' : i ∈ w := hw ▸ Finset.mem_union_left _ ht
      simp [hu, ht, castSplit_symm_apply, unionSplit]
    · simp [hu, ht, castSplit_symm_apply, unionSplit]


variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Regroup `X × Basis s` as `Basis u × (X × Basis w)` along `s = u ∪ w`. -/
def regroupUW (hs1 : s = u ∪ w) (huw : Disjoint u w) :
    (X × Basis Hb s) ≃ Basis Hb u × (X × Basis Hb w) :=
  (Equiv.prodCongr (Equiv.refl X) (castSplit hs1 huw)).trans
    { toFun := fun z => (z.2.1, z.1, z.2.2)
      invFun := fun z => (z.2.1, z.1, z.2.2)
      left_inv := fun z => by rcases z with ⟨x, a, b⟩; rfl
      right_inv := fun z => by rcases z with ⟨a, x, b⟩; rfl }

/-- Split the window factor `w = t ∪ v`, keeping an arbitrary spectator `U` and purifier `X`. -/
def windowSplit {U : Type*} (hw : w = t ∪ v) (htv : Disjoint t v) :
    (U × (X × Basis Hb w)) ≃ U × (X × (Basis Hb t × Basis Hb v)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (castSplit hw htv))

theorem restriction_castSplit_right_op' {S T U : Finset Ω} (h : S = T ∪ U) (hd : Disjoint T U)
    (hU : U ⊆ S) (X : Operator (Basis Hb S)) :
    (restriction (H := Hb) hU).toLinearMap X =
      partialTraceLeft ((QChannel.reindex (castSplit (H := Hb) h hd)).toLinearMap X) := by
  subst h
  exact restriction_union_right hd X

theorem marT_windowSplit {U : Type*} [Fintype U] [DecidableEq U] (hw : w = t ∪ v)
    (htv : Disjoint t v) (hvw : v ⊆ w) (ρ : QState (U × (X × Basis Hb w))) :
    marT (relabel (windowSplit hw htv) ρ) =
      (((restriction (H := Hb) hvw).ancilla X).ancilla U).mapState ρ := by
  apply QState.ext
  ext ⟨a, x, g⟩ ⟨a', x', g'⟩
  rw [marT_val]
  simp [QChannel.mapState, QChannel.ancilla, windowSplit]
  rw [restriction_castSplit_right_op' hw htv hvw]
  simp [QChannel.reindex, Matrix.equivReindexMap, partialTraceLeft_apply]

/-- The `(t, u)` marginal of a state on `Basis s`, as a state on `Basis t × Basis u`. -/
def pairState (htu : Disjoint t u) (hsub : t ∪ u ⊆ s) (σ : QState (Basis Hb s)) :
    QState (Basis Hb t × Basis Hb u) :=
  relabel (unionSplit htu) (restrictState (H := Hb) hsub σ)

@[simp] theorem regroupUW_symm_apply (hs1 : s = u ∪ w) (huw : Disjoint u w)
    (a : Basis Hb u) (x : X) (g : Basis Hb w) :
    (regroupUW hs1 huw).symm (a, x, g) = (x, (castSplit hs1 huw).symm (a, g)) := rfl

@[simp] theorem windowSplit_symm_apply {U : Type*} (hw : w = t ∪ v) (htv : Disjoint t v)
    (a : U) (x : X) (b : Basis Hb t) (c : Basis Hb v) :
    (windowSplit (U := U) (X := X) hw htv).symm (a, x, (b, c)) =
      (a, x, (castSplit hw htv).symm (b, c)) :=
  rfl

@[simp] theorem theta_refl_symm_apply (a : U) (t : T) (x : X) (d : V) :
    (theta (Equiv.refl V)).symm (a, t, x, d) = (a, x, t, d) := rfl

@[simp] theorem swapAC_symm_apply {A B C : Type*} (c : C) (b : B) (a : A) :
    (swapAC (A := A) (B := B) (C := C)).symm (c, b, a) = (a, b, c) := rfl

theorem discardLeft_toLM' {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (X : Matrix (P × Q) (P × Q) ℂ) :
    discardLeftChannel.toLinearMap X = partialTraceLeft X := rfl

theorem traceRight_toLM' {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (X : Matrix (P × Q) (P × Q) ℂ) :
    (QChannel.traceRight P Q).toLinearMap X = partialTraceRight X := rfl

theorem pairOf_windowSplit (hs1 : s = u ∪ w) (huw : Disjoint u w) (hw : w = t ∪ v)
    (htv : Disjoint t v) (htu : Disjoint t u) (hsub : t ∪ u ⊆ s)
    (Ph : QState (X × Basis Hb s)) :
    pairOf (relabel (windowSplit hw htv) (relabel (regroupUW hs1 huw) Ph)) =
      pairState htu hsub ((QChannel.traceLeft X (Basis Hb s)).mapState Ph) := by
  have hs2 : s = (t ∪ u) ∪ v := by
    rw [hs1, hw]; ext i; simp only [Finset.mem_union]; tauto
  have hv : Disjoint (t ∪ u) v := by
    rw [Finset.disjoint_union_left]
    refine ⟨htv, ?_⟩
    rw [Finset.disjoint_left]
    intro i hiu hiv
    exact Finset.disjoint_left.mp huw hiu (hw ▸ Finset.mem_union_right _ hiv)
  apply QState.ext
  ext ⟨b, a⟩ ⟨b', a'⟩
  rw [pairState, restrictState_castSplit_left hs2 hv hsub]
  simp only [pairOf, purif, marginalBC, discardLeft_val', relabel_val, submatrix_apply,
    Equiv.symm_symm, theta_refl_symm_apply, swapAC_symm_apply, windowSplit_symm_apply,
    regroupUW_symm_apply, QChannel.mapState, discardLeft_toLM', traceRight_toLM',
    partialTraceRight_apply, partialTraceLeft_apply, QChannel.traceLeft_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [theta_refl_symm_apply, windowSplit_symm_apply, regroupUW_symm_apply,
    assemble_eq hs1 huw hw htv hs2 htu hv]

theorem reindex_toLM_apply' {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (e : P ≃ Q) (M : Matrix P P ℂ) (i j : Q) :
    (QChannel.reindex e).toLinearMap M i j = M (e.symm i) (e.symm j) := rfl

/-- The window marginal of the regrouped state is the restriction of the physical marginal. -/
theorem traceLeft_groupLeft_regroupUW (hs1 : s = u ∪ w) (huw : Disjoint u w) (hws : w ⊆ s)
    (Ph : QState (X × Basis Hb s)) :
    (QChannel.traceLeft (Basis Hb u × X) (Basis Hb w)).mapState
        (groupLeft (relabel (regroupUW hs1 huw) Ph)) =
      restrictState (H := Hb) hws ((QChannel.traceLeft X (Basis Hb s)).mapState Ph) := by
  rw [restrictState_castSplit_right hs1 huw hws]
  apply QState.ext
  ext g g'
  simp only [QChannel.mapState, QChannel.traceLeft_apply, partialTraceLeft_apply,
    groupLeft_val, relabel_val, submatrix_apply, reindex_toLM_apply', Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, regroupUW_symm_apply]

end Finite

section Bridge

variable {A K W G P : Type*}
variable [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]

theorem QChannel_ext' {Φ Ψ : QChannel P G} (h : Φ.toLinearMap = Ψ.toLinearMap) : Φ = Ψ := by
  cases Φ; cases Ψ; simp_all

/-- `ungroupLeft` is the inverse of `groupLeft`. -/
def ungroupLeft (w : QState ((A × K) × W)) : QState (A × K × W) :=
  relabel (Equiv.prodAssoc A K W) w

theorem groupLeft_ungroupLeft (w : QState ((A × K) × W)) : groupLeft (ungroupLeft w) = w := by
  apply QState.ext
  ext ⟨⟨a, k⟩, x⟩ ⟨⟨a', k'⟩, x'⟩
  simp [ungroupLeft]

theorem traceLeft_traceLeft_eq (ω : QState (A × K × W)) :
    (QChannel.traceLeft K W).mapState ((QChannel.traceLeft A (K × W)).mapState ω) =
      (QChannel.traceLeft (A × K) W).mapState (groupLeft ω) := by
  apply QState.ext
  ext x x'
  simp only [QChannel.mapState, QChannel.traceLeft_apply, partialTraceLeft_apply, groupLeft_val,
    submatrix_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply]
  exact Finset.sum_comm

theorem ancilla_reindex_mapState (e : P ≃ G) (ω : QState (A × P)) :
    ((QChannel.reindex e).ancilla A).mapState ω =
      relabel (Equiv.prodCongr (Equiv.refl A) e) ω := by
  apply QState.ext
  ext ⟨a, g⟩ ⟨a', g'⟩
  simp [QChannel.mapState, QChannel.ancilla, QChannel.reindex, Matrix.equivReindexMap]

theorem ancilla_reindex_eq (e : P ≃ G) :
    (QChannel.reindex e).ancilla A = QChannel.reindex (Equiv.prodCongr (Equiv.refl A) e) := by
  apply QChannel_ext'
  apply LinearMap.ext
  intro M
  ext ⟨a, g⟩ ⟨a', g'⟩
  simp [QChannel.ancilla, QChannel.reindex, Matrix.equivReindexMap]

theorem ancilla_comp_eq {C : Type*} [Fintype C] [DecidableEq C]
    (Ψ : QChannel G C) (Φ : QChannel P G) :
    (Ψ.comp Φ).ancilla A = (Ψ.ancilla A).comp (Φ.ancilla A) := by
  apply QChannel_ext'
  change Matrix.idTensorMapLM (Ψ.toLinearMap.comp Φ.toLinearMap) = _
  rw [Matrix.idTensorMapLM_comp]
  rfl

theorem reindex_mapState_eq (e : P ≃ G) (ω : QState P) :
    (QChannel.reindex e).mapState ω = relabel e ω := rfl

end Bridge

section Assembly

variable {Ω : Type*} [DecidableEq Ω] {Hb : Ω → Type*} [∀ i, Fintype (Hb i)] [∀ i, DecidableEq (Hb i)]
variable {s u w t v : Finset Ω}
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem relabel_prodCongr_prodState {P Q Q' : Type*} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (a : QState P) (b : QState Q) (g : Q ≃ Q') :
    relabel (Equiv.prodCongr (Equiv.refl P) g) (A0FixedAnnulus.prodState a b) =
      A0FixedAnnulus.prodState a (relabel g b) := by
  apply QState.ext
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [A0FixedAnnulus.prodState, kroneckerMap_apply]

end Assembly

section Reduction

variable {Ω : Type*} [hΩ : DecidableEq Ω] {Hb : Ω → Type*} [hFin : ∀ i, Fintype (Hb i)]
  [hDec : ∀ i, DecidableEq (Hb i)]
variable {s u w t0 v0 t1 v1 : Finset Ω}
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {W D Fx : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype Fx] [DecidableEq Fx]

/-- **Core of the A0 step** (generic spectator `U` and purifier `X`).  The window `w` of a
pure state `ρ'' : U × X × Basis w` splits as `t0 ∪ v0` and `t1 ∪ v1`; if the collar-readout
decoupling `Dec` holds for the `t1`-marginal (`U | X × v1`), then it holds for the `t0`-marginal
(`U | X × v0`).  The inputs are the geometric dictionary (`hΞ`, `hcol`), fixed-boundary annulus
uniqueness with ancilla `U × X` (`hS`) and the witness membership of the actual window marginal
(`hmemW`).  This is `A0FixedAnnulus.locallyPurifiable_of_paper_witFiber_subsingleton` read at the
finite-site level. -/
theorem a0_core {U : Type*} [Fintype U] [DecidableEq U]
    (hw0 : w = t0 ∪ v0) (ht0v0 : Disjoint t0 v0) (hw1 : w = t1 ∪ v1) (ht1v1 : Disjoint t1 v1)
    (hv0w : v0 ⊆ w) (hv1w : v1 ⊆ w)
    (Cons : Set (QState W)) (wc : QChannel (Basis Hb w) W) (Res : QChannel W D)
    (Φ : QChannel D Fx) (e0 : Basis Hb v0 ≃ D) (eF : Basis Hb v1 ≃ Fx)
    (hΞ : ∀ M, (Res.comp wc).toLinearMap M =
      (QChannel.reindex e0).toLinearMap ((restriction (H := Hb) hv0w).toLinearMap M))
    (hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M =
      (QChannel.reindex eF).toLinearMap ((restriction (H := Hb) hv1w).toLinearMap M))
    (hS : ∀ τ : QState ((U × X) × Fx),
      (A0FixedAnnulus.witFiber (A := U × X) Cons Res Φ τ).Subsingleton)
    (ρ'' : QState (U × X × Basis Hb w)) (hρ'' : LocalPurifiabilityEntropy.IsPure ρ'')
    (hmemW : wc.mapState ((QChannel.traceLeft (U × X) (Basis Hb w)).mapState (groupLeft ρ'')) ∈ Cons)
    (hDec1 : Dec (marT (relabel (windowSplit hw1 ht1v1) ρ''))) :
    Dec (marT (relabel (windowSplit hw0 ht0v0) ρ'')) := by
  classical
  set T : QChannel (Basis Hb w) D := Res.comp wc with hT
  set ψ : QState (U × Basis Hb t0 × (X × D)) :=
    relabel (theta e0) (relabel (windowSplit hw0 ht0v0) ρ'') with hψdef
  have hψ : LocalPurifiabilityEntropy.IsPure ψ := ((hρ''.relabel _).relabel _)
  have hTe : T = (QChannel.reindex e0).comp (restriction (H := Hb) hv0w) :=
    QChannel_ext' (LinearMap.ext hΞ)
  have hmac : LocalPurifiabilityEntropy.marginalAC ψ =
      ((T.ancilla X).ancilla U).mapState ρ'' := by
    rw [hψdef, marginalAC_theta, marT_windowSplit hw0 ht0v0 hv0w, hTe]
    rw [ancilla_comp_eq, ancilla_comp_eq, QChannel.mapState_comp, ancilla_reindex_eq,
      ancilla_reindex_eq, reindex_mapState_eq]
  have hmem : ∃ w' : QState (U × X × W),
      (QChannel.traceLeft X W).mapState ((QChannel.traceLeft U (X × W)).mapState w') ∈ Cons ∧
      ((Res.ancilla X).ancilla U).mapState w' = LocalPurifiabilityEntropy.marginalAC ψ := by
    refine ⟨ungroupLeft ((wc.ancilla (U × X)).mapState (groupLeft ρ'')), ?_, ?_⟩
    · rw [traceLeft_traceLeft_eq, groupLeft_ungroupLeft]
      have hh : (QChannel.traceLeft (U × X) W).mapState
          ((wc.ancilla (U × X)).mapState (groupLeft ρ'')) =
          wc.mapState ((QChannel.traceLeft (U × X) (Basis Hb w)).mapState (groupLeft ρ'')) := by
        apply QState.ext
        exact FiniteSystem.ancilla_traceLeft wc (groupLeft ρ'').val
      rw [hh]
      exact hmemW
    · apply A0FixedAnnulus.groupLeft_injective
      rw [← A0FixedAnnulus.ancilla_groupLeft, groupLeft_ungroupLeft, hmac,
        ← A0FixedAnnulus.ancilla_groupLeft, ← QChannel.mapState_ancilla_comp]
  have hdec : A0FixedAnnulus.ReadoutDecoupled (Φ.ancilla X)
      (LocalPurifiabilityEntropy.marginalAC ψ) := by
    set ρ1 : QState (U × X × (Basis Hb t1 × Basis Hb v1)) :=
      relabel (windowSplit hw1 ht1v1) ρ'' with hρ1
    have hωF : marT ρ1 = (((restriction (H := Hb) hv1w).ancilla X).ancilla U).mapState ρ'' :=
      marT_windowSplit hw1 ht1v1 hv1w ρ''
    have hprod : marT ρ1 = A0FixedAnnulus.prodState
        ((QChannel.traceRight U (X × Basis Hb v1)).mapState (marT ρ1))
        ((QChannel.traceLeft U (X × Basis Hb v1)).mapState (marT ρ1)) := by
      have := (A0FixedAnnulus.decoupledProduct_eq_self_iff (marT ρ1)).mpr hDec1
      exact this.symm
    have hΦT : Φ.comp T = (QChannel.reindex eF).comp (restriction (H := Hb) hv1w) :=
      QChannel_ext' (LinearMap.ext hcol)
    have himg : ((Φ.ancilla X).ancilla U).mapState (LocalPurifiabilityEntropy.marginalAC ψ) =
        relabel (Equiv.prodCongr (Equiv.refl U) (Equiv.prodCongr (Equiv.refl X) eF)) (marT ρ1) := by
      rw [hmac, ← QChannel.mapState_comp, ← ancilla_comp_eq, ← ancilla_comp_eq, hΦT,
        ancilla_comp_eq, ancilla_comp_eq, QChannel.mapState_comp, ancilla_reindex_eq,
        ancilla_reindex_eq, reindex_mapState_eq, hωF]
    have htr : (QChannel.traceRight U (X × Basis Hb v1)).mapState (marT ρ1) =
        (QChannel.traceRight U (X × D)).mapState (LocalPurifiabilityEntropy.marginalAC ψ) := by
      rw [hωF, hmac, A0FixedAnnulus.traceRight_ancilla_mapState,
        A0FixedAnnulus.traceRight_ancilla_mapState]
    refine A0FixedAnnulus.ReadoutDecoupled.of_image_product (Φ.ancilla X)
      (ω := relabel (Equiv.prodCongr (Equiv.refl X) eF)
        ((QChannel.traceLeft U (X × Basis Hb v1)).mapState (marT ρ1))) ?_
    rw [himg, ← htr]
    conv_lhs => rw [hprod]
    exact relabel_prodCongr_prodState _ _ _
  have key : LocallyPurifiable (marginalBC ψ) :=
    A0FixedAnnulus.locallyPurifiable_of_paper_witFiber_subsingleton hψ (hS _) hmem hdec
  rw [locallyPurifiable_iff_product_of_purification _ ψ hψ rfl] at key
  change Dec (LocalPurifiabilityEntropy.marginalAC ψ) at key
  rw [hψdef, marginalAC_theta, Dec.relabel_prodCongr_iff] at key
  exact key

/-- **Abstract A0 shrink step** (manuscript `thm:extend-A0`, second step, finite-site form).
`Ph` is a pure state on a purifier `X` and the finite region `s = u ∪ w` (`u` is the
decoupled region `C`, `w` the rest of the window).  The window splits as `t0 ∪ v0` (the
shrunken boundary region `B = V ∖ C` and the annulus `Z`) and as `t1 ∪ v1` (the original
boundary region `BC ∖ C` and the fixed outer collar).  The witness channel `wc`, witness
readout `Res` and collar readout `Φ` are abstract; the geometric dictionary consists of

* `hΞ`: the composite `Res ∘ wc` is the physical restriction to `v0`, followed by the
  coordinate change `e0`;
* `hcol`: the composite `Φ ∘ Res ∘ wc` is the physical restriction to the collar `v1`,
  followed by the coordinate change `eF`;
* `hS`: fixed-boundary annulus uniqueness with arbitrary ancilla (relative fiber subsingleton);
* `hmemW`: the actual window marginal is a consistent witness.

From purifiability of `σ|_{t1 ∪ u}` for `(t1, u)` one obtains purifiability of `σ|_{t0 ∪ u}`
for `(t0, u)`. -/
theorem a0_shrink_step
    (hs1 : s = u ∪ w) (huw : Disjoint u w)
    (hw0 : w = t0 ∪ v0) (ht0v0 : Disjoint t0 v0) (hw1 : w = t1 ∪ v1) (ht1v1 : Disjoint t1 v1)
    (htu0 : Disjoint t0 u) (htu1 : Disjoint t1 u) (hsub0 : t0 ∪ u ⊆ s) (hsub1 : t1 ∪ u ⊆ s)
    (hv0w : v0 ⊆ w) (hv1w : v1 ⊆ w) (hws : w ⊆ s)
    (Cons : Set (QState W)) (wc : QChannel (Basis Hb w) W) (Res : QChannel W D)
    (Φ : QChannel D Fx) (e0 : Basis Hb v0 ≃ D) (eF : Basis Hb v1 ≃ Fx)
    (hΞ : ∀ M, (Res.comp wc).toLinearMap M =
      (QChannel.reindex e0).toLinearMap ((restriction (H := Hb) hv0w).toLinearMap M))
    (hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M =
      (QChannel.reindex eF).toLinearMap ((restriction (H := Hb) hv1w).toLinearMap M))
    (hS : ∀ τ : QState ((Basis Hb u × X) × Fx),
      (A0FixedAnnulus.witFiber (A := Basis Hb u × X) Cons Res Φ τ).Subsingleton)
    (Ph : QState (X × Basis Hb s)) (hPure : LocalPurifiabilityEntropy.IsPure Ph)
    (hmemW : wc.mapState (restrictState (H := Hb) hws
      ((QChannel.traceLeft X (Basis Hb s)).mapState Ph)) ∈ Cons)
    (hyp : LocallyPurifiable (pairState htu1 hsub1 ((QChannel.traceLeft X (Basis Hb s)).mapState Ph))) :
    LocallyPurifiable (pairState htu0 hsub0 ((QChannel.traceLeft X (Basis Hb s)).mapState Ph)) := by
  classical
  set ρ'' : QState (Basis Hb u × X × Basis Hb w) := relabel (regroupUW hs1 huw) Ph with hρ''
  have hρ''pure : LocalPurifiabilityEntropy.IsPure ρ'' := hPure.relabel _
  have hDec1 : Dec (marT (relabel (windowSplit hw1 ht1v1) ρ'')) := by
    refine (locallyPurifiable_pairOf_iff (hρ''pure.relabel _)).mp ?_
    rw [hρ'', pairOf_windowSplit hs1 huw hw1 ht1v1 htu1 hsub1 Ph]
    exact hyp
  have hmemW' : wc.mapState ((QChannel.traceLeft (Basis Hb u × X) (Basis Hb w)).mapState
      (groupLeft ρ'')) ∈ Cons := by
    rw [hρ'', traceLeft_groupLeft_regroupUW hs1 huw hws]
    exact hmemW
  have hcore := a0_core hw0 ht0v0 hw1 ht1v1 hv0w hv1w Cons wc Res Φ e0 eF hΞ hcol hS ρ''
    hρ''pure hmemW' hDec1
  rw [← pairOf_windowSplit hs1 huw hw0 ht0v0 htu0 hsub0 Ph]
  rw [locallyPurifiable_pairOf_iff ((hρ''pure).relabel _)]
  exact hcore

end Reduction

section Grow

variable {Ω : Type*} [hΩ : DecidableEq Ω] {Hb : Ω → Type*} [hFin : ∀ i, Fintype (Hb i)]
  [hDec : ∀ i, DecidableEq (Hb i)]
variable {s k w t x v b c : Finset Ω}
variable {X0 : Type*} [Fintype X0] [DecidableEq X0]

/-- `restriction_comp_ancilla_state` with named instance arguments (avoids higher-order
instance unification at concrete site bases). -/
theorem restriction_comp_anc' {s' t' u' : Finset Ω} (hts : t' ⊆ s') (hut : u' ⊆ t')
    (Ph : QState (X0 × Basis Hb s')) :
    ((restriction (H := Hb) hut).ancilla X0).mapState
        (((restriction (H := Hb) hts).ancilla X0).mapState Ph) =
      ((restriction (H := Hb) (hut.trans hts)).ancilla X0).mapState Ph :=
  restriction_comp_ancilla_state X0 hts hut Ph

theorem Dec_prodState {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (a : QState P) (b : QState Q) : Dec (A0FixedAnnulus.prodState a b) := by
  have h1 : partialTraceRight (A0FixedAnnulus.prodState a b).val = a.val :=
    congrArg QState.val (A0FixedAnnulus.traceRight_prodState a b)
  have h2 : partialTraceLeft (A0FixedAnnulus.prodState a b).val = b.val := by
    simpa [QChannel.mapState, QChannel.traceLeft_apply] using
      congrArg QState.val (A0FixedAnnulus.traceLeft_prodState a b)
  unfold Dec
  rw [h1, h2]
  rfl

theorem Dec.map_second {P Q Q' : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] {ω : QState (P × Q)} (h : Dec ω) (Ψ : QChannel Q Q') :
    Dec ((Ψ.ancilla P).mapState ω) := by
  have hprod : ω = A0FixedAnnulus.prodState ((QChannel.traceRight P Q).mapState ω)
      ((QChannel.traceLeft P Q).mapState ω) := ((A0FixedAnnulus.decoupledProduct_eq_self_iff ω).mpr h).symm
  have : (Ψ.ancilla P).mapState ω = A0FixedAnnulus.prodState ((QChannel.traceRight P Q).mapState ω)
      (Ψ.mapState ((QChannel.traceLeft P Q).mapState ω)) := by
    conv_lhs => rw [hprod]
    exact A0FixedAnnulus.ancilla_mapState_prodState _ _ _
  rw [this]
  exact Dec_prodState _ _

/-- Split `X0 × Basis s` along `s = b ∪ c` as the purifier-first tripartite state. -/
def splitBC (hs : s = b ∪ c) (hbc : Disjoint b c) :
    (X0 × Basis Hb s) ≃ X0 × Basis Hb b × Basis Hb c :=
  Equiv.prodCongr (Equiv.refl X0) (castSplit hs hbc)

/-- **Purifiability via the purifier**: when `s = b ∪ c` and `Ph` is a pure state on `X0 × s`,
the `(b, c)` marginal is purifiable iff `c` is decoupled from the purifier. -/
theorem pair_iff_dec (hs : s = b ∪ c) (hbc : Disjoint b c) (hsub : b ∪ c ⊆ s) (hcs : c ⊆ s)
    (Ph : QState (X0 × Basis Hb s)) (hPh : LocalPurifiabilityEntropy.IsPure Ph) :
    LocallyPurifiable (pairState hbc hsub ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph)) ↔
      Dec (((restriction (H := Hb) hcs).ancilla X0).mapState Ph) := by
  have hpure : LocalPurifiabilityEntropy.IsPure (relabel (splitBC hs hbc) Ph) := hPh.relabel _
  have hBC : marginalBC (relabel (splitBC hs hbc) Ph) =
      pairState hbc hsub ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph) := by
    subst hs
    apply QState.ext
    ext ⟨y, z⟩ ⟨y', z'⟩
    simp only [marginalBC_val, partialTraceLeft_apply, relabel_val, submatrix_apply, splitBC,
      pairState, restrictState, QChannel.mapState, QChannel.traceLeft_apply]
    rw [FiniteSystem.restriction_self, partialTraceLeft_apply]
    rfl
  have hAC : LocalPurifiabilityEntropy.marginalAC (relabel (splitBC hs hbc) Ph) =
      ((restriction (H := Hb) hcs).ancilla X0).mapState Ph := by
    apply QState.ext
    ext ⟨x0, z⟩ ⟨x0', z'⟩
    simp only [LocalPurifiabilityEntropy.marginalAC, discardLeft_val', relabel_val, submatrix_apply]
    simp [QChannel.mapState, QChannel.ancilla, splitBC, LocalPurifiabilityEntropy.middleFirst]
    rw [restriction_castSplit_right_op' hs hbc hcs]
    simp [QChannel.reindex, Matrix.equivReindexMap, partialTraceLeft_apply]
  rw [locallyPurifiable_iff_product_of_purification _ (relabel (splitBC hs hbc) Ph) hpure hBC]
  change Dec (LocalPurifiabilityEntropy.marginalAC (relabel (splitBC hs hbc) Ph)) ↔ _
  rw [hAC]


/-- Regroup `X0 × Basis s` along `s = k ∪ w` as `X0 × (Basis k × Basis w)`. -/
def regroupG (hs1 : s = k ∪ w) (hkw : Disjoint k w) :
    (X0 × Basis Hb s) ≃ X0 × (Basis Hb k × Basis Hb w) :=
  Equiv.prodCongr (Equiv.refl X0) (castSplit hs1 hkw)

theorem marT_regroupG (hs1 : s = k ∪ w) (hkw : Disjoint k w) (hvw : v ⊆ w) (hkv : Disjoint k v)
    (hqs : k ∪ v ⊆ s) (Ph : QState (X0 × Basis Hb s)) :
    (((restriction (H := Hb) hvw).ancilla (Basis Hb k)).ancilla X0).mapState
        (relabel (regroupG hs1 hkw) Ph) =
      relabel (Equiv.prodCongr (Equiv.refl X0) (unionSplit hkv))
        (((restriction (H := Hb) hqs).ancilla X0).mapState Ph) := by
  subst hs1
  apply QState.ext
  ext ⟨x0, a, y⟩ ⟨x0', a', y'⟩
  have BB := congrFun (congrFun (FiniteSystem.restriction_union_subregion_ancilla X0 hkw hvw Ph.val)
    ((x0, a), y)) ((x0', a'), y')
  calc _ = (QChannel.ancilla (X0 × Basis Hb k) (restriction hvw)).toLinearMap
        ((QChannel.reindex (unionSplitAncilla X0 hkw)).toLinearMap Ph.val) ((x0, a), y) ((x0', a'), y') := rfl
    _ = _ := BB.symm
    _ = _ := rfl


theorem traceLeft_groupLeft_regroupG (hs1 : s = k ∪ w) (hkw : Disjoint k w) (hws : w ⊆ s)
    (Ph : QState (X0 × Basis Hb s)) :
    (QChannel.traceLeft (X0 × Basis Hb k) (Basis Hb w)).mapState
        (groupLeft (relabel (regroupG hs1 hkw) Ph)) =
      restrictState (H := Hb) hws ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph) := by
  rw [restrictState_castSplit_right hs1 hkw hws]
  apply QState.ext
  ext g g'
  simp only [QChannel.mapState, QChannel.traceLeft_apply, partialTraceLeft_apply,
    groupLeft_val, relabel_val, submatrix_apply, reindex_toLM_apply', Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, regroupG, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  exact Finset.sum_comm


variable {W D Fx : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype Fx] [DecidableEq Fx]
variable {t1 v1 c' : Finset Ω}

/-- **Abstract A0 grow step** (manuscript `thm:extend-A0`, first step, finite-site form,
case `B'C' = BC`).  `Ph` purifies the window `s`; the purifier is `X0`.  The window splits as
`s = k ∪ w` (`k = C⁻`, `w = s ∖ C⁻`), `w = t ∪ x` (`t = B'`, `x = X = C' ∖ C⁻`) and
`w = t1 ∪ v1` (`v1` the fixed inner collar, contained in `c`).  The ancilla of the relative
fiber is the purifier together with `C⁻`.  The geometric dictionary is exactly as in
`a0_shrink_step`, now for the **inner**-fixed annulus: `hΞ`, `hcol`, `hS`, `hmemW`.  From
purifiability of `σ|_{s}` for `(b, c)` (equivalently `c` decoupled from the purifier) one gets
purifiability for `(t, c')`, `c' = C⁻ ∪ X`. -/
theorem a0_grow_step
    (hs1 : s = k ∪ w) (hkw : Disjoint k w) (hw0 : w = t ∪ x) (htx : Disjoint t x)
    (hw1 : w = t1 ∪ v1) (ht1v1 : Disjoint t1 v1)
    (hsbc : s = b ∪ c) (hbc : Disjoint b c) (hsubbc : b ∪ c ⊆ s) (hcs : c ⊆ s)
    (hkc : k ⊆ c) (hv1c : v1 ⊆ c) (hc' : c' = k ∪ x) (htc' : Disjoint t c')
    (hsub' : t ∪ c' ⊆ s) (hc's : c' ⊆ s)
    (hxw : x ⊆ w) (hv1w : v1 ⊆ w) (hws : w ⊆ s)
    (Cons : Set (QState W)) (wc : QChannel (Basis Hb w) W) (Res : QChannel W D)
    (Φ : QChannel D Fx) (e0 : Basis Hb x ≃ D) (eF : Basis Hb v1 ≃ Fx)
    (hΞ : ∀ M, (Res.comp wc).toLinearMap M =
      (QChannel.reindex e0).toLinearMap ((restriction (H := Hb) hxw).toLinearMap M))
    (hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M =
      (QChannel.reindex eF).toLinearMap ((restriction (H := Hb) hv1w).toLinearMap M))
    (hS : ∀ τ : QState ((X0 × Basis Hb k) × Fx),
      (A0FixedAnnulus.witFiber (A := X0 × Basis Hb k) Cons Res Φ τ).Subsingleton)
    (Ph : QState (X0 × Basis Hb s)) (hPure : LocalPurifiabilityEntropy.IsPure Ph)
    (hmemW : wc.mapState (restrictState (H := Hb) hws
      ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph)) ∈ Cons)
    (hyp : LocallyPurifiable (pairState hbc hsubbc ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph))) :
    LocallyPurifiable (pairState htc' hsub' ((QChannel.traceLeft X0 (Basis Hb s)).mapState Ph)) := by
  classical
  have hkx : Disjoint k x := hkw.mono_right hxw
  have hkv1 : Disjoint k v1 := hkw.mono_right hv1w
  have hqs1 : k ∪ v1 ⊆ s := Finset.union_subset (hs1 ▸ Finset.subset_union_left)
    (hv1w.trans hws)
  have hqs0 : k ∪ x ⊆ s := Finset.union_subset (hs1 ▸ Finset.subset_union_left) (hxw.trans hws)
  set ρ'' : QState (X0 × Basis Hb k × Basis Hb w) := relabel (regroupG hs1 hkw) Ph with hρ''
  have hρ''pure : LocalPurifiabilityEntropy.IsPure ρ'' := hPure.relabel _
  have hDecJ : Dec (((restriction (H := Hb) hcs).ancilla X0).mapState Ph) :=
    (pair_iff_dec hsbc hbc hsubbc hcs Ph hPure).mp hyp
  have hkv1c : k ∪ v1 ⊆ c := Finset.union_subset hkc hv1c
  have hDec1 : Dec (marT (relabel (windowSplit hw1 ht1v1) ρ'')) := by
    rw [marT_windowSplit hw1 ht1v1 hv1w, hρ'', marT_regroupG hs1 hkw hv1w hkv1 hqs1 Ph,
      Dec.relabel_prodCongr_iff]
    have h2 : ((restriction (H := Hb) hqs1).ancilla X0).mapState Ph =
        ((restriction (H := Hb) hkv1c).ancilla X0).mapState
          (((restriction (H := Hb) hcs).ancilla X0).mapState Ph) :=
      (restriction_comp_ancilla_state X0 hcs hkv1c Ph).symm
    rw [h2]
    exact hDecJ.map_second _
  have hmemW' : wc.mapState ((QChannel.traceLeft (X0 × Basis Hb k) (Basis Hb w)).mapState
      (groupLeft ρ'')) ∈ Cons := by
    rw [hρ'', traceLeft_groupLeft_regroupG hs1 hkw hws]
    exact hmemW
  have hcore := a0_core (U := X0) (X := Basis Hb k) hw0 htx hw1 ht1v1 hxw hv1w Cons wc Res Φ e0 eF
    hΞ hcol hS ρ'' hρ''pure hmemW' hDec1
  rw [marT_windowSplit hw0 htx hxw, hρ'', marT_regroupG hs1 hkw hxw hkx hqs0 Ph,
    Dec.relabel_prodCongr_iff] at hcore
  subst hc'
  have hs3 : s = t ∪ (k ∪ x) := by
    rw [hs1, hw0]; ext i; simp only [Finset.mem_union]; tauto
  exact (pair_iff_dec hs3 htc' hsub' hc's Ph hPure).mpr hcore


theorem restriction_castSplit_left_op' {S T U : Finset Ω} (h : S = T ∪ U) (hd : Disjoint T U)
    (hT : T ⊆ S) (X : Operator (Basis Hb S)) :
    (restriction (H := Hb) hT).toLinearMap X =
      partialTraceRight ((QChannel.reindex (castSplit (H := Hb) h hd)).toLinearMap X) := by
  subst h
  exact restriction_union_left hd X

/-- Dropping the window from the `(u | X × v)` marginal gives the `(X | u)` marginal. -/
theorem dec_jm_of_marT {t' v' : Finset Ω} (hs1 : s = u ∪ w) (huw : Disjoint u w)
    (hw : w = t' ∪ v') (htv : Disjoint t' v') (hvw : v' ⊆ w) (hcs : u ⊆ s)
    (Ph : QState (X0 × Basis Hb s))
    (h : Dec (marT (relabel (windowSplit hw htv) (relabel (regroupUW hs1 huw) Ph)))) :
    Dec (((restriction (H := Hb) hcs).ancilla X0).mapState Ph) := by
  rw [marT_windowSplit hw htv hvw] at h
  have h2 := h.map_second (QChannel.traceRight X0 (Basis Hb v'))
  have hch : (QChannel.traceRight X0 (Basis Hb v')).comp ((restriction (H := Hb) hvw).ancilla X0) =
      QChannel.traceRight X0 (Basis Hb w) := by
    apply QChannel_ext'
    apply LinearMap.ext
    intro M
    exact FiniteSystem.ancilla_traceRight (restriction (H := Hb) hvw) M
  rw [← QChannel.mapState_comp, ← ancilla_comp_eq, hch] at h2
  have key : ((QChannel.traceRight X0 (Basis Hb w)).ancilla (Basis Hb u)).mapState
      (relabel (regroupUW hs1 huw) Ph) =
      relabel (Equiv.prodComm X0 (Basis Hb u)) (((restriction (H := Hb) hcs).ancilla X0).mapState Ph) := by
    apply QState.ext
    ext ⟨a, x0⟩ ⟨a', x0'⟩
    simp only [QChannel.mapState, QChannel.ancilla, idTensorMapLM_apply, idTensorMap_apply,
      relabel_val, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [restriction_castSplit_left_op' hs1 huw hcs, traceRight_toLM']
    simp only [partialTraceRight_apply, bipartiteBlock_apply, reindex_toLM_apply', submatrix_apply,
      regroupUW_symm_apply]
  rw [key, Dec.relabel_prodComm_iff] at h2
  exact h2


end Grow

section Geometry
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints


universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (p : Point b R) (a : ℝ) (ha : 0≤a) (haR : a<R) (K : Set N) (r : ℝ)
variable (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r) ⊆ U)

/-- Coordinates of the physical image of the visible region in the original basis. -/
def visibleCoordinates
    (hZb : Bornology.IsBounded ((workingSource H p a ha haR).map '' visibleRegion b a)) :
    H.RegionBasis ((workingSource H p a ha haR).map '' visibleRegion b a) hZb ≃
      OriginalBasis (H := H) p :=
  (FiniteEmbeddedWitness.basisEquiv (workingSource H p a ha haR)
    (hW.mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) hZb).symm.trans
    (originalBasisEquiv (H := H) a ha haR p).symm

theorem channel_eq_reindex_restriction
    (hZb : Bornology.IsBounded ((workingSource H p a ha haR).map '' visibleRegion b a))
    (hZU : (workingSource H p a ha haR).map '' visibleRegion b a ⊆ U)
    (X : Operator (H.RegionBasis U hU)) :
    (FiniteSelectedReference.channel p a ha haR K r hU hW hWU).toLinearMap X =
      (QChannel.reindex (visibleCoordinates p a ha haR K r hW hZb)).toLinearMap
        ((H.restriction hZb hU hZU).toLinearMap X) := by
  have h1 := FiniteEmbeddedWitness.restriction_toSource_operator (workingSource H p a ha haR)
    hW hU hWU (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) X
  change (toOriginal a ha haR p).toLinearMap
    (((workingSource H p a ha haR).restriction
      (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).toLinearMap
        ((FiniteEmbeddedWitness.toSource (workingSource H p a ha haR) hW hU hWU).toLinearMap X)) = _
  rw [h1]
  rfl
section Collar
variable {fixed : Set N} (F : Reference b R fixed) (q : Region F)
variable (hWq : InjOn (workingSource H q.val a ha haR).map (selectedWitnessRegion b a fixed (2*r)))
variable (hWqU : (workingSource H q.val a ha haR).map '' selectedWitnessRegion b a fixed (2*r) ⊆ U)

theorem readout_channel_eq_reindex_restriction (X : Operator (H.RegionBasis U hU)) :
    (TameRelativeStateFamily.readout H F q).toLinearMap
      ((FiniteSelectedReference.channel q.val a ha haR fixed r hU hWq hWqU).toLinearMap X) =
    (QChannel.reindex (PhysicalFixedCollar.basisEquiv H F).symm).toLinearMap
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
        (PhysicalFixedCollarReference.physicalRegion_subset F q a ha haR r hWqU)).toLinearMap X) := by
  rw [FiniteSelectedReference.readout_channel F q a ha haR r hU hWq hWqU X,
    ← PhysicalFixedCollarReference.toPhysical_collarChannel F q a ha haR r hU hWq hWqU X]
  exact (FiniteSystem.reindex_inverse_apply (PhysicalFixedCollar.basisEquiv H F).symm _).symm

end Collar


end Geometry

section RegionPurifiability

variable {E : Type*} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem E)

theorem disjoint_regionSites {B C : Set E} (hB : Bornology.IsBounded B)
    (hC : Bornology.IsBounded C) (h : Disjoint B C) :
    Disjoint (H.regionSites B hB) (H.regionSites C hC) := by
  rw [Finset.disjoint_left]
  intro i hiB hiC
  rw [AmbientSpinSystem.mem_regionSites] at hiB hiC
  exact Set.disjoint_left.mp h hiB hiC

theorem regionSites_union_subset {B C U : Set E} (hB : Bornology.IsBounded B)
    (hC : Bornology.IsBounded C) (hU : Bornology.IsBounded U) (hBU : B ⊆ U) (hCU : C ⊆ U) :
    H.regionSites B hB ∪ H.regionSites C hC ⊆ H.regionSites U hU :=
  Finset.union_subset (H.regionSites_mono hB hU hBU) (H.regionSites_mono hC hU hCU)

theorem regionSites_of_union {Z A B : Set E} (hZ : Bornology.IsBounded Z)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (h : Z = A ∪ B) :
    H.regionSites Z hZ = H.regionSites A hA ∪ H.regionSites B hB := by
  ext i
  simp only [AmbientSpinSystem.mem_regionSites, Finset.mem_union, h, Set.mem_union]

theorem regionSites_congr {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) (h : A = B) : H.regionSites A hA = H.regionSites B hB := by
  subst h; rfl

/-- The `(B, C)` marginal of a finite physical state on `U ⊇ B ∪ C`, as a state on the tensor
product of the region bases of `B` and `C`. -/
def regionPairState {U B C : Set E} (hU : Bornology.IsBounded U) (hB : Bornology.IsBounded B)
    (hC : Bornology.IsBounded C) (hBC : Disjoint B C) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (σ : H.RegionState U hU) : QState (H.RegionBasis B hB × H.RegionBasis C hC) :=
  pairState (Hb := H.siteBasis) (disjoint_regionSites H hB hC hBC)
    (regionSites_union_subset H hB hC hU hBU hCU) σ

/-- **`(B, C)`-purifiability of a finite physical state** (manuscript `def:loc_puri` applied to
`σ|_{B ∪ C}`): the regions are bounded, disjoint and inside the support, and the marginal state
on `B ⊔ C`, regarded as a state on the product of the two region bases, is locally
purifiable. -/
def RegionPurifiable {U : Set E} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (B C : Set E) : Prop :=
  ∃ (hB : Bornology.IsBounded B) (hC : Bornology.IsBounded C) (hBC : Disjoint B C)
    (hBU : B ⊆ U) (hCU : C ⊆ U), LocallyPurifiable (regionPairState H hU hB hC hBC hBU hCU σ)

theorem regionPairState_restrict {U Y B C : Set E} (hU : Bornology.IsBounded U)
    (hY : Bornology.IsBounded Y) (hB : Bornology.IsBounded B) (hC : Bornology.IsBounded C)
    (hBC : Disjoint B C) (hBU : B ⊆ U) (hCU : C ⊆ U) (hBY : B ⊆ Y) (hCY : C ⊆ Y) (hYU : Y ⊆ U)
    (σ : H.RegionState U hU) :
    regionPairState H hU hB hC hBC hBU hCU σ =
      pairState (Hb := H.siteBasis) (disjoint_regionSites H hB hC hBC)
        (regionSites_union_subset H hB hC hY hBY hCY) (H.restriction hY hU hYU |>.mapState σ) := by
  unfold regionPairState pairState
  congr 1
  exact (FiniteSystem.restrictState_trans (H := H.siteBasis) (H.regionSites_mono hY hU hYU)
    (regionSites_union_subset H hB hC hY hBY hCY) σ).symm

/-- **Monotonicity, shrinking the interior** (`LocallyPurifiable.shrink_interior` at the level of
physical regions): if `σ|_{B ∪ C''}` is `(B, C'')`-purifiable and `C' ⊆ C''`, then it is
`(B ∪ (C'' ∖ C'), C')`-purifiable.  Proof via the canonical purification: the purifier is
decoupled from `C''`, hence from `C'`. -/
theorem RegionPurifiable.shrink_interior {U : Set E} (hU : Bornology.IsBounded U)
    (σ : H.RegionState U hU) {B C'' C' : Set E} (h : RegionPurifiable H hU σ B C'')
    (hC' : C' ⊆ C'') : RegionPurifiable H hU σ (B ∪ (C'' \ C')) C' := by
  classical
  obtain ⟨hB, hC'', hdisj, hBU, hC''U, hpur⟩ := h
  set Y : Set E := B ∪ C'' with hYdef
  have hY : Bornology.IsBounded Y := hB.union hC''
  have hBY : B ⊆ Y := Set.subset_union_left
  have hC''Y : C'' ⊆ Y := Set.subset_union_right
  have hYU : Y ⊆ U := Set.union_subset hBU hC''U
  set B2 : Set E := B ∪ (C'' \ C') with hB2def
  have hB2 : Bornology.IsBounded B2 := hB.union (hC''.subset Set.sdiff_subset)
  have hC'b : Bornology.IsBounded C' := hC''.subset hC'
  have hdisj2 : Disjoint B2 C' := by
    rw [Set.disjoint_left]
    rintro x (hxB | ⟨hx1, hx2⟩) hxC'
    · exact Set.disjoint_left.mp hdisj hxB (hC' hxC')
    · exact hx2 hxC'
  have hB2Y : B2 ⊆ Y := Set.union_subset hBY (Set.sdiff_subset.trans hC''Y)
  have hC'Y : C' ⊆ Y := hC'.trans hC''Y
  have hYsplit2 : Y = B2 ∪ C' := by
    ext x
    simp only [hYdef, hB2def, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact Or.inl (Or.inl hx)
      · by_cases hxC' : x ∈ C'
        · exact Or.inr hxC'
        · exact Or.inl (Or.inr ⟨hx, hxC'⟩)
    · rintro ((hx | ⟨hx, _⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr hx
      · exact Or.inr (hC' hx)
  set σY : H.RegionState Y hY := (H.restriction hY hU hYU).mapState σ with hσY
  set Ph : QState (H.RegionBasis Y hY × H.RegionBasis Y hY) := σY.purification with hPh
  have hPure : LocalPurifiabilityEntropy.IsPure Ph := ⟨purificationVector _, rfl⟩
  have hmarg : (QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph = σY :=
    QState.ext (canonicalPurification_marginal σY)
  have hs1 : H.regionSites Y hY = H.regionSites B hB ∪ H.regionSites C'' hC'' :=
    regionSites_of_union H hY hB hC'' rfl
  have hs2 : H.regionSites Y hY = H.regionSites B2 hB2 ∪ H.regionSites C' hC'b :=
    regionSites_of_union H hY hB2 hC'b hYsplit2
  have hDec : Dec (((restriction (H := H.siteBasis) (H.regionSites_mono hC'' hY hC''Y)).ancilla
      (H.RegionBasis Y hY)).mapState Ph) := by
    refine (pair_iff_dec (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
      (hDec := inferInstance) hs1 (disjoint_regionSites H hB hC'' hdisj)
      (regionSites_union_subset H hB hC'' hY hBY hC''Y) (H.regionSites_mono hC'' hY hC''Y)
      Ph hPure).mp ?_
    rw [hmarg]
    have h2 := hpur
    rw [regionPairState_restrict H hU hY hB hC'' hdisj hBU hC''U hBY hC''Y hYU σ] at h2
    exact h2
  refine ⟨hB2, hC'b, hdisj2, hB2Y.trans hYU, hC'.trans hC''U, ?_⟩
  rw [regionPairState_restrict H hU hY hB2 hC'b hdisj2 (hB2Y.trans hYU) (hC'.trans hC''U) hB2Y hC'Y
    hYU σ]
  have e : (H.restriction hY hU hYU).mapState σ =
      (QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph := hmarg.symm
  rw [e]
  refine (pair_iff_dec (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
    (hDec := inferInstance) hs2 (disjoint_regionSites H hB2 hC'b hdisj2)
    (regionSites_union_subset H hB2 hC'b hY hB2Y hC'Y) (H.regionSites_mono hC'b hY hC'Y)
    Ph hPure).mpr ?_
  have h3 : ((restriction (H := H.siteBasis) (H.regionSites_mono hC'b hY hC'Y)).ancilla
      (H.RegionBasis Y hY)).mapState Ph =
      ((restriction (H := H.siteBasis) (H.regionSites_mono hC'b hC'' hC')).ancilla
        (H.RegionBasis Y hY)).mapState
        (((restriction (H := H.siteBasis) (H.regionSites_mono hC'' hY hC''Y)).ancilla
          (H.RegionBasis Y hY)).mapState Ph) :=
    (restriction_comp_anc' (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
      (hDec := inferInstance) (H.regionSites_mono hC'' hY hC''Y)
      (H.regionSites_mono hC'b hC'' hC') Ph).symm
  rw [h3]
  exact hDec.map_second _


/-- **Monotonicity, enlarging the ambient region** (`LocallyPurifiable.enlarge_boundary` at the
level of physical regions): if `σ|_{B ∪ C}` is `(B, C)`-purifiable and `B ∪ C ⊆ X ⊆ U`, then
`σ|_X` is `(X ∖ C, C)`-purifiable.  Proof via the canonical purification of `σ|_X`: the purifier
of `σ|_{B ∪ C}` is the purifier of `σ|_X` together with `X ∖ (B ∪ C)`. -/
theorem RegionPurifiable.enlarge {U : Set E} (hU : Bornology.IsBounded U)
    (σ : H.RegionState U hU) {B C : Set E} (h : RegionPurifiable H hU σ B C) {X : Set E}
    (hX : Bornology.IsBounded X) (hXU : X ⊆ U) (hBX : B ⊆ X) (hCX : C ⊆ X) :
    RegionPurifiable H hU σ (X \ C) C := by
  classical
  obtain ⟨hB, hC, hdisj, hBU, hCU, hpur⟩ := h
  have hXC : Bornology.IsBounded (X \ C) := hX.subset Set.sdiff_subset
  have hdisj2 : Disjoint (X \ C) C := Set.disjoint_sdiff_left
  have hBXC : B ⊆ X \ C := fun x hx => ⟨hBX hx, fun hxC => Set.disjoint_left.mp hdisj hx hxC⟩
  set σX : H.RegionState X hX := (H.restriction hX hU hXU).mapState σ with hσX
  set Ph : QState (H.RegionBasis X hX × H.RegionBasis X hX) := σX.purification with hPh
  have hPure : LocalPurifiabilityEntropy.IsPure Ph := ⟨purificationVector _, rfl⟩
  have hmarg : (QChannel.traceLeft (H.RegionBasis X hX) (H.RegionBasis X hX)).mapState Ph = σX :=
    QState.ext (canonicalPurification_marginal σX)
  have hXsplit : X = C ∪ (X \ C) := (Set.union_sdiff_cancel hCX).symm
  have hs1 : H.regionSites X hX = H.regionSites C hC ∪ H.regionSites (X \ C) hXC :=
    regionSites_of_union H hX hC hXC hXsplit
  have hvB : Bornology.IsBounded ((X \ C) \ B) := hXC.subset Set.sdiff_subset
  have hwsplit : X \ C = B ∪ ((X \ C) \ B) := (Set.union_sdiff_cancel hBXC).symm
  have hw : H.regionSites (X \ C) hXC = H.regionSites B hB ∪ H.regionSites ((X \ C) \ B) hvB :=
    regionSites_of_union H hXC hB hvB hwsplit
  have huw : Disjoint (H.regionSites C hC) (H.regionSites (X \ C) hXC) :=
    disjoint_regionSites H hC hXC (Set.disjoint_sdiff_right)
  have htv : Disjoint (H.regionSites B hB) (H.regionSites ((X \ C) \ B) hvB) :=
    disjoint_regionSites H hB hvB (Set.disjoint_sdiff_right)
  have htu : Disjoint (H.regionSites B hB) (H.regionSites C hC) := disjoint_regionSites H hB hC hdisj
  have hBY := regionSites_union_subset H hB hC hX hBX hCX
  have hsub := regionSites_union_subset H hB hC hX hBX hCX
  have hDecM : Dec (marT (relabel (windowSplit hw htv) (relabel (regroupUW hs1 huw) Ph))) := by
    refine (locallyPurifiable_pairOf_iff (((hPure.relabel _).relabel _))).mp ?_
    rw [pairOf_windowSplit (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
      (hDec := inferInstance) hs1 huw hw htv htu hsub Ph, hmarg]
    have h2 := hpur
    rw [regionPairState_restrict H hU hX hB hC hdisj hBU hCU hBX hCX hXU σ] at h2
    exact h2
  have hvw : H.regionSites ((X \ C) \ B) hvB ⊆ H.regionSites (X \ C) hXC :=
    H.regionSites_mono hvB hXC Set.sdiff_subset
  have hcs : H.regionSites C hC ⊆ H.regionSites X hX := H.regionSites_mono hC hX hCX
  have hjm := dec_jm_of_marT (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
    (hDec := inferInstance) hs1 huw hw htv hvw hcs Ph hDecM
  have hXsplit' : X = (X \ C) ∪ C := (Set.diff_union_of_subset hCX).symm
  have hs2 : H.regionSites X hX = H.regionSites (X \ C) hXC ∪ H.regionSites C hC :=
    regionSites_of_union H hX hXC hC hXsplit'
  refine ⟨hXC, hC, hdisj2, Set.sdiff_subset.trans hXU, hCU, ?_⟩
  rw [regionPairState_restrict H hU hX hXC hC hdisj2 (Set.sdiff_subset.trans hXU) hCU
    Set.sdiff_subset hCX hXU σ]
  have e : (H.restriction hX hU hXU).mapState σ =
      (QChannel.traceLeft (H.RegionBasis X hX) (H.RegionBasis X hX)).mapState Ph := hmarg.symm
  rw [e]
  exact (pair_iff_dec (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
    (hDec := inferInstance) hs2 (disjoint_regionSites H hXC hC hdisj2)
    (regionSites_union_subset H hXC hC hX Set.sdiff_subset hCX) hcs Ph hPure).mpr hjm

/-- **Assembly of the general case of `thm:extend-A0`** from the two annulus steps and
monotonicity (manuscript, last paragraph of the proof).  `grow` is step 1 (`C ⊆ C''`, ambient
ball `X`; `a0_grow_step_region`), `shrink` is step 2 (`C' ⊆ V ⊆ X`; `a0_shrink_step_region`,
`round_shrink_A0` for concentric round balls); both enter as hypotheses with their geometric side
conditions already specialized.  The rest is `RegionPurifiable.enlarge` and
`RegionPurifiable.shrink_interior`. -/
theorem a0_general_assembly {U : Set E} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    {B C B' C' X C'' V : Set E} (hBC : RegionPurifiable H hU σ B C)
    (hX : Bornology.IsBounded X) (hXU : X ⊆ U) (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hC'C'' : C' ⊆ C'') (hC''X : C'' ⊆ X) (hVX : V ⊆ X) (hC'V : C' ⊆ V)
    (hB'C'b : Bornology.IsBounded (B' ∪ C')) (hdisj' : Disjoint B' C') (hV : V ⊆ B' ∪ C')
    (hB'C'U : B' ∪ C' ⊆ U)
    (grow : RegionPurifiable H hU σ (X \ C) C → RegionPurifiable H hU σ (X \ C'') C'')
    (shrink : RegionPurifiable H hU σ (X \ C') C' → RegionPurifiable H hU σ (V \ C') C') :
    RegionPurifiable H hU σ B' C' := by
  have h1 : RegionPurifiable H hU σ (X \ C) C := hBC.enlarge H hU σ hX hXU hBX hCX
  have h2 : RegionPurifiable H hU σ (X \ C'') C'' := grow h1
  have h3 : RegionPurifiable H hU σ ((X \ C'') ∪ (C'' \ C')) C' := h2.shrink_interior H hU σ hC'C''
  have hset : (X \ C'') ∪ (C'' \ C') = X \ C' := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · exact ⟨hx, fun h => hx' (hC'C'' h)⟩
      · exact ⟨hC''X hx, hx'⟩
    · rintro ⟨hx, hx'⟩
      by_cases hx'' : x ∈ C''
      · exact Or.inr ⟨hx'', hx'⟩
      · exact Or.inl ⟨hx, hx''⟩
  rw [hset] at h3
  have h4 : RegionPurifiable H hU σ (V \ C') C' := shrink h3
  have h5 := h4.enlarge H hU σ hB'C'b hB'C'U (fun x hx => hV hx.1) (hV.trans' hC'V)
  have hset2 : (B' ∪ C') \ C' = B' := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hx | hx, hx'⟩
      · exact hx
      · exact absurd hx hx'
    · intro hx
      exact ⟨Or.inl hx, fun hxC => Set.disjoint_left.mp hdisj' hx hxC⟩
  rw [hset2] at h5
  exact h5


end RegionPurifiability

section RoundSets
open Set Metric Geometry Geometry.RoundAnnulus
variable {d : ℕ} [NeZero d] (center : Ambient d) (L R r : ℝ)

theorem diff_split (C : Set (Ambient d)) (hr : 0 < r) (hCfar : ∀ x ∈ C, dist x center ≤ L - 2*R - 2*r)
    {a : ℝ} (ha : 0 ≤ a) (haR : a ≤ 2*R) (hR : 0 < R) :
    closedBall center L \ C = (ball center (L - a) \ C) ∪ shell d center L a := by
  ext x
  simp only [Set.mem_sdiff, mem_closedBall, mem_union, mem_ball, shell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hxC⟩
    by_cases h : dist x center < L - a
    · exact Or.inl ⟨h, hxC⟩
    · exact Or.inr ⟨not_lt.mp h |> fun h => by linarith, hx⟩
  · rintro (⟨hx, hxC⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, hxC⟩
    · refine ⟨h2, fun hxC => ?_⟩
      have := hCfar x hxC
      linarith

theorem disjoint_ball_shell (C : Set (Ambient d)) {a : ℝ} (ha : 0 ≤ a) :
    Disjoint (ball center (L - a) \ C) (shell d center L a) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx, _⟩ ⟨h1, _⟩
  rw [mem_ball] at hx
  linarith

end RoundSets

section RegionStep

variable {E : Type*} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem E)

/-- Region-level form of `a0_shrink_step`, with all site sets given by physical regions. -/
theorem a0_shrink_step_region
    {Y C Vw B0 B1 Z Fc : Set E} (hY : Bornology.IsBounded Y) (hC : Bornology.IsBounded C)
    (hVw : Bornology.IsBounded Vw) (hB0 : Bornology.IsBounded B0) (hB1 : Bornology.IsBounded B1)
    (hZ : Bornology.IsBounded Z) (hF : Bornology.IsBounded Fc)
    (hYsplit : Y = C ∪ Vw) (hdjCV : Disjoint C Vw) (hVw0 : Vw = B0 ∪ Z) (hdj0 : Disjoint B0 Z)
    (hVw1 : Vw = B1 ∪ Fc) (hdj1 : Disjoint B1 Fc) (hB0C : Disjoint B0 C) (hB1C : Disjoint B1 C)
    (hB0Y : B0 ⊆ Y) (hB1Y : B1 ⊆ Y) (hCY : C ⊆ Y) (hZVw : Z ⊆ Vw) (hFVw : Fc ⊆ Vw) (hVwY : Vw ⊆ Y)
    {W D Fx : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    [Fintype Fx] [DecidableEq Fx]
    (Cons : Set (QState W)) (wc : QChannel (H.RegionBasis Vw hVw) W) (Res : QChannel W D)
    (Φ : QChannel D Fx) (e0 : H.RegionBasis Z hZ ≃ D) (eF : H.RegionBasis Fc hF ≃ Fx)
    (hΞ : ∀ M, (Res.comp wc).toLinearMap M =
      (QChannel.reindex e0).toLinearMap ((H.restriction hZ hVw hZVw).toLinearMap M))
    (hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M =
      (QChannel.reindex eF).toLinearMap ((H.restriction hF hVw hFVw).toLinearMap M))
    (hS : ∀ τ : QState ((H.RegionBasis C hC × H.RegionBasis Y hY) × Fx),
      (A0FixedAnnulus.witFiber (A := H.RegionBasis C hC × H.RegionBasis Y hY) Cons Res Φ τ).Subsingleton)
    (Ph : QState (H.RegionBasis Y hY × H.RegionBasis Y hY))
    (hPure : LocalPurifiabilityEntropy.IsPure Ph)
    (hmemW : wc.mapState (restrictState (H := H.siteBasis) (H.regionSites_mono hVw hY hVwY)
      ((QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph)) ∈ Cons)
    (hyp : LocallyPurifiable (pairState (Hb := H.siteBasis) (disjoint_regionSites H hB1 hC hB1C)
      (regionSites_union_subset H hB1 hC hY hB1Y hCY)
      ((QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph))) :
    LocallyPurifiable (pairState (Hb := H.siteBasis) (disjoint_regionSites H hB0 hC hB0C)
      (regionSites_union_subset H hB0 hC hY hB0Y hCY)
      ((QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph)) :=
  a0_shrink_step (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
    (hDec := inferInstance) (s := H.regionSites Y hY)
    (u := H.regionSites C hC) (w := H.regionSites Vw hVw) (t0 := H.regionSites B0 hB0)
    (v0 := H.regionSites Z hZ) (t1 := H.regionSites B1 hB1) (v1 := H.regionSites Fc hF)
    (regionSites_of_union H hY hC hVw hYsplit) (disjoint_regionSites H hC hVw hdjCV)
    (regionSites_of_union H hVw hB0 hZ hVw0) (disjoint_regionSites H hB0 hZ hdj0)
    (regionSites_of_union H hVw hB1 hF hVw1) (disjoint_regionSites H hB1 hF hdj1)
    (disjoint_regionSites H hB0 hC hB0C) (disjoint_regionSites H hB1 hC hB1C)
    (regionSites_union_subset H hB0 hC hY hB0Y hCY) (regionSites_union_subset H hB1 hC hY hB1Y hCY)
    (H.regionSites_mono hZ hVw hZVw) (H.regionSites_mono hF hVw hFVw)
    (H.regionSites_mono hVw hY hVwY)
    Cons wc Res Φ e0 eF hΞ hcol hS Ph hPure hmemW hyp

/-- Region-level form of `a0_grow_step` (manuscript `thm:extend-A0`, first step, case
`B'C' = BC`): `Y = BC` is the window, `K = C⁻ ⊆ C`, `Xs = C' ∖ C⁻` the annulus with fixed inner
collar `Fc ⊆ C`, `Tt = B' = Y ∖ C'`, `C' = K ∪ Xs`.  The channels `wc`, `Res`, `Φ` and the
relative fiber `Cons` are those of the **inner**-fixed annulus; this is the single missing
geometric input for the round balls (the project's constructed round recovery is outer-fixed). -/
theorem a0_grow_step_region
    {Y K Wd Tt Xs T1 Fc B C C' : Set E} (hY : Bornology.IsBounded Y) (hK : Bornology.IsBounded K)
    (hWd : Bornology.IsBounded Wd) (hTt : Bornology.IsBounded Tt) (hXs : Bornology.IsBounded Xs)
    (hT1 : Bornology.IsBounded T1) (hF : Bornology.IsBounded Fc) (hB : Bornology.IsBounded B)
    (hC : Bornology.IsBounded C) (hC' : Bornology.IsBounded C')
    (hYK : Y = K ∪ Wd) (hdjKW : Disjoint K Wd) (hW0 : Wd = Tt ∪ Xs) (hdj0 : Disjoint Tt Xs)
    (hW1 : Wd = T1 ∪ Fc) (hdj1 : Disjoint T1 Fc) (hYBC : Y = B ∪ C) (hdjBC : Disjoint B C)
    (hKC : K ⊆ C) (hFC : Fc ⊆ C) (hCeq : C' = K ∪ Xs) (hdjTC' : Disjoint Tt C')
    (hBY : B ⊆ Y) (hCY : C ⊆ Y) (hTtY : Tt ⊆ Y) (hC'Y : C' ⊆ Y) (hXsWd : Xs ⊆ Wd)
    (hFWd : Fc ⊆ Wd) (hWdY : Wd ⊆ Y)
    {X0 W D Fx : Type*} [Fintype X0] [DecidableEq X0] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] [Fintype Fx] [DecidableEq Fx]
    (Cons : Set (QState W)) (wc : QChannel (H.RegionBasis Wd hWd) W) (Res : QChannel W D)
    (Φ : QChannel D Fx) (e0 : H.RegionBasis Xs hXs ≃ D) (eF : H.RegionBasis Fc hF ≃ Fx)
    (hΞ : ∀ M, (Res.comp wc).toLinearMap M =
      (QChannel.reindex e0).toLinearMap ((H.restriction hXs hWd hXsWd).toLinearMap M))
    (hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M =
      (QChannel.reindex eF).toLinearMap ((H.restriction hF hWd hFWd).toLinearMap M))
    (hS : ∀ τ : QState ((X0 × H.RegionBasis K hK) × Fx),
      (A0FixedAnnulus.witFiber (A := X0 × H.RegionBasis K hK) Cons Res Φ τ).Subsingleton)
    (Ph : QState (X0 × H.RegionBasis Y hY)) (hPure : LocalPurifiabilityEntropy.IsPure Ph)
    (hmemW : wc.mapState (restrictState (H := H.siteBasis) (H.regionSites_mono hWd hY hWdY)
      ((QChannel.traceLeft X0 (H.RegionBasis Y hY)).mapState Ph)) ∈ Cons)
    (hyp : LocallyPurifiable (pairState (Hb := H.siteBasis) (disjoint_regionSites H hB hC hdjBC)
      (regionSites_union_subset H hB hC hY hBY hCY)
      ((QChannel.traceLeft X0 (H.RegionBasis Y hY)).mapState Ph))) :
    LocallyPurifiable (pairState (Hb := H.siteBasis) (disjoint_regionSites H hTt hC' hdjTC')
      (regionSites_union_subset H hTt hC' hY hTtY hC'Y)
      ((QChannel.traceLeft X0 (H.RegionBasis Y hY)).mapState Ph)) :=
  a0_grow_step (Hb := H.siteBasis) (hΩ := inferInstance) (hFin := inferInstance)
    (hDec := inferInstance) (s := H.regionSites Y hY) (k := H.regionSites K hK)
    (w := H.regionSites Wd hWd) (t := H.regionSites Tt hTt) (x := H.regionSites Xs hXs)
    (t1 := H.regionSites T1 hT1) (v1 := H.regionSites Fc hF) (b := H.regionSites B hB)
    (c := H.regionSites C hC) (c' := H.regionSites C' hC')
    (regionSites_of_union H hY hK hWd hYK) (disjoint_regionSites H hK hWd hdjKW)
    (regionSites_of_union H hWd hTt hXs hW0) (disjoint_regionSites H hTt hXs hdj0)
    (regionSites_of_union H hWd hT1 hF hW1) (disjoint_regionSites H hT1 hF hdj1)
    (regionSites_of_union H hY hB hC hYBC) (disjoint_regionSites H hB hC hdjBC)
    (regionSites_union_subset H hB hC hY hBY hCY) (H.regionSites_mono hC hY hCY)
    (H.regionSites_mono hK hC hKC) (H.regionSites_mono hF hC hFC)
    (regionSites_of_union H hC' hK hXs hCeq) (disjoint_regionSites H hTt hC' hdjTC')
    (regionSites_union_subset H hTt hC' hY hTtY hC'Y) (H.regionSites_mono hC' hY hC'Y)
    (H.regionSites_mono hXs hWd hXsWd) (H.regionSites_mono hF hWd hFWd)
    (H.regionSites_mono hWd hY hWdY)
    Cons wc Res Φ e0 eF hΞ hcol hS Ph hPure hmemW hyp


end RegionStep

section Round
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe WorkingCollar
open TameStateFamily ImmersedConstraints
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4 * R ≤ L)
variable {r : ℝ} (hr : 0 < r) (hscale : r ≤ (MainScales.constants d).macroscopic * R)
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic * r)
variable (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8 * r))
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
  (standardScheduledConfigurations d micro r))

include hr hscale hX0U hmicro hsmall hbuffer hdata in
/-- **A0 on larger scales, round instance, second step** (manuscript `thm:extend-A0`, shrinking
`B` with the outer boundary of the annulus fixed; concentric round balls).

Setting: `σ` a finite state on the data domain `U ⊇ closedBall center L`; the terminal round
shell has outer radius `L`, collar thickness `R` and width `2R` (`4R ≤ L`); the scale `r` of the
A1 axiom satisfies `r ≤ macroscopic · R`, `micro ≤ microscopic · r`, and `σ` is
`Admission.IsReferenceExtendible` for the scheduled configurations at these scales (this is the
manuscript's microscopic extendibility hypothesis); `hbuffer` is the finite data buffer of the
terminal annulus.  Let `C` be any bounded region with `C ⊆ {dist ≤ L - 2R - 2r}`, i.e.
`C^{+2r}` misses the shell `B(L) ∖ B(L-2R)`.  Then

`σ|_{B(L-R)}` is `(B(L-R) ∖ C, C)`-purifiable  ⟹  `σ|_{B(L-2R)}` is `(B(L-2R) ∖ C, C)`-purifiable.

(`BC = B(L-R)`, `V = B(L-2R)`, `Y = closedBall center L`, `Y ∖ BC` = the fixed collar of
thickness `R`, `Z = Y ∖ V` = the annulus; `R` plays the role of `r₂`.) -/
theorem round_shrink_A0 (C : Set (Ambient d))
    (hCfar : ∀ x ∈ C, dist x center ≤ L - 2 * R - 2 * r) :
    RegionPurifiable H hU σ (ball center (L - R) \ C) C →
      RegionPurifiable H hU σ (ball center (L - 2 * R) \ C) C := by
  classical
  intro hpur0
  set Y : Set (Ambient d) := closedBall center L with hYdef
  have hY : Bornology.IsBounded Y := isBounded_closedBall
  have hCY : C ⊆ Y := fun x hx => mem_closedBall.mpr (by have := hCfar x hx; linarith)
  set Vw : Set (Ambient d) := Y \ C with hVwdef
  have hVw : Bornology.IsBounded Vw := hY.subset Set.sdiff_subset
  have haR := MainScales.constants_working_width_lt hr hscale
  have ha8 : (0:ℝ) ≤ 8 * r := by positivity
  have hrR : r ≤ R := MainScales.constants_reference_le_data hr hscale
  have hWinj := RoundFiniteAnnulusReference.terminal_selected_injOn H center L R hR hL hr hscale
  have himgSel : (workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR).map ''
      selectedWitnessRegion (boundary d) (8 * r) (fixedOuter d) (2 * r) =
      {x | L - 2 * R - 2 * r < dist x center ∧ dist x center ≤ L} :=
    completedPhysicalMap_image_selectedWitnessRegion d center L (2 * R) (8 * r) (2 * r)
      (by linarith) (by linarith) (by positivity) (by linarith) (by linarith)
  have hWV : (workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR).map ''
      selectedWitnessRegion (boundary d) (8 * r) (fixedOuter d) (2 * r) ⊆ Vw := by
    rw [himgSel]
    rintro x ⟨h1, h2⟩
    refine ⟨mem_closedBall.mpr h2, fun hxC => ?_⟩
    have := hCfar x hxC
    linarith
  have hZ : (workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR).map ''
      visibleRegion (boundary d) (8 * r) = shell d center L (2 * R) :=
    completedPhysicalMap_image_visibleRegion d center L (2 * R) (8 * r) (by linarith) (by linarith)
  have hshell_bdd : ∀ a : ℝ, Bornology.IsBounded (shell d center L a) := fun a =>
    isBounded_closedBall.subset (fun x hx => mem_closedBall.mpr hx.2)
  have hZb : Bornology.IsBounded ((workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR).map ''
      visibleRegion (boundary d) (8 * r)) := by rw [hZ]; exact hshell_bdd _
  have hF : PhysicalFixedCollar.physicalRegion (terminalReference d center L R hR hL) =
      shell d center L R := terminal_collar_physical_image d center L R hR hL
  -- set-level decompositions
  set B0 : Set (Ambient d) := ball center (L - 2 * R) \ C with hB0def
  set B1 : Set (Ambient d) := ball center (L - R) \ C with hB1def
  set Zs : Set (Ambient d) := (workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR).map ''
      visibleRegion (boundary d) (8 * r) with hZsdef
  set Fc : Set (Ambient d) := PhysicalFixedCollar.physicalRegion (terminalReference d center L R hR hL)
    with hFcdef
  have hB0 : Bornology.IsBounded B0 := isBounded_ball.subset Set.sdiff_subset
  have hFb : Bornology.IsBounded Fc := PhysicalFixedCollar.physicalRegion_bounded _
  obtain ⟨hB1, hCb, hdisj1, hB1U, hCU, hpur⟩ := hpur0
  have hVw0 : Vw = B0 ∪ Zs := by
    rw [hZ]; exact diff_split center L R r C hr hCfar (by linarith) le_rfl hR
  have hVw1 : Vw = B1 ∪ Fc := by
    rw [hF]; exact diff_split center L R r C hr hCfar hR.le (by linarith) hR
  have hdj0 : Disjoint B0 Zs := by
    rw [hZ]; exact disjoint_ball_shell center L C (by linarith)
  have hdj1 : Disjoint B1 Fc := by
    rw [hF]; exact disjoint_ball_shell center L C hR.le
  have hYsplit : Y = C ∪ Vw := (Set.union_sdiff_cancel hCY).symm
  have hdjCV : Disjoint C Vw := Set.disjoint_sdiff_right
  have hB0C : Disjoint B0 C := Set.disjoint_sdiff_left
  have hB1C : Disjoint B1 C := Set.disjoint_sdiff_left
  have hB0Y : B0 ⊆ Y := (Set.sdiff_subset).trans (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith)))
  have hB1Y : B1 ⊆ Y := (Set.sdiff_subset).trans (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith)))
  have hVwY : Vw ⊆ Y := Set.sdiff_subset
  have hZsVw : Zs ⊆ Vw := by rw [hVw0]; exact subset_union_right
  have hFcVw : Fc ⊆ Vw := by rw [hVw1]; exact subset_union_right
  have hYU : Y ⊆ U := hX0U
  -- purification of the window state
  set σY : H.RegionState Y hY := (H.restriction hY hU hYU).mapState σ with hσY
  set Ph : QState (H.RegionBasis Y hY × H.RegionBasis Y hY) := σY.purification with hPhdef
  have hPure : LocalPurifiabilityEntropy.IsPure Ph := ⟨purificationVector _, rfl⟩
  have hmargPh : (QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph = σY :=
    QState.ext (canonicalPurification_marginal σY)
  -- witness channels
  set F := terminalReference d center L R hR hL with hFdef
  set wc := FiniteSelectedReference.witnessChannel (terminalPoint d center L R hR hL) (8 * r) ha8 haR
    (fixedOuter d) r hVw hWinj hWV with hwc
  set Res := TameSelectedStateFamily.witnessReadout (H := H) (8 * r) ha8 haR (fixedOuter d) r
    (terminalPoint d center L R hR hL) with hRes
  set Φ := TameRelativeStateFamily.readout H F (Region.basePoint F) with hΦ
  set Cons := TameSelectedStateFamily.witnessSet (BallDataOn.ofFiniteState (R := R) hU σ) (8 * r) ha8 haR
    (fixedOuter d) r hrR (terminalPoint d center L R hR hL) with hCons
  set e0 := visibleCoordinates (H := H) (terminalPoint d center L R hR hL) (8 * r) ha8 haR
    (fixedOuter d) r hWinj hZb with he0
  set eF := (PhysicalFixedCollar.basisEquiv H F).symm with heF
  have hVwU : Vw ⊆ U := hVwY.trans hYU
  have hΞ : ∀ M, (Res.comp wc).toLinearMap M = (QChannel.reindex e0).toLinearMap
      ((H.restriction hZb hVw hZsVw).toLinearMap M) := fun M =>
    channel_eq_reindex_restriction (terminalPoint d center L R hR hL) (8 * r) ha8 haR
      (fixedOuter d) r hVw hWinj hWV hZb hZsVw M
  have hcol : ∀ M, (Φ.comp (Res.comp wc)).toLinearMap M = (QChannel.reindex eF).toLinearMap
      ((H.restriction hFb hVw hFcVw).toLinearMap M) := fun M =>
    readout_channel_eq_reindex_restriction (8 * r) ha8 haR r hVw F
      (Region.basePoint F) hWinj hWV M
  have hS : ∀ τ : QState ((H.RegionBasis C hCb × H.RegionBasis Y hY) ×
      TameRelativeStateFamily.FixedBasis H F),
      (A0FixedAnnulus.witFiber (A := H.RegionBasis C hCb × H.RegionBasis Y hY) Cons Res Φ τ).Subsingleton := by
    intro τ
    have h := RoundAnnulusRecovery.terminal_relative_subsingleton H center L R hR hL hr
      (BallDataOn.ofFiniteState (R := R) hU σ) hmicro hsmall hscale hbuffer hdata
      (H.RegionBasis C hCb × H.RegionBasis Y hY) τ
    dsimp only at h
    rw [A0FixedAnnulus.stateSetWithAncilla_eq_witFiber] at h
    exact h
  have hmemW : wc.mapState (restrictState (H := H.siteBasis) (H.regionSites_mono hVw hY hVwY)
      ((QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph)) ∈ Cons := by
    rw [hmargPh]
    have h1 : (H.restriction hVw hY hVwY).mapState σY =
        (H.restriction hVw hU hVwU).mapState σ := H.restriction_trans hVw hY hU hVwY hYU σ
    change wc.mapState ((H.restriction hVw hY hVwY).mapState σY) ∈ Cons
    rw [h1]
    exact FiniteEmbeddedReferenceWindow.toSource_isConsistent
      (workingSource H (terminalPoint d center L R hR hL) (8 * r) ha8 haR) hWinj hU hVw hVwU hWV σ hrR
  have hB0U : B0 ⊆ U := hB0Y.trans hYU
  have hpur' : LocallyPurifiable (pairState (Hb := H.siteBasis) (disjoint_regionSites H hB1 hCb hdisj1)
      (regionSites_union_subset H hB1 hCb hY hB1Y hCY)
      ((QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph)) := by
    rw [hmargPh]
    have h2 := hpur
    rw [regionPairState_restrict H hU hY hB1 hCb hdisj1 hB1U hCU hB1Y hCY hYU σ] at h2
    exact h2
  have key := a0_shrink_step_region H hY hCb hVw hB0 hB1 hZb hFb hYsplit hdjCV hVw0 hdj0 hVw1 hdj1
    hB0C hB1C hB0Y hB1Y hCY hZsVw hFcVw hVwY Cons wc Res Φ e0 eF hΞ hcol hS Ph hPure hmemW hpur'
  refine ⟨hB0, hCb, hB0C, hB0U, hCU, ?_⟩
  rw [regionPairState_restrict H hU hY hB0 hCb hB0C hB0U hCU hB0Y hCY hYU σ]
  have e : (H.restriction hY hU hYU).mapState σ =
      (QChannel.traceLeft (H.RegionBasis Y hY) (H.RegionBasis Y hY)).mapState Ph := hmargPh.symm
  rw [e]
  exact key

include hr hscale hX0U hmicro hsmall hbuffer in
/-- Finite-source form of `round_shrink_A0`: the microscopic hypothesis is the geometric
finite-source A1 axiom for the scheduled configurations (`FiniteSource.IsExtendible`). -/
theorem round_shrink_A0_of_finiteSource (C : Set (Ambient d))
    (hCfar : ∀ x ∈ C, dist x center ≤ L - 2 * R - 2 * r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    RegionPurifiable H hU σ (ball center (L - R) \ C) C →
      RegionPurifiable H hU σ (ball center (L - 2 * R) \ C) C :=
  round_shrink_A0 H center L R hR hL hr hscale hU σ hX0U hmicro hsmall hbuffer
    (hσ.ofFiniteState R) C hCfar

include hr in
/-- **A0 on larger scales, round instance, second step, with the guard interface of
`A0FixedAnnulus.round_locallyPurifiable`.**  The data domain `U` contains the finite geometric
guard ball of the (constant) path at the terminal round shell, `r` is below the guard's scale
ceiling `macroscopic · R`, the microscopic scale is `micro ≤ microscopic · r`, and `σ` satisfies
the geometric finite-source A1 axiom on the scheduled configurations.  For every bounded region
`C ⊆ {dist ≤ L - 2R - 2r}` (so `C^{+2r}` misses the shell `B(L) ∖ B(L-2R)`),

`σ|_{B(L-R)}` is `(B(L-R) ∖ C, C)`-purifiable  ⟹  `σ|_{B(L-2R)}` is `(B(L-2R) ∖ C, C)`-purifiable.

All balls are concentric at `center`; `R` plays the role of the manuscript's `r₂`
(collar thickness), `r` that of the A1 scale. -/
theorem round_shrink_A0_of_guard
    (hceiling : r ≤ (RoundPathRecovery.guard center L R hR hL
      (Region.basePoint (terminalReference d center L R hR hL))
      (Path.refl (Region.basePoint (terminalReference d center L R hR hL)))).ceiling)
    (hguard : closedBall 0 (RoundPathRecovery.guard center L R hR hL
      (Region.basePoint (terminalReference d center L R hR hL))
      (Path.refl (Region.basePoint (terminalReference d center L R hR hL)))).radius ⊆ U)
    (hmicro : 0 < micro) (hsmall : micro ≤ (MainScales.constants d).microscopic * r)
    (C : Set (Ambient d)) (hCfar : ∀ x ∈ C, dist x center ≤ L - 2 * R - 2 * r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    RegionPurifiable H hU σ (ball center (L - R) \ C) C →
      RegionPurifiable H hU σ (ball center (L - 2 * R) \ C) C := by
  have hscale : r ≤ (MainScales.constants d).macroscopic * R := by
    rwa [RoundPathRecovery.guard_ceiling] at hceiling
  have hbuffer := RoundPathRecovery.terminal_buffer center L R hR hL
    (Region.basePoint (terminalReference d center L R hR hL))
    (Path.refl (Region.basePoint (terminalReference d center L R hR hL))) hr hceiling hguard
  have hX0U : closedBall center L ⊆ U :=
    (RoundPathRecovery.guard center L R hR hL
      (Region.basePoint (terminalReference d center L R hR hL))
      (Path.refl (Region.basePoint (terminalReference d center L R hR hL)))).support_subset.trans hguard
  exact round_shrink_A0_of_finiteSource H center L R hR hL hr hscale hU σ hX0U hmicro hsmall
    hbuffer C hCfar hσ


end Round

end ExtendibilityPaper.A0LargeScale

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.A0LargeScale.locallyPurifiable_pairOf_iff,
      ``ExtendibilityPaper.A0LargeScale.pairOf_windowSplit,
      ``ExtendibilityPaper.A0LargeScale.marT_windowSplit,
      ``ExtendibilityPaper.A0LargeScale.traceLeft_groupLeft_regroupUW,
      ``ExtendibilityPaper.A0LargeScale.a0_shrink_step,
      ``ExtendibilityPaper.A0LargeScale.a0_core,
      ``ExtendibilityPaper.A0LargeScale.a0_shrink_step_region,
      ``ExtendibilityPaper.A0LargeScale.marT_regroupG,
      ``ExtendibilityPaper.A0LargeScale.pair_iff_dec,
      ``ExtendibilityPaper.A0LargeScale.a0_grow_step,
      ``ExtendibilityPaper.A0LargeScale.a0_grow_step_region,
      ``ExtendibilityPaper.A0LargeScale.channel_eq_reindex_restriction,
      ``ExtendibilityPaper.A0LargeScale.readout_channel_eq_reindex_restriction,
      ``ExtendibilityPaper.A0LargeScale.regionPairState_restrict,
      ``ExtendibilityPaper.A0LargeScale.round_shrink_A0,
      ``ExtendibilityPaper.A0LargeScale.round_shrink_A0_of_finiteSource,
      ``ExtendibilityPaper.A0LargeScale.round_shrink_A0_of_guard,
      ``ExtendibilityPaper.A0LargeScale.dec_jm_of_marT,
      ``ExtendibilityPaper.A0LargeScale.RegionPurifiable.enlarge,
      ``ExtendibilityPaper.A0LargeScale.RegionPurifiable.shrink_interior,
      ``ExtendibilityPaper.A0LargeScale.a0_general_assembly] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
