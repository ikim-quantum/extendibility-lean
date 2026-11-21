import ExtendibilityPaper.Quantum.ProductStateExtendible
import Mathlib.Analysis.Normed.Affine.Convex

/-! The microscopic hypothesis for one entangled pair of qubits.

The ambient system has exactly two sites, both qubits, at positions `x` and
`y`, in the state `(|00⟩+|11⟩)/√2`. When `dist x y < 2 * micro` this global
state satisfies `MicroExtendible` at thickness `micro` and every radius.

For an actual scheduled configuration, every point at distance less than
twice the thickness from `C` lies in `BCDE`. So either `C` carries no site
and the recovery only discards `E`, or `BCDE` carries both sites, its
reference is pure, and the recovery prepares the output marginal. -/
noncomputable section
open scoped BigOperators ComplexOrder
open Matrix Set Metric

namespace ExtendibilityPaper.SectionNine.ExteriorDimer
open Geometry Geometry.MicroRecipe FiniteSystem

/-! ### The buffer around `C` -/
section Buffer
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two points off both thickened sheets and closer than twice the
thickness lie in the same component of the complement of the sheets. -/
theorem mem_component_of_dist_lt {L U : Set F} {a : ℝ} {m c z : F}
    (hc : c ∈ connectedComponentIn (L ∪ U)ᶜ m) (cL : c ∉ thickening a L) (cU : c ∉ thickening a U)
    (zL : z ∉ thickening a L) (zU : z ∉ thickening a U) (near : dist c z < 2*a) :
    z ∈ connectedComponentIn (L ∪ U)ᶜ m := by
  have far {w p : F} (hw : w ∈ L ∪ U) (pL : p ∉ thickening a L) (pU : p ∉ thickening a U) :
      a ≤ dist p w := by
    by_contra h
    rw [not_le] at h
    rcases hw with hw | hw
    · exact pL (mem_thickening_iff.mpr ⟨w, hw, h⟩)
    · exact pU (mem_thickening_iff.mpr ⟨w, hw, h⟩)
  have sub : segment ℝ c z ⊆ (L ∪ U)ᶜ := by
    intro w hw hS
    have e := dist_add_dist_of_mem_segment hw
    have h1 := far hS cL cU
    have h2 := far hS zL zU
    rw [dist_comm z w] at h2
    linarith
  have conn := (convex_segment c z).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ c z) sub
  rw [← connectedComponentIn_eq hc] at conn
  exact conn (right_mem_segment ℝ c z)

/-- The open ball of twice the thickness around a point of `C` lies in
`BCDE`, for a configuration of the literal sheet recipe. -/
theorem ball_subset_support_of_recipe (q : Configuration F) {L U : Set F} {a : ℝ} {m : F}
    (hC : q.C = connectedComponentIn (L ∪ U)ᶜ m \ (thickening a L ∪ thickening a U))
    (hin : q.input = thickening a L) (hdis : q.discardedSide = thickening a U)
    {c : F} (hc : c ∈ q.C) : ball c (2*a) ⊆ q.support := by
  intro z hz
  rw [hC] at hc
  have inL : thickening a L ⊆ q.support := by
    rw [← hin]
    intro w hw
    simp only [Configuration.input, Configuration.support, mem_union] at hw ⊢
    tauto
  have inU : thickening a U ⊆ q.support := by
    rw [← hdis]
    intro w hw
    simp only [Configuration.discardedSide, Configuration.support, mem_union] at hw ⊢
    tauto
  by_cases zL : z ∈ thickening a L
  · exact inL zL
  by_cases zU : z ∈ thickening a U
  · exact inU zU
  have zc : z ∈ q.C := by
    rw [hC]
    refine ⟨mem_component_of_dist_lt hc.1 (fun h => hc.2 (Or.inl h)) (fun h => hc.2 (Or.inr h))
      zL zU ?_, fun h => h.elim zL zU⟩
    rw [dist_comm]
    exact mem_ball.mp hz
  simp only [Configuration.support, mem_union]
  tauto

/-- The buffer for every actual scheduled configuration, in every ambient
dimension. The inequality on the distance is strict. -/
theorem scheduled_ball_subset_support {d : ℕ} {micro r : ℝ} {q : Configuration (Ambient d)}
    (hq : q ∈ standardScheduledConfigurations d micro r) {c : Ambient d} (hc : c ∈ q.C) :
    ball c (2*micro) ⊆ q.support := by
  by_cases hd : d = 1
  · simp only [standardScheduledConfigurations, ite_eq_left hd] at hq
    obtain ⟨p, rfl⟩ := hq
    exact ball_subset_support_of_recipe _
      (by rw [p.configuration_C_eq_component, p.range_sphereMap])
      p.configuration_input p.configuration_discardedSide hc
  · simp only [standardScheduledConfigurations, ite_eq_right hd] at hq
    obtain ⟨p, rfl⟩ := hq
    exact ball_subset_support_of_recipe _
      (by rw [p.configuration_C_eq_component, p.range_sphereMap])
      p.configuration_input p.configuration_discardedSide hc

end Buffer

/-! ### The two recoveries -/
section Recovery
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- A positive multiple of a rank-one projector with unit trace is its own
support projection. -/
private theorem supportProj_eq_self (σ : QState A) (idem : σ.val * σ.val = σ.val) :
    σ.positive.supportProj = σ.val := by
  have kernel : σ.positive.supportProj * (1 - σ.val) = 0 := by
    ext i j
    have col : σ.val *ᵥ ((1 - σ.val) *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, mul_sub, mul_one, idem, sub_self, zero_mulVec]
    have h := σ.positive.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _ col
    rw [mulVec_mulVec] at h
    simpa [mulVec_single_one] using congrFun h i
  calc σ.positive.supportProj
      = σ.positive.supportProj * σ.val + σ.positive.supportProj * (1 - σ.val) := by
        rw [← mul_add, add_sub_cancel, mul_one]
    _ = σ.val := by rw [σ.positive.supportProj_mul_self, kernel, add_zero]

/-- A rank-one reference is recovered by discarding the input and preparing
the output marginal. Nothing is correlated with the purifying system. -/
theorem recoveryFor_rankOne (σ : QState A) (ψ : A → ℂ) (k : ℂ)
    (hσ : σ.val = k • vecMulVec ψ (star ψ)) (input : QChannel A B) (output : QChannel A C) :
    RecoveryFor σ input output (QChannel.replace B (output.mapState σ)) := by
  have norm : k * (ψ ⬝ᵥ star ψ) = 1 := by
    have h := σ.trace_one
    rwa [hσ, trace_smul, trace_vecMulVec, smul_eq_mul] at h
  have norm' : k * (star ψ ⬝ᵥ ψ) = 1 := by rwa [dotProduct_comm]
  have sandwich (X : Operator A) :
      σ.val * X * σ.val = (k * (star ψ ⬝ᵥ (X *ᵥ ψ))) • σ.val := by
    have core : vecMulVec ψ (star ψ) * X * vecMulVec ψ (star ψ) =
        (star ψ ⬝ᵥ (X *ᵥ ψ)) • vecMulVec ψ (star ψ) := by
      rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_mulVec]
    rw [hσ]
    simp only [smul_mul_assoc, mul_smul_comm, core, smul_smul]
    congr 1
    ring
  have idem : σ.val * σ.val = σ.val := by
    have h := sandwich 1
    rw [mul_one, one_mulVec, norm', one_smul] at h
    exact h
  unfold RecoveryFor
  rw [purification_test_iff_support]
  intro X hX
  rw [supportProj_eq_self σ idem, sandwich] at hX
  rw [← hX]
  simp only [QChannel.comp, map_smul, LinearMap.comp_apply]
  congr 1
  change (input.toLinearMap σ.val).trace • output.toLinearMap σ.val = _
  rw [input.cptp.trace_map, σ.trace_one, one_smul]

variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- With no site in `C`, discarding `E` recovers every reference. -/
theorem extendible_of_C_eq_empty (p : FiniteLocalAxioms.Configuration Ω) (hC : p.C = ∅)
    (σ : QState (Basis H p.support)) : p.Extendible H σ := by
  have sub : p.output ⊆ p.input := by
    intro i hi
    simp only [FiniteLocalAxioms.Configuration.output, hC, Finset.union_empty] at hi
    exact Finset.mem_union_left _ hi
  refine ⟨restriction sub, ?_⟩
  unfold RecoveryFor
  congr 1
  exact restriction_comp_linearMap p.input_subset sub

end Recovery

/-! ### The system and its state -/
section Pair
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The vector `|u⟩+|v⟩` for two basis elements. -/
def pairVector (u v : A) : A → ℂ := Pi.single u 1 + Pi.single v 1

/-- The equal superposition of two distinct basis vectors. -/
def pairState (u v : A) (h : u ≠ v) : QState A where
  val := (1/2 : ℂ) • vecMulVec (pairVector u v) (star (pairVector u v))
  positive := by
    have e : (1/2 : ℂ) • vecMulVec (pairVector u v) (star (pairVector u v)) =
        (1/2 : ℝ) • vecMulVec (pairVector u v) (star (pairVector u v)) := by
      ext a b
      simp
    rw [e]
    exact (posSemidef_vecMulVec_self_star _).smul (by norm_num)
  trace_one := by
    have diag (a : A) : pairVector u v a * star (pairVector u v a) =
        (if a = u then 1 else 0) + (if a = v then 1 else 0) := by
      by_cases au : a = u
      · subst au
        simp [pairVector, h]
      · by_cases av : a = v
        · subst av
          simp [pairVector, Ne.symm h]
        · simp [pairVector, au, av]
    rw [trace_smul, trace_vecMulVec]
    simp only [dotProduct, Pi.star_apply, diag, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, smul_eq_mul]
    norm_num

theorem pairState_apply (u v : A) (h : u ≠ v) (a b : A) :
    (pairState u v h).val a b =
      (1/2 : ℂ) * (((if a = u then 1 else 0) + (if a = v then 1 else 0)) *
        ((if b = u then 1 else 0) + (if b = v then 1 else 0))) := by
  change (1/2 : ℂ) • (pairVector u v a * star (pairVector u v b)) = _
  simp only [pairVector, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

end Pair

variable {d : ℕ}

/-- Two qubits at the positions `x` and `y`, and no other site. -/
def system (x y : Ambient d) : AmbientSpinSystem.{0,0} (Ambient d) where
  Site := Bool
  position := fun i => if i = true then y else x
  dim := fun _ => 2
  dim_pos := fun _ => two_pos
  finite_on_compact := fun _ _ => Set.toFinite _

instance (x y : Ambient d) : Fintype (system x y).Site := inferInstanceAs (Fintype Bool)

/-- The configuration with both qubits in the basis state `0`. -/
def zeros (x y : Ambient d) : Basis (system x y).siteBasis Finset.univ := fun _ => (0 : Fin 2)

/-- The configuration with both qubits in the basis state `1`. -/
def ones (x y : Ambient d) : Basis (system x y).siteBasis Finset.univ := fun _ => (1 : Fin 2)

theorem zeros_ne_ones (x y : Ambient d) : zeros x y ≠ ones x y := by
  intro h
  have e := congrFun h ⟨(true : Bool), Finset.mem_univ _⟩
  exact absurd e (by decide : (0 : Fin 2) ≠ 1)

/-- The maximally entangled pair `(|00⟩+|11⟩)/√2` on the whole system. -/
def pair (x y : Ambient d) : QState (Basis (system x y).siteBasis Finset.univ) :=
  pairState (zeros x y) (ones x y) (zeros_ne_ones x y)

/-- The physical global state. Every finite marginal is the partial trace
of the pair. -/
def state (x y : Ambient d) : GlobalState (system x y).siteBasis where
  state s := restrictState (Finset.subset_univ s) (pair x y)
  consistent h := restrictState_trans (Finset.subset_univ _) h (pair x y)

theorem state_univ (x y : Ambient d) : (state x y).state Finset.univ = pair x y :=
  restrictState_self (pair x y)

/-- The global state has a pair coherence between the two product
configurations. -/
theorem state_coherent (x y : Ambient d) :
    ((state x y).state Finset.univ).val (zeros x y) (ones x y) = 1/2 := by
  rw [state_univ, pair, pairState_apply]
  simp [zeros_ne_ones x y, (zeros_ne_ones x y).symm]

/-- Each qubit of the global state is a perfect record of the other. A
configuration in which the two basis values differ has no weight. -/
theorem state_record (x y : Ambient d) (c : Basis (system x y).siteBasis Finset.univ)
    (differ : (c ⟨true, Finset.mem_univ _⟩).val ≠ (c ⟨false, Finset.mem_univ _⟩).val) :
    ((state x y).state Finset.univ).val c c = 0 := by
  have h0 : c ≠ zeros x y := by
    rintro rfl
    exact differ rfl
  have h1 : c ≠ ones x y := by
    rintro rfl
    exact differ rfl
  rw [state_univ, pair, pairState_apply]
  simp [h0, h1]

/-- A reference carrying both sites is rank one. -/
private theorem state_rankOne (x y : Ambient d) (s : Finset (system x y).Site) (hs : s = Finset.univ) :
    ∃ (ψ : Basis (system x y).siteBasis s → ℂ) (k : ℂ),
      ((state x y).state s).val = k • vecMulVec ψ (star ψ) := by
  subst hs
  exact ⟨pairVector (zeros x y) (ones x y), 1/2, by rw [state_univ]; rfl⟩

/-- The pair satisfies the scheduled microscopic hypothesis at every
thickness exceeding half the distance between its two sites, and at every
radius. -/
theorem microExtendible (x y : Ambient d) {micro r : ℝ} (near : dist x y < 2*micro) :
    MicroExtendible (system x y) (state x y) micro r := by
  intro q hq bounded
  by_cases hC : (q.ambientConfiguration (system x y) bounded).C = ∅
  · exact extendible_of_C_eq_empty _ hC _
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hC
  rw [Configuration.mem_ambientConfiguration_C] at hi
  have buffer := scheduled_ball_subset_support hq hi
  have positive : 0 < 2*micro := (dist_nonneg).trans_lt near
  have all : (q.ambientConfiguration (system x y) bounded).support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    rw [Configuration.mem_ambientConfiguration_support]
    apply buffer
    rw [mem_ball]
    cases i <;> cases j <;>
      simp only [system, Bool.false_eq_true, ↓reduceIte, dist_self] <;>
      first | exact positive | exact near | (rw [dist_comm]; exact near)
  obtain ⟨ψ, k, rank⟩ := state_rankOne x y _ all
  exact ⟨_, recoveryFor_rankOne _ ψ k rank _ _⟩

/-- Every region of the system has dimension at most four. -/
theorem dimension_bound (x y c : Ambient d) :
    Fintype.card ((system x y).RegionBasis (ball c 1) isBounded_ball) ≤ 4 := by
  have card : Fintype.card ((system x y).RegionBasis (ball c 1) isBounded_ball) =
      2 ^ ((system x y).regionSites (ball c 1) isBounded_ball).card := by
    change Fintype.card ((i : ((system x y).regionSites (ball c 1) isBounded_ball)) → Fin 2) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [card]
  calc 2 ^ ((system x y).regionSites (ball c 1) isBounded_ball).card
      ≤ 2 ^ (Finset.univ : Finset (system x y).Site).card :=
        Nat.pow_le_pow_right two_pos (Finset.card_le_card (Finset.subset_univ _))
    _ = 4 := by
        change 2 ^ Fintype.card Bool = 4
        rw [Fintype.card_bool]
        norm_num

end ExtendibilityPaper.SectionNine.ExteriorDimer

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorDimer.scheduled_ball_subset_support,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.recoveryFor_rankOne,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.extendible_of_C_eq_empty,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.state_coherent,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.state_record,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.microExtendible,
      ``ExtendibilityPaper.SectionNine.ExteriorDimer.dimension_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
