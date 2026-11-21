import ExtendibilityPaper.SectionTen.AbstractCompletionHamiltonian
import ExtendibilityPaper.SectionTen.LocalExtendibility

/-! Theorem 10.16 with an abstract purifier.

A configuration of the original system and its image among the original
sites of the system with one fresh site have the same recovery test: a
recovery channel for the lifted configuration, conjugated by the lift, is a
recovery channel for the original one. Consequently the spherical completion
in assumption (2) of Theorem `thm:LTQO_local_extendibility` may use the
fresh site as its auxiliary system `Y`, with any finite basis. No site of
the original system is reserved for it. -/

noncomputable section
universe u
open Matrix

namespace ExtendibilityPaper.SectionTen
open FiniteSystem FiniteLocalAxioms

variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {ι : Type*} (K : LocalHamiltonian H ι)
variable (Aux : Type u) [Fintype Aux] [DecidableEq Aux]

/-- The image of a configuration among the original sites. -/
def adjoinConfiguration (q : Configuration Ω) : Configuration (Option Ω) where
  B := liftSet q.B
  C := liftSet q.C
  D := liftSet q.D
  E := liftSet q.E
  disjoint_BC := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_BC
  disjoint_BD := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_BD
  disjoint_BE := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_BE
  disjoint_CD := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_CD
  disjoint_CE := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_CE
  disjoint_DE := (isLift_liftSet _).disjoint (isLift_liftSet _) q.disjoint_DE

section Sets
variable (q : Configuration Ω)

theorem isLift_input : IsLift q.input (adjoinConfiguration q).input :=
  (isLift_liftSet _).union (isLift_liftSet _)

theorem isLift_output : IsLift q.output (adjoinConfiguration q).output :=
  (isLift_liftSet _).union (isLift_liftSet _)

theorem isLift_discarded : IsLift (q.D ∪ q.E) ((adjoinConfiguration q).D ∪ (adjoinConfiguration q).E) :=
  (isLift_liftSet _).union (isLift_liftSet _)

theorem isLift_support : IsLift q.support (adjoinConfiguration q).support :=
  (isLift_liftSet _).union ((isLift_liftSet _).union ((isLift_liftSet _).union (isLift_liftSet _)))

theorem adjoin_stronger {p q : Configuration Ω} (h : p.Stronger q) :
    (adjoinConfiguration p).Stronger (adjoinConfiguration q) :=
  ⟨((isLift_input q).subset_iff (isLift_input p)).mpr h.input_subset,
    ((isLift_discarded q).subset_iff (isLift_discarded p)).mpr h.discarded_subset,
    ((isLift_liftSet p.C).subset_iff (isLift_liftSet q.C)).mpr h.interior_subset,
    ((isLift_support q).subset_iff (isLift_support p)).mpr h.support_subset⟩

end Sets

variable {Aux}

theorem ancilla_lower_lift_state {Y : Type u} [Fintype Y] [DecidableEq Y] {S : Finset Ω}
    {S' : Finset (Option Ω)} (h : IsLift S S') (ρ : QState (Y × Basis H S)) :
    ((lowerChannel H Aux h).ancilla Y).mapState (((liftChannel H Aux h).ancilla Y).mapState ρ) =
      ρ := by
  apply QState.ext
  rw [liftChannel, lowerChannel, BoundaryGluingCollar.reindex_ancilla_val, MarkovTensor.relabel_val,
    BoundaryGluingCollar.reindex_ancilla_val, MarkovTensor.relabel_val]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp

/-- **Extendibility returns from the lifted system.** A recovery channel for
the lifted configuration and the lifted state gives one for the original
configuration and state. -/
theorem extendible_of_adjoin (q : Configuration Ω) (ρ : QState (Basis H q.support))
    (h : (adjoinConfiguration q).Extendible (AdjoinFamily H Aux)
      ((liftChannel H Aux (isLift_support q)).mapState ρ)) :
    q.Extendible H ρ := by
  obtain ⟨R', hR'⟩ := h
  let φ : QState (Basis H q.support × Basis H q.support) := ρ.purification
  have hmφ : partialTraceLeft φ.val = ρ.val := canonicalPurification_marginal ρ
  let φ' := ((liftChannel H Aux (isLift_support q)).ancilla (Basis H q.support)).mapState φ
  have hm' : partialTraceLeft φ'.val =
      ((liftChannel H Aux (isLift_support q)).mapState ρ).val := by
    change partialTraceLeft (((liftChannel H Aux (isLift_support q)).ancilla
      (Basis H q.support)).toLinearMap φ.val) = _
    rw [ancilla_traceLeft, hmφ]
    rfl
  have hrec := hR'.on_state φ' hm'
  have hin : (((adjoinConfiguration q).inputReadout (AdjoinFamily H Aux)).ancilla
      (Basis H q.support)).mapState φ' =
      ((liftChannel H Aux (isLift_input q)).ancilla (Basis H q.support)).mapState
        (((q.inputReadout H).ancilla (Basis H q.support)).mapState φ) := by
    have hc := congrArg (fun Φ : QChannel (Basis H q.support)
        (Basis (AdjoinFamily H Aux) (adjoinConfiguration q).input) =>
      (Φ.ancilla (Basis H q.support)).mapState φ)
      (restriction_comp_liftChannel (Aux := Aux) (isLift_support q) (isLift_input q)
        q.input_subset (adjoinConfiguration q).input_subset)
    simp only [QChannel.mapState_ancilla_comp] at hc
    exact hc
  have hout : (((adjoinConfiguration q).outputReadout (AdjoinFamily H Aux)).ancilla
      (Basis H q.support)).mapState φ' =
      ((liftChannel H Aux (isLift_output q)).ancilla (Basis H q.support)).mapState
        (((q.outputReadout H).ancilla (Basis H q.support)).mapState φ) := by
    have hc := congrArg (fun Φ : QChannel (Basis H q.support)
        (Basis (AdjoinFamily H Aux) (adjoinConfiguration q).output) =>
      (Φ.ancilla (Basis H q.support)).mapState φ)
      (restriction_comp_liftChannel (Aux := Aux) (isLift_support q) (isLift_output q)
        q.output_subset (adjoinConfiguration q).output_subset)
    simp only [QChannel.mapState_ancilla_comp] at hc
    exact hc
  refine ⟨(lowerChannel H Aux (isLift_output q)).comp
    (R'.comp (liftChannel H Aux (isLift_input q))), ?_⟩
  have E : ((((lowerChannel H Aux (isLift_output q)).comp
      (R'.comp (liftChannel H Aux (isLift_input q)))).comp (q.inputReadout H)).ancilla
        (Basis H q.support)).mapState φ =
      ((q.outputReadout H).ancilla (Basis H q.support)).mapState φ := by
    simp only [QChannel.mapState_ancilla_comp]
    rw [← hin, hrec, hout, ancilla_lower_lift_state]
  exact congrArg QState.val E

variable (H Aux) in
/-- The tensor basis of the fresh site alone is its own basis. -/
def purifierBasis : Basis (AdjoinFamily H Aux) ({none} : Finset (Option Ω)) ≃ Aux where
  toFun x := x ⟨none, Finset.mem_singleton_self none⟩
  invFun a := fun i =>
    match i with
    | ⟨none, _⟩ => a
    | ⟨some j, h⟩ => (Option.some_ne_none j (Finset.mem_singleton.mp h)).elim
  left_inv x := by
    funext i
    match i with
    | ⟨none, _⟩ => rfl
    | ⟨some j, h⟩ => exact (Option.some_ne_none j (Finset.mem_singleton.mp h)).elim
  right_inv a := rfl

omit [DecidableEq Ω] in
theorem purifier_disjoint {S : Finset Ω} {S' : Finset (Option Ω)} (h : IsLift S S') :
    Disjoint ({none} : Finset (Option Ω)) S' :=
  Finset.disjoint_singleton_left.mpr h.none_not_mem

variable {K}

theorem finite_adjoin_window {S : Finset Ω} {S' : Finset (Option Ω)} (hS : IsLift S S')
    [Finite {i // K.support i ⊆ S}] : Finite {i // (K.adjoin Aux).support i ⊆ S'} :=
  Finite.of_injective
    (fun i => (⟨i.val, (LocalHamiltonian.adjoin_support_subset_iff hS i.val).mp i.property⟩ :
      {i // K.support i ⊆ S}))
    (fun x y he => by
      have hv := congrArg Subtype.val he
      exact Subtype.ext hv)

theorem adjoin_Q_ne_one (i : ι) (h : (K.adjoin Aux).Q i ≠ 1) : K.Q i ≠ 1 := by
  intro he
  apply h
  change liftObservable H Aux _ (K.Q i) = 1
  rw [he, map_one]

/-- **Theorem 10.16 with an abstract purifier.** The commuting spherical
completion of `H_X` lives on `X` together with one fresh site of arbitrary
finite basis `Aux`. Its cap acts on the fresh site and the collar `V`, which
is disjoint from the stronger configuration. With the inner LTQO of the
original Hamiltonian, the outer LTQO of the completion, and the term cover
of the original terms, every zero-energy state of `H_Z` has an extendible
marginal on the configuration `q`. -/
theorem abstract_ltqo_local_extendibility {X V G Z collar : Finset Ω}
    {V' : Finset (Option Ω)} (hV : IsLift V V')
    [Finite {i // K.support i ⊆ X}] (p q : Configuration Ω) (hstrong : p.Stronger q)
    (c : (K.adjoin Aux).SphericalCompletion (liftSet X) {none} V')
    (hc : c.IsCommuting (K.adjoin Aux))
    (hGX : G ⊆ X) (hX : X ⊆ Z) (hqG : q.support ⊆ G) (hinner : K.LTQO hGX)
    (hsmall : p.D ∪ p.E ⊆ collar) (hlarge : collar ⊆ q.D ∪ q.E)
    (hout : ((K.adjoin Aux).addCap (liftSet X) ({none} ∪ V') c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet X)
        (((isLift_liftSet collar).subset_iff (isLift_discarded p)).mpr hsmall)))
    (hVp : Disjoint V p.support)
    (hcover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ X \ p.D →
      K.support i ⊆ (X \ p.support) ∪ p.input ∨ K.support i ⊆ p.input ∪ p.C)
    (σ : QState (Basis H Z)) (hσ : K.ZeroEnergy σ) :
    q.Extendible H (q.reference H ((hqG.trans hGX).trans hX) σ) := by
  have : Finite {i // (K.adjoin Aux).support i ⊆ liftSet X} :=
    finite_adjoin_window (isLift_liftSet X)
  have hGX' : liftSet G ⊆ liftSet X :=
    ((isLift_liftSet X).subset_iff (isLift_liftSet G)).mpr hGX
  have hX' : liftSet X ⊆ liftSet Z :=
    ((isLift_liftSet Z).subset_iff (isLift_liftSet X)).mpr hX
  have hqG' : (adjoinConfiguration q).support ⊆ liftSet G :=
    ((isLift_liftSet G).subset_iff (isLift_support q)).mpr hqG
  have hlarge' : liftSet collar ⊆ (adjoinConfiguration q).D ∪ (adjoinConfiguration q).E :=
    ((isLift_discarded q).subset_iff (isLift_liftSet collar)).mpr hlarge
  have hcover' : ∀ i,
      ((K.adjoin Aux).addCap (liftSet X) ({none} ∪ V') c.cap c.cap_projection).Q i ≠ 1 →
      ((K.adjoin Aux).addCap (liftSet X) ({none} ∪ V') c.cap c.cap_projection).support i ⊆
        ({none} ∪ liftSet X) \ (adjoinConfiguration p).D →
      ((K.adjoin Aux).addCap (liftSet X) ({none} ∪ V') c.cap c.cap_projection).support i ⊆
        (({none} ∪ liftSet X) \ (adjoinConfiguration p).support) ∪ (adjoinConfiguration p).input ∨
      ((K.adjoin Aux).addCap (liftSet X) ({none} ∪ V') c.cap c.cap_projection).support i ⊆
        (adjoinConfiguration p).input ∪ (adjoinConfiguration p).C := by
    intro i hn hi
    cases i with
    | none =>
      left
      intro o ho
      change o ∈ ({none} : Finset (Option Ω)) ∪ V' at ho
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ?_)
      rcases Finset.mem_union.mp ho with h0 | hv
      · rw [Finset.mem_singleton.mp h0]
        exact ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _),
          (isLift_support p).none_not_mem⟩
      · obtain ⟨v, hv', rfl⟩ := (hV _).mp hv
        exact ⟨Finset.mem_union_right _ (c.collar_subset hv), fun hs =>
          Finset.disjoint_left.mp hVp hv' ((isLift_support p).some_mem.mp hs)⟩
    | some j =>
      have hq : K.Q j.val ≠ 1 := adjoin_Q_ne_one j.val hn
      have hi' : liftSet (K.support j.val) ⊆
          ({none} ∪ liftSet X) \ (adjoinConfiguration p).D := hi
      have hphys : K.support j.val ⊆ X \ p.D := by
        intro x hx
        have hx' := Finset.mem_sdiff.mp (hi' ((isLift_liftSet _).some_mem.mpr hx))
        refine Finset.mem_sdiff.mpr ⟨?_, fun hD => hx'.2 ((isLift_liftSet p.D).some_mem.mpr hD)⟩
        rcases Finset.mem_union.mp hx'.1 with h0 | hX0
        · exact (Option.some_ne_none x (Finset.mem_singleton.mp h0)).elim
        · exact (isLift_liftSet X).some_mem.mp hX0
      rcases hcover j.val hq hphys with hl | hr
      · left
        intro o ho
        obtain ⟨x, hx, rfl⟩ := (isLift_liftSet (K.support j.val) o).mp ho
        rcases Finset.mem_union.mp (hl hx) with h1 | h2
        · obtain ⟨hxX, hxs⟩ := Finset.mem_sdiff.mp h1
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ ((isLift_liftSet X).some_mem.mpr hxX),
              fun hs => hxs ((isLift_support p).some_mem.mp hs)⟩)
        · exact Finset.mem_union_right _ ((isLift_input p).some_mem.mpr h2)
      · right
        intro o ho
        obtain ⟨x, hx, rfl⟩ := (isLift_liftSet (K.support j.val) o).mp ho
        rcases Finset.mem_union.mp (hr hx) with h1 | h2
        · exact Finset.mem_union_left _ ((isLift_input p).some_mem.mpr h1)
        · exact Finset.mem_union_right _ ((isLift_liftSet p.C).some_mem.mpr h2)
  have hres := ltqo_local_extendibility (K.adjoin Aux) (adjoinConfiguration p)
    (adjoinConfiguration q) (adjoin_stronger hstrong) c hc hGX' hX' hqG'
    (LocalHamiltonian.LTQO.adjoin (isLift_liftSet G) (isLift_liftSet X) hGX' hinner)
    (((isLift_liftSet collar).subset_iff (isLift_discarded p)).mpr hsmall) hlarge' hout hcover'
    ((liftChannel H Aux (isLift_liftSet Z)).mapState σ)
    ((LocalHamiltonian.zeroEnergy_lift_iff (isLift_liftSet Z) σ).mpr hσ)
  apply extendible_of_adjoin (Aux := Aux)
  have href : (adjoinConfiguration q).reference (AdjoinFamily H Aux)
      ((hqG'.trans hGX').trans hX') ((liftChannel H Aux (isLift_liftSet Z)).mapState σ) =
      (liftChannel H Aux (isLift_support q)).mapState
        (q.reference H ((hqG.trans hGX).trans hX) σ) :=
    restrictState_lift (isLift_liftSet Z) (isLift_support q) _ _ σ
  rw [← href]
  exact hres

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.extendible_of_adjoin,
      ``ExtendibilityPaper.SectionTen.abstract_ltqo_local_extendibility] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
