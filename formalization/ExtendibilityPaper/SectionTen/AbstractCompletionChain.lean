import ExtendibilityPaper.SectionTen.AbstractCompletionExtendibility
import ExtendibilityPaper.SectionTen.CommutingCorollaries
import ExtendibilityPaper.SectionTen.LargeCompletion
import ExtendibilityPaper.SectionTen.PhysicalWindow

/-! Spherical completions with an abstract purifier.

Propositions `prop:nested_ltqo_sphere_completion` and
`prop:spherical_completion_large_ltqo` and Corollaries
`corollary:commuting_case`, `corollary:spherical_completion_consolidated`
choose the auxiliary system `B` as a purification of the window `A`. Here
`B` is one fresh site whose basis is the tensor basis of `A`. All LTQO,
spherical LTQO and commutation hypotheses are those of the original
Hamiltonian on original sites. The completion is a Hamiltonian on the
original sites of `A` and the fresh site.

Combined with Theorem 10.16 for an abstract purifier, the finite list of
LTQO conditions gives extendibility with no auxiliary block of sites and no
condition on the size of any physical Hilbert space. -/

noncomputable section
universe u
open Matrix

namespace ExtendibilityPaper.SectionTen
open FiniteSystem FiniteLocalAxioms LocalHamiltonian

variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {ι : Type*}

omit [DecidableEq Ω] in
theorem liftSet_mono {S T : Finset Ω} (h : S ⊆ T) : liftSet S ⊆ liftSet T :=
  ((isLift_liftSet T).subset_iff (isLift_liftSet S)).mpr h

variable (H) in
/-- The fresh site with basis `Basis H A` purifies the window `A`. -/
def purifierEquiv (A : Finset Ω) :
    Basis (AdjoinFamily H (Basis H A)) ({none} : Finset (Option Ω)) ≃
      Basis (AdjoinFamily H (Basis H A)) (liftSet A) :=
  (purifierBasis H (Basis H A)).trans (liftBasis H (Basis H A) (isLift_liftSet A)).symm

/-- **Proposition 10.8 with an abstract purifier.** Three nested LTQO tests
and one zero-energy state on the outer region give a spherical completion on
the outer region and one fresh site, with LTQO outside the first shell. -/
theorem abstract_nested_completion [Fintype ι] (K : LocalHamiltonian H ι)
    {A₀ A₁ A₂ A : Finset Ω} (h₀ : A₀ ⊆ A₁) (h₁ : A₁ ⊆ A₂) (h₂ : A₂ ⊆ A)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : (K.adjoin (Basis H A)).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet A₀),
      ((K.adjoin (Basis H A)).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet A₀))
        c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A) (liftSet_mono h₀))) :=
  nested_ltqo_canonical_completion (K.adjoin (Basis H A))
    (purifier_disjoint (isLift_liftSet A)) (purifierEquiv H A)
    (liftSet_mono h₀) (liftSet_mono h₁) (liftSet_mono h₂)
    (LTQO.adjoin (isLift_liftSet _) (isLift_liftSet _) _ q₀)
    (LTQO.adjoin (isLift_liftSet _) (isLift_liftSet _) _ q₁)
    (LTQO.adjoin (isLift_liftSet _) (isLift_liftSet _) _ q₂)
    ((liftChannel H (Basis H A) (isLift_liftSet A)).mapState ρ)
    ((zeroEnergy_lift_iff (isLift_liftSet A) ρ).mpr hz)

/-- **Proposition 10.7 with an abstract purifier.** A spherical completion on
`A` and one fresh site, for a commuting Hamiltonian, has a commuting
spherical completion on the enlarged collar with the same ground states. -/
theorem abstract_upgrade_completion [Fintype ι] (K : LocalHamiltonian H ι)
    (Aux : Type u) [Fintype Aux] [DecidableEq Aux] {A V U : Finset Ω}
    (c : (K.adjoin Aux).SphericalCompletion (liftSet A) {none} (liftSet V))
    (hK : K.CommutingOn A) (hVU : V ⊆ U) (hUA : U ⊆ A)
    (hrange : ∀ i, K.support i ⊆ A → K.Q i ≠ 1 → ¬ Disjoint (K.support i) V →
      K.support i ⊆ U) :
    ∃ c' : (K.adjoin Aux).SphericalCompletion (liftSet A) {none} (liftSet U),
      c'.IsCommuting (K.adjoin Aux) ∧
      ∀ (W : Finset (Option Ω)), {none} ∪ liftSet U ⊆ W →
        ∀ ρ : QState (Basis (AdjoinFamily H Aux) W),
          ((K.adjoin Aux).addCap (liftSet A) ({none} ∪ liftSet U) c'.cap
            c'.cap_projection).ZeroEnergy ρ ↔
          ((K.adjoin Aux).addCap (liftSet A) ({none} ∪ liftSet V) c.cap
            c.cap_projection).ZeroEnergy ρ :=
  upgrade_spherical_completion (K := K.adjoin Aux) c (CommutingOn.adjoin (isLift_liftSet A) hK)
    (liftSet_mono hVU) (liftSet_mono hUA) (fun i hi hq hnd =>
      liftSet_mono (hrange i ((adjoin_support_subset_iff (isLift_liftSet A) i).mp hi)
        (adjoin_Q_ne_one i hq)
        (fun hdis => hnd ((isLift_liftSet _).disjoint (isLift_liftSet V) hdis))))

/-- **Proposition 10.11 with an abstract purifier.** Three LTQO tests and
one spherical LTQO test on nested original regions, with one zero-energy
state on `A`, give a spherical completion on `A` and one fresh site with
LTQO outside `D`. -/
theorem abstract_large_completion [Fintype ι] (K : LocalHamiltonian H ι)
    {S D I₀ I₁ W A : Finset Ω} (hSD : S ⊆ D) (hDI : D ⊆ I₀) (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W)
    (h₂ : W ⊆ A) (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (Finset.sdiff_subset_sdiff_right W (hDI.trans h₀))
      (Finset.sdiff_subset_sdiff_right W hSD) Finset.sdiff_subset h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : (K.adjoin (Basis H A)).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet I₀),
      ((K.adjoin (Basis H A)).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet I₀))
        c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A) (liftSet_mono hSD))) := by
  have hl (U : Finset Ω) := isLift_liftSet U
  have hd := purifier_disjoint (hl A)
  obtain ⟨ψ, hp, hm⟩ := exists_pure_region_extension hd (purifierEquiv H A)
    ((liftChannel H (Basis H A) (hl A)).mapState ρ)
  have qs' : SphericalLTQO (K.adjoin (Basis H A))
      (Finset.sdiff_subset_sdiff_right (liftSet W) (liftSet_mono (hDI.trans h₀)))
      (Finset.sdiff_subset_sdiff_right (liftSet W) (liftSet_mono hSD)) Finset.sdiff_subset
      (liftSet_mono h₂) :=
    SphericalLTQO.adjoin ((hl W).sdiff (hl I₁)) ((hl W).sdiff (hl D)) ((hl W).sdiff (hl S))
      (hl W) (hl A) _ _ _ _ qs
  exact spherical_completion_large_ltqo (K.adjoin (Basis H A)) hd (Finset.singleton_nonempty _)
    (liftSet_mono hSD) (liftSet_mono hDI) (liftSet_mono h₀) (liftSet_mono h₁) (liftSet_mono h₂)
    (LTQO.adjoin (hl _) (hl _) _ q₀) (LTQO.adjoin (hl _) (hl _) _ q₁)
    (LTQO.adjoin (hl _) (hl _) _ q₂) qs' ψ hp
    (hm ▸ (zeroEnergy_lift_iff (hl A) ρ).mpr hz)

/-- A nonidentity term meeting the outer shell `A ∖ I₀` misses `Z`. This is
the consequence of the interaction range used for the commuting cap. -/
def ShellSeparated (K : LocalHamiltonian H ι) (A I₀ Z : Finset Ω) : Prop :=
  ∀ i, K.Q i ≠ 1 → K.support i ⊆ A → ∀ x ∈ K.support i, x ∈ A \ I₀ →
    ∀ y ∈ K.support i, y ∉ Z

/-- The reach condition of the commuting upgrade in the lifted system. -/
theorem adjoin_reach (K : LocalHamiltonian H ι) (Aux : Type u) [Fintype Aux] [DecidableEq Aux]
    {A I₀ Z : Finset Ω} (hZI : Z ⊆ I₀)
    (hsep : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, x ∈ A \ I₀ → ∀ y ∈ K.support i, y ∉ Z) :
    (K.adjoin Aux).canonicalExpansion (liftSet A \ liftSet I₀) ∩ (liftSet A : Set (Option Ω)) ⊆
      ((liftSet A \ liftSet Z : Finset (Option Ω)) : Set (Option Ω)) := by
  rintro o ⟨ho, hoA⟩
  obtain ⟨y, hyA, rfl⟩ := (isLift_liftSet A _).mp (Finset.mem_coe.mp hoA)
  refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hoA, fun hZ' => ?_⟩)
  have hyZ : y ∈ Z := (isLift_liftSet Z).some_mem.mp hZ'
  rcases ho with h | h
  · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp h)).2
      ((isLift_liftSet I₀).some_mem.mpr (hZI hyZ))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨⟨hn, x', hx', hix'⟩, hiy⟩ := Set.mem_iUnion.mp hi
    have hix'' : x' ∈ liftSet (K.support i) := hix'
    obtain ⟨x, hx, rfl⟩ := (isLift_liftSet (K.support i) _).mp hix''
    have hxs : x ∈ A \ I₀ :=
      ((isLift_liftSet A).sdiff (isLift_liftSet I₀)).some_mem.mp hx'
    have hiy' : some y ∈ liftSet (K.support i) := Finset.mem_coe.mp hiy
    exact hsep i (adjoin_Q_ne_one i hn) x hx hxs y
      ((isLift_liftSet (K.support i)).some_mem.mp hiy') hyZ

/-- **Corollaries 10.12 and 10.13 with an abstract purifier.** For a
commuting Hamiltonian, three LTQO tests and one spherical LTQO test on
nested original regions give a commuting spherical completion on `A` and one
fresh site. Its cap acts on the fresh site and `A ∖ Z`, and it has LTQO
outside `D'`. -/
theorem abstract_commuting_completion [Fintype ι] [DecidableEq ι] (K : LocalHamiltonian H ι)
    {S D D' Z I₀ I₁ W A : Finset Ω} (hc : K.CommutingOn A)
    (hSD : S ⊆ D) (hDD' : D ⊆ D') (hDI : D ⊆ I₀) (hSZ : S ⊆ Z) (hZI : Z ⊆ I₀)
    (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W) (h₂ : W ⊆ A)
    (hsep : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, x ∈ A \ I₀ → ∀ y ∈ K.support i, y ∉ Z)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (Finset.sdiff_subset_sdiff_right W (hDI.trans h₀))
      (Finset.sdiff_subset_sdiff_right W hSD) Finset.sdiff_subset h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : (K.adjoin (Basis H A)).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet Z),
      c.IsCommuting (K.adjoin (Basis H A)) ∧
      ((K.adjoin (Basis H A)).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet Z))
        c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A) (liftSet_mono (hSD.trans hDD')))) := by
  have hl (U : Finset Ω) := isLift_liftSet U
  have qs' : SphericalLTQO (K.adjoin (Basis H A))
      (Finset.sdiff_subset_sdiff_right (liftSet W) (liftSet_mono (hDI.trans h₀)))
      (Finset.sdiff_subset_sdiff_right (liftSet W) (liftSet_mono hSD)) Finset.sdiff_subset
      (liftSet_mono h₂) :=
    SphericalLTQO.adjoin ((hl W).sdiff (hl I₁)) ((hl W).sdiff (hl D)) ((hl W).sdiff (hl S))
      (hl W) (hl A) _ _ _ _ qs
  exact commuting_spherical_completion (A := liftSet A) (S := liftSet S) (D := liftSet D)
    (D' := liftSet D') (Z := liftSet Z) (I₀ := liftSet I₀) (I₁ := liftSet I₁) (W := liftSet W)
    (B := {none}) (K.adjoin (Basis H A)) (purifier_disjoint (hl A))
    (Finset.singleton_nonempty _) (purifierEquiv H A) (CommutingOn.adjoin (hl A) hc)
    (liftSet_mono hSD) (liftSet_mono hDD') (liftSet_mono hDI) (liftSet_mono hSZ)
    (liftSet_mono hZI) (liftSet_mono h₀) (liftSet_mono h₁) (liftSet_mono h₂)
    (adjoin_reach K _ hZI hsep)
    (LTQO.adjoin (hl _) (hl _) _ q₀) (LTQO.adjoin (hl _) (hl _) _ q₁)
    (LTQO.adjoin (hl _) (hl _) _ q₂) qs'
    ((liftChannel H (Basis H A) (hl A)).mapState ρ) ((zeroEnergy_lift_iff (hl A) ρ).mpr hz)

/-- The same for a Hamiltonian with any index type and finitely many terms
in the window: the completion is that of the terms inside `A`. -/
theorem abstract_commuting_completion_window (K : LocalHamiltonian H ι)
    {S D D' Z I₀ I₁ W A : Finset Ω} [Finite {i // K.support i ⊆ A}] (hc : K.CommutingOn A)
    (hSD : S ⊆ D) (hDD' : D ⊆ D') (hDI : D ⊆ I₀) (hSZ : S ⊆ Z) (hZI : Z ⊆ I₀)
    (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W) (h₂ : W ⊆ A) (hsep : ShellSeparated K A I₀ Z)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (Finset.sdiff_subset_sdiff_right W (hDI.trans h₀))
      (Finset.sdiff_subset_sdiff_right W hSD) Finset.sdiff_subset h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : ((K.onWindow A).adjoin (Basis H A)).SphericalCompletion (liftSet A) {none}
        (liftSet A \ liftSet Z),
      c.IsCommuting ((K.onWindow A).adjoin (Basis H A)) ∧
      (((K.onWindow A).adjoin (Basis H A)).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet Z))
        c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl {none})
          (Finset.sdiff_subset_sdiff_right (liftSet A) (liftSet_mono (hSD.trans hDD')))) := by
  classical
  let _ : Fintype {i // K.support i ⊆ A} := Fintype.ofFinite _
  exact abstract_commuting_completion (K.onWindow A) (K.commuting_onWindow hc)
    hSD hDD' hDI hSZ hZI h₀ h₁ h₂ (fun i hn => hsep i.val hn i.property)
    (K.ltqo_onWindow (h₁.trans h₂) q₀) (K.ltqo_onWindow h₂ q₁)
    (K.ltqo_onWindow (Finset.Subset.refl A) q₂) (K.spherical_onWindow qs) ρ
    ((K.zeroEnergy_onWindow (Finset.Subset.refl A) ρ).mpr hz)

private theorem ltqo_set_congr {Ω' : Type u} [DecidableEq Ω'] {H' : Ω' → Type u}
    [∀ i, Fintype (H' i)] [∀ i, DecidableEq (H' i)] {κ : Type*} (K : LocalHamiltonian H' κ)
    {A B A' B' : Finset Ω'} (hA : A = A') (hB : B = B')
    {h : A ⊆ B} {h' : A' ⊆ B'} (hL : K.LTQO h) : K.LTQO h' := by
  subst A'; subst B'; exact hL

private theorem union_sdiff_eq {α : Type*} [DecidableEq α] {B A V : Finset α}
    (hd : Disjoint B A) (h : V ⊆ A) : B ∪ (A \ V) = (B ∪ A) \ V := by
  ext x
  have hdis := Finset.disjoint_left.mp hd
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hb | ⟨ha, hv⟩)
    · exact ⟨Or.inl hb, fun hv => hdis hb (h hv)⟩
    · exact ⟨Or.inr ha, hv⟩
  · rintro ⟨hb | ha, hv⟩
    · exact Or.inl hb
    · exact Or.inr ⟨ha, hv⟩

/-- **The finite list of LTQO conditions without a physical purifier.** On
nested original regions `S₀ ⊆ D ⊆ D'`, `S₀ ⊆ Z ⊆ I₀ ⊆ I₁ ⊆ W ⊆ A`, assume
commutation on `A`, the three LTQO tests, the spherical LTQO test, the two
consequences of the interaction range, and one zero-energy state on `A`.
Then that state has an extendible marginal on every configuration `q ⊆ Z`
weaker than `p`, where `p` has discarded side `S₀` and `D' ⊆ q.D ∪ q.E`. -/
theorem abstract_chain_extendible (K : LocalHamiltonian H ι)
    {S₀ D D' Z I₀ I₁ W A : Finset Ω} [Finite {i // K.support i ⊆ A}]
    (p q : Configuration Ω) (hS : S₀ = p.D ∪ p.E) (hs : p.Stronger q)
    (hq : q.support ⊆ Z) (hcoll : D' ⊆ q.D ∪ q.E)
    (hSD : S₀ ⊆ D) (hDD' : D ⊆ D') (hDI : D ⊆ I₀) (hSZ : S₀ ⊆ Z) (hZI : Z ⊆ I₀)
    (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W) (h₂ : W ⊆ A) (hc : K.CommutingOn A)
    (hsep : ShellSeparated K A I₀ Z)
    (hcover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ A \ p.D →
      K.support i ⊆ (A \ p.support) ∪ p.input ∨ K.support i ⊆ p.input ∪ p.C)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (Finset.sdiff_subset_sdiff_right W (hDI.trans h₀))
      (Finset.sdiff_subset_sdiff_right W hSD) Finset.sdiff_subset h₂)
    (σ : QState (Basis H A)) (hz : K.ZeroEnergy σ) :
    q.Extendible H (q.reference H (hq.trans (hZI.trans (h₀.trans (h₁.trans h₂)))) σ) := by
  classical
  let K₀ := K.onWindow A
  let _ : Fintype {i // K.support i ⊆ A} := Fintype.ofFinite _
  have hZA : Z ⊆ A := hZI.trans (h₀.trans (h₁.trans h₂))
  have hz₀ : K₀.ZeroEnergy σ := (K.zeroEnergy_onWindow (Finset.Subset.refl A) σ).mpr hz
  obtain ⟨c, hcomm, hout⟩ := abstract_commuting_completion K₀ (K.commuting_onWindow hc)
    hSD hDD' hDI hSZ hZI h₀ h₁ h₂ (fun i hn => hsep i.val hn i.property)
    (K.ltqo_onWindow (h₁.trans h₂) q₀) (K.ltqo_onWindow h₂ q₁)
    (K.ltqo_onWindow (Finset.Subset.refl A) q₂) (K.spherical_onWindow qs) σ hz₀
  have hsmall : p.D ∪ p.E ⊆ D' := hS ▸ hSD.trans hDD'
  have hqsupp : q.D ∪ q.E ⊆ q.support := by
    intro x hx
    simp only [Configuration.support, Finset.mem_union] at hx ⊢
    tauto
  have hDA : D' ⊆ A := hcoll.trans (hqsupp.trans (hq.trans hZA))
  have hd := purifier_disjoint (isLift_liftSet A)
  have hSlift : liftSet S₀ = (adjoinConfiguration p).D ∪ (adjoinConfiguration p).E := by
    rw [hS]
    exact Finset.map_union _ _
  have hout' := ltqo_set_congr
    ((K₀.adjoin (Basis H A)).addCap (liftSet A) ({none} ∪ (liftSet A \ liftSet Z))
      c.cap c.cap_projection)
    (union_sdiff_eq hd (liftSet_mono hDA))
    (show ({none} : Finset (Option Ω)) ∪ (liftSet A \ liftSet S₀) =
        ({none} ∪ liftSet A) \ ((adjoinConfiguration p).D ∪ (adjoinConfiguration p).E) by
      rw [← hSlift]
      exact union_sdiff_eq hd (liftSet_mono (hSZ.trans hZA)))
    (h' := Finset.sdiff_subset_sdiff_right ({none} ∪ liftSet A)
      (((isLift_liftSet D').subset_iff (isLift_discarded p)).mpr hsmall)) hout
  have hVp : Disjoint (A \ Z) p.support :=
    Finset.disjoint_left.mpr fun x hx hp =>
      (Finset.mem_sdiff.mp hx).2 (hq (hs.support_subset hp))
  exact abstract_ltqo_local_extendibility (K := K₀) (Aux := Basis H A) (X := A) (V := A \ Z)
    (G := W) (Z := A) (collar := D') ((isLift_liftSet A).sdiff (isLift_liftSet Z)) p q hs c hcomm
    h₂ (Finset.Subset.refl A) (hq.trans (hZI.trans (h₀.trans h₁)))
    (K.ltqo_onWindow (Finset.Subset.refl A) q₂) hsmall hcoll hout' hVp
    (fun i hn hi => hcover i.val hn hi) σ hz₀

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.abstract_nested_completion,
      ``ExtendibilityPaper.SectionTen.abstract_upgrade_completion,
      ``ExtendibilityPaper.SectionTen.abstract_large_completion,
      ``ExtendibilityPaper.SectionTen.abstract_commuting_completion,
      ``ExtendibilityPaper.SectionTen.abstract_commuting_completion_window,
      ``ExtendibilityPaper.SectionTen.abstract_chain_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
