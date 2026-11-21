import ExtendibilityPaper.SectionTen.GroundPreparationReplacementGate

/-! Gate data for the weak support form of the preparation statement.

* `Configuration.retain`: from a configuration `p`, keep an arbitrary part
  `K` of its input, recreate the rest of the input together with `C`, and
  erase `D`. It has the support of `p` and is stronger than every
  configuration that `p` is stronger than. With `K = p.input` the retained
  region is the whole lower collar `BE`.
* The support condition of Eq. `eq:supps_assumption_v2` for three regions
  given as sets, `B ⊆ B̃ ⊆ B̂`, in the form used by the growth gates.
* `LocalHamiltonian.nonzero`: the nonzero terms of a Hamiltonian. When they
  are indexed by distinct supports, as in `H = ∑_X (1 - Q_X)`, only finitely
  many lie in a finite window: they inject into its powerset. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.Configuration
variable {X : Type*}

/-- Keep `K ⊆ BE`, recreate `(BE ∪ C) ∖ K`, erase `D`. -/
def retain (p : Configuration X) (K : Set X) (hK : K ⊆ p.input) : Configuration X where
  B := K
  C := (p.input ∪ p.C) \ K
  D := p.D
  E := ∅
  disjoint_BC := disjoint_sdiff_right
  disjoint_BD := by
    refine disjoint_left.mpr fun x hx hd => ?_
    rcases hK hx with hb | he
    · exact disjoint_left.mp p.disjoint_BD hb hd
    · exact disjoint_left.mp p.disjoint_DE hd he
  disjoint_BE := disjoint_empty _
  disjoint_CD := by
    refine disjoint_left.mpr fun x hx hd => ?_
    rcases hx.1 with (hb | he) | hc
    · exact disjoint_left.mp p.disjoint_BD hb hd
    · exact disjoint_left.mp p.disjoint_DE hd he
    · exact disjoint_left.mp p.disjoint_CD hc hd
  disjoint_CE := disjoint_empty _
  disjoint_DE := disjoint_empty _

theorem retain_support (p : Configuration X) (K : Set X) (hK : K ⊆ p.input) :
    (p.retain K hK).support = p.support := by
  ext x
  simp only [support, retain, input, mem_union, mem_sdiff, mem_empty_iff_false, or_false]
  constructor
  · rintro ((hk | ⟨(hb | he) | hc, _⟩) | hd)
    · rcases hK hk with hb | he
      · exact Or.inl (Or.inl (Or.inl hb))
      · exact Or.inr he
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact Or.inr he
    · exact Or.inl (Or.inl (Or.inr hc))
    · exact Or.inl (Or.inr hd)
  · rintro (((hb | hc) | hd) | he)
    · by_cases hk : x ∈ K
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr ⟨Or.inl (Or.inl hb), hk⟩)
    · by_cases hk : x ∈ K
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr ⟨Or.inr hc, hk⟩)
    · exact Or.inr hd
    · by_cases hk : x ∈ K
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr ⟨Or.inl (Or.inr he), hk⟩)

theorem retain_stronger {p q : Configuration X} (h : p.Stronger q) (K : Set X)
    (hK : K ⊆ p.input) : (p.retain K hK).Stronger q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hk | he
    · exact h.input_subset (hK hk)
    · exact he.elim
  · intro x hx
    rcases hx with hd | he
    · exact h.discarded_subset (Or.inl hd)
    · exact he.elim
  · intro x hx
    have hc := h.interior_subset hx
    refine ⟨Or.inr hc, fun hk => ?_⟩
    rcases hK hk with hb | he
    · exact disjoint_left.mp p.disjoint_BC hb hc
    · exact disjoint_left.mp p.disjoint_CE hc he
  · rw [retain_support]
    exact h.support_subset

end ExtendibilityPaper.Geometry.MicroRecipe.Configuration

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry GeometricCircuitRecovery LocalHamiltonian
open Geometry.MicroRecipe (Configuration)

section Sites
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {V : Set E} (hV : Bornology.IsBounded V) {ι : Type*} [Fintype ι]
variable {K : LocalHamiltonian H.siteBasis ι}

theorem sites_union (U W : Set E) :
    sites (H:=H) hV (U ∪ W) = sites (H:=H) hV U ∪ sites (H:=H) hV W := by
  ext i
  simp only [GeometricCircuitRecovery.mem_sites, Finset.mem_union, mem_union]
  tauto

omit [ProperSpace E] in
theorem supportCondition_congr {B small large large' : Finset H.Site} (he : large = large')
    {hBs : B ⊆ small} {hBl : B ⊆ large} {hBl' : B ⊆ large'}
    (h : K.SupportCondition hBs hBl) : K.SupportCondition hBs hBl' := by
  subst he
  exact h

/-- The support condition for the regions `B ⊆ B̃ ⊆ B̃ ∪ B ∪ C`, given as
sets, is the condition used by the growth gate with comparison window `B̃`. -/
theorem windowSupportCondition_of_sets {p : Configuration E} {window : Set E}
    (hB : p.B ⊆ window)
    (h : K.SupportCondition (sites_mono (H:=H) hV hB)
      (sites_mono (H:=H) hV (hB.trans (subset_union_left : window ⊆ window ∪ (p.B ∪ p.C))))) :
    WindowSupportCondition hV K p window hB :=
  supportCondition_congr (by rw [sites_union, sites_union]) h

end Sites

namespace LocalHamiltonian
universe u v
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type v}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι : Type*}
variable (K : LocalHamiltonian H ι)

/-- The nonzero terms `1 - Q_i ≠ 0` of the Hamiltonian. -/
def nonzero : LocalHamiltonian H {i // K.Q i ≠ 1} where
  support i := K.support i.val
  Q i := K.Q i.val
  projection i := K.projection i.val

/-- Zero terms do not constrain a state. -/
theorem zeroEnergy_nonzero {V : Finset Ω} (ρ : QState (Basis H V)) :
    K.nonzero.ZeroEnergy ρ ↔ K.ZeroEnergy ρ := by
  constructor
  · intro hρ i hi
    by_cases hq : K.Q i = 1
    · rw [hq, one_mul]
    · exact hρ ⟨i, hq⟩ hi
  · exact fun hρ i hi => hρ i.val hi

/-- **Finitely many nonzero terms in a finite window.** If the nonzero terms
have distinct supports, those inside `A` inject into the powerset of `A`. -/
theorem finite_nonzero_window (hinj : Set.InjOn K.support {i | K.Q i ≠ 1}) (A : Finset Ω) :
    Finite {i // K.nonzero.support i ⊆ A} :=
  Finite.of_injective
    (fun i => (⟨K.support i.val.val, Finset.mem_powerset.mpr i.property⟩ : A.powerset))
    (fun x y he => by
      have hv := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext (hinj x.val.property y.val.property hv)))

end LocalHamiltonian
end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.retain_stronger,
      ``ExtendibilityPaper.SectionTen.windowSupportCondition_of_sets,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.zeroEnergy_nonzero,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.finite_nonzero_window] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
