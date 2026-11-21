import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorSheetTheorem
import ExtendibilityPaper.SectionNine.MergingPhysicalExteriorGluing

/-! The outer shell of the exterior readout from the marginal on the old
host.

The quotient `Q.Bridge` of an exterior gluing is the bridge of `Q₀` glued
to the old material along a seam, by a homeomorphism `e`. The old
occurrence of a point `y` of the old material is `o y`:
it lies on the annulus sheet over `y`. A section `f` of the physical map
that takes values on the annulus sheet off the tube therefore selects the
old occurrence over every old point off the tube
(`section_eq_oldOccurrence`), so the selected occurrences of an ambient
set of old points off the tube are old occurrences
(`selectedOccurrences_subset_oldOccurrences`).

Consequently a state with a spectator that has the marginal of the host
purification on the old occurrences over a set `A₁` has it on the selected
occurrences of every `A ⊆ A₁` of old points off the tube
(`protection_of_old_marginal`). The purification may live on a host `D`
larger than the region `D₁` on which the old marginal is stated
(`toSource_restriction_ancilla`, `protection_of_old_marginal_subhost`).

`exterior_readout_of_gluing` is `exterior_readout_on_sheet` with the
agreement on the outer shell replaced by the marginal on the old
occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Metric Topology

namespace ExtendibilityPaper.FiniteEmbeddedWitness
open ImmersedConstraints FiniteSystem Matrix
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {W : Set P} (hW : InjOn s.map W)
variable {U₁ U : Set E} (hU₁ : Bornology.IsBounded U₁) (hU : Bornology.IsBounded U)
  (h : U₁ ⊆ U) (hWU : s.map '' W ⊆ U₁)

/-- Occurrence coordinates of a region from a smaller host, after the
partial trace from a larger host, are its occurrence coordinates from the
larger host. -/
theorem toSource_restriction_operator (X : Operator (H.RegionBasis U hU)) :
    (toSource s hW hU₁ hWU).toLinearMap ((H.restriction hU₁ hU h).toLinearMap X)=
      (toSource s hW hU (hWU.trans h)).toLinearMap X := by
  change (fromPhysical s hW (hU₁.subset hWU)).toLinearMap
    ((H.restriction (hU₁.subset hWU) hU₁ hWU).toLinearMap ((H.restriction hU₁ hU h).toLinearMap X))=
    (fromPhysical s hW (hU.subset (hWU.trans h))).toLinearMap
      ((H.restriction (hU.subset (hWU.trans h)) hU (hWU.trans h)).toLinearMap X)
  exact congrArg _ (restriction_comp (H:=H.siteBasis) (H.regionSites_mono _ _ h)
    (H.regionSites_mono _ _ hWU) X)

/-- **Change of the purification host, with a spectator.** -/
theorem toSource_restriction_ancilla (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((toSource s hW hU₁ hWU).ancilla A).mapState (((H.restriction hU₁ hU h).ancilla A).mapState ρ)=
      ((toSource s hW hU (hWU.trans h)).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (toSource_restriction_operator s hW hU₁ hU h hWU
    (bipartiteBlock ρ.val a b)) x) y

end ExtendibilityPaper.FiniteEmbeddedWitness

namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness SectionEight
universe u v
variable {d : ℕ} [NeZero d] {T S K Wn D₀ old : Set (Ambient d)} {r₀ : ℝ}
  {Q : Overlap T S K Wn D₀ r₀} (H : AmbientSpinSystem.{0,u} (Ambient d))
  (o : ↥old → Q.Bridge)

/-- The old occurrences over an ambient set, for a map `o` sending each
old point to its occurrence in the quotient. For an exterior gluing
`o y = o y`. -/
def oldOccurrences (A : Set (Ambient d)) : Set Q.Bridge := o '' (Subtype.val ⁻¹' A)

theorem oldOccurrences_mono {A B : Set (Ambient d)} (h : A ⊆ B) :
    oldOccurrences o A ⊆ oldOccurrences o B :=
  image_mono (preimage_mono h)

theorem oldOccurrences_injOn (hright : ∀ y, Q.phys (o y)=y.val)
    (A : Set (Ambient d)) : InjOn (physicalSource Q H).map (oldOccurrences o A) := by
  rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩ eq
  change Q.phys (o x)=Q.phys (o y) at eq
  rw [hright,hright] at eq
  exact congrArg o (Subtype.ext eq)

theorem phys_oldOccurrences_subset (hright : ∀ y, Q.phys (o y)=y.val)
    (A : Set (Ambient d)) : (physicalSource Q H).map '' oldOccurrences o A ⊆ A := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change Q.phys (o x)∈A
  rw [hright]
  exact hx

/-- **The section selects the old occurrence.** Over an old point off the
tube, a section with values on the annulus sheet is the old occurrence. -/
theorem section_eq_oldOccurrence (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V : Set (Ambient d)}
    (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (rest : ∀ x : ↥V, x.val∉T → f x∈range Q.annulusPoint) (x : ↥V) (hx : x.val∈old)
    (hT : x.val∉T) : f x=o ⟨x.val,hx⟩ := by
  obtain ⟨w,hw⟩ := rest x hT
  obtain ⟨w',hw'⟩ := hann ⟨x.val,hx⟩
  have p₁ : w.val=x.val := by
    rw [←right x,←hw]
    rfl
  have p₂ : w'.val=x.val := by
    have := hright ⟨x.val,hx⟩
    rw [←hw'] at this
    exact this
  rw [←hw,←hw']
  exact congrArg Q.annulusPoint (Subtype.ext (p₁.trans p₂.symm))

/-- The selected occurrences of a set of old points off the tube are old
occurrences. -/
theorem selectedOccurrences_subset_oldOccurrences
    (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V : Set (Ambient d)}
    (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (rest : ∀ x : ↥V, x.val∉T → f x∈range Q.annulusPoint) {A : Set (Ambient d)}
    (hAold : A ⊆ old) (hAT : Disjoint A T) :
    selectedOccurrences Q f A ⊆ oldOccurrences o A := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x.val,hAold hx⟩,hx,(section_eq_oldOccurrence o hright hann f right rest x (hAold hx)
    (disjoint_left.mp hAT hx)).symm⟩

/-- Over a set in the domain of the section the two families agree. -/
theorem selectedOccurrences_eq_oldOccurrences
    (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V : Set (Ambient d)}
    (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (rest : ∀ x : ↥V, x.val∉T → f x∈range Q.annulusPoint) {A : Set (Ambient d)}
    (hAold : A ⊆ old) (hAT : Disjoint A T) (hAV : A ⊆ V) :
    selectedOccurrences Q f A=oldOccurrences o A := by
  apply Subset.antisymm
    (selectedOccurrences_subset_oldOccurrences o hright hann f right rest hAold hAT)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨⟨y.val,hAV hy⟩,hy,section_eq_oldOccurrence o hright hann f right rest ⟨y.val,hAV hy⟩
    y.property (disjoint_left.mp hAT hy)⟩

/-- **Protection from the old marginal.** A state with a spectator that
has the marginal of `ψ` on the old occurrences over `A₁` has it on the
selected occurrences of every `A ⊆ A₁` of old points off the tube. -/
theorem protection_of_old_marginal (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V : Set (Ambient d)}
    (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (rest : ∀ x : ↥V, x.val∉T → f x∈range Q.annulusPoint) {A A₁ : Set (Ambient d)}
    (hA : A ⊆ A₁) (hAold : A ⊆ old) (hAT : Disjoint A T) {D : Set (Ambient d)}
    (hD : Bornology.IsBounded D) (hA₁D : A₁ ⊆ D) {X : Set Q.Bridge}
    (hOX : oldOccurrences o A₁ ⊆ X) (P : Type v) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) (γ : QState (P × (physicalSource Q H).RegionBasis X))
    (hold : (((physicalSource Q H).restriction hOX).ancilla P).mapState γ=
      ((toSource (physicalSource Q H) (oldOccurrences_injOn H o hright A₁) hD
        ((phys_oldOccurrences_subset H o hright A₁).trans hA₁D)).ancilla P).mapState ψ) :
    ∃ hCX : selectedOccurrences Q f A ⊆ X,
      (((physicalSource Q H).restriction hCX).ancilla P).mapState γ=
        ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right A) hD
          ((phys_selectedOccurrences_subset Q H f right A).trans (hA.trans hA₁D))).ancilla
            P).mapState ψ := by
  have hCO : selectedOccurrences Q f A ⊆ oldOccurrences o A₁ :=
    (selectedOccurrences_subset_oldOccurrences o hright hann f right rest hAold hAT).trans
      (oldOccurrences_mono o hA)
  have eq := congrArg (((physicalSource Q H).restriction hCO).ancilla P).mapState hold
  rw [Source.restriction_trans_ancilla,restriction_toSource_ancilla] at eq
  exact ⟨hCO.trans hOX,eq⟩

/-- **Protection from the old marginal on a smaller host.** The old
marginal is stated against the partial trace of `ψ` to `D₁ ⊆ D`. -/
theorem protection_of_old_marginal_subhost
    (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V : Set (Ambient d)}
    (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    (rest : ∀ x : ↥V, x.val∉T → f x∈range Q.annulusPoint) {A A₁ : Set (Ambient d)}
    (hA : A ⊆ A₁) (hAold : A ⊆ old) (hAT : Disjoint A T) {D₁ D : Set (Ambient d)}
    (hD₁ : Bornology.IsBounded D₁) (hD : Bornology.IsBounded D) (hD₁D : D₁ ⊆ D)
    (hA₁D : A₁ ⊆ D₁) {X : Set Q.Bridge} (hOX : oldOccurrences o A₁ ⊆ X) (P : Type v)
    [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
    (γ : QState (P × (physicalSource Q H).RegionBasis X))
    (hold : (((physicalSource Q H).restriction hOX).ancilla P).mapState γ=
      ((toSource (physicalSource Q H) (oldOccurrences_injOn H o hright A₁) hD₁
        ((phys_oldOccurrences_subset H o hright A₁).trans hA₁D)).ancilla P).mapState
          (((H.restriction hD₁ hD hD₁D).ancilla P).mapState ψ)) :
    ∃ hCX : selectedOccurrences Q f A ⊆ X,
      (((physicalSource Q H).restriction hCX).ancilla P).mapState γ=
        ((toSource (physicalSource Q H) (selectedOccurrences_injOn Q H f right A) hD
          ((phys_selectedOccurrences_subset Q H f right A).trans
            (hA.trans (hA₁D.trans hD₁D)))).ancilla P).mapState ψ := by
  rw [toSource_restriction_ancilla] at hold
  exact protection_of_old_marginal H o hright hann f right rest hA hAold hAT hD
    (hA₁D.trans hD₁D) hOX P ψ γ hold

/-- **The old occurrence map of an exterior gluing.** The right parent of
the gluing, composed with its homeomorphism, sends each old point to an
occurrence on the annulus sheet over it, and every section with values on
the annulus sheet off the tube agrees with it over old points off the
tube. -/
theorem IsExteriorGluing.exists_oldOccurrence {seam : Set (Ambient d)}
    {Q₀ : Overlap T S K Wn D₀ r₀} {Q' : Overlap T (S ∪ old) K Wn D₀ r₀}
    (glue : IsExteriorGluing Q₀ Q' seam) :
    ∃ (l : ↥seam ↪ Q₀.Bridge) (r' : ↥seam ↪ ↥old) (e : Glued l r' ≃ₜ Q'.Bridge),
      (∀ y, Q'.phys (e (Glued.right l r' y))=y.val) ∧
      (∀ y, e (Glued.right l r' y)∈range Q'.annulusPoint) ∧
      ∀ {V : Set (Ambient d)} (f : C(↥V,Q'.Bridge)), (∀ x,Q'.phys (f x)=x.val) →
        (∀ x : ↥V, x.val∉T → f x∈range Q'.annulusPoint) → ∀ (x : ↥V) (hx : x.val∈old),
          x.val∉T → f x=e (Glued.right l r' ⟨x.val,hx⟩) := by
  obtain ⟨l,r',e,-,-,hright,-,hann⟩ := glue
  exact ⟨l,r',e,hright,hann,fun f right rest x hx hT =>
    section_eq_oldOccurrence (fun y => e (Glued.right l r' y)) hright hann f right rest x hx hT⟩

/-! ### The outer shell -/

theorem outerShell_disjoint {c : Ambient d} {L Qr : ℝ} {Bd : Set (Ambient d)}
    (h : Bd ⊆ ball c (L-Qr)) : Disjoint (outerShell c L Qr) Bd := by
  rw [disjoint_left]
  intro x hx hB
  have := mem_ball.mp (h hB)
  linarith [hx.1]

/-- The outer shell lies in the old material of a host that contains the
closed ball, when the removed disks lie inside the inner sphere of the
shell. -/
theorem outerShell_subset_old {c : Ambient d} {L Qr : ℝ} {Yh : Set (Ambient d)}
    (hYh : closedBall c L ⊆ Yh) {ι : Type*} {O : ι → Set (Ambient d)}
    (hO : ∀ j, O j ⊆ ball c (L-Qr)) : outerShell c L Qr ⊆ Yh \ ⋃ j, interior (O j) := by
  intro x hx
  refine ⟨hYh (outerShell_subset c L Qr hx),fun mem => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  exact disjoint_left.mp (outerShell_disjoint (hO j)) hx (interior_subset hj)

/-- A bounded set lies inside the inner sphere of every large shell. -/
theorem exists_subset_ball_sub {Bd : Set (Ambient d)} (hB : Bornology.IsBounded Bd)
    (c : Ambient d) (Qr : ℝ) : ∃ L₂ : ℝ, ∀ L : ℝ, L₂ ≤ L → Bd ⊆ ball c (L-Qr) := by
  obtain ⟨ρ,hρ⟩ := hB.subset_closedBall c
  refine ⟨ρ+Qr+1,fun L hL => hρ.trans (closedBall_subset_ball (by linarith))⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_restriction_ancilla,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.section_eq_oldOccurrence,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.IsExteriorGluing.exists_oldOccurrence,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.selectedOccurrences_eq_oldOccurrences,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.protection_of_old_marginal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.protection_of_old_marginal_subhost,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.outerShell_subset_old] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
