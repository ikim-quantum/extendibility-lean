import ExtendibilityPaper.SectionNine.MergingWorkingExteriorReadoutTheorem
import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorProtection

/-! Transport of the exterior readout from the material quotient to a
target source.

Let `Θ` be a continuous map from the material quotient `Q.Bridge` to the
space of a source `t` over the physical maps, `t.map (Θ p) = Q.phys p`,
such as the embedding of `SmallRatio.exists_quotient_embedding` into the
working completion of the glued manifold. A section `fQ` of `Q.phys`
composed with `Θ` is a section of `t.map` (`compSection`), its selected
occurrences are the images under `Θ` of those of `fQ`, and over old points
off the tube they are the images of the old occurrences
(`sectionOccurrences_compSection_subset_of_old`).

`working_exterior_readout_of_quotient` is `working_exterior_readout` for
this section, with the placements stated on the images under `Θ` and the
placement of the outer shell in the protected region `C` stated pointwise
on the old occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace TameRelative MicroRecipe WorkingCollar SmoothHoledBall
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameCoreReadout
open ReversePhysical MaterialCollar
universe u v w
variable {d : ℕ} [NeZero d]

section Comp
variable {X T' : Type*} [TopologicalSpace X] [TopologicalSpace T']

/-- A section of the quotient followed by a continuous map to the target. -/
def compSection (Θ : T' → X) (hΘ : Continuous Θ) {V₀ : Set (Ambient d)} (f : C(↥V₀,T')) :
    C(↥V₀,X) := ⟨Θ ∘ f,hΘ.comp f.continuous⟩

omit [NeZero d] in
theorem sectionOccurrences_compSection (Θ : T' → X) (hΘ : Continuous Θ) {V₀ : Set (Ambient d)}
    (f : C(↥V₀,T')) (A : Set (Ambient d)) :
    sectionOccurrences (compSection Θ hΘ f) A=Θ '' (f '' (Subtype.val ⁻¹' A)) :=
  (image_image Θ f _).symm

omit [NeZero d] in
theorem range_compSection (Θ : T' → X) (hΘ : Continuous Θ) {V₀ : Set (Ambient d)}
    (f : C(↥V₀,T')) : range (compSection Θ hΘ f)=Θ '' range f :=
  range_comp Θ f

end Comp

/-- **The shell in the protected region, from the old occurrences.** If
`Θ` sends the old occurrence of every point of `A` into `C`, then the
occurrences selected by the transported section over `A` lie in `C`, for
`A` a set of old points off the tube. -/
theorem sectionOccurrences_compSection_subset_of_old {X : Type*} [TopologicalSpace X]
    {T S K Wn D₀ old : Set (Ambient d)} {r₀ : ℝ} {Q : Overlap T S K Wn D₀ r₀}
    (o : ↥old → Q.Bridge) (hright : ∀ y, Q.phys (o y)=y.val)
    (hann : ∀ y, o y∈range Q.annulusPoint) {V₀ : Set (Ambient d)} (f : C(↥V₀,Q.Bridge))
    (right : ∀ x,Q.phys (f x)=x.val) (rest : ∀ x : ↥V₀, x.val∉T → f x∈range Q.annulusPoint)
    {A : Set (Ambient d)} (hAold : A ⊆ old) (hAT : Disjoint A T) (Θ : Q.Bridge → X)
    (hΘ : Continuous Θ) {C : Set X} (hΘo : ∀ y : ↥old, y.val∈A → Θ (o y)∈C) :
    sectionOccurrences (compSection Θ hΘ f) A ⊆ C := by
  rintro _ ⟨x,hx,rfl⟩
  change Θ (f x)∈C
  rw [section_eq_oldOccurrence o hright hann f right rest x (hAold hx)
    (disjoint_left.mp hAT hx)]
  exact hΘo _ hx

/-- **The exterior readout on a target source through the material
quotient.** -/
theorem working_exterior_readout_of_quotient (F : SmoothDiskEmbedding d) (i : Fin d)
    {s a w₀ b Qr r : ℝ} (Pc : ReachIsotopy.Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀)
    (hw₀a : w₀ ≤ a/1024) (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Qr) (hQb : Qr ≤ b/512)
    (hr : 0 < r) (hrb : 2*r ≤ b/512) (hs : r ≤ (MainScales.constants d).macroscopic*Qr)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (configuration F i a).support ⊆ closedBall c L ∧
      ∃ guard : ℝ, ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) {X : Type w}
        [TopologicalSpace X] [CompactSpace X] (t : Source H X)
        {T S K Wn D₀ old : Set (Ambient d)} {r₀ : ℝ} (Q : Overlap T S K Wn D₀ r₀)
        (o : ↥old → Q.Bridge) (_ : ∀ y, Q.phys (o y)=y.val)
        (_ : ∀ y, o y∈range Q.annulusPoint) (Θ : Q.Bridge → X) (_ : Continuous Θ)
        (_ : ∀ p, t.map (Θ p)=Q.phys p) {Yh : Set (Ambient d)} (_ : closedBall c L ⊆ Yh)
        (fQ : C(↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)),Q.Bridge))
        (_ : ∀ x,Q.phys (fQ x)=x.val)
        (_ : ∀ x : ↥(Yh \ thickening (a/2) (F.boundaryMap '' band i)), x.val∉T →
          fQ x∈range Q.annulusPoint)
        (_ : outerShell c L Qr ⊆ old) (_ : Disjoint (outerShell c L Qr) T)
        {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
        (σ : H.RegionState U hU) {micro : ℝ} (_ : 0 < micro)
        (_ : micro ≤ (MainScales.constants d).microscopic*r) (_ : closedBall 0 guard ⊆ U)
        (_ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
        {D : Set (Ambient d)} (hD : Bornology.IsBounded D) (hDU : D ⊆ U)
        (_ : closedBall c L ⊆ D) {Xv Xw C : Set X} (hXY : Xv ⊆ Xw)
        (_ : Θ '' selectedOccurrences Q fQ (closedBall c L) ⊆ Xw)
        (_ : Θ '' selectedOccurrences Q fQ (closedBall c L \
          {z | patchReadoutFunction (ReadoutSeed.exteriorCore F i a a w₀) b hb z < 2*b/4}) ⊆ Xv)
        (hCX : C ⊆ Xv) (hCi : InjOn t.map C) (hCD : t.map '' C ⊆ D)
        (_ : ∀ y : ↥old, y.val∈outerShell c L Qr → Θ (o y)∈C)
        (P : Type v) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
        (_ : (QChannel.traceLeft P _).mapState ψ=(H.restriction hD hU hDU).mapState σ)
        (τ : QState (P × t.RegionBasis Xv))
        (_ : τ∈(constraints t (BallDataOn.ofFiniteState hU σ) Xw r
          (MainScales.constants_reference_le_data hr hs)).informationConvexWithAncilla P
            (t.regionSites_mono hXY))
        (_ : ((t.restriction hCX).ancilla P).mapState τ=
          ((toSource t hCi hD hCD).ancilla P).mapState ψ)
        {M : Set X} (_ : M ⊆ Θ '' range fQ)
        (_ : t.map '' M ⊆
          (closedBall c L \ (configuration F i a).support) ∪ (configuration F i a).B)
        (hMX : M ⊆ Xv) (hM : InjOn t.map M) (hMD : t.map '' M ⊆ D),
        ((t.restriction hMX).ancilla P).mapState τ=
          ((toSource t hM hD hMD).ancilla P).mapState ψ := by
  obtain ⟨L₀,hL₀,h⟩ := working_exterior_readout.{u,v,w} F i Pc wide hw₀ hw₀a hb hbw hQ hQb hr hrb
    hs margin c
  refine ⟨L₀,hL₀,fun L hL => ?_⟩
  obtain ⟨hsup,guard,hall⟩ := h L hL
  refine ⟨hsup,guard,?_⟩
  intro H X _ _ t T S K Wn D₀ old r₀ Q o hright hann Θ hΘ lifts Yh hYh fQ right rest hShellOld
    hShellT U hU σ micro hmicro hsmall hguard hσ D hD hDU hLD Xv Xw C hXY hfY hfX hCX hCi hCD hΘo
    P _ _ ψ hm τ hτ hprotect M hMf hMJ hMX hM hMD
  exact hall H t hYh (compSection Θ hΘ fQ) (fun x => (lifts _).trans (right x)) hU σ hmicro hsmall
    hguard hσ hD hDU hLD hXY (by rw [sectionOccurrences_compSection]; exact hfY)
    (by rw [sectionOccurrences_compSection]; exact hfX) hCX hCi hCD
    (sectionOccurrences_compSection_subset_of_old o hright hann fQ right rest hShellOld hShellT Θ
      hΘ hΘo) P ψ hm τ hτ hprotect (by rw [range_compSection]; exact hMf) hMJ hMX hM hMD

end ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.sectionOccurrences_compSection_subset_of_old,
      ``ExtendibilityPaper.SectionNine.StandardMerging.WorkingExterior.working_exterior_readout_of_quotient]
      do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
