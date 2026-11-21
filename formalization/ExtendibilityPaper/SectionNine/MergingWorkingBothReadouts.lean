import ExtendibilityPaper.SectionNine.MergingWorkingBallReadout
import ExtendibilityPaper.SectionNine.MergingWorkingExteriorReadoutTheorem

/-! Both uniqueness comparisons on the same section in the working
source. The annulus uses the old visible marginal with its purifier and
the ball uses its trace. The auxiliary finite test window for annulus
uniqueness is chosen after the radius of the host has been fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open Set Metric Topology Function _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
open MaterialCollar WorkingExterior
universe u v w

/-- A physical section identifies its range, with its subspace topology,
with the physical domain of the section. -/
theorem section_range_physical {E X : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
    [TopologicalSpace X] [CompactSpace X] (t : Source H X) {U : Set E}
    (f : C(↥U,X)) (right : ∀ x,t.map (f x)=x.val) :
    t.map '' range f = U ∧ IsEmbedding (fun x : range f => t.map x.val) := by
  have eq : t.map ∘ f = Subtype.val := funext right
  have hf := IsEmbedding.of_comp f.continuous t.continuous_map (eq ▸ IsEmbedding.subtypeVal)
  let e := hf.toHomeomorph
  have onRange : (fun z : range f => t.map z.val) = Subtype.val ∘ e.symm := by
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    change t.map (f x) = (e.symm (e x)).val
    rw [right,e.symm_apply_apply]
  refine ⟨?_,onRange ▸ IsEmbedding.subtypeVal.comp e.symm.isEmbedding⟩
  rw [←range_comp,eq,Subtype.range_coe]

/-- The host radius can be chosen before the gluing placement or state.
On its retained section the BC readout agrees with the global state.
On B with the entire host exterior it agrees with the purified host state
as soon as the old visible marginal does so on a set containing the outer
shell. Both comparisons hold for the very same glued state. -/
theorem both_marginals_on_working_section {d : ℕ} [NeZero d]
    (F : SmoothDiskEmbedding d) (i : Fin d) {s a r R' micro : ℝ} (fam : Family F i s)
    (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d*s) (hr : 0 < r) (hR' : 0 < R')
    (fit : 16384000*R' ≤ a) (scale : r ≤ (MainScales.constants d).macroscopic*R')
    (hm : 0 < micro) (hμ : micro ≤ (MainScales.constants d).microscopic*r) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L →
      let Y := closedBall c L
      let q := configuration F i a
      q.support ⊆ Y ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis)
        (_ : MicroExtendible H σ micro r) {X : Type w} [TopologicalSpace X] [CompactSpace X]
        (t : Source H X) (f : C(↥(Y \ thickening (a/2) (F.boundaryMap '' band i)),X))
        (_ : ∀ x,t.map (f x)=x.val) {V W C : Set X} (hVW : V ⊆ W) (visible : range f ⊆ V)
        (hCV : C ⊆ V) (hCi : InjOn t.map C) (hCY : t.map '' C ⊆ Y)
        (_ : sectionOccurrences f (outerShell c L R') ⊆ C)
        {R : ℝ} (hR : r ≤ R) (Z : Type v) [Fintype Z] [DecidableEq Z]
        (ψ : QState (Z × H.RegionBasis Y isBounded_closedBall))
        (_ : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y isBounded_closedBall))
        (τ : QState (Z × t.RegionBasis V))
        (_ : τ ∈ (constraints t (BallDataOn.ofGlobalState (U:=univ) σ) W r hR).informationConvexWithAncilla Z
          (t.regionSites_mono hVW)),
        let Bpart := range f ∩ t.map ⁻¹' (q.B ∪ q.C)
        (∃ (inj : InjOn t.map Bpart) (sub : t.map '' Bpart ⊆ Y),
          (t.restriction (inter_subset_left.trans visible : Bpart ⊆ V)).mapState
            ((QChannel.traceLeft Z _).mapState τ) =
            (toSource t inj isBounded_closedBall sub).mapState (σ.state (H.regionSites Y isBounded_closedBall))) ∧
        (((t.restriction hCV).ancilla Z).mapState τ =
          ((toSource t hCi isBounded_closedBall hCY).ancilla Z).mapState ψ →
          ∀ {J : Set X}, J ⊆ range f → t.map '' J ⊆ (Y \ q.support) ∪ q.B →
            ∀ (jV : J ⊆ V) (inj : InjOn t.map J) (sub : t.map '' J ⊆ Y),
              ((t.restriction jV).ancilla Z).mapState τ =
                ((toSource t inj isBounded_closedBall sub).ancilla Z).mapState ψ) := by
  have reserve := MainScales.constants_annulus_scale hr scale
  obtain ⟨L₁,pos,large⟩ := working_exterior_readout F i (fam.physical dim ha small) (wide small)
    (w₀:=a/1024) (by positivity) le_rfl (b:=a/8192) (by positivity) (by linarith)
    hR' (by linarith) hr (by linarith) scale (by linarith) c
  obtain ⟨L₂,room⟩ := (F.isCompact_image.isBounded.thickening (δ:=2*a)).subset_closedBall c
  refine ⟨max L₁ L₂,lt_max_of_lt_left pos,?_⟩
  intro L hL Y q
  obtain ⟨inside,guard,compare⟩ := large L ((le_max_left _ _).trans hL)
  refine ⟨inside,?_⟩
  intro H σ ext X _ _ t f right V W C hVW visible hCV hCi hCY shell R hR Z _ _ ψ marginal τ member Bpart
  obtain ⟨rangeEq,embed⟩ := section_range_physical t f right
  have hrR' := MainScales.constants_reference_le_data hr scale
  have roomY : thickening (2*a) F.image ⊆ Y :=
    room.trans (closedBall_subset_closedBall ((le_max_right _ _).trans hL))
  refine ⟨working_ball_marginal F i fam dim ha small hR hR' (by linarith) H σ hr hm hμ scale ext
    isBounded_closedBall roomY t hVW visible embed rangeEq Z τ member,?_⟩
  intro protect J part whereJ jV inj sub
  let U := closedBall (0 : Ambient d) guard ∪ Y
  have hU : Bornology.IsBounded U := isBounded_closedBall.union isBounded_closedBall
  have hYU : Y ⊆ U := subset_union_right
  have vis (B : Set (Ambient d)) : sectionOccurrences f B ⊆ V := (image_subset_range _ _).trans visible
  apply compare H t (Yh:=Y) Subset.rfl f right hU (σ.state (H.regionSites U hU)) hm hμ
    subset_union_left (ext.finiteSource hU) isBounded_closedBall hYU Subset.rfl hVW
    ((vis _).trans hVW) (vis _) hCV hCi hCY shell Z ψ
    (marginal.trans (GeometricCollar.window_marginal σ hU isBounded_closedBall hYU).symm) τ
    (admissible_on_window t σ hU hR hrR' hVW Z τ member) protect part whereJ jV inj sub

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.both_marginals_on_working_section
