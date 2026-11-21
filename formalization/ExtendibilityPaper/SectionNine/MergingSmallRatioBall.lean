import ExtendibilityPaper.SectionNine.MergingSmallRatioScales
import ExtendibilityPaper.SectionNine.MergingEmbeddedBallMarginal

/-! # Theorem 9.16 at a fixed small ratio: the `B`, `C` sheet in any glued source

`selected_readout` reads `B` and `C` in the topological quotient of the
bridge. The attachment of Theorem 9.15 produces its state in another model
of the same glued region, the working source of the smooth glued manifold.
`ball_sheet` is the readout for an arbitrary source `t` with visible region
`A` and witness region `B'`.

For a sphere in `Δ_m(s)` and `0 < a ≤ ratio * s` there is one tame disk
`X ⊇ B ∪ C` at radius `R`, `524288 R ≤ a`, depending only on the sphere,
such that the following holds for every source: if a set `K` on which the
source map is an embedding covers, inside the visible region, the open
`2a`-neighbourhood of the filled sphere outside the open `a/2`-neighbourhood
of the middle band, then every state of the information convex set has the
reference marginal on every part of `K` over `X.image`.

The remaining geometric input for the `B`, `C` identity in the source of the
attachment is therefore the embedded sheet `K` alone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Filter Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open ImmersedConstraints FiniteEmbeddedWitness
universe u v

/-- **The `B`, `C` sheet at small ratio, in any source.** -/
theorem ball_sheet {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) {s a : ℝ}
    (fam : Family F i s) (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d * s)
    {R r micro : ℝ} (hR : 0 < R) (hRa : 524288*R ≤ a)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) (hr : 0 < r)
    (hm : 0 < micro) (hmicro : micro ≤ (MainScales.constants d).microscopic*r)
    (hsR : r ≤ (MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (collar : thickening (2*a) F.image ⊆ U) :
    ∃ X : SmoothDiskEmbedding d, X.IsTameBoundary R ∧ (configuration F i a).B ⊆ X.image ∧
      (configuration F i a).C ⊆ X.image ∧
      thickening (2*r) X.image ⊆
        thickening (2*a) F.image \ thickening (a/2) (F.boundaryMap '' band i) ∧
      ∀ {T : Type v} [TopologicalSpace T] [CompactSpace T] (t : Source H T) {A B' K : Set T}
        (hAB : A ⊆ B') (_ : IsEmbedding (fun z : K => t.map z.val))
        (_ : thickening (2*a) F.image \ thickening (a/2) (F.boundaryMap '' band i) ⊆
          t.map '' (K ∩ A))
        (γ : t.RegionState A)
        (_ : γ∈informationConvexOn t
          (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) A B' hAB r
          (MainScales.constants_reference_le_data hr hsR))
        {J : Set T} (_ : J ⊆ K) (visible : J ⊆ A) (_ : t.map '' J ⊆ X.image),
        ∃ (inj : InjOn t.map J) (sub : t.map '' J ⊆ U),
          (t.restriction visible).mapState γ =
            (toSource t inj hU sub).mapState (σ.state (H.regionSites U hU)) := by
  obtain ⟨fitR,margin,fitY,fitU⟩ := readout_fit hr hRa
    (MainScales.constants_working_width_lt hr hsR)
  obtain ⟨X,-,tame,hB,hC,-,room,balls⟩ := ReadoutSeed.offset_readout_inputs F i
    (fam.physical dim ha small) (wide small) (h:=a) le_rfl (by linarith) (w:=a/4096)
    (by positivity) le_rfl (κ:=a/4096/1024) (by positivity) le_rfl hR fitR hr.le
    (Y:=thickening (2*a) F.image) (ρ:=2*a) Subset.rfl fitY margin
  refine ⟨X,tame,hB,hC,room,?_⟩
  intro T _ _ t A B' K hAB emb cover γ consistent J part visible inDisk
  have outer : thickening (2*r) X.image ⊆ t.map '' (K ∩ B') :=
    (room.trans cover).trans (image_mono (inter_subset_inter_right K hAB))
  have inner : X.image ⊆ t.map '' (K ∩ A) :=
    ((self_subset_thickening (by positivity) _).trans room).trans cover
  exact embedded_ball_marginal t hAB emb X tame outer inner σ hr hm hmicro hsR admit hU
    (fun x hx => (balls x hx).trans ((thickening_mono fitU _).trans collar)) γ consistent part
    visible inDisk

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.ball_sheet] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.ball_sheet
