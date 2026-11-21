import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorReadout
import ExtendibilityPaper.Geometry.SmoothDiskReadoutTerminalPaths

/-! The native reference annulus of the exterior readout.

A compact set `S` of positive reach whose small regularized neighbourhoods
are roundifiable has, at every readout scale `a ≤ R/4`, every tame radius
`Q ≤ a/512`, every centre `c` and every sufficiently large outer radius
`L`, a native reference on the holed ball
`closedBall c L \ {patchReadoutFunction S a < 2a/4}` whose base is the
inclusion, whose fixed collar is the outer shell of width `Q`, and which
has a round terminal path. This is the input of the fixed-boundary annulus
comparison. `exterior_annulus_readout` applies it to the eroded hole of
the standard merging configuration, where the hole
`{patchReadoutFunction S a' ≤ 2a'/4}` is the tame disk of
`exterior_hole_configuration`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

variable {d : ℕ} [NeZero d]

/-- The readout hole of a roundifiable seed is roundifiable at every
centre. -/
theorem SeedRoundifiable.roundifiable_readout {S : Set (Ambient d)} (hS : IsCompact S)
    (hne : S.Nonempty) {R a : ℝ} (hreach : HasReach S R) (seed : SeedRoundifiable S)
    (ha : 0 < a) (haR : a ≤ R/4) (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable {z | patchReadoutFunction S a ha z ≤ 2*a/4}
      {z | patchReadoutFunction S a ha z < 2*a/4} c := by
  obtain ⟨v₀,hv₀,all⟩ := seed
  have hσ : 0 < QuarterNeighborhood.radius (2*a) := QuarterNeighborhood.radius_pos (by positivity)
  have hσw : QuarterNeighborhood.radius (2*a) ≤ 2*a/4/1024 := by
    dsimp [QuarterNeighborhood.radius]
    linarith
  have hv : 0 < min (2*a/4) v₀ := lt_min (by positivity) hv₀
  have hη : 0 < min (min (2*a/4) v₀/32768) (QuarterNeighborhood.radius (2*a)/32) :=
    lt_min (by positivity) (by positivity)
  obtain ⟨c',round⟩ := all _ _ hη hv (min_le_right _ _) (min_le_left _ _)
  exact (roundifiable_of_small_seed hS hne hreach hv (min_le_left _ _) (by linarith) hη
    (min_le_left _ _) hσ hσw (min_le_right _ _) round).change_center c

/-- For every sufficiently large outer radius the holed ball around the
readout hole of `S` has a native reference at tame radius `Q` whose base
is the inclusion, whose fixed collar is the outer shell of width `Q`, and
which has a round terminal path. -/
def HasTerminalAnnulus (S : Set (Ambient d)) (hS : IsCompact S) {R : ℝ} (hreach : HasReach S R)
    (a : ℝ) (ha : 0 < a) (haR : a ≤ R/4) (Q : ℝ) (hQ : 0 < Q) (c : Ambient d) : Prop :=
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (hL : 0 < L) (hscale : 4*Q ≤ L)
      (hhole : {z | patchReadoutFunction S a ha z ≤ 2*a/4} ⊆ ball c L),
      let hg := QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)
      let reg₀ := fun z : {z : Ambient d | patchReadoutFunction S a ha z=2*a/4} =>
        QuarterNeighborhood.boundary_regular hS R hreach (by positivity : 0 < 2*a)
          (by linarith) ⟨z.val,z.property⟩
      letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
      letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
      letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
      letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
      ∃ ref : TameRelative.Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary Q
          (SmoothHoledBall.outerBoundary (patchReadoutFunction S a ha) (2*a/4) c L),
        (∀ x, ref.base.f.map x=x.val) ∧
        ref.base.f.map '' ref.collar.region={x : Ambient d | L-Q ≤ dist x c ∧ dist x c ≤ L} ∧
        Nonempty (RoundTerminalPath ref c L hQ hscale)

/-- The construction behind `SeedRoundifiable.terminal_paths`. -/
theorem SeedRoundifiable.terminal_paths_aux {S : Set (Ambient d)} (hS : IsCompact S)
    (hne : S.Nonempty) {R a Q : ℝ} (hreach : HasReach S R) (seed : SeedRoundifiable S)
    (ha : 0 < a) (haR : a ≤ R/4) (hQ : 0 < Q) (hQa : Q ≤ a/512) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (hL : 0 < L) (hscale : 4*Q ≤ L)
      (hhole : {z | patchReadoutFunction S a ha z ≤ 2*a/4} ⊆ ball c L),
      let hg := QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)
      let reg₀ := fun z : {z : Ambient d | patchReadoutFunction S a ha z=2*a/4} =>
        QuarterNeighborhood.boundary_regular hS R hreach (by positivity : 0 < 2*a)
          (by linarith) ⟨z.val,z.property⟩
      letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
      letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
      letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
      letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
      ∃ ref : TameRelative.Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary Q
          (SmoothHoledBall.outerBoundary (patchReadoutFunction S a ha) (2*a/4) c L),
        (∀ x, ref.base.f.map x=x.val) ∧
        ref.base.f.map '' ref.collar.region={x : Ambient d | L-Q ≤ dist x c ∧ dist x c ≤ L} ∧
        Nonempty (RoundTerminalPath ref c L hQ hscale) := by
  have paths : SmoothRoundIsotopy.HasPrescribedRelativePaths (patchReadoutFunction S a ha)
      (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) (2*a/4) Q c
      (fun z hz => QuarterNeighborhood.boundary_regular hS R hreach
        (by positivity : 0 < 2*a) (by linarith) ⟨z,hz⟩) := by
    apply SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer _ _ _ hQ
    · apply (patchReadout_normalTube_injOn hS hreach ha haR).mono
      rintro ⟨z,t⟩ ⟨hz,ht⟩
      exact ⟨hz,⟨(neg_le_neg hQa).trans_lt ht.1,ht.2.trans_le hQa⟩⟩
    · intro z hz v _
      have hb : Q*‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hQa (norm_nonneg _)).trans
          (patchReadout_normal_fderiv_bound hS hreach ha haR z hz)
      calc
        _ ≤ Q*(‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖*‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hQ.le
        _ = (Q*‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖)*‖v‖ := by ring
        _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = ‖v‖ := one_mul _
    · exact seed.roundifiable_readout hS hne hreach ha haR c
  obtain ⟨H,hH,hHi,hzero,hclosed,hopen,L₀,hL₀,hall⟩ := paths
  refine ⟨L₀,hL₀,fun L hLL => ?_⟩
  obtain ⟨hL,hfix,hQL,hholeL,ref,hbase,hcollar,q₁,γ,hend,hγ⟩ := hall L hLL
  refine ⟨hL,hQL.le,hholeL,?_⟩
  let hreg : ∀ z, patchReadoutFunction S a ha z=2*a/4 →
      0 < ‖fderiv ℝ (patchReadoutFunction S a ha) z‖ := fun z hz =>
    QuarterNeighborhood.boundary_regular hS R hreach (by positivity : 0 < 2*a) (by linarith) ⟨z,hz⟩
  let reg₀ := fun z : {z : Ambient d | patchReadoutFunction S a ha z=2*a/4} =>
    hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL hholeL reg₀
  let := SmoothHoledBall.boundaryChartedSpace
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL hholeL reg₀
  let := SmoothHoledBall.source_isManifold
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL hholeL reg₀
  let := SmoothHoledBall.boundary_isManifold
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL hholeL reg₀
  obtain ⟨e,he,p,hp,⟨κ⟩,-⟩ :=
    SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint H
      (patchReadoutFunction S a ha)
      (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hQ hL hQL.le
      hholeL hreg hfix hclosed ref q₁ hend γ
  exact ⟨ref,hbase,hcollar,⟨⟨e,he,p,hp,κ⟩⟩⟩

/-- **Native reference annulus with a round terminal path.** -/
theorem SeedRoundifiable.terminal_paths {S : Set (Ambient d)} (hS : IsCompact S)
    (hne : S.Nonempty) {R a Q : ℝ} (hreach : HasReach S R) (seed : SeedRoundifiable S)
    (ha : 0 < a) (haR : a ≤ R/4) (hQ : 0 < Q) (hQa : Q ≤ a/512) (c : Ambient d) :
    HasTerminalAnnulus S hS hreach a ha haR Q hQ c := by
  unfold HasTerminalAnnulus
  exact SeedRoundifiable.terminal_paths_aux hS hne hreach seed ha haR hQ hQa c

/-- **The exterior readout of the standard merging configuration.** For
`640a ≤ s` the complementary region is a tame disk inside `BCDE` that
misses `B` and contains the buffer of the middle band, and the holed ball
around it has a native reference with a round terminal path at every
centre. -/
theorem exterior_annulus_readout (F : SmoothDiskEmbedding d) (i : Fin d) {s a w₀ b Q r : ℝ}
    (P : Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀) (hw₀a : w₀ ≤ a/1024)
    (hb : 0 < b) (hbw : b ≤ w₀/8) (hQ : 0 < Q) (hQb : Q ≤ b/512) (hr : 0 ≤ r)
    (margin : 2*r+w₀ ≤ a/4) (c : Ambient d) :
    (∃ D : SmoothDiskEmbedding d,
      D.image={z | patchReadoutFunction (exteriorCore F i a a w₀) b hb z ≤ 2*b/4} ∧
      D.IsTameBoundary (2*b/4/128) ∧
      D.image ⊆ (configuration F i a).support ∧
      Disjoint D.image (configuration F i a).B ∧
      cthickening (a/2+2*r) (F.boundaryMap '' band i) ⊆ D.image ∧
      Disjoint (thickening (2*r) D.imageᶜ) (thickening (a/2) (F.boundaryMap '' band i)) ∧
      F.image \ D.image ⊆ thickening (a+w₀) (capPair F i)) ∧
    ∃ reach : HasReach (exteriorCore F i a a w₀) (w₀/2),
      HasTerminalAnnulus (exteriorCore F i a a w₀) (isCompact_exteriorCore F i a a w₀) reach b hb
        (by linarith) Q hQ c := by
  have hσ : 0 < QuarterNeighborhood.radius (2*b) := QuarterNeighborhood.radius_pos (by positivity)
  obtain ⟨reach,seed,ne,D,image,rest⟩ := exterior_hole_configuration F i P wide hw₀ hw₀a
    (w:=2*b/4) (σ:=QuarterNeighborhood.radius (2*b)) (r:=r) (by positivity) (by linarith) hσ
    (by
      dsimp [QuarterNeighborhood.radius]
      linarith) hr margin
  exact ⟨⟨D,image,rest⟩,reach,seed.terminal_paths (isCompact_exteriorCore F i a a w₀) ne reach hb
    (by linarith) hQ hQb c⟩

open TameParameterSpace WorkingCollar in
/-- **Image of the selected witness region of a holed-ball reference.**
For a reference based at the inclusion, every point of the selected
witness region of width `w` is mapped into the closed ball outside the
open hole, or within `w` of the boundary of the hole. -/
theorem holedBall_witness_image {g : Ambient d → ℝ} {wv L Q : ℝ} {c : Ambient d}
    (hg : ContDiff ℝ ∞ g) (hL : 0 < L) (hhole : {z | g z ≤ wv} ⊆ ball c L)
    (hreg : ∀ z : {z : Ambient d | g z=wv}, 0 < ‖fderiv ℝ g z.val‖) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.source_isManifold hg hL hhole hreg
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
    ∀ (ref : TameRelative.Reference (SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary Q
        (SmoothHoledBall.outerBoundary g wv c L)),
      (∀ x, ref.base.f.map x=x.val) → ∀ (a₀ w : ℝ)
        (z : Completion (SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary a₀),
        z∈selectedWitnessRegion (SmoothHoledBall.immersedRegion hg hL hhole hreg).boundary a₀
          (SmoothHoledBall.outerBoundary g wv c L) w →
        (ref.base.completedMap a₀ z∈closedBall c L ∧ wv ≤ g (ref.base.completedMap a₀ z)) ∨
          ∃ q, g q=wv ∧ dist (ref.base.completedMap a₀ z) q < w := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.source_isManifold hg hL hhole hreg
  let := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  intro ref hbase a₀ w z hz
  rcases hz with ⟨x,rfl⟩|⟨⟨n,t⟩,⟨hn,ht⟩,rfl⟩
  · left
    rw [ref.base.completedMap_original,hbase]
    have mem : x.val∈closedBall c L \ {z | g z < wv} := by
      rw [←SmoothHoledBall.sublevel_eq hL hhole]
      exact x.property
    exact ⟨mem.1,not_lt.mp mem.2⟩
  · right
    refine ⟨n.val,?_,?_⟩
    · have zero : n.val∈{z | SmoothHoledBall.definingFunction g wv c L z=0} := n.property
      rw [SmoothHoledBall.zero_level_eq hL] at zero
      exact zero.resolve_right hn
    · have far := ref.base.completedMap_outer_dist a₀ ⟨n,t⟩
      rw [hbase] at far
      change dist _ n.val=_ at far
      rw [far]
      linarith [ht]

/-- **The exterior witness region lies in the domain of the selected
sheet.** A point outside the open readout hole, or within `2r` of its
boundary, is outside the open `a/2`-neighbourhood of the middle band. -/
theorem exterior_witness_avoids_band (F : SmoothDiskEmbedding d) (i : Fin d) {s a w₀ b r : ℝ}
    (P : Physical F i s a) (wide : 640*a ≤ s) (hw₀ : 0 < w₀) (hw₀a : w₀ ≤ a/1024)
    (hb : 0 < b) (hbw : b ≤ w₀/8) (hr : 0 ≤ r) (margin : 2*r+w₀ ≤ a/4) {p : Ambient d}
    (hp : 2*b/4 ≤ patchReadoutFunction (exteriorCore F i a a w₀) b hb p ∨
      ∃ q, patchReadoutFunction (exteriorCore F i a a w₀) b hb q=2*b/4 ∧ dist p q < 2*r) :
    p∉thickening (a/2) (F.boundaryMap '' band i) := by
  have hσ : 0 < QuarterNeighborhood.radius (2*b) := QuarterNeighborhood.radius_pos (by positivity)
  have hσw : QuarterNeighborhood.radius (2*b) ≤ 2*b/4/1024 := by
    dsimp [QuarterNeighborhood.radius]
    linarith
  obtain ⟨reach,-,-,D,image,-,-,-,buffer,avoid,-⟩ := exterior_hole_configuration F i P wide hw₀
    hw₀a (w:=2*b/4) (σ:=QuarterNeighborhood.radius (2*b)) (r:=r) (by positivity) (by linarith)
    hσ hσw hr margin
  have compact := isCompact_exteriorCore F i a a w₀
  have inner := interior_smoothDistanceSublevel compact (w₀/2) reach
    (by positivity : 0 < 2*b/4) (by linarith) (QuarterNeighborhood.radius (2*b)) hσ (by linarith)
  have edge := frontier_smoothDistanceSublevel compact (w₀/2) reach
    (by positivity : 0 < 2*b/4) (by linarith) (QuarterNeighborhood.radius (2*b)) hσ (by linarith)
  rw [←image] at inner edge
  intro inBand
  rcases hp with level|⟨q,hq,near⟩
  · have open_sub : thickening (a/2) (F.boundaryMap '' band i) ⊆ interior D.image :=
      interior_maximal ((thickening_subset_cthickening _ _).trans
        ((cthickening_mono (by linarith) _).trans buffer)) isOpen_thickening
    have lt : patchReadoutFunction (exteriorCore F i a a w₀) b hb p < 2*b/4 := by
      have mem := open_sub inBand
      rw [inner] at mem
      exact mem
    linarith
  · have front : q∈frontier D.image := by
      rw [edge]
      exact hq
    rw [frontier_eq_closure_inter_closure] at front
    obtain ⟨q',hq',close⟩ := Metric.mem_closure_iff.mp front.2 (2*r-dist p q) (by linarith)
    have tri := dist_triangle p q q'
    exact disjoint_left.mp avoid (mem_thickening_iff.mpr ⟨q',hq',by linarith⟩) inBand

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.SeedRoundifiable.roundifiable_readout,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.SeedRoundifiable.terminal_paths,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exterior_annulus_readout,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.holedBall_witness_image,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exterior_witness_avoids_band] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
