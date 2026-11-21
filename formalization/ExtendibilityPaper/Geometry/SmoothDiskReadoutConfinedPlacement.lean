import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceScale
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

/-!
# Actual closed-collar placement of both readouts

The inner boundary is the literal half-scale smoothed patch level and lies
inside the closed `2a` neighborhood of the original disk. Its unit normal
therefore puts every closed-Q inward ray in the chosen core ball. The
original outer reference collar is exactly the full closed spherical shell,
so every outer ray stays beyond the confined-dilation transition region.
No placement or normal certificate is an input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

section Patch
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S⊆F.image) {R a L depth Q : ℝ}
  (hreach : HasReach S R) (ha : 0<a) (haR : a≤R/4)
  (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hQ : 0<Q) (hQa : Q≤a/512)

local notation "ref" => F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL
  hdepth hcover hmargin hQ hQa

/-- A physical core bound and outer gap prove the required placement of
the actual readout Point, including the full closed endpoint at depth Q. -/
theorem patchReadoutReferenceAtScale_confinedCollarPlacement {A s : ℝ}
    (hcore : cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap : 2*(s*A)<L-Q) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (ref).base.ConfinedCollarPlacement (F.patchReadoutFixed S a ha L)ᶜ
      F.outerBallCenter A s := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let p := (ref).base
  intro n t ht htQ
  constructor
  · intro hn
    have hn0 : n.val∈{z | SmoothHoledBall.definingFunction
        (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L z=0} := n.property
    rw [SmoothHoledBall.zero_level_eq hL] at hn0
    have hnlevel : patchReadoutFunction S a ha n.val=2*a/4 := hn0.resolve_right hn
    have hnclose : n.val∈cthickening (2*a) F.image := by
      have htrap := (QuarterNeighborhood.region_trapping hS hne (2*a) (by positivity)).2
        hnlevel.le
      exact cthickening_subset_of_subset (2*a) hSI
        (cthickening_mono (by linarith : 2*a/4+2*a/4096≤2*a) S htrap)
    have hnB : dist n.val F.outerBallCenter<A-Q := hcore hnclose
    have hoff := CompactFamilyDilationPlacement.offset_dist_le F.outerBallCenter n.val
      (u := -t) (r := Q) (v := p.normal.map n)
      (by simpa only [abs_neg,abs_of_nonneg ht] using htQ)
      (p.normal.norm_one n).le
    rw [neg_smul,←sub_eq_add_neg] at hoff
    change dist (n.val-t • p.normal.map n) F.outerBallCenter<A
    linarith
  · intro hn
    have hnouter : n∈F.patchReadoutFixed S a ha L := by
      simpa only [mem_compl_iff,not_not] using hn
    let z : F.patchReadoutFixed S a ha L × Icc (0:ℝ) Q :=
      (⟨n,hnouter⟩,⟨t,ht,htQ⟩)
    have hmem : ((ref).collar.map z).val ∈
        (fun x : F.PatchReadoutSource S a ha L => x.val) '' (ref).collar.region :=
      ⟨_,⟨z,rfl⟩,rfl⟩
    rw [F.patchReadoutReferenceAtScale_region_image hS hne hSI hreach ha haR hL
      hdepth hcover hmargin hQ hQa] at hmem
    have he : ((ref).collar.map z).val=p.f.boundaryMap n-t • p.normal.map n :=
      (ref).collar.normal_formula z
    change 2*(s*A)<dist (p.f.boundaryMap n-t • p.normal.map n) F.outerBallCenter
    rw [←he]
    exact hgap.trans_le hmem.1

end Patch

section ActualReadouts
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

local notation "Q" => regularCompatibleTameRadius d a

/-- The upper readout uses exactly the host's original common tame scale. -/
theorem smoothedUpperReadoutReferenceCommonScale_confinedCollarPlacement {A s : ℝ}
    (hcore : cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap : 2*(s*A)<L-Q) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.ConfinedCollarPlacement
      (F.smoothedUpperReadoutFixed i ha)ᶜ F.outerBallCenter A s := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_confinedCollarPlacement
    (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) (F.upperPatch_subset_image i)
    (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)
    hcore hgap

/-- The lower readout has the same closed-Q core and outer placement. -/
theorem smoothedLowerReadoutReferenceCommonScale_confinedCollarPlacement {A s : ℝ}
    (hcore : cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q))
    (hgap : 2*(s*A)<L-Q) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.ConfinedCollarPlacement
      (F.smoothedLowerReadoutFixed i ha)ᶜ F.outerBallCenter A s := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_confinedCollarPlacement
    (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) (F.lowerPatch_subset_image i)
    (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)
    hcore hgap

end ActualReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_confinedCollarPlacement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
