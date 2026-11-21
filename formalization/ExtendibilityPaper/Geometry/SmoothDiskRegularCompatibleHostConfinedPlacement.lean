import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostReference
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

/-! The actual native host has closed-collar placement for confined dilation.
A base outer sphere and core are chosen before any later family radius or
amplification factor. Enlarging the outer sphere can therefore follow the
fixed-base-family construction without circular choices.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "outer" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

/-- Both inequalities concern actual full closed-Q rays, including depth Q. -/
theorem regularCompatibleHostPoint_confinedCollarPlacement {A s : ℝ}
    (hcore : L-depth+Q<A) (hgap : 2*(s*A)<L+b-Q) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (pt).ConfinedCollarPlacement (outer)ᶜ F.outerBallCenter A s := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro n t ht htQ
  constructor
  · intro hn
    have hnB := F.regularCompatibleHostBoundary_nonouter_lt i htame hΓ ha haR hL hcover hmargin hb n hn
    have hoff := CompactFamilyDilationPlacement.offset_dist_le F.outerBallCenter
      ((pt).f.boundaryMap n) (u := -t) (r := Q) (v := (pt).normal.map n)
      (by simpa only [abs_neg,abs_of_nonneg ht] using htQ)
      ((pt).normal.norm_one n).le
    rw [neg_smul,←sub_eq_add_neg] at hoff
    change dist ((pt).f.boundaryMap n) F.outerBallCenter<L-depth at hnB
    linarith
  · intro hn
    have hnouter : n∈outer := by simpa only [mem_compl_iff,not_not] using hn
    have hd := F.regularCompatibleHostOuterPhysical_dist i htame hΓ ha haR hL hcover hmargin hb
      (⟨n,hnouter⟩,⟨t,ht,htQ⟩)
    change dist ((pt).f.boundaryMap n-t • (pt).normal.map n) F.outerBallCenter=L+b-t at hd
    rw [hd]
    linarith

include ha in
omit i htame hΓ haR hL hcover hmargin hb in
/-- Geometry alone chooses the base enclosure before the uniform radius of
its later raw deformation is derived. The factor-one placement has room for
the entire original closed Q collar. -/
theorem exists_regularCompatibleHostBasePlacement :
    ∃ A : ℝ, 0<A ∧ ∃ L : ℝ, 0<L ∧ ∃ depth : ℝ,
      a/256≤depth ∧
      cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q) ∧
      thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth) ∧
      L-depth+Q<A ∧ 2*A<L-Q := by
  have hQ := regularCompatibleTameRadius_pos d ha
  obtain ⟨B,hB,hBcover⟩ := (F.isCompact_image.cthickening (r:=2*a)).isBounded.subset_ball_lt
    0 F.outerBallCenter
  let A := B+Q+1
  let L := 4*A+4*Q+a+1
  let depth := L-B
  refine ⟨A,by dsimp [A]; linarith,L,by dsimp [L,A]; linarith,depth,
    by dsimp [depth,L,A]; linarith,?_,?_,?_,?_⟩
  · exact hBcover.trans (ball_subset_ball (by dsimp [A]; linarith))
  · have hsub : thickening (2*a) F.image⊆cthickening (2*a) F.image :=
      thickening_subset_cthickening _ _
    exact hsub.trans (by simpa only [depth,sub_sub_cancel] using hBcover)
  · dsimp [depth,A]
    linarith
  · dsimp [L,A]
    linarith

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostBasePlacement] do
    unless (←getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
