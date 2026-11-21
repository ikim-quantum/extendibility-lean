import ExtendibilityPaper.SectionNine.ReversePhysicalAmplification
import ExtendibilityPaper.SectionNine.ReversePhysicalHoleFace
import ExtendibilityPaper.SectionNine.RoundShellStraighteningMaterial

/-! A retained physical annulus in an outer filling determines its missing
disk and the quantitative fixed-boundary paths after round enclosure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

/-- The original annulus supplies its own missing disk, geometric
placement, one-sided reach and shape bounds. Every smaller macroscopic
scale is available, and the round enclosure is chosen afterwards. -/
theorem exists_material_terminal_paths
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (hb : A.boundary=RoundAnnulus.boundary d) (ha : Function.Injective A.map)
    {R : ℝ} (htame : A.IsTame R) (F : SmoothDiskEmbedding d)
    (hsub : range A.map⊆F.image)
    (houter : range F.boundaryMap=range (fun n => A.map (n,1))) :
    ∃ (G : SmoothDiskEmbedding d) (g : Ambient d→ℝ) (hg : ContDiff ℝ ∞ g)
       (reg : ∀z, g z=1 → 0<‖fderiv ℝ g z‖),
      range G.boundaryMap=range (fun n => A.map (n,0)) ∧
      G.image⊆interior F.image ∧ {z | g z≤1}=G.image ∧ {z | g z<1}=interior G.image ∧
      range A.map=F.image \ interior G.image ∧
      ∀ c : Ambient d, ∀ Q (hQ : 0<Q), Q<R → FilledDiskExterior.HasTerminalPaths g hg 1 Q c hQ reg := by
  obtain ⟨G,hface,hGF,hA⟩ := RoundShellStraightening.exists_material_hole A ha F hsub houter
  obtain ⟨g,hg,hS,hO,reg⟩ := FilledDiskExterior.exists_regular_defining_function G
  have hlevel : range G.boundaryMap={z | g z=1} := by
    rw [G.boundaryMap_range_eq_frontier,G.isClosed_image.frontier_eq,←hO,←hS]
    ext z
    change (g z≤1 ∧ ¬g z<1) ↔ g z=1
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,not_lt_of_ge h.ge⟩⟩
  have himg : A.boundaryMap '' (RoundAnnulus.fixedOuter d)={z | g z=1} := by
    rw [←hlevel,hface,RoundAnnulus.fixedOuter,←range_comp]
    apply congrArg range
    funext n
    change A.map (A.boundary.inclusion (.inl n))=_
    rw [hb]
    rfl
  have hside (x : RoundAnnulus.Source d) : 1≤g (A.map x) := by
    apply le_of_not_gt
    intro hx
    have hmiss : A.map x∈range A.map := mem_range_self x
    rw [hA,←hO] at hmiss
    exact hmiss.2 hx
  obtain ⟨hin,hcurv⟩ := quantitative_hole_face A ha htame _ (RoundAnnulus.fixedOuter_clopen d).isOpen
    hg reg himg hside
  refine ⟨G,g,hg,reg,hface,hGF,hS,hO,hA,fun c Q hQ hQR => ?_⟩
  obtain ⟨L₀,hL₀,hall⟩ := exists_terminal_path_of_tame_start G c hQ hg hS reg
  obtain ⟨B,hB⟩ := G.isCompact_image.isBounded.subset_closedBall c
  let r := (Q+R)/2
  have hQr : Q<r := by dsimp [r]; linarith
  have hrR : r<R := by dsimp [r]; linarith
  refine ⟨max L₀ (max B 0+4*r),lt_of_lt_of_le hL₀ (le_max_left ..),fun L hLmin => ?_⟩
  obtain ⟨hL,hscale,hhole,hw⟩ := hall L ((le_max_left ..).trans hLmin)
  refine ⟨hL,hscale,hhole,?_⟩
  apply hw
  have hbig := (le_max_right L₀ (max B 0+4*r)).trans hLmin
  apply isTame_of_outward_hole_strip hg hL hhole _ hQ hQr (by linarith [le_max_right B 0])
  · intro z hz
    have hmem : z∈G.image := by rw [←hS]; exact hz.le
    change dist z c≤L-4*r
    exact (show dist z c≤B from hB hmem).trans (by linarith [le_max_left B 0])
  · exact hin r (hQ.trans hQr).le hrR
  · intro z hz v hv
    exact (mul_le_mul_of_nonneg_right hQR.le (norm_nonneg _)).trans (hcurv z hz v hv)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_material_terminal_paths do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
