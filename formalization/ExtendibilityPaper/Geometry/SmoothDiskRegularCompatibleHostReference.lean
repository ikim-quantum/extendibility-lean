import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterComponent
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTameness
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-! The actual compatible host has a relative reference retaining the entire
closed outer collar at its proved tame radius. -/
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
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "K" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a
local notation "σ" => F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb

include ha hcover hmargin hb in
theorem regularCompatibleTameRadius_lt_outerRadius : Q<L+b := by
  have hh := F.patchReadout_depth_lt_radius ha hcover
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

theorem regularCompatibleHostOuterPhysical_eq (z : K × Icc (0:ℝ) Q) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ClosedFixedNormalCollar.physical pt K z=
      F.outerBallCenter+(L+b-z.2.val) • ((L+b)⁻¹ • (P z.1.val.val-F.outerBallCenter)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  change P z.1.val.val-z.2.val •
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb z.1.val=_
  rw [F.regularCompatibleHostOuterComponent_normal i htame hΓ ha haR hL hcover hmargin hb z.1.val z.1.property]
  have hT : L+b≠0 := ne_of_gt (by linarith : 0<L+b)
  simp only [smul_smul,sub_mul,mul_inv_cancel₀ hT,sub_smul,one_smul]
  abel

theorem regularCompatibleHostOuterPhysical_dist (z : K × Icc (0:ℝ) Q) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    dist (ClosedFixedNormalCollar.physical pt K z) F.outerBallCenter=L+b-z.2.val := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  rw [F.regularCompatibleHostOuterPhysical_eq i htame hΓ ha haR hL hcover hmargin hb]
  have hT : 0<L+b := by linarith
  have hQ := F.regularCompatibleTameRadius_lt_outerRadius ha hcover hmargin hb
  have hn : ‖P z.1.val.val-F.outerBallCenter‖=L+b := z.1.property
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith [z.2.property.2]),
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le),hn,inv_mul_cancel₀ hT.ne',mul_one]

theorem regularCompatibleHostOuterPhysical_injective :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    Function.Injective (ClosedFixedNormalCollar.physical pt K) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro z y he
  have ht : z.2=y.2 := by
    apply Subtype.ext
    have hd := congrArg (fun x => dist x F.outerBallCenter) he
    rw [F.regularCompatibleHostOuterPhysical_dist i htame hΓ ha haR hL hcover hmargin hb,
      F.regularCompatibleHostOuterPhysical_dist i htame hΓ ha haR hL hcover hmargin hb] at hd
    linarith
  apply Prod.ext ?_ ht
  apply Subtype.ext
  apply F.regularCompatibleHostOuterComponent_physical_injOn i htame hΓ ha haR hL hcover hmargin hb z.1.property y.1.property
  rw [F.regularCompatibleHostOuterPhysical_eq i htame hΓ ha haR hL hcover hmargin hb,
    F.regularCompatibleHostOuterPhysical_eq i htame hΓ ha haR hL hcover hmargin hb,←ht] at he
  have hh := add_left_cancel he
  have hQ := F.regularCompatibleTameRadius_lt_outerRadius ha hcover hmargin hb
  have hpos : 0<(L+b-z.2.val)*(L+b)⁻¹ := mul_pos (by linarith [z.2.property.2]) (inv_pos.mpr (by linarith))
  simp only [smul_smul] at hh
  exact sub_left_injective (smul_right_injective (M:=Ambient d) hpos.ne' hh)

theorem regularCompatibleHostOuterPhysical_range :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    range (ClosedFixedNormalCollar.physical pt K)=
      {x:Ambient d | L+b-Q≤dist x F.outerBallCenter ∧ dist x F.outerBallCenter≤L+b} := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rw [mem_ofPred_eq,F.regularCompatibleHostOuterPhysical_dist i htame hΓ ha haR hL hcover hmargin hb]
    exact ⟨by linarith [z.2.property.2],by linarith [z.2.property.1]⟩
  · intro hx
    have hQ := F.regularCompatibleTameRadius_lt_outerRadius ha hcover hmargin hb
    have hd : 0<dist x F.outerBallCenter := by linarith [hx.1]
    have hT : 0<L+b := by linarith
    let y : sphere F.outerBallCenter (L+b) :=
      ⟨F.outerBallCenter+(L+b) • (dist x F.outerBallCenter)⁻¹ • (x-F.outerBallCenter),by
        rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hT.le,
          norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←dist_eq_norm,
          inv_mul_cancel₀ hd.ne',mul_one]⟩
    let n : K := ⟨σ y,y.property⟩
    let t : Icc (0:ℝ) Q := ⟨L+b-dist x F.outerBallCenter,by constructor <;> linarith [hx.1,hx.2]⟩
    refine ⟨(n,t),?_⟩
    rw [F.regularCompatibleHostOuterPhysical_eq i htame hΓ ha haR hL hcover hmargin hb]
    change F.outerBallCenter+(L+b-(L+b-dist x F.outerBallCenter)) •
      ((L+b)⁻¹ • (F.outerBallCenter+(L+b) • (dist x F.outerBallCenter)⁻¹ •
        (x-F.outerBallCenter)-F.outerBallCenter))=x
    simp only [sub_sub_cancel,add_sub_cancel_left,smul_smul]
    rw [inv_mul_cancel_left₀ hT.ne',mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]

def regularCompatibleHostReference :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    TameRelative.Reference (pt).f.boundary Q K := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.compactSpace_regularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
  let hK := F.isClopen_regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  exact {
    base := pt
    fixed_clopen := hK
    collar := (pt).closedFixedNormalCollar K
    physical_isEmbedding := ((ClosedFixedNormalCollar.continuous_physical pt K).isClosedEmbedding
      (F.regularCompatibleHostOuterPhysical_injective i htame hΓ ha haR hL hcover hmargin hb)).isEmbedding }

theorem regularCompatibleHostReference_region_image :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    P '' (F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb).collar.region=
      {x:Ambient d | L+b-Q≤dist x F.outerBallCenter ∧ dist x F.outerBallCenter≤L+b} := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let ref := F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb
  change P '' range ref.collar.map=_
  rw [←range_comp']
  have he : (fun x => P (ref.collar.map x))=ClosedFixedNormalCollar.physical pt K := funext ref.collar.normal_formula
  rw [he]
  exact F.regularCompatibleHostOuterPhysical_range i htame hΓ ha haR hL hcover hmargin hb

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleTameRadius_lt_outerRadius,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPhysical_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPhysical_dist,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPhysical_injective,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPhysical_range,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostReference,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostReference_region_image] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
