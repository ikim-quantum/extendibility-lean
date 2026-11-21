import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame
import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReferenceExistence
import ExtendibilityPaper.Geometry.OutwardNormal

/-! A relative reference at the original physical scale uses the
one-sided tameness of the holed region and its large round outer sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative SmoothHoledBall
variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {a L Q : ℝ} {c : Ambient d}

theorem exists_reference_of_tame (hg : ContDiff ℝ ∞ g) (hL : 0<L)
    (hhole : {z | g z≤a}⊆ball c L)
    (reg : ∀z : {z : Ambient d | g z=a}, 0<‖fderiv ℝ g z.val‖) (hQL : Q<L) :
    letI := sourceChartedSpace hg hL hhole reg
    letI := boundaryChartedSpace hg hL hhole reg
    letI := source_isManifold hg hL hhole reg
    letI := boundary_isManifold hg hL hhole reg
    (immersedRegion hg hL hhole reg).IsTame Q →
    ∃ ref : Reference (immersedRegion hg hL hhole reg).boundary Q (outerBoundary g a c L),
      ∀ x, ref.base.f.map x=x.val := by
  let := sourceChartedSpace hg hL hhole reg
  let := boundaryChartedSpace hg hL hhole reg
  let := source_isManifold hg hL hhole reg
  let := boundary_isManifold hg hL hhole reg
  let : CompactSpace (Source g a c L) := isCompact_iff_compactSpace.mp (isCompact_source hg hL hhole)
  let : CompactSpace (sphere c L) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (outerBoundary g a c L) := (outerBoundaryHomeomorph (g:=g) (w:=a) hL).compactSpace
  rintro ⟨hQ,ν,hc,⟨u⟩⟩
  obtain ⟨r,hr,hbound,hdepth,htube,hcurv⟩ := exists_normal_geometry_lt hg hL hhole reg hL
  have hrL := hbound.trans_le (min_le_right _ _)
  have hshape (z : Ambient d) (hz : g z=a) (v : Ambient d) (_ : fderiv ℝ g z v=0) :
      r*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖ := by
    calc _ ≤ r*(‖fderiv ℝ (SmoothLevel.normal g) z‖*‖v‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm _) hr.le
         _ ≤ _ := by
           rw [←mul_assoc]
           exact mul_le_of_le_one_left (norm_nonneg _) (hcurv z hz)
  have hn := u.normal_eq hQ (normalCollar hg hL hhole reg hr hrL.le hdepth htube hshape) hr
  subst ν
  let p : Point (immersedRegion hg hL hhole reg).boundary Q :=
    ⟨immersedRegion hg hL hhole reg,rfl,unitNormal hg hL hhole reg,hQ,hc,⟨u⟩⟩
  let K := outerBoundary g a c L
  let f := ClosedFixedNormalCollar.physical p K
  have hval (z : K × Icc (0:ℝ) Q) :
      f z=c+(L-z.2.val) • (L⁻¹ • (z.1.val.val-c)) := by
    change z.1.val.val-z.2.val • SmoothLevel.normal (definingFunction g a c L) z.1.val.val=_
    rw [normal_outer hg hL hhole z.1.property]
    simp only [smul_smul,sub_mul,mul_inv_cancel₀ hL.ne',sub_smul,one_smul]
    abel
  have hdist (z : K × Icc (0:ℝ) Q) : dist (f z) c=L-z.2.val := by
    rw [hval,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (by linarith [z.2.property.2] : 0≤L-z.2.val),norm_sphere_normal hL ⟨z.1.val.val,z.1.property⟩,mul_one]
  have hi : Function.Injective f := by
    intro z y h
    have ht : z.2=y.2 := by
      apply Subtype.ext
      have hd := congrArg (fun x => dist x c) h
      simp only [hdist] at hd
      linarith
    apply Prod.ext ?_ ht
    apply Subtype.ext
    apply Subtype.ext
    rw [hval,hval,←ht] at h
    have hh := add_left_cancel h
    simp only [smul_smul] at hh
    have hp : 0<(L-z.2.val)*L⁻¹ := mul_pos (by linarith [z.2.property.2]) (inv_pos.mpr hL)
    exact sub_left_injective (smul_right_injective (M:=Ambient d) hp.ne' hh)
  refine ⟨⟨p,isClopen_outerBoundary hg hL hhole,p.closedFixedNormalCollar K,
    ((ClosedFixedNormalCollar.continuous_physical p K).isClosedEmbedding hi).isEmbedding⟩,fun _ => rfl⟩

/-- Placement of a given inward collar in the moving core and in the
stationary outer region follows from its physical boundary positions. -/
theorem placement_of_reference (hg : ContDiff ℝ ∞ g) (hL : 0<L)
    (hhole : {z | g z≤a}⊆ball c L)
    (reg : ∀z : {z : Ambient d | g z=a}, 0<‖fderiv ℝ g z.val‖)
    {B A s : ℝ} (hsmall : {z | g z≤a}⊆ball c B) (hBA : B+Q<A)
    (hgap : 2*(s*A)+Q<L) :
    letI := sourceChartedSpace hg hL hhole reg
    letI := boundaryChartedSpace hg hL hhole reg
    ∀ ref : Reference (immersedRegion hg hL hhole reg).boundary Q (outerBoundary g a c L),
      (∀ x, ref.base.f.map x=x.val) →
      ref.base.ConfinedCollarPlacement (outerBoundary g a c L)ᶜ c A s := by
  let := sourceChartedSpace hg hL hhole reg
  let := boundaryChartedSpace hg hL hhole reg
  intro ref hbase n t ht htQ
  have hn : ref.base.f.boundaryMap n=n.val := by
    change ref.base.f.map (ref.base.f.boundary.inclusion n)=_
    rw [ref.base.boundary_eq,hbase]
    rfl
  have hdx : dist (n.val-t • ref.base.normal.map n) n.val=t := by
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg ht,
      ref.base.normal.norm_one,mul_one]
  rw [hn]
  constructor
  · intro h
    have hz : n.val∈{z | definingFunction g a c L z=0} := n.property
    rw [zero_level_eq hL] at hz
    have hl : g n.val=a := hz.resolve_right h
    linarith [show dist n.val c<B from hsmall hl.le,
      dist_triangle (n.val-t • ref.base.normal.map n) n.val c]
  · intro h
    have he : dist n.val c=L := by
      have hn' : n∈outerBoundary g a c L := by simpa using h
      exact hn'
    linarith [dist_triangle n.val (n.val-t • ref.base.normal.map n) c,
      dist_comm n.val (n.val-t • ref.base.normal.map n)]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.exists_reference_of_tame,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.placement_of_reference] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
