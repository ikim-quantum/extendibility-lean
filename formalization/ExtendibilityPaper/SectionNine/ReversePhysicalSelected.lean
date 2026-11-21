import ExtendibilityPaper.SectionNine.ReversePhysicalOuterStrip
import ExtendibilityPaper.SectionNine.ReversePhysicalWitness

/-! The original embedded outer collar of a readout annulus suffices to
embed the selected witness into the same closed round purification window. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry SmoothHoledBall WorkingCollar TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d] {g : Ambient d→ℝ} {a L Q w : ℝ} {c : Ambient d}

theorem selected_completion_of_missing_strip (hg : ContDiff ℝ ∞ g) (hL : 0<L)
    (hhole : {z | g z≤a}⊆ball c L) (reg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hstrip : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=a} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioc (-w) 0)) (b : ℝ) :
    let hreg := fun z : {z : Ambient d | g z=a} => reg _ z.property
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∀p : Point (immersedRegion hg hL hhole hreg).boundary Q,
    (∀x, p.f.map x=x.val) →
    let S := selectedWitnessRegion (immersedRegion hg hL hhole hreg).boundary b (outerBoundary g a c L) w
    InjOn (p.completedMap b) S ∧ p.completedMap b '' S⊆closedBall c L := by
  intro hreg
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let F := immersedRegion hg hL hhole hreg
  let K := outerBoundary g a c L
  intro p hbase
  have hlevel (n : Boundary g a c L) (hn : n∉K) : g n.val=a := by
    have he := n.property
    change n.val∈{z | definingFunction g a c L z=0} at he
    rw [zero_level_eq hL] at he
    exact he.resolve_right hn
  have hbd (n : Boundary g a c L) : p.f.boundaryMap n=n.val := by
    change p.f.map (p.f.boundary.inclusion n)=_
    rw [p.boundary_eq,hbase]
    rfl
  have hvis (x : Source g a c L) : x.val∈closedBall c L ∧ a≤g x.val := by
    have hx := x.property
    change x.val∈{z | definingFunction g a c L z≤0} at hx
    rw [sublevel_eq hL hhole] at hx
    exact ⟨hx.1,le_of_not_gt hx.2⟩
  have himg : p.f.boundaryMap '' Kᶜ={z | g z=a} := by
    ext z
    constructor
    · rintro ⟨n,hn,rfl⟩
      rw [hbd]
      exact hlevel n hn
    · intro hz
      have hzero : z∈{z | definingFunction g a c L z=0} := by rw [zero_level_eq hL]; exact Or.inl hz
      let n : Boundary g a c L := ⟨z,hzero⟩
      refine ⟨n,?_,hbd n⟩
      exact (show dist z c<L from hhole (show g z=a from hz).le).ne
  have hnrm := hole_face_normal p.f p.positive p.collar Kᶜ
    (isClosed_outerBoundary (g:=g) (w:=a) (c:=c) (L:=L)).isOpen_compl hg reg himg
    (fun x => (hbase x).symm ▸ (hvis x).2)
  let level (n : Boundary g a c L) (hn : n∉K) : {z : Ambient d | g z=a} := ⟨n.val,hlevel n hn⟩
  let tube := NormalTube.normalMap (fun z : {z : Ambient d | g z=a} => z.val)
    (fun z => SmoothLevel.normal g z.val)
  have houter (q : Boundary g a c L × Icc (-b) 0) (hq : q.1∉K) :
      p.completedMap b (outer F.boundary b q)=tube (level q.1 hq,q.2.val) := by
    have h := hnrm q.1 hq
    rw [hbd] at h
    rw [p.completedMap_outer,hbase]
    change q.1.val-q.2.val • p.normal.map q.1=q.1.val+q.2.val • SmoothLevel.normal g q.1.val
    rw [h,smul_neg,sub_eq_add_neg]
  have hcross (x : Source g a c L) (q : Boundary g a c L × Icc (-b) 0)
      (hq : q.1∉K ∧ -w<q.2.val)
      (he : p.completedMap b (original F.boundary b x)=p.completedMap b (outer F.boundary b q)) :
      original F.boundary b x=outer F.boundary b q := by
    rw [p.completedMap_original,hbase,houter q hq.1] at he
    have hzero : q.2.val=0 := by
      apply q.2.property.2.eq_of_not_lt
      intro hneg
      have hbad := missing_strip_mem_hole hg reg hstrip (level q.1 hq.1) ⟨hq.2,hneg⟩
      exact (not_lt_of_ge (hvis x).2) (he.symm ▸ hbad)
    apply (original_eq_outer_iff ..).mpr
    exact ⟨Subtype.ext (by change x.val=q.1.val; simpa [tube,level,NormalTube.normalMap,hzero] using he),hzero⟩
  constructor
  · rintro z (⟨x,rfl⟩ | ⟨p₁,hp,rfl⟩) y (⟨v,rfl⟩ | ⟨q,hq,rfl⟩) he
    · rw [p.completedMap_original,p.completedMap_original,hbase,hbase] at he
      exact congrArg (original F.boundary b) (Subtype.ext he)
    · exact hcross x q hq he
    · exact (hcross v p₁ hp he.symm).symm
    · rw [houter p₁ hp.1,houter q hq.1] at he
      have eq := hstrip (x₁:=(level p₁.1 hp.1,p₁.2.val)) (x₂:=(level q.1 hq.1,q.2.val))
        ⟨trivial,hp.2,p₁.2.property.2⟩ ⟨trivial,hq.2,q.2.property.2⟩ he
      exact congrArg (outer F.boundary b) (Prod.ext
        (Subtype.ext (congrArg (fun z : {z : Ambient d | g z=a} × ℝ => z.1.val) eq))
        (Subtype.ext (congrArg Prod.snd eq)))
  · rintro _ ⟨z,(⟨x,rfl⟩ | ⟨q,hq,rfl⟩),rfl⟩
    · rw [p.completedMap_original,hbase]
      exact (hvis x).1
    · rw [houter q hq.1]
      rcases q.2.property.2.eq_or_lt with hzero | hneg
      · simpa [tube,level,NormalTube.normalMap,hzero] using
          (ball_subset_closedBall (hhole (hlevel q.1 hq.1).le))
      · exact ball_subset_closedBall (hhole (missing_strip_mem_hole hg reg hstrip
          (level q.1 hq.1) ⟨hq.2,hneg⟩).le)
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.selected_completion_of_missing_strip do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
