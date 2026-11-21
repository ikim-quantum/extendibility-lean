import ExtendibilityPaper.SectionNine.ReversePhysicalCapWindow

/-! The inner face of the physical cap takes the given labels of the trimmed
bridge. Its other face has the actual round parametrization and radial normal. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry SmoothHoledBall
variable {d : ℕ} [NeZero d] {g : Ambient d→ℝ} {L : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0<L) (hole : {z | g z≤1}⊆ball c L)
  (reg : ∀z : {z : Ambient d | g z=1},0<‖fderiv ℝ g z.val‖)
  (k : RoundBall.Boundary d→Ambient d) (ck : Continuous k) (ik : Injective k) (rk : range k={z | g z=1})

include hg hL hole reg ck ik rk in
theorem exists_cap_marks :
    letI := sourceChartedSpace hg hL hole reg
    letI := boundaryChartedSpace hg hL hole reg
    let f := immersedRegion hg hL hole reg
    let ν := unitNormal hg hL hole reg
    ∃ (j : RoundBall.Boundary d↪Boundary g 1 c L) (mk : RoundBall.Boundary d→Boundary g 1 c L),
      IsOpenEmbedding j ∧
      (∀z, f.boundaryMap (j z)=k z) ∧ (∀z, ν.map (j z)= -SmoothLevel.normal g (k z)) ∧
      (∀z, mk z∉range j) ∧ (∀z, f.boundaryMap (mk z)=c+L • z.val) ∧
      (∀z, ν.map (mk z)=z.val) ∧ Injective f.map ∧
      range f.map=closedBall c L \ {z | g z<1} := by
  let := sourceChartedSpace hg hL hole reg
  let := boundaryChartedSpace hg hL hole reg
  intro f ν
  have kn (n : RoundBall.Boundary d) : g (k n)=1 := by
    have h : k n∈range k := mem_range_self _
    rw [rk] at h
    exact h
  let j : RoundBall.Boundary d↪Boundary g 1 c L :=
    ⟨fun n => ⟨k n,by
      change k n∈{z | definingFunction g 1 c L z=0}
      rw [zero_level_eq hL]
      exact Or.inl (kn n)⟩,fun _ _ h => ik (congrArg Subtype.val h)⟩
  have cb : Continuous j := ck.subtype_mk _
  have jr : range j=(outerBoundary g 1 c L)ᶜ := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩ ho
      exact (ne_of_lt (show dist (k n) c<L from hole (kn n).le)) ho
    · intro hx
      have he : x.val∈{z | g z=1}∪sphere c L := by rw [←zero_level_eq hL]; exact x.property
      have hl : x.val∈range k := rk.symm ▸ he.resolve_right hx
      obtain ⟨n,hn⟩ := hl
      exact ⟨n,Subtype.ext hn⟩
  let mk := fun n : RoundBall.Boundary d => (outerBoundaryParameter (g:=g) (w:=1) (c:=c) hL n).val
  refine ⟨j,mk,⟨(cb.isClosedEmbedding j.injective).isEmbedding,jr ▸ isClosed_outerBoundary.isOpen_compl⟩,
    fun _ => rfl,fun n => normal_inner hg hL hole (kn n),?_,fun _ => rfl,?_,Subtype.val_injective,?_⟩
  · intro n
    rw [jr]
    exact fun h => h ((outerBoundaryParameter (g:=g) (w:=1) (c:=c) hL n).property)
  · intro n
    change SmoothLevel.normal (definingFunction g 1 c L) (mk n).val=n.val
    rw [normal_outer hg hL hole (outerBoundaryParameter (g:=g) (w:=1) (c:=c) hL n).property]
    change L⁻¹ • (c+L • n.val-c)=n.val
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  · change range (Subtype.val : Source g 1 c L→Ambient d)=_
    rw [Subtype.range_coe]
    exact sublevel_eq hL hole

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_cap_marks do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
