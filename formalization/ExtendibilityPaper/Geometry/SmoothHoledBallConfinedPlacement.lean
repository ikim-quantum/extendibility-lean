import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReference
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement

/-! The canonical holed-ball point has the genuine closed-collar placement
needed for confined dilation. Inner and outer cases follow from the actual
boundary decomposition and its actual normalized-gradient normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothHoledBall
variable {d : ℕ} [NeZero d] {g : Ambient d→ℝ} {w L Q : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0<L)
  (hhole : {z | g z≤w} ⊆ ball c L)
  (hreg : ∀z : {z:Ambient d // g z=w}, 0<‖fderiv ℝ g z.val‖)
  (hQ : 0<Q) (hQL : Q≤L)
  (hdepth : {z | g z=w} ⊆ closedBall c (L-2*Q))
  (htube : InjOn (NormalTube.normalMap Subtype.val
    (fun z : {z:Ambient d // g z=w} => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-Q) Q))
  (hshape : ∀z:Ambient d, g z=w → ∀v:Ambient d,
    fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖)

/-- Strict core containment of the hole and a gap outside the entire closed
outer Q-collar imply the actual placement condition, including depth Q. -/
theorem point_confinedCollarPlacement {B A s : ℝ}
    (hsmall : {z | g z≤w} ⊆ ball c B) (hBA : B+Q<A)
    (hA : 0<A) (hs : 1≤s) (hgap : 2*(s*A)<L-Q) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (point hg hL hhole hreg hQ hQL hdepth htube hshape).ConfinedCollarPlacement
      (outerBoundary g w c L)ᶜ c A s := by
  letI := sourceChartedSpace hg hL hhole hreg
  letI := boundaryChartedSpace hg hL hhole hreg
  let p := point hg hL hhole hreg hQ hQL hdepth htube hshape
  have hQL' : Q<L := by nlinarith [mul_pos (zero_lt_one.trans_le hs) hA]
  intro n t ht htQ
  constructor
  · intro hn
    have hn0 : n.val∈{z | definingFunction g w c L z=0} := n.property
    rw [zero_level_eq hL] at hn0
    have hnlevel : g n.val=w := hn0.resolve_right hn
    have hnB : dist n.val c<B := hsmall hnlevel.le
    have hoff := CompactFamilyDilationPlacement.offset_dist_le c n.val
      (u := -t) (r := Q) (v := p.normal.map n)
      (by simpa only [abs_neg,abs_of_nonneg ht] using htQ)
      (p.normal.norm_one n).le
    change dist (n.val-t • p.normal.map n) c<A
    rw [neg_smul,←sub_eq_add_neg] at hoff
    linarith
  · intro hn
    have hnouter : n∈outerBoundary g w c L := by simpa using hn
    have hd := outerPhysical_dist hg hL hhole hreg hQ hQL' hdepth htube hshape
      (⟨n,hnouter⟩,⟨t,ht,htQ⟩)
    change dist (p.f.boundaryMap n-t • p.normal.map n) c=L-t at hd
    change 2*(s*A)<dist (p.f.boundaryMap n-t • p.normal.map n) c
    rw [hd]
    linarith

include hg hL hhole in
omit [NeZero d] in
/-- The selected moving components are literally the complement of the
original outer sphere, and form a clopen boundary subset. -/
theorem isClopen_movingBoundary : IsClopen ((outerBoundary g w c L)ᶜ) :=
  (isClopen_outerBoundary hg hL hhole).compl

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothHoledBall.point_confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isClopen_movingBoundary] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
