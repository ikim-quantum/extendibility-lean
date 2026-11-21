import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReference
import ExtendibilityPaper.Geometry.RegularLevelNormalSides
import ExtendibilityPaper.Quantum.TameStateFamily

/-! The whole physical witness window on a round cap with a smooth cut
hole is embedded, including the two strict exterior strips. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option quotPrecheck false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar SmoothHoledBall TameParameterSpace
variable {d : ℕ} [NeZero d] {g : Ambient d→ℝ} {L Q a w : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0<L) (hole : {z | g z≤1}⊆ball c L)
  (reg : ∀z : {z : Ambient d | g z=1},0<‖fderiv ℝ g z.val‖)
  (hQ : 0<Q) (hQL : Q<L)
  (deep : {z | g z=1}⊆closedBall c (L-2*Q))
  (tube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=1} => z.val)
    (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-Q) Q))
  (shape : ∀z, g z=1 → ∀v : Ambient d,fderiv ℝ g z v=0 →
    Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖)
local notation "φ" => definingFunction g 1 c L
local notation "cap" => point hg hL hole reg hQ hQL.le deep tube shape

theorem cap_witness_embedding (hw : 0<w) (hwQ : w≤Q) (a : ℝ) :
    letI := sourceChartedSpace hg hL hole reg
    letI := boundaryChartedSpace hg hL hole reg
    let K := witnessRegion (immersedRegion hg hL hole reg).boundary a w
    InjOn ((cap).completedMap a) K ∧ (cap).completedMap a '' K ⊆ ball c (L+w) := by
  let := sourceChartedSpace hg hL hole reg
  let := boundaryChartedSpace hg hL hole reg
  let p := cap
  let b := (immersedRegion hg hL hole reg).boundary
  change InjOn (p.completedMap a) (witnessRegion b a w) ∧ p.completedMap a '' witnessRegion b a w⊆ball c (L+w)
  have orig (x : Source g 1 c L) : p.completedMap a (original b a x)=x.val := p.completedMap_original a x
  have extMap (q : Boundary g 1 c L × Icc (-a) 0) : p.completedMap a (outer b a q)=
      q.1.val-q.2.val • SmoothLevel.normal φ q.1.val := p.completedMap_outer a q
  let X := Completion b a
  have cases' (x : X) : (∃y, x=original b a y) ∨
      (∃q : Boundary g 1 c L × Icc (-a) 0,x=outer b a q ∧ q.2.val<0) := by
    by_cases ht : x.val.2=0
    · exact Or.inl ⟨x.val.1,Subtype.ext (Prod.ext rfl ht)⟩
    · obtain ⟨⟨n,hn⟩,hh⟩ := x.property.resolve_left ht
      exact Or.inr ⟨(n,⟨x.val.2,hh⟩),Subtype.ext (Prod.ext hn.symm rfl),lt_of_le_of_ne hh.2 ht⟩
  have Ktube := normalMap_injOn hg hL hole reg hQ hQL.le deep tube
  have positive (q : Boundary g 1 c L × Icc (-a) 0) (hw' : -w<q.2.val) (hneg : q.2.val<0) :
      0<φ (p.completedMap a (outer b a q)) := by
    have hval := SmoothLevel.normal_offset_gt_of_pos (contDiff_definingFunction hg 1 c L)
      (norm_fderiv_pos_zero hg hL hole reg) hQ Ktube q.1 (-q.2.val) (by linarith) (by linarith)
    rw [extMap]
    change 0<φ (q.1.val-q.2.val • SmoothLevel.normal φ q.1.val)
    simpa [sub_eq_add_neg] using hval
  constructor
  · intro x hx y hy he
    rcases cases' x with ⟨x,rfl⟩|⟨p₁,rfl,t₁⟩ <;> rcases cases' y with ⟨y,rfl⟩|⟨p₂,rfl,t₂⟩
    · rw [orig,orig] at he
      exact congrArg (original b a) (Subtype.ext he)
    · have h := positive p₂ hy t₂
      rw [←he,orig] at h
      exact (not_lt_of_ge x.property h).elim
    · have h := positive p₁ hx t₁
      rw [he,orig] at h
      exact (not_lt_of_ge y.property h).elim
    · rw [extMap,extMap] at he
      have ht₁ : -w<p₁.2.val := hx
      have ht₂ : -w<p₂.2.val := hy
      have collision := Ktube (x₁:=(p₁.1,-p₁.2.val)) (x₂:=(p₂.1,-p₂.2.val))
        ⟨trivial,by constructor <;> linarith⟩ ⟨trivial,by constructor <;> linarith⟩ (by
          change p₁.1.val+(-p₁.2.val) • SmoothLevel.normal φ p₁.1.val=p₂.1.val+(-p₂.2.val) • SmoothLevel.normal φ p₂.1.val
          simpa only [neg_smul,←sub_eq_add_neg] using he)
      have ang := congrArg Prod.fst collision
      have dist := congrArg Prod.snd collision
      exact congrArg (outer b a) (Prod.ext ang (Subtype.ext (neg_injective dist)))
  · rintro _ ⟨x,hx,rfl⟩
    rcases cases' x with ⟨y,rfl⟩|⟨q,rfl,ht⟩
    · rw [orig]
      have ym : y.val∈{z | φ z≤0} := y.property
      rw [sublevel_eq hL hole] at ym
      have hy := ym.1
      change dist y.val c<L+w
      linarith [show dist y.val c≤L from hy]
    · rw [extMap]
      have qm : q.1.val∈{z | φ z≤0} := q.1.property.le
      rw [sublevel_eq hL hole] at qm
      have hbnd := qm.1
      have hd : dist (q.1.val-q.2.val • p.normal.map q.1) q.1.val = -q.2.val := by
        rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,p.normal.norm_one,mul_one,Real.norm_eq_abs,abs_of_neg ht]
      have ht' : -w<q.2.val := hx
      have tri := dist_triangle (q.1.val-q.2.val • p.normal.map q.1) q.1.val c
      rw [hd] at tri
      change dist (q.1.val-q.2.val • p.normal.map q.1) c<L+w
      linarith [show dist q.1.val c≤L from hbnd]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.cap_witness_embedding do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
