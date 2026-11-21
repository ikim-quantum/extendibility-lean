import ExtendibilityPaper.SectionNine.ReversePhysicalOccupiedCut
import ExtendibilityPaper.SectionNine.ReversePhysicalHoleFace

/-! The level normal of the cut disk equals the material outward normal.
Its entire signed tube comes from the original inner collar on both sides
of the shifted cut. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry ImmersedRegion WorkingCollar

private theorem scalar_normal_neg {d : ℕ} (g : Ambient d→ℝ) :
    SmoothLevel.normal (-g)= -SmoothLevel.normal g := by
  funext x
  simp [SmoothLevel.normal,SmoothLevel.scalarGradient,fderiv_neg]

variable {d : ℕ} [NeZero d]
private abbrev Ann0 (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
variable (B ret : Ann0 d) {ν : B.UnitNormal} {μ : ret.UnitNormal}
  {R W δ : ℝ} (u : B.InnerNormalCollar ν R) (v : ret.InnerNormalCollar μ W) (hW : 0<W)
  (hc : ret.CurvatureBound μ W) (bi : Injective B.map) (ri : Injective ret.map)
  (marks : ∀n : RoundBall.Boundary d, ret.boundaryMap (.inr n)=B.boundaryMap (.inr n)-δ • ν.map (.inr n))
  (normals : ∀n : RoundBall.Boundary d, μ.map (.inr n)=ν.map (.inr n))
  {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) (reg : ∀z,g z=1 → 0<‖fderiv ℝ g z‖)
  (face : range (fun n : RoundBall.Boundary d => ret.boundaryMap (.inr n))={z | g z=1})
  (side : ∀x,g (ret.map x)≤1)

include u v hW hc bi ri marks normals hg reg face side in
/-- An actual enclosing level function inherits the original normal labels,
an explicit two-sided tube, and the tangent curvature estimate. -/
theorem shifted_level_geometry :
    (∀n : RoundBall.Boundary d, SmoothLevel.normal g (ret.boundaryMap (.inr n))=ν.map (.inr n)) ∧
    (∀ Q : ℝ, Q≤δ → δ+Q≤R → InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=1} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-Q) Q)) ∧
    ∀ z : Ambient d, g z=1 → ∀ h : Ambient d, fderiv ℝ g z h=0 →
      W*‖fderiv ℝ (SmoothLevel.normal g) z h‖≤‖h‖ := by
  let Z := range (Sum.inr : RoundBall.Boundary d → RoundAnnulus.Boundary d)
  have level : ret.boundaryMap '' Z={z | (-g) z= -1} := by
    rw [show ret.boundaryMap '' Z=range (fun n : RoundBall.Boundary d => ret.boundaryMap (.inr n)) by
      rw [←range_comp]; rfl,face]
    ext z
    change g z=1 ↔ -g z= -1
    exact neg_inj.symm
  have reg' (z : Ambient d) (hz : (-g) z= -1) : 0<‖fderiv ℝ (-g) z‖ := by
    rw [fderiv_neg,norm_neg]
    exact reg _ (neg_injective hz)
  have sides (x : RoundAnnulus.Source d) : -1≤(-g) (ret.map x) := neg_le_neg (side x)
  have smoothNeg : ContDiff ℝ ∞ (-g) := hg.neg
  have nr := hole_face_normal ret hW v Z isOpen_range_inr smoothNeg reg' level sides
  have nrm (n : RoundBall.Boundary d) : SmoothLevel.normal g (ret.boundaryMap (.inr n))=ν.map (.inr n) := by
    have he := nr (.inr n) (mem_range_self n)
    rw [scalar_normal_neg,normals] at he
    exact neg_injective he
  refine ⟨nrm,?_,?_⟩
  · intro Q hQ hQR
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ eq
    obtain ⟨n,hn⟩ := (show x.val∈range (fun n : RoundBall.Boundary d => ret.boundaryMap (.inr n)) by rw [face]; exact x.property)
    obtain ⟨m,hm⟩ := (show y.val∈range (fun n : RoundBall.Boundary d => ret.boundaryMap (.inr n)) by rw [face]; exact y.property)
    have ray (z : RoundBall.Boundary d) (l : ℝ) (hl : l∈Ioo (-Q) Q) :
        (Sum.inr z,inwardHalf (δ-l))∈u.chart.source ∧
        B.map (u.chart (.inr z,inwardHalf (δ-l)))=ret.boundaryMap (.inr z)+l • SmoothLevel.normal g (ret.boundaryMap (.inr z)) := by
      have h₀ : 0≤δ-l := by linarith [hl.2]
      have hsrc : (Sum.inr z,inwardHalf (δ-l))∈u.chart.source := by
        rw [u.source_eq]
        change max 0 (δ-l)<R
        rw [max_eq_right h₀]
        linarith [hl.1]
      refine ⟨hsrc,?_⟩
      rw [u.normal_formula _ hsrc,nrm,marks]
      change B.boundaryMap (.inr z)-max 0 (δ-l) • ν.map (.inr z)=_
      rw [max_eq_right h₀,sub_smul]
      abel
    have hne := ray n t ht
    have hme := ray m s hs
    change x.val+t • SmoothLevel.normal g x.val=y.val+s • SmoothLevel.normal g y.val at eq
    rw [←hn,←hm] at eq
    have pq := u.chart.injOn hne.1 hme.1 (bi (hne.2.trans (eq.trans hme.2.symm)))
    obtain rfl : n=m := Sum.inr_injective (congrArg Prod.fst pq)
    have tsm := congrArg ImmersedRegion.collarParameter pq
    change max 0 (δ-t)=max 0 (δ-s) at tsm
    rw [max_eq_right (by linarith [ht.2]),max_eq_right (by linarith [hs.2])] at tsm
    exact Prod.ext (Subtype.ext (hn.symm.trans hm)) (by linarith)
  · intro z hz h hv
    have shape := (quantitative_hole_face ret ri ⟨hW,μ,hc,⟨v⟩⟩ Z isOpen_range_inr smoothNeg reg' level sides).2
      z (congrArg Neg.neg hz) h (by rw [fderiv_neg]; simp [hv])
    rw [scalar_normal_neg,fderiv_neg] at shape
    simpa using shape

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.shifted_level_geometry do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
