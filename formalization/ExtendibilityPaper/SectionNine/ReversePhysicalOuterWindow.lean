import ExtendibilityPaper.SectionNine.ReversePhysicalRetainOuter
import ExtendibilityPaper.Geometry.RoundBallTameSupport

/-! The surviving round component of the cap's actual Section 8 parent
contains each physical site of the open outer purification shell. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry TameParameterSpace WorkingCollar SectionEight SectionEight.ExtensionSide
variable {d : ℕ} [NeZero d] {M S N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  {b : SmoothBoundary d M S} {R a w : ℝ}
variable (p : Point b R) (j : N ↪ S) (mark : RoundBall.Boundary d → S)
  (c : Ambient d) (L : ℝ)

def outerWindowPoints (b : SmoothBoundary d M S) (mark : RoundBall.Boundary d→S) (a w : ℝ) :
    Set (Completion b a) :=
  {x | ∃ (n : RoundBall.Boundary d) (t : Ico (-a) 0), -w<t.val ∧
    x=outer b a (mark n,closedDepth a t)}

theorem outerWindow_kept (away : ∀n, mark n∉range j) (cut : ℝ→Prop) :
    outerWindowPoints b mark a w ⊆ truncated b (j:=j) (a:=a) w cut := by
  rintro _ ⟨n,t,ht,rfl⟩
  exact ⟨.inr (.inl (⟨mark n,away n⟩,t)),ht,rfl⟩

theorem outerWindow_image (hL : 0<L) (hw : w≤a)
    (point : ∀n, p.f.map (b.inclusion (mark n))=c+L • n.val)
    (norm : ∀n,p.normal.map (mark n)=n.val) :
    p.completedMap a '' outerWindowPoints b mark a w = ball c (L+w) \ closedBall c L := by
  ext x
  constructor
  · rintro ⟨y,⟨n,t,ht,rfl⟩,rfl⟩
    rw [p.completedMap_outer,point,norm]
    change c+L • n.val - t.val • n.val∈_
    have he : c+L • n.val - t.val • n.val=c+(L-t.val) • n.val := by rw [sub_smul]; abel
    rw [he]
    have hn : ‖n.val‖=1 := mem_sphere_zero_iff_norm.mp n.property
    have eq : dist (c+(L-t.val) • n.val) c=L-t.val := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith [t.property.2]),hn,mul_one]
    exact ⟨mem_ball.mpr (eq.trans_lt (by linarith)),fun h => by have := mem_closedBall.mp h; rw [eq] at this; linarith [t.property.2]⟩
  · rintro ⟨hin,hout⟩
    have htop := mem_ball.mp hin
    have hlow : L<dist x c := lt_of_not_ge (fun h => hout (mem_closedBall.mpr h))
    rw [dist_eq_norm] at htop hlow
    have hpos : 0<‖x-c‖ := hL.trans hlow
    let n : RoundBall.Boundary d := ⟨‖x-c‖⁻¹ • (x-c),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']⟩
    let t : Ico (-a) 0 := ⟨L-‖x-c‖,by constructor <;> linarith⟩
    refine ⟨_,⟨n,t,by dsimp [t]; linarith,rfl⟩,?_⟩
    rw [p.completedMap_outer,point,norm]
    change c+L • n.val-(L-‖x-c‖) • n.val=x
    have eq : ‖x-c‖ • n.val=x-c := by
      change ‖x-c‖ • (‖x-c‖⁻¹ • (x-c))=_
      rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    rw [sub_smul,eq]
    abel
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.outerWindow_kept,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.outerWindow_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
