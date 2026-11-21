import ExtendibilityPaper.SectionNine.BridgeCapFaceLevelRepair
import ExtendibilityPaper.SectionNine.BridgeCapInteriorPlacement

/-! Put a collared handle on a cap using boundary data on its actual
closed face. Its continuation past the side wall need not follow the sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- Match the whole material side of a rim even when an extension outside
the cylinder has a different contact profile. Only the zero section inside
the closed face is required to land on the cap sphere. -/
theorem place_closed_face_at_port (c : OpenPartialHomeomorph P V)
    (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:E) 1, ‖c (0,x)‖=1)
    (orientation : ∀ x∈closedBall (0:E) 1,
      0<fderiv ℝ (fun p => 1-‖c p‖^2) (0,x) (1,0))
    {K : Set V} (compactK : IsCompact K) (inside : K⊆ball 0 1) (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (W : Set P), IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
      W⊆c.source ∧ (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2≤1 ↔ z∈closedBall 0 1) ∧
      A '' K ⊆ distalCapPatch s ∧
      (∀ p∈W, p.2∈closedBall (0:E) 1 → A (c p)=physicalHandle (s*(1+p.1),p.2)) ∧
      ∃ b : OpenPartialHomeomorph P V, W⊆b.source ∧ ContDiffOn ℝ ∞ b b.source ∧
        ContDiffOn ℝ ∞ b.symm b.target ∧ (∀ p∈W, A (b p)=physicalHandle (s*(1+p.1),p.2)) ∧
        ∀ p∈W, p.2∈closedBall (0:E) 1 → b p=c p := by
  let D (p : P) := 1-‖c p‖^2
  have sd : ContDiffOn ℝ ∞ D c.source := contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn sc)
  obtain ⟨R,U,ou,faceU,into,fixed,side⟩ := repair_face_level c.open_source cover sd
    (fun x hx => by simp [D,face x hx]) orientation
  let j := R.toHomeomorph.toOpenPartialHomeomorph.trans c
  let a := j.restr U
  have src : a.source=j.source∩U := j.restr_source' _ ou
  have ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source := fun _ hp => src ▸ ⟨⟨trivial,into (faceU hp)⟩,faceU hp⟩
  have sa : ContDiffOn ℝ ∞ a a.source := sc.comp R.contDiff.contDiffOn (fun _ hp => (src ▸ hp).1.2)
  have sia : ContDiffOn ℝ ∞ a.symm a.target := R.symm.contDiff.contDiffOn.comp
    (sic.mono (fun y hy => by
      have hit := a.map_target hy
      have e : a (a.symm y)∈c.target := c.map_source ((src ▸ hit).1.2)
      rwa [a.right_inv hy] at e)) (mapsTo_univ _ _)
  have selectSide (p : P) (hp : p∈a.source) : ‖a p‖<1 ↔ 0<p.1 := by
    have pos := (side p ((src ▸ hp).2)).2
    change (0<1-‖a p‖^2) ↔ 0<p.1 at pos
    have sq := sq_lt_sq₀ (norm_nonneg (a p)) (zero_le_one : (0:ℝ)≤1)
    simp only [one_pow] at sq
    exact sq.symm.trans (by rwa [sub_pos] at pos)
  obtain ⟨A,W,ow,cov,sub,caps,place,away⟩ := place_collar_with_interior_hole a ca sa sia selectSide s hs compactK inside
  refine ⟨A,W∩c.source,ow.inter c.open_source,subset_inter cov cover,inter_subset_right,caps,away,?_,
    a,inter_subset_left.trans sub,sa,sia,fun p hp => place p hp.1,?_⟩
  · intro p hp hx
    have eq := place p hp.1
    change A (c (R p))=_ at eq
    rwa [show R p=p from fixed p.1 p.2 hx] at eq
  · intro p _ hx
    exact congrArg c (fixed p.1 p.2 hx)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
