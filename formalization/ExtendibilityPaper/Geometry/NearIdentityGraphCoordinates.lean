import ExtendibilityPaper.Geometry.UnitBallProjection
import ExtendibilityPaper.Geometry.SmoothNearIdentity

/-! # Global graph coordinates for the microscopic sheets

This is the radial-extension and graph-coordinate step used in manuscript
`prop:smooth-replacement` (and equations `gmp_def`, `hmp_def`, `hmp_prop`).
The input is only the half-Lipschitz deviation on the closed unit disk.
The global base homeomorphism, its inverse bound, the graph height and its
Lipschitz bound are constructed. Two sheets with matching boundary values
have the same base body and matching heights outside its open interior.

The product norm in the input is the maximum norm; an orthogonal Euclidean
coordinate map gives this bound by its two coordinate projections.
-/
noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend the deviation radially, leaving the horizontal identity exact. -/
def diskSheetExtension (f : E → E × ℝ) (x : E) : E × ℝ :=
  (x, 0) + unitDiskExtension (fun y => f y - (y, 0)) x

theorem diskSheetExtension_agrees (f : E → E × ℝ) :
    EqOn (diskSheetExtension f) f (closedBall (0 : E) 1) := by
  intro x hx
  rw [diskSheetExtension, unitDiskExtension_agrees _ hx]
  abel

theorem diskSheetExtension_lipschitz_deviation {f : E → E × ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    LipschitzWith K (fun x => diskSheetExtension f x - (x, 0)) := by
  simpa only [diskSheetExtension, add_sub_cancel_left] using unitDiskExtension_lipschitz hf

def diskSheetBase (f : E → E × ℝ) (x : E) : E := (diskSheetExtension f x).1

def diskSheetVertical (f : E → E × ℝ) (x : E) : ℝ := (diskSheetExtension f x).2

theorem diskSheetBase_lipschitz_deviation {f : E → E × ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    LipschitzWith K (fun x => diskSheetBase f x - x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (diskSheetExtension_lipschitz_deviation hf).dist_le_mul x y
  have hp := norm_fst_le ((diskSheetExtension f x - (x, 0)) -
    (diskSheetExtension f y - (y, 0)))
  calc
    _ ≤ dist (diskSheetExtension f x - (x, 0)) (diskSheetExtension f y - (y, 0)) := by
      simpa only [dist_eq_norm, Prod.fst_sub, diskSheetBase] using hp
    _ ≤ _ := h

theorem diskSheetVertical_lipschitz {f : E → E × ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    LipschitzWith K (diskSheetVertical f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (diskSheetExtension_lipschitz_deviation hf).dist_le_mul x y
  have hp := norm_snd_le ((diskSheetExtension f x - (x, 0)) -
    (diskSheetExtension f y - (y, 0)))
  calc
    _ ≤ dist (diskSheetExtension f x - (x, 0)) (diskSheetExtension f y - (y, 0)) := by
      simpa only [dist_eq_norm, Prod.snd_sub, sub_zero, diskSheetVertical] using hp
    _ ≤ _ := h

theorem diskSheetExtension_eq_outside {f g : E → E × ℝ}
    (hfg : EqOn f g (sphere (0 : E) 1)) {x : E} (hx : 1 ≤ ‖x‖) :
    diskSheetExtension f x = diskSheetExtension g x := by
  unfold diskSheetExtension
  congr 1
  apply unitDiskExtension_eq_outside _ hx
  intro y hy
  dsimp
  rw [hfg hy]

section Complete
variable [CompleteSpace E]

/-- The actual global inverse is constructed from the half-Lipschitz bound. -/
def diskSheetBaseHomeomorph (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    E ≃ₜ E :=
  perturbationHomeomorph (diskSheetBase f) (by norm_num)
    (diskSheetBase_lipschitz_deviation hf)

@[simp] theorem diskSheetBaseHomeomorph_apply (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (x : E) : diskSheetBaseHomeomorph f hf x = diskSheetBase f x := rfl

theorem diskSheetBaseHomeomorph_inverse_lipschitz (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    LipschitzWith 2 (diskSheetBaseHomeomorph f hf).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let e := diskSheetBaseHomeomorph f hf
  have h := perturbation_inverse_bound (diskSheetBase f) (by norm_num : (1 / 2 : ℝ≥0) < 1)
    (diskSheetBase_lipschitz_deviation hf) (e.symm x) (e.symm y)
  change dist (e.symm x) (e.symm y) ≤ _ * dist (e (e.symm x)) (e (e.symm y)) at h
  norm_num at h ⊢
  exact h

/-- Height as a function of the actual physical base coordinate. -/
def diskSheetGraphHeight (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (z : E) : ℝ := diskSheetVertical f ((diskSheetBaseHomeomorph f hf).symm z)

theorem diskSheetGraphHeight_lipschitz (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    LipschitzWith 1 (diskSheetGraphHeight f hf) := by
  change LipschitzWith 1 (diskSheetVertical f ∘ (diskSheetBaseHomeomorph f hf).symm)
  simpa only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    using (diskSheetVertical_lipschitz hf).comp (diskSheetBaseHomeomorph_inverse_lipschitz f hf)

theorem diskSheetExtension_eq_graph (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (x : E) :
    diskSheetExtension f x =
      (diskSheetBaseHomeomorph f hf x, diskSheetGraphHeight f hf (diskSheetBaseHomeomorph f hf x)) := by
  simp only [diskSheetGraphHeight, Homeomorph.symm_apply_apply]
  rfl

/-- The sheet over the original closed disk is exactly this graph. -/
theorem diskSheet_image_eq_graph (f : E → E × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1)) :
    f '' closedBall (0 : E) 1 =
      {p | p.1 ∈ diskSheetBaseHomeomorph f hf '' closedBall (0 : E) 1 ∧
        p.2 = diskSheetGraphHeight f hf p.1} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← diskSheetExtension_agrees f hx, diskSheetExtension_eq_graph f hf x]
    exact ⟨⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨⟨x, hx, hxp⟩, hp⟩
    refine ⟨x, hx, ?_⟩
    rw [← diskSheetExtension_agrees f hx, diskSheetExtension_eq_graph f hf x, hxp, ← hp]

/-- Two global homeomorphisms equal on the complement have identical images
of a set. This proves the common base body without a degree hypothesis. -/
theorem Homeomorph.image_eq_of_eqOn_compl {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e f : X ≃ₜ Y) (S : Set X) (h : EqOn e f Sᶜ) :
    e '' S = f '' S := by
  have hincl (e f : X ≃ₜ Y) (h : EqOn e f Sᶜ) : e '' S ⊆ f '' S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨f.symm (e x), ?_, f.apply_symm_apply _⟩
    by_contra hn
    have heq := h hn
    rw [f.apply_symm_apply] at heq
    have hid := e.injective heq
    exact hn (hid.symm ▸ hx)
  exact Subset.antisymm (hincl e f h) (hincl f e h.symm)

theorem diskSheetBaseHomeomorph_image_ball_eq {f g : E → E × ℝ}
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1)) :
    diskSheetBaseHomeomorph f hf '' ball (0 : E) 1 =
      diskSheetBaseHomeomorph g hg '' ball (0 : E) 1 := by
  apply Homeomorph.image_eq_of_eqOn_compl
  intro x hx
  exact congrArg Prod.fst (diskSheetExtension_eq_outside hfg
    (by simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx))

theorem diskSheetBaseHomeomorph_image_closedBall_eq {f g : E → E × ℝ}
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1)) :
    diskSheetBaseHomeomorph f hf '' closedBall (0 : E) 1 =
      diskSheetBaseHomeomorph g hg '' closedBall (0 : E) 1 := by
  apply Homeomorph.image_eq_of_eqOn_compl
  intro x hx
  exact congrArg Prod.fst (diskSheetExtension_eq_outside hfg
    (le_of_lt (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hx)))

/-- Matching boundary values imply that the two global graph heights agree
everywhere outside the common open base body, including its boundary. -/
theorem diskSheetGraphHeight_eq_outside {f g : E → E × ℝ}
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : E) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : E) 1))
    (hfg : EqOn f g (sphere (0 : E) 1)) {z : E}
    (hz : z ∉ diskSheetBaseHomeomorph f hf '' ball (0 : E) 1) :
    diskSheetGraphHeight f hf z = diskSheetGraphHeight g hg z := by
  let e := diskSheetBaseHomeomorph f hf
  let e' := diskSheetBaseHomeomorph g hg
  have hx : 1 ≤ ‖e.symm z‖ := by
    by_contra hn
    apply hz
    exact ⟨e.symm z, mem_ball_zero_iff.mpr (lt_of_not_ge hn), e.apply_symm_apply z⟩
  have hext := diskSheetExtension_eq_outside hfg hx
  have hbase : e' (e.symm z) = z := by
    calc
      e' (e.symm z) = e (e.symm z) := (congrArg Prod.fst hext).symm
      _ = z := e.apply_symm_apply z
  have hinv : e'.symm z = e.symm z := by
    apply e'.injective
    rw [e'.apply_symm_apply, hbase]
  change diskSheetVertical f (e.symm z) = diskSheetVertical g (e'.symm z)
  rw [hinv]
  exact congrArg Prod.snd hext

end Complete
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.diskSheetExtension_agrees,
      ``ExtendibilityPaper.Geometry.diskSheetBase_lipschitz_deviation,
      ``ExtendibilityPaper.Geometry.diskSheetVertical_lipschitz,
      ``ExtendibilityPaper.Geometry.diskSheetBaseHomeomorph,
      ``ExtendibilityPaper.Geometry.diskSheetBaseHomeomorph_inverse_lipschitz,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_lipschitz,
      ``ExtendibilityPaper.Geometry.diskSheet_image_eq_graph,
      ``ExtendibilityPaper.Geometry.diskSheetBaseHomeomorph_image_ball_eq,
      ``ExtendibilityPaper.Geometry.diskSheetBaseHomeomorph_image_closedBall_eq,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_eq_outside] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
