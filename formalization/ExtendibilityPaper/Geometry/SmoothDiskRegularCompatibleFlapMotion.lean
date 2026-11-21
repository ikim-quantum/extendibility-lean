import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapBounds
import ExtendibilityPaper.Geometry.DiskVerticalCompression
import ExtendibilityPaper.Geometry.SmoothDiskInteriorSupportedMotion

/-!
# Actual smooth motions separating the two filled compatible flaps

Compactness of the original native caps supplies the internal support radii.
Finite small bump translations then compress the two reference caps to
opposite coordinate halfspaces. Transport through the actual disk interior
produces ambient diffeomorphism families fixing the disk boundary and its
whole exterior. The source disk and its two labels are retained explicitly.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a)

/-- The concrete coordinate motions and all their properties are constructed
from the actual filled flap sets. No separation or motion certificate is input. -/
theorem exists_regularCompatibleFlapCoordinateMotions :
    ∃ r∈Ioo (0:ℝ) 1,
    ∃ Cleft Cright : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Cleft p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Cright p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (Cleft p.1).symm p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (Cright p.1).symm p.2) ∧
      (∀ x, Cleft 0 x=x ∧ Cright 0 x=x) ∧
      (∀ u x, r≤‖x‖ → Cleft u x=x ∧ Cright u x=x) ∧
      (∀ x∈F.regularCompatibleLeftFlap i ha, Cleft 1 x.val i<0) ∧
      (∀ x∈F.regularCompatibleRightFlap i ha, 0<Cright 1 x.val i) := by
  obtain ⟨r₀,hr₀,hleft,hright⟩ := F.regularCompatibleFlaps_exists_innerRadius i ha
  let r := (r₀+1)/2
  have hr : r₀<r := by dsimp [r]; linarith [hr₀.2]
  have hr1 : r<1 := by dsimp [r]; linarith [hr₀.2]
  let e : Ambient d := EuclideanSpace.single i 1
  have he : ‖e‖=1 := by simp [e]
  have hi (x : Ambient d) : inner ℝ e x=x i := by
    simp [e,EuclideanSpace.inner_single_left]
  obtain ⟨Cleft,hCl,hCli,hCl0,hClfix,hClend⟩ :=
    DiskVerticalCompression.exists_compression e he hr₀.1 hr
  obtain ⟨Cright,hCr,hCri,hCr0,hCrfix,hCrend⟩ :=
    DiskVerticalCompression.exists_positive_compression e he hr₀.1 hr
  refine ⟨r,⟨hr₀.1.trans hr,hr1⟩,Cleft,Cright,hCl,hCr,hCli,hCri,
    fun x => ⟨hCl0 x,hCr0 x⟩,fun u x hx => ⟨hClfix u x hx,hCrfix u x hx⟩,?_,?_⟩
  · intro x hx
    rw [←hi]
    apply hClend
    intro hp
    exact (hleft x hx (by simpa only [hi] using hp)).le
  · intro x hx
    rw [←hi]
    apply hCrend
    intro hp
    exact (hright x hx (by simpa only [hi] using hp)).le

/-- Coordinate and physical families are exported together, with exact
closed-disk conjugacy and terminal separation of the actual original flaps.
The physical families fix every point outside the disk interior at all times. -/
theorem exists_regularCompatibleFlapMotions :
    ∃ r∈Ioo (0:ℝ) 1,
    ∃ Cleft Cright Aleft Aright : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Cleft p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Cright p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Aleft p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => Aright p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (Aleft p.1).symm p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×Ambient d => (Aright p.1).symm p.2) ∧
      (∀ x, Cleft 0 x=x ∧ Cright 0 x=x ∧ Aleft 0 x=x ∧ Aright 0 x=x) ∧
      (∀ u x, r≤‖x‖ → Cleft u x=x ∧ Cright u x=x) ∧
      (∀ u y, y∉interior F.image → Aleft u y=y ∧ Aright u y=y) ∧
      (∀ u (x : RoundBall.Source d),
        Aleft u (F.map x)=F.ambientMap (Cleft u x.val) ∧
        Aright u (F.map x)=F.ambientMap (Cright u x.val)) ∧
      (∀ u x, (Cleft u x∈closedBall (0 : Ambient d) 1 ↔ x∈closedBall 0 1) ∧
        (Cright u x∈closedBall (0 : Ambient d) 1 ↔ x∈closedBall 0 1)) ∧
      (∀ u y, (Aleft u y∈F.image ↔ y∈F.image) ∧ (Aright u y∈F.image ↔ y∈F.image)) ∧
      (∀ x∈F.regularCompatibleLeftFlap i ha, Cleft 1 x.val i<0) ∧
      (∀ x∈F.regularCompatibleRightFlap i ha, 0<Cright 1 x.val i) := by
  obtain ⟨r,hr,Cleft,Cright,hCl,hCr,hCli,hCri,hzero,hfix,hleft,hright⟩ :=
    F.exists_regularCompatibleFlapCoordinateMotions i ha
  have hfixl : ∀u x, x∉closedBall (0 : Ambient d) r → Cleft u x=x := by
    intro u x hx
    exact (hfix u x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).1
  have hfixr : ∀u x, x∉closedBall (0 : Ambient d) r → Cright u x=x := by
    intro u x hx
    exact (hfix u x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).2
  let Aleft := F.interiorSupportedIsotopy hr.2 Cleft hfixl
  let Aright := F.interiorSupportedIsotopy hr.2 Cright hfixr
  refine ⟨r,hr,Cleft,Cright,Aleft,Aright,hCl,hCr,
    F.contDiff_interiorSupportedIsotopy hr.2 Cleft hfixl hCl,
    F.contDiff_interiorSupportedIsotopy hr.2 Cright hfixr hCr,
    F.contDiff_interiorSupportedIsotopy_symm hr.2 Cleft hfixl hCl,
    F.contDiff_interiorSupportedIsotopy_symm hr.2 Cright hfixr hCr,
    ?_,hfix,?_,?_,?_,?_,hleft,hright⟩
  · intro x
    exact ⟨(hzero x).1,(hzero x).2,
      F.interiorSupportedIsotopy_zero hr.2 Cleft hfixl (fun y => (hzero y).1) x,
      F.interiorSupportedIsotopy_zero hr.2 Cright hfixr (fun y => (hzero y).2) x⟩
  · intro u y hy
    exact ⟨F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cleft u) (hfixl u) hy,
      F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cright u) (hfixr u) hy⟩
  · intro u x
    exact ⟨F.interiorSupportedMotion_apply_disk hr.2 (Cleft u) (hfixl u) x,
      F.interiorSupportedMotion_apply_disk hr.2 (Cright u) (hfixr u) x⟩
  · intro u x
    exact ⟨interiorCoordinateMotion_closedBall_iff hr.2 (Cleft u) (hfixl u) x,
      interiorCoordinateMotion_closedBall_iff hr.2 (Cright u) (hfixr u) x⟩
  · intro u y
    exact ⟨F.interiorSupportedMotion_preserves_image hr.2 (Cleft u) (hfixl u) y,
      F.interiorSupportedMotion_preserves_image hr.2 (Cright u) (hfixr u) y⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleFlapCoordinateMotions,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleFlapMotions] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
