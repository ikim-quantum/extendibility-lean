import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapMotion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapSeparation

/-!
# Constructed ambient motions with an embedded actual-host endpoint

The motions, support, opposite cap separation and embedded endpoint are all
derived from the original disk and the concrete compatible holes. No motion,
separation, annulus or retraction certificate is an input to this theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (X : Set (Ambient d))

/-- Actual supported smooth ambient motions separate the native flaps and
embed the original compact double at time one. Annulus identification is a
separate geometric statement, not an implicit consequence of this embedding. -/
theorem exists_regularCompatibleSeparatedFlapMotions
    (hX : IsCompact X) (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    ∃ p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => p z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => q z.1 z.2) ∧
      (∀ x, p 0 x=x ∧ q 0 x=x) ∧
      (∀ t x, x∉interior F.image → p t x=x ∧ q t x=x) ∧
      IsClosedEmbedding (DoubledCompactSource.descend
        (G := F.regularCompatibleSharedRegion i X a ha)
        (fun x : F.regularCompatibleLeftPiece i X a ha => p 1 x.val)
        (fun x : F.regularCompatibleRightPiece i X a ha => q 1 x.val)) := by
  obtain ⟨r,hr,Cleft,Cright,hCl,hCr,_,_,hzero,hfix,hleft,hright⟩ :=
    F.exists_regularCompatibleFlapCoordinateMotions i ha
  have hfixl : ∀ t x, x∉closedBall (0 : Ambient d) r → Cleft t x=x := by
    intro t x hx
    exact (hfix t x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).1
  have hfixr : ∀ t x, x∉closedBall (0 : Ambient d) r → Cright t x=x := by
    intro t x hx
    exact (hfix t x (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx))).2
  let p := F.interiorSupportedIsotopy hr.2 Cleft hfixl
  let q := F.interiorSupportedIsotopy hr.2 Cright hfixr
  refine ⟨p,q,F.contDiff_interiorSupportedIsotopy hr.2 Cleft hfixl hCl,
    F.contDiff_interiorSupportedIsotopy hr.2 Cright hfixr hCr,?_,?_,?_⟩
  · intro x
    exact ⟨F.interiorSupportedIsotopy_zero hr.2 Cleft hfixl (fun y => (hzero y).1) x,
      F.interiorSupportedIsotopy_zero hr.2 Cright hfixr (fun y => (hzero y).2) x⟩
  · intro t x hx
    exact ⟨F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cleft t) (hfixl t) hx,
      F.interiorSupportedMotion_fixed_outside_interior hr.2 (Cright t) (hfixr t) hx⟩
  · exact F.regularCompatibleInteriorMotions_descend_isClosedEmbedding i ha X hr.2
      (Cleft 1) (Cright 1) (hfixl 1) (hfixr 1) hleft hright hX hne

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleSeparatedFlapMotions do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Actual separated flap motions depend on forbidden axiom {ax}"
