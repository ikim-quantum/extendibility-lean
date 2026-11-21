import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleFlapBounds
import ExtendibilityPaper.Geometry.SmoothDiskInteriorSupportedMotion
import ExtendibilityPaper.Geometry.DoubledSourceSeparatedMotion

/-!
# Actual host injectivity after opposite interior coordinate motions

This bridge uses the original disk coordinates and the original labeled
host. Opposite signs of the transported filled flaps remove precisely the
duplicated interior points; exterior occurrences remain fixed and shared.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (X : Set (Ambient d))
variable {r : ℝ} (hr : r<1) (p q : Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ x, x∉closedBall (0 : Ambient d) r → p x=x)
  (hq : ∀ x, x∉closedBall (0 : Ambient d) r → q x=x)
  (hleft : ∀ x∈F.regularCompatibleLeftFlap i ha, (p x.val) i<0)
  (hright : ∀ x∈F.regularCompatibleRightFlap i ha, 0<(q x.val) i)

local notation "A" => F.regularCompatibleLeftPiece i X a ha
local notation "B" => F.regularCompatibleRightPiece i X a ha
local notation "Γ₀" => F.regularCompatibleSharedRegion i X a ha
local notation "P" => F.interiorSupportedMotion hr p hp
local notation "Q" => F.interiorSupportedMotion hr q hq

include hleft hright

/-- The actual physical images of the two moved filled flaps are disjoint. -/
theorem regularCompatibleInteriorMotions_separate :
    Disjoint ((P) '' (A∩F.image)) ((Q) '' (B∩F.image)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨u,rfl⟩ := hx.2
  obtain ⟨v,rfl⟩ := hy.2
  rw [F.interiorSupportedMotion_apply_disk hr p hp,
    F.interiorSupportedMotion_apply_disk hr q hq] at he
  have hu : p u.val∈closedBall (0 : Ambient d) 1 :=
    (interiorCoordinateMotion_closedBall_iff hr p hp u.val).mpr u.property
  have hv : q v.val∈closedBall (0 : Ambient d) 1 :=
    (interiorCoordinateMotion_closedBall_iff hr q hq v.val).mpr v.property
  have huv := F.ambientMap_injOn hv hu he
  have hlu := hleft u hx.1.2
  have hrv := hright v hy.1.2
  rw [huv] at hrv
  exact (not_lt_of_ge hlu.le) hrv

/-- Concrete separation in the original disk coordinates yields source
injectivity of the actual descended map, with no quotient of interior copies. -/
theorem regularCompatibleInteriorMotions_descend_injective
    (hX : IsClosed X) (hne : (Γ₀).Nonempty) :
    Function.Injective (DoubledCompactSource.descend (G := Γ₀)
      (fun x : A => (P) x.val) (fun x : B => (Q) x.val)) := by
  apply DoubledCompactSource.injective_descend_of_separatedMotion
    (F.isClosed_compatibleHostSharedRegion hX) hne
    (Set.disjoint_left.mpr (fun x hx hK => F.regularCompatibleSharedRegion_subset_exterior i ha hx hK))
    (fun _ hx => ⟨hx.1,fun h => hx.2 (interior_subset h)⟩)
    (P) (Q) (P).injective (Q).injective
  · intro x hx
    exact F.interiorSupportedMotion_fixed_outside_interior hr p hp
      (fun hi => hx (interior_subset hi))
  · intro x hx
    exact F.interiorSupportedMotion_fixed_outside_interior hr q hq
      (fun hi => hx (interior_subset hi))
  · exact F.regularCompatibleInteriorMotions_separate i ha X hr p q hp hq hleft hright

/-- At the endpoint, the original compact host is actually embedded. -/
theorem regularCompatibleInteriorMotions_descend_isClosedEmbedding
    (hX : IsCompact X) (hne : (Γ₀).Nonempty) :
    IsClosedEmbedding (DoubledCompactSource.descend (G := Γ₀)
      (fun x : A => (P) x.val) (fun x : B => (Q) x.val)) := by
  let := F.compactSpace_regularCompatibleHost i hX ha
  apply Continuous.isClosedEmbedding ?_
    (F.regularCompatibleInteriorMotions_descend_injective i ha X hr p q hp hq hleft hright hX.isClosed hne)
  apply DoubledCompactSource.continuous_descend (hX.diff isOpen_interior) (hX.diff isOpen_interior)
    ((P).continuous.comp continuous_subtype_val) ((Q).continuous.comp continuous_subtype_val)
  apply DoubledCompactSource.separatedMotion_compatible
    (F.isClosed_compatibleHostSharedRegion hX.isClosed) hne
    (Set.disjoint_left.mpr (fun x hx hK => F.regularCompatibleSharedRegion_subset_exterior i ha hx hK))
  · intro x hx
    exact F.interiorSupportedMotion_fixed_outside_interior hr p hp
      (fun hi => hx (interior_subset hi))
  · intro x hx
    exact F.interiorSupportedMotion_fixed_outside_interior hr q hq
      (fun hi => hx (interior_subset hi))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleInteriorMotions_separate,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleInteriorMotions_descend_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleInteriorMotions_descend_isClosedEmbedding] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
