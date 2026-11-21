import ExtendibilityPaper.Geometry.WorkingCollarNearbyHeight
import Mathlib.Topology.Maps.Proper.Basic

/-! Inverses inside the range of the same actual nearby lift. These maps
choose preimages, but injectivity makes their values unique; continuity and
all physical equations are derived, not additional inverse-lift assumptions. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

/-- The unique inverse on a covered target source. -/
def inverseOnCovered {A X Y : Type*} (E : X → Y) (i : A → Y)
    (hcover : range i ⊆ range E) (z : A) : X :=
  Classical.choose (hcover ⟨z,rfl⟩)

theorem inverseOnCovered_right {A X Y : Type*} (E : X → Y) (i : A → Y)
    (hcover : range i ⊆ range E) (z : A) :
    E (inverseOnCovered E i hcover z) = i z := Classical.choose_spec (hcover ⟨z,rfl⟩)

theorem inverseOnCovered_unique {A X Y : Type*} (E : X → Y) (i : A → Y)
    (hcover : range i ⊆ range E) (hE : Function.Injective E)
    (z : A) (x : X) (hx : E x = i z) : inverseOnCovered E i hcover z = x :=
  hE ((inverseOnCovered_right E i hcover z).trans hx.symm)

theorem continuous_inverseOnCovered {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → Y) (i : A → Y) (hcover : range i ⊆ range E)
    (hE : IsEmbedding E) (hi : Continuous i) :
    Continuous (inverseOnCovered E i hcover) := by
  apply hE.continuous_iff.mpr
  simpa only [Function.comp_def,inverseOnCovered_right] using hi

/-- A jointly continuous family of embeddings from a compact source embeds
its total space, even when the parameter space is not compact. -/
theorem isClosedEmbedding_total_of_compact
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (E : P → X → Y)
    (hE : Continuous (fun qx : P × X => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) :
    IsClosedEmbedding (fun qx : P × X => (qx.1,E qx.1 qx.2)) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_fst.prodMk hE)
  · rintro ⟨q,x⟩ ⟨p,y⟩ h
    have hp : q = p := congrArg Prod.fst h
    subst p
    exact Prod.ext rfl (hinj q (congrArg Prod.snd h))
  · intro C hC
    let T : Set ((P × Y) × X) := {z | (z.1.1,z.2) ∈ C ∧ E z.1.1 z.2 = z.1.2}
    have hT : IsClosed T :=
      (hC.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
        (isClosed_eq (hE.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
          (continuous_snd.comp continuous_fst))
    have heq : (fun qx : P × X => (qx.1,E qx.1 qx.2)) '' C = Prod.fst '' T := by
      ext z
      constructor
      · rintro ⟨⟨q,x⟩,hx,rfl⟩
        exact ⟨((q,E q x),x),⟨hx,rfl⟩,rfl⟩
      · rintro ⟨⟨⟨q,y⟩,x⟩,⟨hx,hxy⟩,rfl⟩
        exact ⟨(q,x),hx,Prod.ext rfl hxy⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace T hT

/-- Compactness gives joint continuity of the inverse family of these same
embeddings; no independently chosen reverse lift occurs. -/
theorem continuous_inverseOnCovered_joint
    {P A X Y : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (E : P → X → Y) (i : A → Y)
    (hcover : ∀ q, range i ⊆ range (E q))
    (hE : Continuous (fun qx : P × X => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) (hi : Continuous i) :
    Continuous (fun qz : P × A => inverseOnCovered (E qz.1) i (hcover qz.1) qz.2) := by
  have htotal := isClosedEmbedding_total_of_compact E hE hinj
  have hpair : Continuous (fun qz : P × A =>
      (qz.1,inverseOnCovered (E qz.1) i (hcover qz.1) qz.2)) := by
    apply htotal.isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def,inverseOnCovered_right] using
      (continuous_fst.prodMk (hi.comp continuous_snd) : Continuous (fun qz : P × A => (qz.1,i qz.2)))
  exact continuous_snd.comp hpair

namespace WorkingCollar
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {a c e : ℝ}

abbrev inverseLift (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) :=
  inverseOnCovered E (inclusion hea) hcover

theorem inverseLift_right (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) (z : Completion b e) :
    E (inverseLift E hea hcover z) = inclusion hea z := inverseOnCovered_right _ _ _ z

theorem continuous_inverseLift (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) (hE : IsEmbedding E) :
    Continuous (inverseLift E hea hcover) :=
  continuous_inverseOnCovered E _ hcover hE (continuous_inclusion hea)

theorem isClosedEmbedding_inverseLift [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
    (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) (hE : IsEmbedding E) :
    IsClosedEmbedding (inverseLift E hea hcover) := by
  apply (continuous_inverseLift E hea hcover hE).isClosedEmbedding
  intro z w h
  apply inclusion_injective hea
  exact (inverseLift_right E hea hcover z).symm.trans
    ((congrArg E h).trans (inverseLift_right E hea hcover w))

theorem inverseLift_height_close (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) {ε : ℝ}
    (hheight : ∀ x, |(E x).val.2-x.val.2| < ε) (z : Completion b e) :
    |(inverseLift E hea hcover z).val.2-z.val.2| < ε := by
  have h := hheight (inverseLift E hea hcover z)
  rw [inverseLift_right E hea hcover z] at h
  simpa only [inclusion_val,abs_sub_comm] using h

theorem inverseLift_image_witness (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) {ε : ℝ}
    (hheight : ∀ x, |(E x).val.2-x.val.2| < ε) (w : ℝ) :
    inverseLift E hea hcover '' witnessRegion b e w ⊆ witnessRegion b c (w+ε) :=
  image_witnessRegion_subset_of_height_close _ (inverseLift_height_close E hea hcover hheight) w

theorem inverseLift_image_visible (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E) {ε : ℝ}
    (hheight : ∀ x, |(E x).val.2-x.val.2| < ε) :
    inverseLift E hea hcover '' visibleRegion b e ⊆ witnessRegion b c ε :=
  image_visibleRegion_subset_of_height_close _ (inverseLift_height_close E hea hcover hheight)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M] {R : ℝ}
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem inverseLift_physical (p q : Point b R)
    (E : Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : range (inclusion (b := b) hea) ⊆ range E)
    (hphys : ∀ x, p.completedMap a (E x) = q.completedMap c x) (z : Completion b e) :
    q.completedMap c (inverseLift E hea hcover z) = p.completedMap e z := by
  rw [← hphys,inverseLift_right E hea hcover z,p.completedMap_inclusion]

theorem continuous_inverseLift_joint {P : Type*} [TopologicalSpace P]
    (E : P → Completion b c → Completion b a) (hea : e ≤ a)
    (hcover : ∀ q, range (inclusion (b := b) hea) ⊆ range (E q))
    (hE : Continuous (fun qx : P × Completion b c => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) :
    Continuous (fun qz : P × Completion b e => inverseLift (E qz.1) hea (hcover qz.1) qz.2) :=
  continuous_inverseOnCovered_joint E _ hcover hE hinj (continuous_inclusion hea)

end WorkingCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.continuous_inverseOnCovered_joint,
      ``ExtendibilityPaper.Geometry.WorkingCollar.isClosedEmbedding_inverseLift,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_inverseLift_joint,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inverseLift_physical,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inverseLift_height_close,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inverseLift_image_witness,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inverseLift_image_visible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
