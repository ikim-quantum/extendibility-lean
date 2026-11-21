import ExtendibilityPaper.Quantum.TameAnchoredChannel
import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward
import ExtendibilityPaper.Geometry.ProtectedInnerCollar
import ExtendibilityPaper.Geometry.WorkingCollarStationaryInward

/-! Exact source coordinates of the protected inner collar for the already
chosen anchored comparisons. Source injectivity, rather than physical
injectivity, identifies the two normal-ray lifts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p : Point b R} {hr : 0 < r} {hw : 8*r < R}
variable (a : Anchor p hr hw)

/-- Equality in the common source chart determines the actual transition
on an original source point. No physical injectivity is required. -/
theorem embedding_original_eq (q s : a.domain) (x y : M)
    (hxy : a.map s (original b (4*r) x) = a.map q (original b (4*r) y)) :
    (a.embedding (H := H) q s).map (original b (3*r) x) =
      original b (8*r) y := by
  have h : anchoredTransition a.map hr a.cover a.height q s (original b (3*r) x) =
      original b (4*r) y := by
    apply (a.closed_map q).injective
    rw [anchoredTransition_right a.map hr a.cover a.height]
    exact hxy
  change inclusion (by linarith : 4*r ≤ 8*r)
    (anchoredTransition a.map hr a.cover a.height q s (original b (3*r) x)) = _
  rw [h]
  rfl

/-- A common anchored normal ray is carried to that same normal ray by
the physical comparison already chosen for the unprotected state family. -/
theorem embedding_inwardStrip (q s : a.domain) (T : ℝ)
    (z : N × Icc (0:ℝ) T)
    (hq : a.map q (original b (4*r) (q.val.inwardStrip T z)) =
      original b (8*r) (p.inwardStrip T z))
    (hs : a.map s (original b (4*r) (s.val.inwardStrip T z)) =
      original b (8*r) (p.inwardStrip T z)) :
    (a.embedding (H := H) q s).map (original b (3*r) (s.val.inwardStrip T z)) =
      original b (8*r) (q.val.inwardStrip T z) :=
  a.embedding_original_eq q s _ _ (hs.trans hq.symm)

/-- Literal equality of the entire protected source collar images. Its
boundary subset may be arbitrary, and both depth endpoints are retained. -/
theorem embedding_protectedInnerCollar_image (q s : a.domain) (K : Set N) (T : ℝ)
    (hq : ∀ z : ProtectedInnerCollar.Parameter K T,
      a.map q (original b (4*r) (ProtectedInnerCollar.collarMap q.val K T z)) =
        original b (8*r) (ProtectedInnerCollar.collarMap p K T z))
    (hs : ∀ z : ProtectedInnerCollar.Parameter K T,
      a.map s (original b (4*r) (ProtectedInnerCollar.collarMap s.val K T z)) =
        original b (8*r) (ProtectedInnerCollar.collarMap p K T z)) :
    (a.embedding (H := H) q s).map ''
        (original b (3*r) '' ProtectedInnerCollar.region s.val K T) =
      original b (8*r) '' ProtectedInnerCollar.region q.val K T := by
  have he (z : ProtectedInnerCollar.Parameter K T) :
      (a.embedding (H := H) q s).map
        (original b (3*r) (ProtectedInnerCollar.collarMap s.val K T z)) =
      original b (8*r) (ProtectedInnerCollar.collarMap q.val K T z) :=
    a.embedding_inwardStrip q s T (z.1.val,z.2) (hq z) (hs z)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨z,rfl⟩,(he z).symm⟩
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,he z⟩

/-- One geometric neighborhood works for every boundary subset and every
inward depth below the given collar radius. The anchor maps are unchanged. -/
theorem exists_open_protectedInnerCollar :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ V ⊆ a.domain ∧
      ∀ (q : a.domain), q.val ∈ V →
      ∀ (K : Set N) (O : Set M), IsOpen O → b.inclusion '' K ⊆ O →
        EqOn p.f.map q.val.f.map O →
      ∀ T : ℝ, 0 ≤ T → T < R → ∀ z : ProtectedInnerCollar.Parameter K T,
        a.map q (original b (4*r) (ProtectedInnerCollar.collarMap q.val K T z)) =
          original b (8*r) (ProtectedInnerCollar.collarMap p K T z) := by
  obtain ⟨V,hV,hp,hVa,hfixed⟩ := p.exists_open_stationary_inward
    (8*r) (4*r) (by linarith) (by linarith) hw
    a.domain a.isOpen_domain a.mem_domain (fun qx => a.map qx.1 qx.2)
    a.continuous_map a.physical a.base
  refine ⟨V,hV,hp,hVa,?_⟩
  intro q hq K O hO hKO heq T hT hTR z
  exact hfixed ⟨q.val,hq⟩ z.1.val
    (heq (hKO ⟨z.1.val,z.1.property,rfl⟩)).symm
    (ProtectedInnerCollar.normal_eqOn_of_eqOn_open p q.val K hO hKO heq z.1.property).symm
    T hT hTR z.2

/-- The same previously chosen pairwise source embeddings preserve the
complete protected collar for all nearby stationary source geometries. -/
theorem exists_open_protected_embedding :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ V ⊆ a.domain ∧
      ∀ (q s : a.domain), q.val ∈ V → s.val ∈ V →
      ∀ (K : Set N) (O : Set M), IsOpen O → b.inclusion '' K ⊆ O →
        EqOn p.f.map q.val.f.map O → EqOn p.f.map s.val.f.map O →
      ∀ T : ℝ, 0 ≤ T → T < R →
        (∀ z : ProtectedInnerCollar.Parameter K T,
          (a.embedding (H := H) q s).map
            (original b (3*r) (ProtectedInnerCollar.collarMap s.val K T z)) =
          original b (8*r) (ProtectedInnerCollar.collarMap q.val K T z)) ∧
        (a.embedding (H := H) q s).map ''
            (original b (3*r) '' ProtectedInnerCollar.region s.val K T) =
          original b (8*r) '' ProtectedInnerCollar.region q.val K T := by
  obtain ⟨V,hV,hp,hVa,hfixed⟩ := a.exists_open_protectedInnerCollar
  refine ⟨V,hV,hp,hVa,?_⟩
  intro q s hq hs K O hO hKO heq hes T hT hTR
  have hq' := hfixed q hq K O hO hKO heq T hT hTR
  have hs' := hfixed s hs K O hO hKO hes T hT hTR
  exact ⟨fun z => a.embedding_inwardStrip q s T (z.1.val,z.2) (hq' z) (hs' z),
    a.embedding_protectedInnerCollar_image q s K T hq' hs'⟩

end ExtendibilityPaper.TameAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_original_eq,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_inwardStrip,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_protectedInnerCollar_image,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_protectedInnerCollar,
      ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_protected_embedding] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
