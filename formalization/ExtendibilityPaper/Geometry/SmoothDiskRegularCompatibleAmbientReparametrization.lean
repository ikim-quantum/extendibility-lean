import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleAmbientTransport
import ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlasSmoothLift
import ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Smooth source and boundary transport between native compatible hosts

The actual ambient transport preserves the intrinsic boundary because it is
a diffeomorphism for the proved source atlases. Its restriction is smooth in
both constructed hypersurface atlases and commutes with the original source
inclusions. No boundary matching, collar, or tame-radius transfer is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry
namespace ImmersedHalfSpaceAtlas.AtlasData
variable {d : ℕ} [NeZero d] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {PX : X→Ambient d} {PY : Y→Ambient d}
  (A : AtlasData PX) (B : AtlasData PY) (e : X≃ₜY) (j : Ambient d≃ₘ[ℝ]Ambient d)
  (hphysical : ∀x, PY (e x)=j (PX x))

include j hphysical in
/-- Intrinsic boundary membership follows from the actual source
Diffeomorphism, not a separately supplied matching premise. -/
theorem physicalHomeomorph_mem_boundary_iff (x:X) :
    x∈A.boundarySet ↔ e x∈B.boundarySet := by
  let := A.chartedSpace
  let := B.chartedSpace
  let := A.isManifold
  let := B.isManifold
  exact ((A.physicalDiffeomorph B e j hphysical).isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)

/-- Restriction of the literal source map to its actual intrinsic boundary. -/
def physicalBoundaryHomeomorph : A.Boundary≃ₜB.Boundary :=
  e.subtype (A.physicalHomeomorph_mem_boundary_iff B e j hphysical)

@[simp] theorem physicalBoundaryHomeomorph_val (x:A.Boundary) :
    (A.physicalBoundaryHomeomorph B e j hphysical x).val=e x.val := rfl

/-- Both smooth directions are derived from ambient physical formulas in
the actual boundary atlases. -/
def physicalBoundaryDiffeomorph :
    letI := A.boundaryChartedSpace; letI := B.boundaryChartedSpace;
    Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) A.Boundary B.Boundary ∞ := by
  let := A.boundaryChartedSpace
  let := B.boundaryChartedSpace
  let h := A.physicalBoundaryHomeomorph B e j hphysical
  refine {h.toEquiv with contMDiff_toFun := ?_,contMDiff_invFun := ?_}
  · apply B.boundaryAtlasData.contMDiff_of_physical h.continuous
    have he : (fun x : B.Boundary => PY x.val) ∘ h=
        j ∘ (fun x : A.Boundary => PX x.val) := funext (fun x => hphysical x.val)
    rw [he]
    exact j.contMDiff.comp A.contMDiff_boundary_physical
  · apply A.boundaryAtlasData.contMDiff_of_physical h.symm.continuous
    have he : (fun x : A.Boundary => PX x.val) ∘ h.symm=
        j.symm ∘ (fun x : B.Boundary => PY x.val) := by
      funext y
      apply j.injective
      change j (PX (e.symm y.val))=j (j.symm (PY y.val))
      rw [j.apply_symm_apply]
      simpa only [e.apply_symm_apply] using (hphysical (e.symm y.val)).symm
    rw [he]
    exact j.symm.contMDiff.comp B.contMDiff_boundary_physical

@[simp] theorem physicalBoundaryDiffeomorph_val (x:A.Boundary) :
    letI := A.boundaryChartedSpace; letI := B.boundaryChartedSpace;
    (A.physicalBoundaryDiffeomorph B e j hphysical x).val=e x.val := rfl

/-- Genuine source/boundary reparametrization, with literal inclusion
commutation and no substitute boundary coordinates. -/
def physicalBoundaryReparametrization :
    letI := A.chartedSpace; letI := B.chartedSpace;
    letI := A.boundaryChartedSpace; letI := B.boundaryChartedSpace;
    SmoothBoundaryReparametrization A.smoothBoundary B.smoothBoundary := by
  let := A.chartedSpace
  let := B.chartedSpace
  let := A.boundaryChartedSpace
  let := B.boundaryChartedSpace
  exact {
    source := A.physicalDiffeomorph B e j hphysical
    boundary := A.physicalBoundaryDiffeomorph B e j hphysical
    commute := fun _ => rfl }

@[simp] theorem physicalBoundaryReparametrization_source (x:X) :
    letI := A.chartedSpace; letI := B.chartedSpace;
    letI := A.boundaryChartedSpace; letI := B.boundaryChartedSpace;
    (A.physicalBoundaryReparametrization B e j hphysical).source x=e x := rfl

@[simp] theorem physicalBoundaryReparametrization_boundary (x:A.Boundary) :
    letI := A.chartedSpace; letI := B.chartedSpace;
    letI := A.boundaryChartedSpace; letI := B.boundaryChartedSpace;
    ((A.physicalBoundaryReparametrization B e j hphysical).boundary x).val=e x.val := rfl

end ImmersedHalfSpaceAtlas.AtlasData

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (e : Ambient d≃ₜAmbient d)
  (hfix : EqOn e id (thickening (2*a) F.image))

/-- Rewrite the actual transported enclosure to a specified target set. -/
def regularCompatibleHostAmbientHomeomorphTo
    (X Y : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) (hXY : e '' X=Y) :
    F.RegularCompatibleHost i X a ha≃ₜF.RegularCompatibleHost i Y a ha :=
  (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne).trans
    (Homeomorph.setCongr (by rw [hXY]))

@[simp] theorem regularCompatibleHostAmbientHomeomorphTo_physical
    (X Y : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) (hXY : e '' X=Y)
    (z : F.RegularCompatibleHost i X a ha) :
    F.regularCompatibleHostPhysical i Y a ha
      (F.regularCompatibleHostAmbientHomeomorphTo i ha e hfix X Y hX hne hXY z)=
        e (F.regularCompatibleHostPhysical i X a ha z) :=
  F.regularCompatibleHostAmbientHomeomorph_physical i ha e hfix X hX hne z

section RoundHosts
variable {R L₀ L₁ depth₀ depth₁ b₀ b₁ : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R) (haR : a≤R/2)
  (hL₀ : 0<L₀) (hL₁ : 0<L₁)
  (hcover₀ : thickening (2*a) F.image⊆ball F.outerBallCenter (L₀-depth₀))
  (hmargin₀ : a/256≤depth₀) (hb₀ : 0≤b₀)
  (hcover₁ : thickening (2*a) F.image⊆ball F.outerBallCenter (L₁-depth₁))
  (hmargin₁ : a/256≤depth₁) (hb₁ : 0≤b₁)
  (j : Ambient d≃ₘ[ℝ]Ambient d) (hjfix : EqOn j id (thickening (2*a) F.image))
  (houter : j '' closedBall F.outerBallCenter (L₀+b₀)=closedBall F.outerBallCenter (L₁+b₁))

local notation "A₀" => F.regularCompatibleHostAtlasData i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
local notation "A₁" => F.regularCompatibleHostAtlasData i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
local notation "H₀" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L₀+b₀)) a ha
local notation "H₁" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L₁+b₁)) a ha
local notation "I₀" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
local notation "I₁" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁

/-- Native source and boundary equivalence between the two actual round
hosts. Its only transport conditions are the literal ambient core-fixing
and outer-ball image equations, both satisfied by the radial exterior map. -/
def regularCompatibleHostAmbientReparametrization :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    SmoothBoundaryReparametrization (I₀).boundary (I₁).boundary := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
  let e₀ := F.regularCompatibleHostAmbientHomeomorphTo i ha j.toHomeomorph hjfix
    (closedBall F.outerBallCenter (L₀+b₀)) (closedBall F.outerBallCenter (L₁+b₁))
    (isCompact_closedBall _ _)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover₀ hmargin₀ hb₀) houter
  exact (A₀).physicalBoundaryReparametrization (A₁) e₀ j
    (F.regularCompatibleHostAmbientHomeomorphTo_physical i ha j.toHomeomorph hjfix
      _ _ (isCompact_closedBall _ _)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover₀ hmargin₀ hb₀) houter)

/-- The actual source change has precisely the requested physical formula. -/
theorem regularCompatibleHostAmbientReparametrization_source_physical (x:H₀) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    (I₁).map ((F.regularCompatibleHostAmbientReparametrization i ha htame hΓ haR hL₀ hL₁
      hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter).source x)=j ((I₀).map x) :=
  F.regularCompatibleHostAmbientHomeomorphTo_physical i ha j.toHomeomorph hjfix
    _ _ (isCompact_closedBall _ _)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover₀ hmargin₀ hb₀) houter x

/-- The induced boundary change retains the original boundary occurrences
and has the identical ambient radial formula. -/
theorem regularCompatibleHostAmbientReparametrization_boundary_physical
    (x : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    (I₁).boundaryMap ((F.regularCompatibleHostAmbientReparametrization i ha htame hΓ haR hL₀ hL₁
      hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter).boundary x)=j ((I₀).boundaryMap x) :=
  F.regularCompatibleHostAmbientReparametrization_source_physical i ha htame hΓ haR hL₀ hL₁
    hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter x.val

/-- The source inverse has the actual ambient inverse formula as well. -/
theorem regularCompatibleHostAmbientReparametrization_source_symm_physical (y:H₁) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
    (I₀).map ((F.regularCompatibleHostAmbientReparametrization i ha htame hΓ haR hL₀ hL₁
      hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter).source.symm y)=j.symm ((I₁).map y) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₀ hcover₀ hmargin₀ hb₀
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL₁ hcover₁ hmargin₁ hb₁
  let r := F.regularCompatibleHostAmbientReparametrization i ha htame hΓ haR hL₀ hL₁
    hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter
  have hh := F.regularCompatibleHostAmbientReparametrization_source_physical i ha htame hΓ haR hL₀ hL₁
    hcover₀ hmargin₀ hb₀ hcover₁ hmargin₁ hb₁ j hjfix houter (r.source.symm y)
  change (I₁).map (r.source (r.source.symm y))=j ((I₀).map (r.source.symm y)) at hh
  rw [r.source.apply_symm_apply] at hh
  apply j.injective
  change j ((I₀).map (r.source.symm y))=j (j.symm ((I₁).map y))
  rw [j.apply_symm_apply]
  exact hh.symm

end RoundHosts
end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.physicalHomeomorph_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.physicalBoundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.physicalBoundaryDiffeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.physicalBoundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorphTo,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorphTo_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientReparametrization_source_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientReparametrization_boundary_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientReparametrization_source_symm_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
