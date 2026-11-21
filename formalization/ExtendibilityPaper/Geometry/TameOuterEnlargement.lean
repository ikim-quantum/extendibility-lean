import ExtendibilityPaper.Geometry.ConfinedOuterEnlargement
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.RoundBallFixedScale
import ExtendibilityPaper.Geometry.TamePointMapExt
import ExtendibilityPaper.Geometry.ClosedFixedNormalCollar

/-!
# Enlarging only the outer collar of an actual tame point

The complementary ambient diffeomorphism fixes the inner affine core and
scales the far exterior. Its collar is constructed from the original collar
by scaling depth only on the outer boundary components. A subsequent confined
dilation then ends at the literal global centered dilation.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) (K : Set N) (c : Ambient d) {A s : ℝ}
    (hA : 0 < A) (hs : 1 ≤ s)
    (hplace : p.ConfinedCollarPlacement K c A 1)

/-- The local affine translation accompanying outer-component expansion. -/
def outerEnlargementCenter (K : Set N) (c : Ambient d) (s : ℝ) (n : N) : Ambient d :=
  if n∈Kᶜ then c-s • c else 0

include hplace in
theorem outerEnlargement_localFormula (n : N) :
    (ConfinedOuterEnlargement.enlargement c hA hs : Ambient d → Ambient d)
      =ᶠ[𝓝 (p.f.boundaryMap n)]
        (fun z => outerEnlargementCenter K c s n+(if n∈Kᶜ then s else 1) • z) := by
  have hzero := hplace n 0 le_rfl p.positive.le
  simp only [zero_smul,sub_zero,one_mul] at hzero
  by_cases hn : n∈Kᶜ
  · simpa only [outerEnlargementCenter,ite_eq_left hn] using
      ConfinedOuterEnlargement.eventuallyEq_exterior c hA hs (hzero.2 hn)
  · have hnin : n∈K := by simpa only [mem_compl_iff,not_not] using hn
    simpa only [outerEnlargementCenter,ite_eq_right hn,one_smul,zero_add,Function.id_def] using
      ConfinedOuterEnlargement.eventuallyEq_core c hA hs (hzero.1 hnin)

include hplace in
/-- The actual transformed straight rays have the appropriate componentwise depth. -/
theorem outerEnlargement_collarFormula (n : N) (t : ℝ) (ht : 0 ≤ t) (htR : t < R) :
    ConfinedOuterEnlargement.enlargement c hA hs (p.f.boundaryMap n-t • p.normal.map n) =
      ConfinedOuterEnlargement.enlargement c hA hs (p.f.boundaryMap n)-
        ((if n∈Kᶜ then s else 1)*t) • p.normal.map n := by
  have hseg := hplace n t ht htR.le
  have hzero := hplace n 0 le_rfl p.positive.le
  simp only [zero_smul,sub_zero,one_mul] at hzero
  simp only [one_mul] at hseg
  by_cases hn : n∈Kᶜ
  · rw [ite_eq_left hn,
      ConfinedOuterEnlargement.enlargement_exterior c hA hs (hseg.2 hn).le,
      ConfinedOuterEnlargement.enlargement_exterior c hA hs (hzero.2 hn).le]
    simp only [smul_sub,smul_smul]
    abel
  · have hnin : n∈K := by simpa only [mem_compl_iff,not_not] using hn
    rw [ite_eq_right hn,one_mul,
      ConfinedOuterEnlargement.enlargement_core c hA hs (hseg.1 hnin).le,
      ConfinedOuterEnlargement.enlargement_core c hA hs (hzero.1 hnin).le]

variable (hK : IsClopen K)

/-- The original-radius tame point after actual outer enlargement. -/
def outerEnlargementAt : Point b R where
  f := p.f.postcompose (ConfinedOuterEnlargement.enlargement c hA hs)
  boundary_eq := p.boundary_eq
  normal := p.f.postcomposeNormal (ConfinedOuterEnlargement.enlargement c hA hs) p.normal
    (outerEnlargementCenter K c s) (fun n => if n∈Kᶜ then s else 1)
    (p.outerEnlargement_localFormula K c hA hs hplace)
  positive := p.positive
  curvature := p.f.postcompose_curvatureBound_of_one_le
    (ConfinedOuterEnlargement.enlargement c hA hs) p.normal (outerEnlargementCenter K c s)
    (fun n => if n∈Kᶜ then s else 1)
    (p.outerEnlargement_localFormula K c hA hs hplace)
    (fun n => by split_ifs; exact hs; rfl) p.positive.le p.curvature
  collar_exists := ⟨p.collar.localExpansion Kᶜ hK.compl s (zero_lt_one.trans_le hs)
    (ConfinedOuterEnlargement.enlargement c hA hs) (outerEnlargementCenter K c s)
    (by
      intro n
      by_cases hn : n∈Kᶜ
      · simpa only [ite_eq_left hn] using p.outerEnlargement_localFormula K c hA hs hplace n
      · simpa only [ite_eq_right hn] using p.outerEnlargement_localFormula K c hA hs hplace n) hs p.positive.le
    (by
      intro n t ht htR
      by_cases hn : n∈Kᶜ
      · simpa only [ite_eq_left hn] using p.outerEnlargement_collarFormula K c hA hs hplace n t ht htR
      · simpa only [ite_eq_right hn] using p.outerEnlargement_collarFormula K c hA hs hplace n t ht htR)⟩

@[simp] theorem outerEnlargementAt_map (x : M) :
    (p.outerEnlargementAt K c hA hs hplace hK).f.map x =
      ConfinedOuterEnlargement.enlargement c hA hs (p.f.map x) := rfl

@[simp] theorem outerEnlargementAt_normal (n : N) :
    (p.outerEnlargementAt K c hA hs hplace hK).normal.map n = p.normal.map n := rfl

theorem outerEnlargementAt_boundary_inner (n : N) (hn : n∈K) :
    (p.outerEnlargementAt K c hA hs hplace hK).f.boundaryMap n = p.f.boundaryMap n := by
  have hh := (hplace n 0 le_rfl p.positive.le).1 hn
  simp only [zero_smul,sub_zero] at hh
  exact ConfinedOuterEnlargement.enlargement_core c hA hs hh.le

theorem outerEnlargementAt_boundary_outer (n : N) (hn : n∉K) :
    (p.outerEnlargementAt K c hA hs hplace hK).f.boundaryMap n =
      c+s • (p.f.boundaryMap n-c) := by
  have hh := (hplace n 0 le_rfl p.positive.le).2 hn
  simp only [zero_smul,sub_zero,one_mul] at hh
  exact ConfinedOuterEnlargement.enlargement_exterior c hA hs hh.le

/-- Outer Q-rays of the enlarged point are dilations of the original rays
at depth Q/s, so their whole closed strip lies outside the confined support. -/
theorem outerEnlargementAt_confinedPlacement :
    (p.outerEnlargementAt K c hA hs hplace hK).ConfinedCollarPlacement K c A s := by
  intro n t ht htR
  constructor
  · intro hn
    rw [p.outerEnlargementAt_boundary_inner K c hA hs hplace hK n hn,
      p.outerEnlargementAt_normal]
    exact (hplace n t ht htR).1 hn
  · intro hn
    have hspos := zero_lt_one.trans_le hs
    have hts : t/s ≤ R := (div_le_iff₀ hspos).mpr (by nlinarith [p.positive])
    have ho := (hplace n (t/s) (div_nonneg ht hspos.le) hts).2 hn
    simp only [one_mul] at ho
    rw [p.outerEnlargementAt_boundary_outer K c hA hs hplace hK n hn,
      p.outerEnlargementAt_normal]
    have he : c+s • (p.f.boundaryMap n-c)-t • p.normal.map n =
        c+s • ((p.f.boundaryMap n-(t/s) • p.normal.map n)-c) := by
      simp only [smul_sub,smul_smul,mul_div_cancel₀ _ hspos.ne']
      abel
    rw [he,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hspos.le,
      ← dist_eq_norm]
    nlinarith

/-- A literal global centered dilation, kept at the original tame scale. -/
def centeredDilationAt (p : Point b R) (c : Ambient d) (s : ℝ) (hs : 1 ≤ s) : Point b R :=
  (similarity (c-s • c) s (zero_lt_one.trans_le hs)
    (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale p.positive
      (by nlinarith [p.positive])

@[simp] theorem centeredDilationAt_map (p : Point b R) (c : Ambient d) (s : ℝ)
    (hs : 1 ≤ s) (x : M) :
    (p.centeredDilationAt c s hs).f.map x = c+s • (p.f.map x-c) := by
  change c-s • c+s • p.f.map x = _
  rw [smul_sub]
  abel

/-- The endpoint equality identifies the actual tame parameters, including
their canonical normals, rather than only their physical images. -/
theorem outerEnlargementAt_confined_one :
    (p.outerEnlargementAt K c hA hs hplace hK).confinedDilationAt K c hA hs
      (p.outerEnlargementAt_confinedPlacement K c hA hs hplace hK) hK 1 =
      p.centeredDilationAt c s hs := by
  apply eq_of_map_eq
  intro x
  rw [confinedDilationAt_map,outerEnlargementAt_map,centeredDilationAt_map]
  exact ConfinedOuterEnlargement.confined_comp_enlargement c hA hs (p.f.map x)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

/-- The actual Q-path enlarges the inner part while holding the new outer
collar fixed, and ends exactly at the globally dilated original point. -/
def outerEnlargementConfinedPath :
    Path (p.outerEnlargementAt K c hA hs hplace hK) (p.centeredDilationAt c s hs) :=
  ((p.outerEnlargementAt K c hA hs hplace hK).confinedDilationPath K c hA hs
    (p.outerEnlargementAt_confinedPlacement K c hA hs hplace hK) hK).cast rfl
      (p.outerEnlargementAt_confined_one K c hA hs hplace hK).symm

@[simp] theorem outerEnlargementConfinedPath_map (t : unitInterval) (x : M) :
    (p.outerEnlargementConfinedPath K c hA hs hplace hK t).f.map x =
      ConfinedDilation.isotopy c hA hs t
        (ConfinedOuterEnlargement.enlargement c hA hs (p.f.map x)) := rfl

@[simp] theorem outerEnlargementConfinedPath_normal (t : unitInterval) (n : N) :
    (p.outerEnlargementConfinedPath K c hA hs hplace hK t).normal.map n = p.normal.map n := rfl

/-- Every source occurrence in the new fixed physical exterior stays fixed. -/
theorem outerEnlargementConfinedPath_fixed (t : unitInterval) (x : M)
    (hx : 2*(s*A) ≤ dist ((p.outerEnlargementAt K c hA hs hplace hK).f.map x) c) :
    (p.outerEnlargementConfinedPath K c hA hs hplace hK t).f.map x =
      (p.outerEnlargementAt K c hA hs hplace hK).f.map x :=
  ConfinedDilation.isotopy_exterior c hA hs t hx

/-- In particular the entire closed radius-R outer collar is fixed,
including its endpoint, with its actual source occurrences retained. -/
theorem outerEnlargementConfinedPath_fixed_closed_collar
    (C : ClosedFixedNormalCollar (p.outerEnlargementAt K c hA hs hplace hK) Kᶜ)
    (t : unitInterval) (z : ↥(Kᶜ) × Icc (0 : ℝ) R) :
    (p.outerEnlargementConfinedPath K c hA hs hplace hK t).f.map (C.map z) =
      (p.outerEnlargementAt K c hA hs hplace hK).f.map (C.map z) := by
  apply p.outerEnlargementConfinedPath_fixed K c hA hs hplace hK t (C.map z)
  let q := p.outerEnlargementAt K c hA hs hplace hK
  have hh := (p.outerEnlargementAt_confinedPlacement K c hA hs hplace hK
    z.1.val z.2.val z.2.property.1 z.2.property.2).2 z.1.property
  have hbm : q.f.boundaryMap z.1.val = q.f.map (b.inclusion z.1.val) := by
    change q.f.map (q.f.boundary.inclusion z.1.val) = _
    rw [q.boundary_eq]
  change 2*(s*A) < dist (q.f.boundaryMap z.1.val-z.2.val • q.normal.map z.1.val) c at hh
  rw [hbm] at hh
  rw [C.normal_formula]
  exact hh.le

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_localFormula,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_collarFormula,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_map,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_normal,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_boundary_inner,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_boundary_outer,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_confinedPlacement,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredDilationAt,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredDilationAt_map,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_confined_one,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_map,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_normal,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_fixed,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_fixed_closed_collar] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
