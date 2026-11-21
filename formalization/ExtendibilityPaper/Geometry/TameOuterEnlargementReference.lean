import ExtendibilityPaper.Geometry.TameOuterEnlargement
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-! The full closed reference collar after outer enlargement is the literal
old reference collar with depth divided by the enlargement factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry
open TameParameterSpace

/-- Depth division on the same closed interval, retaining its actual endpoints. -/
def divideClosedDepth {R : ℝ} (s : ℝ) (hs : 1 ≤ s) (t : Icc (0:ℝ) R) : Icc (0:ℝ) R :=
  ⟨t.val/s,div_nonneg t.property.1 (zero_le_one.trans hs),
    (div_le_iff₀ (zero_lt_one.trans_le hs)).mpr (by nlinarith [t.property.1,t.property.2])⟩

theorem continuous_divideClosedDepth {R : ℝ} (s : ℝ) (hs : 1 ≤ s) :
    Continuous (divideClosedDepth (R:=R) s hs) :=
  (continuous_subtype_val.div_const s).subtype_mk _

@[simp] theorem divideClosedDepth_zero {R : ℝ} (s : ℝ) (hs : 1 ≤ s) (hR : 0 ≤ R) :
    divideClosedDepth s hs ⟨0,le_rfl,hR⟩=⟨0,le_rfl,hR⟩ := Subtype.ext (zero_div s)

namespace TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) (K : Set N) (c : Ambient d) {A s : ℝ}
    (hA : 0<A) (hs : 1≤s) (hplace : p.ConfinedCollarPlacement K c A 1) (hK : IsClopen K)

/-- The old closed collar at divided depth has the new exact physical ray. -/
theorem outerEnlargement_map_divided_collar (C : ClosedFixedNormalCollar p Kᶜ)
    (z : ↥(Kᶜ) × Icc (0:ℝ) R) :
    (p.outerEnlargementAt K c hA hs hplace hK).f.map
      (C.map (z.1,divideClosedDepth s hs z.2)) =
      ClosedFixedNormalCollar.physical (p.outerEnlargementAt K c hA hs hplace hK) Kᶜ z := by
  let t := divideClosedDepth s hs z.2
  have hout := (hplace z.1.val t.val t.property.1 t.property.2).2 z.1.property
  have hzero := (hplace z.1.val 0 le_rfl p.positive.le).2 z.1.property
  simp only [one_mul] at hout
  simp only [zero_smul,sub_zero,one_mul] at hzero
  have hb : p.f.map (b.inclusion z.1.val)=p.f.boundaryMap z.1.val := by
    change p.f.map (b.inclusion z.1.val)=p.f.map (p.f.boundary.inclusion z.1.val)
    rw [p.boundary_eq]
  change ConfinedOuterEnlargement.enlargement c hA hs (p.f.map (C.map (z.1,t))) =
    ConfinedOuterEnlargement.enlargement c hA hs (p.f.map (b.inclusion z.1.val))-
      z.2.val • p.normal.map z.1.val
  rw [C.normal_formula,hb,
    ConfinedOuterEnlargement.enlargement_exterior c hA hs hout.le,
    ConfinedOuterEnlargement.enlargement_exterior c hA hs hzero.le]
  change c+s • (p.f.boundaryMap z.1.val-(z.2.val/s) • p.normal.map z.1.val-c)=_
  simp only [smul_sub,smul_smul,mul_div_cancel₀ _ (zero_lt_one.trans_le hs).ne']
  abel

/-- The equality is of actual source points, not just their physical images. -/
theorem outerEnlargement_closed_collar_eq [T2Space M]
    (C : ClosedFixedNormalCollar p Kᶜ)
    (D : ClosedFixedNormalCollar (p.outerEnlargementAt K c hA hs hplace hK) Kᶜ)
    (z : ↥(Kᶜ) × Icc (0:ℝ) R) :
    D.map z = C.map (z.1,divideClosedDepth s hs z.2) := by
  let q := p.outerEnlargementAt K c hA hs hplace hK
  let : PreconnectedSpace (Icc (0:ℝ) R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : (fun t : Icc (0:ℝ) R => D.map (z.1,t)) =
      (fun t => C.map (z.1,divideClosedDepth s hs t)) := by
    refine (T2Space.isSeparatedMap q.f.map).eq_of_comp_eq q.f.isLocallyInjective
      (D.continuous_map.comp (continuous_const.prodMk continuous_id))
      (C.continuous_map.comp (continuous_const.prodMk (continuous_divideClosedDepth s hs)))
      ?_ ⟨0,le_rfl,p.positive.le⟩ ?_
    · funext t
      exact (D.normal_formula (z.1,t)).trans
        (p.outerEnlargement_map_divided_collar K c hA hs hplace hK C (z.1,t)).symm
    · rw [divideClosedDepth_zero s hs p.positive.le,D.boundary_eq,C.boundary_eq]
  exact congrFun heq z.2

end TameParameterSpace.Point

namespace TameRelative.Reference
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ} {K : Set N}
variable (F : TameRelative.Reference b R Kᶜ) (c : Ambient d) {A s : ℝ}
    (hA : 0<A) (hs : 1≤s) (hplace : F.base.ConfinedCollarPlacement K c A 1)

omit [T2Space M] [IsManifold (𝓡 (d-1)) ∞ N] in
/-- The enlarged physical closed collar is an actual embedding. -/
theorem outerEnlargement_physical_isEmbedding :
    IsEmbedding (ClosedFixedNormalCollar.physical
      (F.base.outerEnlargementAt K c hA hs hplace (by simpa only [compl_compl] using F.fixed_clopen.compl)) Kᶜ) := by
  let : CompactSpace N := b.compactSpace
  let : CompactSpace ↥(Kᶜ) := isCompact_iff_compactSpace.mp F.fixed_clopen.isClosed.isCompact
  suffices hi : Function.Injective (ClosedFixedNormalCollar.physical
      (F.base.outerEnlargementAt K c hA hs hplace
        (by simpa only [compl_compl] using F.fixed_clopen.compl)) Kᶜ) from
    ((ClosedFixedNormalCollar.continuous_physical _ _).isClosedEmbedding hi).isEmbedding
  intro x y hxy
  have hp : (x.1,divideClosedDepth s hs x.2) = (y.1,divideClosedDepth s hs y.2) := by
    apply F.physical_isEmbedding.injective
    apply (ConfinedOuterEnlargement.enlargement c hA hs).injective
    simp only [ClosedFixedNormalCollar.physical]
    rw [← F.collar.normal_formula (x.1,divideClosedDepth s hs x.2),
      ← F.collar.normal_formula (y.1,divideClosedDepth s hs y.2)]
    exact (F.base.outerEnlargement_map_divided_collar K c hA hs hplace
      (by simpa only [compl_compl] using F.fixed_clopen.compl) F.collar x).trans
      (hxy.trans (F.base.outerEnlargement_map_divided_collar K c hA hs hplace
        (by simpa only [compl_compl] using F.fixed_clopen.compl) F.collar y).symm)
  apply Prod.ext
  · simpa only using congrArg (fun z : ↥(Kᶜ) × Icc (0:ℝ) R => z.1) hp
  · apply Subtype.ext
    have hd := congrArg (fun z : ↥(Kᶜ) × Icc (0:ℝ) R => z.2.val) hp
    exact (div_left_inj' (zero_lt_one.trans_le hs).ne').mp hd

/-- A genuine relative reference for the enlarged source, with its full
closed original-radius collar and no new embedding premise. -/
def outerEnlargement : TameRelative.Reference b R Kᶜ where
  base := F.base.outerEnlargementAt K c hA hs hplace (by simpa only [compl_compl] using F.fixed_clopen.compl)
  fixed_clopen := F.fixed_clopen
  collar := (F.base.outerEnlargementAt K c hA hs hplace (by simpa only [compl_compl] using F.fixed_clopen.compl)).closedFixedNormalCollar Kᶜ
  physical_isEmbedding := F.outerEnlargement_physical_isEmbedding c hA hs hplace

@[simp] theorem outerEnlargement_collar_map (z : ↥(Kᶜ) × Icc (0:ℝ) R) :
    (F.outerEnlargement c hA hs hplace).collar.map z =
      F.collar.map (z.1,divideClosedDepth s hs z.2) :=
  F.base.outerEnlargement_closed_collar_eq K c hA hs hplace (by simpa only [compl_compl] using F.fixed_clopen.compl) F.collar _ z

theorem outerEnlargement_collar_region_subset :
    (F.outerEnlargement c hA hs hplace).collar.region ⊆ F.collar.region := by
  rintro _ ⟨z,rfl⟩
  rw [F.outerEnlargement_collar_map]
  exact ⟨_,rfl⟩

end TameRelative.Reference
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.continuous_divideClosedDepth,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_map_divided_collar,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_closed_collar_eq,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_physical_isEmbedding,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_collar_map,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_collar_region_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
