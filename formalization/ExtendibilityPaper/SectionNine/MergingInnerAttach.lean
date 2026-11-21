import ExtendibilityPaper.SectionNine.MergingInnerCapFacePair
import ExtendibilityPaper.Geometry.SmoothDiskNormalSides
import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart

/-!
# The attaching disk in a smooth chart

The attaching disk `δ_j` is the image of a compact subset `attachingPlanar` of the
tangent hyperplane at the cap axis under one explicit map `attachingChart`: the
stereographic chart of the sphere followed by the outward shift by `b/2`. This map is
`C∞` on the whole hyperplane, injective, and has injective differential everywhere.
The planar set is the closed stereographic disk of the cap cut by the single closed
inequality `(5/16 + c) b² ≤ dist(chart v, rim)²`.

Two further facts locate that level. The squared rim distance of a raised point exceeds
`(b/2)²` by an amount comparable to the squared rim distance of its foot, with factors
`1 ∓ b/(2s)`. And all raised cap points with wall function at most `b/32` lie on the
boundary level of the inner cap disk, so the attaching disk has a collar of width
`(1/32 + c) b` in the wall coordinate inside the top face of the inner disk.

**Not proved here:** that the planar set is a smooth closed disk, i.e. the image of a
round closed ball under a diffeomorphism of the hyperplane. Everything else about the
attaching disk is reduced to this one planar statement.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-! ### The chart -/

/-- The stereographic chart of the sphere at the cap axis, raised by `b/2` along the
outward normal. -/
def attachingChart (j : Bool) (b : ℝ) (v : normalHyperplane (capAxis i j)) : Ambient d :=
  F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) (v, b/2)

theorem attachingChart_eq_outer (j : Bool) (b : ℝ) (v : normalHyperplane (capAxis i j)) :
    attachingChart F i ν hs tube j b v = F.outerBoundaryMap ν hs tube (b/2)
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) := rfl

theorem contDiff_attachingChart (j : Bool) (b : ℝ) :
    ContDiff ℝ ∞ (attachingChart F i ν hs tube j b) :=
  (F.contDiff_stereographicNormalMap outN (capAxis i j) (capAxis_norm i j)).comp
    (contDiff_id.prodMk contDiff_const)

theorem attachingChart_injective (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) :
    Function.Injective (attachingChart F i ν hs tube j b) := by
  intro v v' h
  have hmem : ∀ x : normalHyperplane (capAxis i j),
      ((x, b/2) : normalHyperplane (capAxis i j) × ℝ) ∈ (univ : Set _) ×ˢ Ioo (-s) s :=
    fun x => ⟨mem_univ _, by constructor <;> linarith⟩
  exact congrArg Prod.fst (F.stereographicNormalMap_injOn outN (capAxis i j) (capAxis_norm i j)
    outTube (hmem v) (hmem v') h)

/-- The chart is an immersion of the whole hyperplane. -/
theorem fderiv_attachingChart_injective (curv : F.toImmersedRegion.CurvatureBound ν s)
    (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) (v : normalHyperplane (capAxis i j)) :
    Function.Injective (fderiv ℝ (attachingChart F i ν hs tube j b) v) := by
  have hcurv := F.outwardNormal_curvatureBound ν hs tube curv
  have hp : |((v, b/2) : normalHyperplane (capAxis i j) × ℝ).2| < s := by
    rw [abs_of_pos (half_pos hb)]; linarith
  have hD := (F.hasFDerivAt_stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) hcurv
    (v, b/2) hp).comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v (b/2))
  have he : fderiv ℝ (attachingChart F i ν hs tube j b) v = _ := hD.fderiv
  rw [he]
  intro x y hxy
  have h := (F.stereographicNormalDerivativeEquiv outN (capAxis i j) (capAxis_norm i j) hcurv
    (v, b/2) hp).injective hxy
  exact congrArg Prod.fst h

/-! ### The planar set -/

/-- The planar model of the attaching disk: the stereographic disk of the cap, cut by one
closed superlevel of the squared rim distance of the raised point. -/
def attachingPlanar (j : Bool) (b c : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {v | v ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius ∧
    (5/16 + c) * b^2 ≤ infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j)^2}

theorem isCompact_attachingPlanar (j : Bool) (b c : ℝ) :
    IsCompact (attachingPlanar F i ν hs tube j b c) := by
  apply (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) capRadius).of_isClosed_subset _
    (fun _ h => h.1)
  exact isClosed_closedBall.inter (isClosed_le continuous_const
    (((continuous_infDist_pt _).comp (contDiff_attachingChart F i ν hs tube j b).continuous).pow 2))

include F in
private theorem mem_cap_iff_chart (j : Bool) (q : Boundary d) :
    q ∈ cap i j ↔ ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius,
      inverseStereoSphere (capAxis i j) (capAxis_norm i j) v = q := by
  have hcap := cap_stereographic F i j
  constructor
  · intro hq
    have hmem : F.boundaryMap q ∈ capImage F i j := ⟨q, hq, rfl⟩
    rw [← hcap] at hmem
    obtain ⟨v, hv, hveq⟩ := hmem
    exact ⟨v, hv, F.boundaryMap_injective hveq⟩
  · rintro ⟨v, hv, rfl⟩
    have hmem : F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v ∈ capImage F i j := by
      rw [← hcap]; exact ⟨v, hv, rfl⟩
    obtain ⟨q', hq', hqeq⟩ := hmem
    have : q' = inverseStereoSphere (capAxis i j) (capAxis_norm i j) v := F.boundaryMap_injective hqeq
    exact this ▸ hq'

/-- **The attaching disk is the chart image of the planar set.** -/
theorem attachingDisk_eq_chart_image (j : Bool) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < c) :
    attachingDisk F i ν hs tube j b c =
      attachingChart F i ν hs tube j b '' attachingPlanar F i ν hs tube j b c := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' := (mem_attachingBase_iff_distance F i ν hs tube j hb hbs hc q).mp hq
    obtain ⟨v, hv, rfl⟩ := (mem_cap_iff_chart F i j q).mp hq'.1
    exact ⟨v, ⟨hv, hq'.2⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hdist⟩, rfl⟩
    exact ⟨inverseStereoSphere (capAxis i j) (capAxis_norm i j) v,
      (mem_attachingBase_iff_distance F i ν hs tube j hb hbs hc _).mpr
        ⟨(mem_cap_iff_chart F i j _).mpr ⟨v, hv, rfl⟩, hdist⟩, rfl⟩

/-! ### The level in terms of the foot -/

/-- Upper comparison: the raised squared rim distance exceeds `(b/2)²` by at most
`(1 + b/(2s))` times the squared rim distance of the foot. -/
theorem raised_rim_distance_le (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (q : Boundary d) :
    infDist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap '' rim i j)^2 ≤
      (b/2)^2 + (1 + b/2/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 := by
  have hn : |b/2| < s := by rw [abs_of_pos (half_pos hb)]; linarith
  have h := trenchFunction_normalTube_le F i outN outTube hs j (physical_rim_nonempty F i hd j)
    q hn b
  rw [trenchFunction, F.signedNormalHeight_normalTube outN outTube q (b/2) hn,
    abs_of_pos (half_pos hb)] at h
  have he : F.outerBoundaryMap ν hs tube (b/2) q =
      WorkingCollar.normalTube F.toImmersedRegion outN (q, b/2) := rfl
  rw [he]
  nlinarith

/-- Lower comparison, from the lower chord inequality against every rim point. -/
theorem le_raised_rim_distance (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (q : Boundary d) :
    (b/2)^2 + (1 - b/2/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 ≤
      infDist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap '' rim i j)^2 := by
  have hne := physical_rim_nonempty F i hd j
  have hcl : IsClosed (rim i j) := isClosed_eq (continuous_boundary_coordinate i) continuous_const
  have hcomp : IsCompact (F.boundaryMap '' rim i j) :=
    hcl.isCompact.image F.boundaryMap.contMDiff.continuous
  obtain ⟨z, ⟨p, hp, rfl⟩, hz⟩ := hcomp.exists_infDist_eq_dist hne
    (F.outerBoundaryMap ν hs tube (b/2) q)
  have hlow := chord_lower F outN outTube hs q p (b/2)
  have hfoot : infDist (F.boundaryMap q) (F.boundaryMap '' rim i j) ≤
      dist (F.boundaryMap q) (F.boundaryMap p) := infDist_le_dist_of_mem ⟨p, hp, rfl⟩
  have hsq := mul_self_le_mul_self infDist_nonneg hfoot
  have hfac : 0 ≤ 1 - b/2/s := by
    have : b/2/s ≤ 1 := by rw [div_le_iff₀ hs]; linarith
    linarith
  have hprod := mul_le_mul_of_nonneg_left hsq hfac
  have he : F.outerBoundaryMap ν hs tube (b/2) q =
      WorkingCollar.normalTube F.toImmersedRegion outN (q, b/2) := rfl
  rw [hz, he, abs_of_pos (half_pos hb)] at *
  nlinarith

/-- **The attaching base is squeezed between two rim-distance superlevels of the foot.**
With `τ = (1/16 + c) b²`: feet with `(1 - b/(2s)) δ² ≥ τ` are in the base, and feet in the
base have `(1 + b/(2s)) δ² ≥ τ`, where `δ` is the distance of the foot to the rim. -/
theorem attachingBase_squeeze (hd : 2 ≤ d) (j : Bool) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < c) (q : Boundary d) (hq : q ∈ cap i j) :
    ((1/16 + c) * b^2 ≤
        (1 - b/2/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 →
      q ∈ attachingBase F i ν hs tube j b c) ∧
    (q ∈ attachingBase F i ν hs tube j b c →
      (1/16 + c) * b^2 ≤
        (1 + b/2/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2) := by
  have hup := raised_rim_distance_le F i ν hs tube hd j hb hbs q
  have hlow := le_raised_rim_distance F i ν hs tube hd j hb hbs q
  constructor
  · intro h
    exact (mem_attachingBase_iff_distance F i ν hs tube j hb hbs hc q).mpr ⟨hq, by nlinarith⟩
  · intro h
    have h' := ((mem_attachingBase_iff_distance F i ν hs tube j hb hbs hc q).mp h).2
    nlinarith

/-! ### The collar inside the top face of the inner disk -/

/-- **Collar in the face of the inner disk.** Every raised cap point whose wall function is
at most `b/32` lies on the boundary level of the inner cap disk. The attaching disk is the
part with wall function at most `-c·b`. -/
theorem raised_plateau_subset_face_level (hd : 2 ≤ d) (j : Bool) {b ρ : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) :
    F.outerBoundaryMap ν hs tube (b/2) '' {q | q ∈ cap i j ∧
        seamWall F outN outTube (F.boundaryMap '' rim i j) b
          (F.outerBoundaryMap ν hs tube (b/2) q) ≤ b/32} ⊆
      {x | faceFunction F i j (b/2) ρ (half_pos hb) hρ x = b/2} := by
  rintro _ ⟨q, ⟨hq, hwall⟩, rfl⟩
  exact (faceFunction_near_wall F i ν hs tube hd j hb hbs hρ hρw hq (n := b/2)
    (by rw [sub_self, abs_zero]; positivity) hwall).1

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_attachingChart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingChart_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fderiv_attachingChart_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isCompact_attachingPlanar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_eq_chart_image,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raised_rim_distance_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.le_raised_rim_distance,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingBase_squeeze,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.raised_plateau_subset_face_level] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_eq_chart_image
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fderiv_attachingChart_injective
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingBase_squeeze
