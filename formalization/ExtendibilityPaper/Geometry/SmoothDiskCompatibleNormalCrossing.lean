import ExtendibilityPaper.Geometry.SmoothDiskCompatibleNormalGraph
import ExtendibilityPaper.Geometry.PositiveLevelCrossing

/-! # Actual unique, continuous crossing heights for compatible holes

The corrected levels cross original patch-distance rays exactly once. The
height is constructed from the literal defining function and satisfies the
sharper eleven-kernel-radius bound. Continuity follows from its closed graph.
-/
noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0<w) (hwR : w≤R/8)

/-- The actual ray function has its literal outward Fréchet derivative. -/
theorem hasDerivAt_regularCompatibleUpper_normal (x : Ambient d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.regularCompatibleUpperFunction i w hw
      (x+s • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x))
      (fderiv ℝ (F.regularCompatibleUpperFunction i w hw)
        (x+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)
        (NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)) t := by
  let n := NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x
  have hs := ((F.contDiff_regularCompatibleUpperFunction i w hw).differentiable
    (by norm_num) (x+t • n)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x+s • n) n t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const n).const_add x
  simpa only [Function.comp_def] using hs.comp_hasDerivAt t hl

include htame hΓ hwR in
/-- Sixteen kernel radii bracket the level strictly; the actual correction
has value error at most eleven kernel radii. -/
theorem regularCompatibleUpper_normal_endpoint_signs {x : Ambient d}
    (hx : infDist x (F.upperPatch i)=w) :
    F.regularCompatibleUpperFunction i w hw
      (x+(-(16*CompatibleSmoothingScale.radius w)) •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)<w ∧
    w<F.regularCompatibleUpperFunction i w hw
      (x+(16*CompatibleSmoothingScale.radius w) •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  have hρw : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have hneg : -(16*ρ)∈Ioo (-w) (R-w) := ⟨by linarith,by linarith⟩
  have hpos : 16*ρ∈Ioo (-w) (R-w) := ⟨by linarith,by linarith⟩
  have hn := (NearestPoint.level_offset_spec (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) hx hneg).1
  have hp := (NearestPoint.level_offset_spec (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) hx hpos).1
  have hen := (F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ
    (x+(-(16*ρ)) • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)).2
  have hep := (F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ
    (x+(16*ρ) • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)).1
  rw [hn] at hen
  rw [hp] at hep
  change F.compatibleUpperFunctionAtRadius i ρ hρ
      (x+(-(16*ρ)) • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)<w ∧
    w<F.compatibleUpperFunctionAtRadius i ρ hρ
      (x+(16*ρ) • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)
  constructor <;> linarith

include htame hΓ hwR in
/-- An actual unique crossing, requiring neither a monotonicity certificate
nor a prescribed root. -/
theorem existsUnique_regularCompatibleUpper_level_on_normal {x : Ambient d}
    (hx : infDist x (F.upperPatch i)=w) :
    ∃! t : ℝ, t∈Icc (-(16*CompatibleSmoothingScale.radius w))
      (16*CompatibleSmoothingScale.radius w) ∧
      F.regularCompatibleUpperFunction i w hw
        (x+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)=w := by
  have hc : Continuous (fun t : ℝ => F.regularCompatibleUpperFunction i w hw
      (x+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x)) :=
    (F.contDiff_regularCompatibleUpperFunction i w hw).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨hn,hp⟩ := F.regularCompatibleUpper_normal_endpoint_signs i htame hΓ hw hwR hx
  apply PositiveLevelCrossing.existsUnique_of_deriv_pos_at_level
    (by linarith [CompatibleSmoothingScale.radius_pos hw]) hc.continuousOn
    (fun t _ => F.hasDerivAt_regularCompatibleUpper_normal i (R:=R) hw x t) ?_ hn hp
  intro t ht hz
  have hh := F.fderiv_regularCompatibleUpper_normal_ge_eighth i htame hΓ hw hwR hx
    (abs_le.mpr ht) hz
  linarith

/-- The chosen height is specified by the literal corrected level equation. -/
def regularCompatibleUpperNormalHeight
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w}) :
    Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w) :=
  ⟨(F.existsUnique_regularCompatibleUpper_level_on_normal i htame hΓ hw hwR x.property).choose,
    (F.existsUnique_regularCompatibleUpper_level_on_normal i htame hΓ hw hwR x.property).choose_spec.1.1⟩

theorem regularCompatibleUpperNormalHeight_spec
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w}) :
    F.regularCompatibleUpperFunction i w hw
      (x.val+(F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)=w :=
  (F.existsUnique_regularCompatibleUpper_level_on_normal i htame hΓ hw hwR x.property).choose_spec.1.2

theorem regularCompatibleUpperNormalHeight_unique
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w}) {t : ℝ}
    (ht : t∈Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w))
    (he : F.regularCompatibleUpperFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)=w) :
    (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val=t :=
  (F.existsUnique_regularCompatibleUpper_level_on_normal i htame hΓ hw hwR x.property).unique
    ⟨(F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).property,
      F.regularCompatibleUpperNormalHeight_spec i htame hΓ hw hwR x⟩ ⟨ht,he⟩

/-- The actual crossing obeys the sharper eleven-radius value-error bound. -/
theorem abs_regularCompatibleUpperNormalHeight_le
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w}) :
    |(F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val|≤
      11*CompatibleSmoothingScale.radius w := by
  let ρ := CompatibleSmoothingScale.radius w
  let t := (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  have hρw : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have ht : t∈Icc (-(16*ρ)) (16*ρ) := (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).property
  have hts : t∈Ioo (-w) (R-w) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd := (NearestPoint.level_offset_spec (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) x.property hts).1
  have he := F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)
  have hs := F.regularCompatibleUpperNormalHeight_spec i htame hΓ hw hwR x
  change F.compatibleUpperFunctionAtRadius i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)=w at hs
  rw [hd,hs] at he
  exact abs_le.mpr ⟨by linarith [he.2],by linarith [he.1]⟩

/-- The unique actual root depends continuously on the whole original
patch-distance level, by the closed-graph theorem with compact height range. -/
theorem continuous_regularCompatibleUpperNormalHeight :
    Continuous (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR) := by
  apply continuous_of_isClosed_graph
  have hgraph : (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR).graph =
      {p : {x : Ambient d | infDist x (F.upperPatch i)=w} ×
          Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w) |
        F.regularCompatibleUpperFunction i w hw
          (p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w p.1.val)=w} := by
    ext p
    change F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR p.1=p.2 ↔
      F.regularCompatibleUpperFunction i w hw
        (p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w p.1.val)=w
    constructor
    · intro he
      simpa only [he] using F.regularCompatibleUpperNormalHeight_spec i htame hΓ hw hwR p.1
    · intro he
      exact Subtype.ext (F.regularCompatibleUpperNormalHeight_unique i htame hΓ hw hwR p.1 p.2.property he)
  rw [hgraph]
  have hn : Continuous (fun x : {x : Ambient d | infDist x (F.upperPatch i)=w} =>
      NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val) :=
    (NearestPoint.lipschitzOnWith_levelNormal (F.isCompact_upperPatch i) R (by linarith)
      (F.upperPatch_hasReach i htame hΓ) hw (by linarith)).continuousOn.domRestrict
  apply isClosed_eq ((F.contDiff_regularCompatibleUpperFunction i w hw).continuous.comp ?_) continuous_const
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (hn.comp continuous_fst))

/-- The actual ray function has its literal outward Fréchet derivative. -/
theorem hasDerivAt_regularCompatibleLower_normal (x : Ambient d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.regularCompatibleLowerFunction i w hw
      (x+s • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x))
      (fderiv ℝ (F.regularCompatibleLowerFunction i w hw)
        (x+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)
        (NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)) t := by
  let n := NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x
  have hs := ((F.contDiff_regularCompatibleLowerFunction i w hw).differentiable
    (by norm_num) (x+t • n)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x+s • n) n t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const n).const_add x
  simpa only [Function.comp_def] using hs.comp_hasDerivAt t hl

include htame hΓ hwR in
/-- Sixteen kernel radii bracket the level strictly; the actual correction
has value error at most eleven kernel radii. -/
theorem regularCompatibleLower_normal_endpoint_signs {x : Ambient d}
    (hx : infDist x (F.lowerPatch i)=w) :
    F.regularCompatibleLowerFunction i w hw
      (x+(-(16*CompatibleSmoothingScale.radius w)) •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)<w ∧
    w<F.regularCompatibleLowerFunction i w hw
      (x+(16*CompatibleSmoothingScale.radius w) •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  have hρw : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have hneg : -(16*ρ)∈Ioo (-w) (R-w) := ⟨by linarith,by linarith⟩
  have hpos : 16*ρ∈Ioo (-w) (R-w) := ⟨by linarith,by linarith⟩
  have hn := (NearestPoint.level_offset_spec (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) hx hneg).1
  have hp := (NearestPoint.level_offset_spec (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) hx hpos).1
  have hen := (F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ
    (x+(-(16*ρ)) • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)).2
  have hep := (F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ
    (x+(16*ρ) • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)).1
  rw [hn] at hen
  rw [hp] at hep
  change F.compatibleLowerFunctionAtRadius i ρ hρ
      (x+(-(16*ρ)) • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)<w ∧
    w<F.compatibleLowerFunctionAtRadius i ρ hρ
      (x+(16*ρ) • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)
  constructor <;> linarith

include htame hΓ hwR in
/-- An actual unique crossing, requiring neither a monotonicity certificate
nor a prescribed root. -/
theorem existsUnique_regularCompatibleLower_level_on_normal {x : Ambient d}
    (hx : infDist x (F.lowerPatch i)=w) :
    ∃! t : ℝ, t∈Icc (-(16*CompatibleSmoothingScale.radius w))
      (16*CompatibleSmoothingScale.radius w) ∧
      F.regularCompatibleLowerFunction i w hw
        (x+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)=w := by
  have hc : Continuous (fun t : ℝ => F.regularCompatibleLowerFunction i w hw
      (x+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x)) :=
    (F.contDiff_regularCompatibleLowerFunction i w hw).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨hn,hp⟩ := F.regularCompatibleLower_normal_endpoint_signs i htame hΓ hw hwR hx
  apply PositiveLevelCrossing.existsUnique_of_deriv_pos_at_level
    (by linarith [CompatibleSmoothingScale.radius_pos hw]) hc.continuousOn
    (fun t _ => F.hasDerivAt_regularCompatibleLower_normal i (R:=R) hw x t) ?_ hn hp
  intro t ht hz
  have hh := F.fderiv_regularCompatibleLower_normal_ge_eighth i htame hΓ hw hwR hx
    (abs_le.mpr ht) hz
  linarith

/-- The chosen height is specified by the literal corrected level equation. -/
def regularCompatibleLowerNormalHeight
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w}) :
    Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w) :=
  ⟨(F.existsUnique_regularCompatibleLower_level_on_normal i htame hΓ hw hwR x.property).choose,
    (F.existsUnique_regularCompatibleLower_level_on_normal i htame hΓ hw hwR x.property).choose_spec.1.1⟩

theorem regularCompatibleLowerNormalHeight_spec
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w}) :
    F.regularCompatibleLowerFunction i w hw
      (x.val+(F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)=w :=
  (F.existsUnique_regularCompatibleLower_level_on_normal i htame hΓ hw hwR x.property).choose_spec.1.2

theorem regularCompatibleLowerNormalHeight_unique
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w}) {t : ℝ}
    (ht : t∈Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w))
    (he : F.regularCompatibleLowerFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)=w) :
    (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val=t :=
  (F.existsUnique_regularCompatibleLower_level_on_normal i htame hΓ hw hwR x.property).unique
    ⟨(F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).property,
      F.regularCompatibleLowerNormalHeight_spec i htame hΓ hw hwR x⟩ ⟨ht,he⟩

/-- The actual crossing obeys the sharper eleven-radius value-error bound. -/
theorem abs_regularCompatibleLowerNormalHeight_le
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w}) :
    |(F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val|≤
      11*CompatibleSmoothingScale.radius w := by
  let ρ := CompatibleSmoothingScale.radius w
  let t := (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  have hρw : ρ≤w/4096 := CompatibleSmoothingScale.radius_le hw.le
  have ht : t∈Icc (-(16*ρ)) (16*ρ) := (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).property
  have hts : t∈Ioo (-w) (R-w) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd := (NearestPoint.level_offset_spec (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) x.property hts).1
  have he := F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)
  have hs := F.regularCompatibleLowerNormalHeight_spec i htame hΓ hw hwR x
  change F.compatibleLowerFunctionAtRadius i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)=w at hs
  rw [hd,hs] at he
  exact abs_le.mpr ⟨by linarith [he.2],by linarith [he.1]⟩

/-- The unique actual root depends continuously on the whole original
patch-distance level, by the closed-graph theorem with compact height range. -/
theorem continuous_regularCompatibleLowerNormalHeight :
    Continuous (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR) := by
  apply continuous_of_isClosed_graph
  have hgraph : (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR).graph =
      {p : {x : Ambient d | infDist x (F.lowerPatch i)=w} ×
          Icc (-(16*CompatibleSmoothingScale.radius w)) (16*CompatibleSmoothingScale.radius w) |
        F.regularCompatibleLowerFunction i w hw
          (p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w p.1.val)=w} := by
    ext p
    change F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR p.1=p.2 ↔
      F.regularCompatibleLowerFunction i w hw
        (p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w p.1.val)=w
    constructor
    · intro he
      simpa only [he] using F.regularCompatibleLowerNormalHeight_spec i htame hΓ hw hwR p.1
    · intro he
      exact Subtype.ext (F.regularCompatibleLowerNormalHeight_unique i htame hΓ hw hwR p.1 p.2.property he)
  rw [hgraph]
  have hn : Continuous (fun x : {x : Ambient d | infDist x (F.lowerPatch i)=w} =>
      NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val) :=
    (NearestPoint.lipschitzOnWith_levelNormal (F.isCompact_lowerPatch i) R (by linarith)
      (F.lowerPatch_hasReach i htame hΓ) hw (by linarith)).continuousOn.domRestrict
  apply isClosed_eq ((F.contDiff_regularCompatibleLowerFunction i w hw).continuous.comp ?_) continuous_const
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (hn.comp continuous_fst))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasDerivAt_regularCompatibleUpper_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_normal_endpoint_signs,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.existsUnique_regularCompatibleUpper_level_on_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperNormalHeight_spec,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperNormalHeight_unique,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_regularCompatibleUpperNormalHeight_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleUpperNormalHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasDerivAt_regularCompatibleLower_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_normal_endpoint_signs,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.existsUnique_regularCompatibleLower_level_on_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerNormalHeight_spec,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerNormalHeight_unique,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_regularCompatibleLowerNormalHeight_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleLowerNormalHeight] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
