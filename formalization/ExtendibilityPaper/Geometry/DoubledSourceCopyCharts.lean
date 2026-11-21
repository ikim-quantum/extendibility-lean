import ExtendibilityPaper.Geometry.DoubledSourceLocal
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Actual open copy charts of the labeled doubled source

Positive and negative auxiliary heights select the two native copies.
Their inverse charts are the literal left and right inclusions. At height
zero, closedness and nonemptiness of the shared set locate the physical
point in that set. This gives the source cover used to assemble local
charts, without asserting a global manifold structure or physical embedding.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E : Type*} [MetricSpace E] {A B G W : Set E}

theorem physical_mem_left_of_height_pos (z : Source A B G) (hz : 0<z.val.2) :
    physical A B G z∈A := by
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact x.property
  · change 0 < -infDist x.val G at hz
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr infDist_nonneg)) hz)

theorem physical_mem_right_of_height_neg (z : Source A B G) (hz : z.val.2<0) :
    physical A B G z∈B := by
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · change infDist x.val G<0 at hz
    exact False.elim ((not_lt_of_ge infDist_nonneg) hz)
  · exact x.property

/-- A total extension of the physical projection into the left subtype.
The chosen fallback is irrelevant on the positive-height chart source. -/
def leftCopyProjection (hA : A.Nonempty) (z : Source A B G) : A := by
  classical
  exact if hz : physical A B G z∈A then ⟨physical A B G z,hz⟩ else ⟨hA.choose,hA.choose_spec⟩

def rightCopyProjection (hB : B.Nonempty) (z : Source A B G) : B := by
  classical
  exact if hz : physical A B G z∈B then ⟨physical A B G z,hz⟩ else ⟨hB.choose,hB.choose_spec⟩

theorem leftCopyProjection_val (hA : A.Nonempty) (z : Source A B G)
    (hz : physical A B G z∈A) : (leftCopyProjection hA z).val=physical A B G z := by
  simp only [leftCopyProjection,dite_eq_left hz]

theorem rightCopyProjection_val (hB : B.Nonempty) (z : Source A B G)
    (hz : physical A B G z∈B) : (rightCopyProjection hB z).val=physical A B G z := by
  simp only [rightCopyProjection,dite_eq_left hz]

@[simp] theorem leftCopyProjection_left (hA : A.Nonempty) (x : A) :
    leftCopyProjection hA (left A B G x)=x :=
  Subtype.ext (leftCopyProjection_val hA _ x.property)

@[simp] theorem rightCopyProjection_right (hB : B.Nonempty) (x : B) :
    rightCopyProjection hB (right A B G x)=x :=
  Subtype.ext (rightCopyProjection_val hB _ x.property)

/-- The actual positive-height source is an open portion of the left copy. -/
def positiveCopyChart (hA : A.Nonempty) : OpenPartialHomeomorph (Source A B G) A where
  toFun := leftCopyProjection hA
  invFun := left A B G
  source := {z | 0<z.val.2}
  target := {x | 0 < infDist x.val G}
  map_source' := by
    intro z hz
    change 0 < infDist (leftCopyProjection hA z).val G
    rw [leftCopyProjection_val hA z (physical_mem_left_of_height_pos z hz),
      ←height_eq_of_nonneg z hz.le]
    exact hz
  map_target' := fun _ hx => hx
  left_inv' := by
    intro z hz
    apply Subtype.ext
    apply Prod.ext
    · exact leftCopyProjection_val hA z (physical_mem_left_of_height_pos z hz)
    · change infDist (leftCopyProjection hA z).val G=z.val.2
      rw [leftCopyProjection_val hA z (physical_mem_left_of_height_pos z hz)]
      exact (height_eq_of_nonneg z hz.le).symm
  right_inv' := fun x _ => leftCopyProjection_left hA x
  open_source := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const ((continuous_infDist_pt G).comp continuous_subtype_val)
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (continuous_physical A B G).continuousOn.congr
    intro z hz
    exact leftCopyProjection_val hA z (physical_mem_left_of_height_pos z hz)
  continuousOn_invFun := (continuous_left A B G).continuousOn

/-- The actual negative-height source is an open portion of the right copy. -/
def negativeCopyChart (hB : B.Nonempty) : OpenPartialHomeomorph (Source A B G) B where
  toFun := rightCopyProjection hB
  invFun := right A B G
  source := {z | z.val.2<0}
  target := {x | 0 < infDist x.val G}
  map_source' := by
    intro z hz
    change 0 < infDist (rightCopyProjection hB z).val G
    rw [rightCopyProjection_val hB z (physical_mem_right_of_height_neg z hz)]
    have hh := height_eq_of_nonpos z hz.le
    change z.val.2 < 0 at hz
    linarith
  map_target' := by
    intro x hx
    change -infDist x.val G<0
    exact neg_neg_of_pos hx
  left_inv' := by
    intro z hz
    apply Subtype.ext
    apply Prod.ext
    · exact rightCopyProjection_val hB z (physical_mem_right_of_height_neg z hz)
    · change -infDist (rightCopyProjection hB z).val G=z.val.2
      rw [rightCopyProjection_val hB z (physical_mem_right_of_height_neg z hz)]
      exact (height_eq_of_nonpos z hz.le).symm
  right_inv' := fun x _ => rightCopyProjection_right hB x
  open_source := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  open_target := isOpen_lt continuous_const ((continuous_infDist_pt G).comp continuous_subtype_val)
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (continuous_physical A B G).continuousOn.congr
    intro z hz
    exact rightCopyProjection_val hB z (physical_mem_right_of_height_neg z hz)
  continuousOn_invFun := (continuous_right A B G).continuousOn

@[simp] theorem positiveCopyChart_source (hA : A.Nonempty) :
    (positiveCopyChart (B := B) (G := G) hA).source={z | 0<z.val.2} := rfl

@[simp] theorem negativeCopyChart_source (hB : B.Nonempty) :
    (negativeCopyChart (A := A) (G := G) hB).source={z | z.val.2<0} := rfl

@[simp] theorem positiveCopyChart_target (hA : A.Nonempty) :
    (positiveCopyChart (B := B) (G := G) hA).target={x | 0 < infDist x.val G} := rfl

@[simp] theorem negativeCopyChart_target (hB : B.Nonempty) :
    (negativeCopyChart (A := A) (G := G) hB).target={x | 0 < infDist x.val G} := rfl

theorem positiveCopyChart_apply (hA : A.Nonempty) {z : Source A B G} (hz : 0<z.val.2) :
    (positiveCopyChart hA z).val=physical A B G z :=
  leftCopyProjection_val hA z (physical_mem_left_of_height_pos z hz)

theorem negativeCopyChart_apply (hB : B.Nonempty) {z : Source A B G} (hz : z.val.2<0) :
    (negativeCopyChart hB z).val=physical A B G z :=
  rightCopyProjection_val hB z (physical_mem_right_of_height_neg z hz)

@[simp] theorem positiveCopyChart_symm_apply (hA : A.Nonempty) (x : A) :
    (positiveCopyChart (B := B) (G := G) hA).symm x=left A B G x := rfl

@[simp] theorem negativeCopyChart_symm_apply (hB : B.Nonempty) (x : B) :
    (negativeCopyChart (A := A) (G := G) hB).symm x=right A B G x := rfl

/-- In the intended double, a shared point supplies the needed total-map
fallback for the left chart. No arbitrary inhabitance premise is added. -/
def positiveCopyChartOfShared (hne : G.Nonempty) (hGA : G⊆A) :
    OpenPartialHomeomorph (Source A B G) A := positiveCopyChart (hne.mono hGA)

def negativeCopyChartOfShared (hne : G.Nonempty) (hGB : G⊆B) :
    OpenPartialHomeomorph (Source A B G) B := negativeCopyChart (hne.mono hGB)

/-- Zero height is a genuinely shared physical point when `G` is closed
and nonempty; this excludes the empty-set default of `infDist`. -/
theorem physical_mem_shared_of_height_zero (hG : IsClosed G) (hne : G.Nonempty)
    (z : Source A B G) (hz : z.val.2=0) : physical A B G z∈G := by
  apply (hG.mem_iff_infDist_zero hne).mpr
  have hh := height_eq_of_nonneg z (by linarith)
  linarith

/-- Every source point is in a native-copy chart or above any chosen
physical neighborhood of the shared region. Openness is not needed for coverage. -/
theorem physical_mem_or_height_pos_or_neg (hG : IsClosed G) (hne : G.Nonempty)
    (hGW : G⊆W) (z : Source A B G) :
    physical A B G z∈W ∨ 0<z.val.2 ∨ z.val.2<0 := by
  rcases lt_trichotomy z.val.2 0 with hz | hz | hz
  · exact Or.inr (Or.inr hz)
  · exact Or.inl (hGW (physical_mem_shared_of_height_zero hG hne z hz))
  · exact Or.inr (Or.inl hz)

/-- The three concrete chart regions cover the entire literal source. -/
theorem copyChart_cover (hG : IsClosed G) (hne : G.Nonempty)
    (hGA : G⊆A) (hGB : G⊆B) (hGW : G⊆W) :
    physical A B G ⁻¹' W ∪ (positiveCopyChartOfShared hne hGA).source ∪
      (negativeCopyChartOfShared hne hGB).source=univ := by
  apply eq_univ_of_forall
  intro z
  rcases physical_mem_or_height_pos_or_neg hG hne hGW z with hW | hp | hn
  · exact Or.inl (Or.inl hW)
  · exact Or.inl (Or.inr hp)
  · exact Or.inr hn

/-- If the shared neighborhood is physically open, its actual source
preimage is open, completing the open cover with the two copy-chart sources. -/
theorem isOpen_physical_shared_neighborhood (hW : IsOpen W) :
    IsOpen (physical A B G ⁻¹' W) := hW.preimage (continuous_physical A B G)

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_mem_left_of_height_pos,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_mem_right_of_height_neg,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.leftCopyProjection,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.rightCopyProjection,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.leftCopyProjection_val,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.rightCopyProjection_val,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.leftCopyProjection_left,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.rightCopyProjection_right,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChart,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChart,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChart_source,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChart_source,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChart_target,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChart_target,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChart_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChart_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChart_symm_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChart_symm_apply,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.positiveCopyChartOfShared,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.negativeCopyChartOfShared,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_mem_shared_of_height_zero,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_mem_or_height_pos_or_neg,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.copyChart_cover,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.isOpen_physical_shared_neighborhood] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
