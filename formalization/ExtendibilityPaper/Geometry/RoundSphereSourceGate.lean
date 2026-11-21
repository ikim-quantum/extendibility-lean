import ExtendibilityPaper.Geometry.RoundSphereGraph
import ExtendibilityPaper.Geometry.RoundSphereRadial
import ExtendibilityPaper.Geometry.RoundSphereChartMargins
import ExtendibilityPaper.Geometry.TameGrowthCopiedGraphGate

/-!
# Actual graph gates on the round sphere source collar

The source gates copy the physical sheet neighborhoods through the actual
normal-coordinate homeomorphism. The cap formula proves exact physical
faithfulness on their whole support; the inverse estimate supplies the
source chord and height bounds and the two-micro input/output margins.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere
open TameGrowth

variable {d : ℕ} {S : ℝ}

/-- Place the genuine spherical cap into its source collar. -/
def sourcePlacement (hS : 0 < S) (y : Sphere d S)
    (z : normalHyperplane (unitNormal hS y) × ℝ) : Sphere d S × ℝ :=
  graphPlacement (capMap hS y) z

/-- A physical graph gate copied to the actual spherical source patch. -/
def sourceGate (hS : 0 < S) (y : Sphere d S) (s : ℝ)
    (lower upper : Sphere d S → ℝ) (micro : ℝ) : Gate (Sphere d S × ℝ) :=
  copiedGraphGate (offsetCoordinateHomeomorph hS y) 0 s (capMap hS y) lower upper micro

/-- The copied source placement has exactly the genuine radial-offset formula. -/
theorem sourceOffset_sourcePlacement (hS : 0 < S) (y : Sphere d S)
    {z : normalHyperplane (unitNormal hS y) × ℝ} (hz : ‖z.1‖ ≤ S) :
    sourceOffset hS (sourcePlacement hS y z) = offsetMap hS y z := by
  change (capMap hS y z.1 : Ambient d) +
    z.2 • (S⁻¹ • (capMap hS y z.1 : Ambient d)) = _
  rw [capMap_coe hS y hz]
  rfl

/-- Every source support point retains a bounded coordinate witness. -/
theorem sourceGate_support_parameter (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth)
    {p : Sphere d S × ℝ} (hp : p ∈ (sourceGate hS y s lower upper micro).support) :
    ∃ z : normalHyperplane (unitNormal hS y) × ℝ,
      z ∈ closedBall 0 (s+2*micro) ×ˢ Icc (-depth-2*micro) (depth+2*micro) ∧
      sourcePlacement hS y z = p :=
  copiedGraphGate_support_parameter _ (offsetCoordinateHomeomorph_symm_lipschitz hS y)
    0 (capMap hS y) lower upper hmicro hlower hupper hp

/-- The whole physical support pulls back inside the box on which the
coordinate chart is the genuine radial-offset formula. -/
theorem sourceGate_parameter_mem_box (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s+2*micro ≤ 7*S/40) (hdepth : depth+2*micro ≤ S/128)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth)
    {z : normalHyperplane (unitNormal hS y) × ℝ}
    (hz : offsetCoordinateHomeomorph hS y z ∈
      (physicalGraphGate (offsetCoordinateHomeomorph hS y) (closedBall 0 s)
        (lower ∘ capMap hS y) (upper ∘ capMap hS y) micro).support) :
    z ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128) := by
  have hb := physicalGraphGate_support_preimage_subset _
    (offsetCoordinateHomeomorph_symm_lipschitz hS y) hmicro hlower hupper hz
  exact ⟨hb.1.trans hsize, by constructor <;> linarith [hb.2.1,hb.2.2]⟩

/-- Physical copying is an actual left inverse throughout the complete gate. -/
theorem sourceGate_physical_leftInverse (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s+2*micro ≤ 7*S/40) (hdepth : depth+2*micro ≤ S/128)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth)
    {z : normalHyperplane (unitNormal hS y) × ℝ}
    (hz : offsetCoordinateHomeomorph hS y z ∈
      (physicalGraphGate (offsetCoordinateHomeomorph hS y) (closedBall 0 s)
        (lower ∘ capMap hS y) (upper ∘ capMap hS y) micro).support) :
    sourceOffset hS (sourcePlacement hS y z) = offsetCoordinateHomeomorph hS y z := by
  have hb := sourceGate_parameter_mem_box hS y lower upper hmicro hsize hdepth hlower hupper hz
  rw [offsetCoordinateHomeomorph_eq hS y hb, sourceOffset_sourcePlacement hS y]
  have hv : ‖z.1‖ ≤ 7*S/40 := by simpa using hb.1
  linarith

/-- All three source gate sets have exactly the intended physical images. -/
theorem sourceGate_physical_image (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s+2*micro ≤ 7*S/40) (hdepth : depth+2*micro ≤ S/128)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth) :
    (sourceGate hS y s lower upper micro).image (sourceOffset hS) =
      physicalGraphGate (offsetCoordinateHomeomorph hS y) (closedBall 0 s)
        (lower ∘ capMap hS y) (upper ∘ capMap hS y) micro :=
  copiedGraphGate_physical_image _ 0 s (capMap hS y) lower upper micro (sourceOffset hS)
    (fun _ hz => sourceGate_physical_leftInverse hS y lower upper hmicro hsize hdepth
      hlower hupper hz)

/-- The physical map is faithful on the complete source gate support. -/
theorem sourceGate_physical_injOn (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s+2*micro ≤ 7*S/40) (hdepth : depth+2*micro ≤ S/128)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth) :
    Set.InjOn (sourceOffset hS) (sourceGate hS y s lower upper micro).support :=
  copiedGraphGate_physical_injOn _ 0 s (capMap hS y) lower upper micro (sourceOffset hS)
    (fun _ hz => sourceGate_physical_leftInverse hS y lower upper hmicro hsize hdepth
      hlower hupper hz)

/-- The cap's actual chord distance is bounded by twice its horizontal radius. -/
theorem capMap_dist_center_le_two (hS : 0 < S) (y : Sphere d S)
    {a : ℝ} (ha : a ≤ 7*S/40) {v : normalHyperplane (unitNormal hS y)}
    (hv : v ∈ closedBall 0 a) : dist (capMap hS y v) y ≤ 2*dist v 0 := by
  have ha0 : 0 ≤ a := (dist_nonneg (x:=v) (y:=0)).trans hv
  have h := (capMap_lipschitzOn hS y ha).dist_le_mul v hv 0 (mem_closedBall_self ha0)
  rw [capMap_zero] at h
  norm_num only [NNReal.coe_div,NNReal.coe_ofNat] at h
  nlinarith [dist_nonneg (x:=v) (y:=0)]

/-- A quantitative source cylinder containing the entire actual support. -/
theorem sourceGate_support_subset_cylinder (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s+2*micro ≤ 7*S/40)
    (hlower : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ depth) :
    (sourceGate hS y s lower upper micro).support ⊆
      closedBall y (2*(s+2*micro)) ×ˢ Icc (-depth-2*micro) (depth+2*micro) :=
  copiedGraphGate_support_subset_source_cylinder _
    (offsetCoordinateHomeomorph_symm_lipschitz hS y) 0 (capMap hS y) lower upper y
    hmicro hlower hupper (fun _ hv => capMap_dist_center_le_two hS y hsize hv)

/-- The radius-`2a` gates used by the actual schedule fit inside the open
chord ball of radius `8a`, together with the controlled signed height strip. -/
theorem sourceGate_support_subset_eight (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {a micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hmicroa : micro < a) (hsize : 2*a+2*micro ≤ 7*S/40)
    (hdepth : depth+2*micro ≤ S/128)
    (hlower : ∀ v ∈ closedBall 0 (2*a), |lower (capMap hS y v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall 0 (2*a), |upper (capMap hS y v)| ≤ depth) :
    (sourceGate hS y (2*a) lower upper micro).support ⊆
      ball y (8*a) ×ˢ Icc (-(S/128)) (S/128) := by
  intro p hp
  have hb := sourceGate_support_subset_cylinder hS y lower upper hmicro hsize hlower hupper hp
  refine ⟨?_,by constructor <;> linarith [hb.2.1,hb.2.2]⟩
  change dist p.1 y < 8*a
  have hd : dist p.1 y ≤ 2*(2*a+2*micro) := hb.1
  linarith

/-- Actual source input lies below the lower sheet with two-micro slack. -/
theorem sourceGate_input_subset_buffered_subgraph (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro : ℝ}
    (hlip : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ capMap hS y)
      (closedBall 0 (7*S/40)))
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ 7*S/40)
    (hheight : ∀ v ∈ closedBall 0 s, |lower (capMap hS y v)| ≤ S/128-2*micro) :
    (sourceGate hS y s lower upper micro).input ⊆ subgraph (fun x => lower x+2*micro) :=
  copiedGraphGate_input_subset_buffered_subgraph _
    (offsetCoordinateHomeomorph_symm_lipschitz hS y) 0 (capMap hS y) lower upper
    (offsetCoordinateHomeomorph_slabInverseBound hS y _ hlip) hmicro hsize hheight

/-- The buffered actual upper subgraph is contained in the output on support. -/
theorem sourceGate_buffered_subgraph_inter_support_subset_output
    (hS : 0 < S) (y : Sphere d S) (lower upper : Sphere d S → ℝ) {s micro : ℝ}
    (hlip : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ capMap hS y)
      (closedBall 0 (7*S/40)))
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ 7*S/40)
    (hheight : ∀ v ∈ closedBall 0 s, |upper (capMap hS y v)| ≤ S/128-2*micro) :
    subgraph (fun x => upper x-2*micro) ∩ (sourceGate hS y s lower upper micro).support ⊆
      (sourceGate hS y s lower upper micro).output :=
  copiedGraphGate_buffered_subgraph_inter_support_subset_output _
    (offsetCoordinateHomeomorph_symm_lipschitz hS y) 0 (capMap hS y) lower upper
    (offsetCoordinateHomeomorph_slabInverseBound hS y _ hlip) hmicro hsize hheight

/-- Every source band point belongs to the gate, independently of size budgets. -/
theorem sourceGate_band_coverage (hS : 0 < S) (y : Sphere d S) (s : ℝ)
    (lower upper : Sphere d S → ℝ) (micro : ℝ) :
    sourcePlacement hS y '' graphBand (closedBall 0 s)
      (lower ∘ capMap hS y) (upper ∘ capMap hS y) ⊆
      (sourceGate hS y s lower upper micro).support :=
  copiedGraphGate_band_coverage _ 0 s (capMap hS y) lower upper micro

/-- Pointwise band coverage convenient for schedule growth differences. -/
theorem sourceGate_mem_of_between (hS : 0 < S) (y : Sphere d S)
    (lower upper : Sphere d S → ℝ) {s micro : ℝ}
    {v : normalHyperplane (unitNormal hS y)} (hv : v ∈ closedBall 0 s) {t : ℝ}
    (hlo : lower (capMap hS y v) < t) (hhi : t ≤ upper (capMap hS y v)) :
    (capMap hS y v,t) ∈ (sourceGate hS y s lower upper micro).support :=
  sourceGate_band_coverage hS y s lower upper micro ⟨(v,t),⟨hv,hlo,hhi⟩,rfl⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceOffset_sourcePlacement,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_parameter_mem_box,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_physical_image,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_physical_injOn,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_support_subset_eight,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_input_subset_buffered_subgraph,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_buffered_subgraph_inter_support_subset_output,
      ``ExtendibilityPaper.Geometry.RoundSphere.sourceGate_band_coverage] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
