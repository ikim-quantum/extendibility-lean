import ExtendibilityPaper.Geometry.RoundSphereSourceGate
import ExtendibilityPaper.Geometry.RoundSphereCoordinateLayers
import ExtendibilityPaper.Geometry.RoundSphereBudgets
import ExtendibilityPaper.Geometry.TameGrowthLayerAssembly
import ExtendibilityPaper.Geometry.TameGrowthGrowthCoverage

/-!
# Actual finite spherical growth circuits

The concrete spherical partition determines every sheet and every gate.
Two-micro margins prove the local transformation conditions, active tents
cover new points, and separated colors give disjoint parallel supports.
The final existence theorem chooses the partition from compactness and
retains the identity of every gate in the assembled circuit.
-/

noncomputable section
open Set Finset Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere
open TameGrowth

variable {d : ℕ} {S : ℝ} {I : Type*} [Fintype I] {m : ℕ}

/-- The actual source gate for one disk, at its own color's scheduled height. -/
def coordinateSourceGate (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin m)
    (a growth micro start : ℝ) (i : I) : Gate (Sphere d S × ℝ) :=
  let q := tentFamily hS center (2*a)
  sourceGate hS (center i) (2*a)
    (fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x)
    (fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) micro

/-- The vertical support stays at the microscopic schedule scale, independently
of the much larger source sphere radius. -/
theorem coordinateSourceGate_support_height (hS : 0 < S)
    (center : I → Sphere d S) (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (htotal : ∀ x, a ≤ weightTotal (tentFamily hS center (2*a)) x)
    (i : I) {p : Sphere d S × ℝ}
    (hp : p ∈ (coordinateSourceGate hS center color a growth micro start i).support) :
    |p.2| ≤ |start|+growth+4*m*micro+4*micro := by
  let q := tentFamily hS center (2*a)
  let lower := fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  let upper := fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  have hheight := fun x ↦ normalized_shifted_surfaces_abs_le color q
    (fun j z ↦ tent_nonneg hS (center j) (2*a) z) (color i).isLt.le hgrowth hmicro
    start x (ha.trans_le (htotal x))
  obtain ⟨z, hz, rfl⟩ := sourceGate_support_parameter hS (center i) lower upper hmicro
    (fun v _ ↦ (hheight (capMap hS (center i) v)).1)
    (fun v _ ↦ (hheight (capMap hS (center i) v)).2) hp
  apply abs_le.mpr
  change -(|start|+growth+4*m*micro+4*micro) ≤ z.2 ∧
    z.2 ≤ |start|+growth+4*m*micro+4*micro
  constructor <;> linarith [hz.2.1, hz.2.2]

/-- Every concrete coordinate gate has exactly its intended physical image. -/
theorem coordinateSourceGate_physical_image (hS : 0 < S)
    (center : I → Sphere d S) (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hsize : 2*a+2*micro ≤ 7*S/40)
    (hdepth : |start|+growth+4*m*micro+4*micro ≤ S/128)
    (htotal : ∀ x, a ≤ weightTotal (tentFamily hS center (2*a)) x) (i : I) :
    let q := tentFamily hS center (2*a)
    (coordinateSourceGate hS center color a growth micro start i).image (sourceOffset hS) =
      physicalGraphGate (offsetCoordinateHomeomorph hS (center i)) (closedBall 0 (2*a))
        ((fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘ capMap hS (center i))
        ((fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘ capMap hS (center i)) micro := by
  dsimp only
  let q := tentFamily hS center (2*a)
  have hheight := fun x ↦ normalized_shifted_surfaces_abs_le color q
    (fun j z ↦ tent_nonneg hS (center j) (2*a) z) (color i).isLt.le hgrowth hmicro
    start x (ha.trans_le (htotal x))
  exact sourceGate_physical_image hS (center i) _ _ hmicro hsize (by linarith :
      (|start|+(growth+4*m*micro)+2*micro)+2*micro ≤ S/128)
    (fun v _ ↦ (hheight (capMap hS (center i) v)).1)
    (fun v _ ↦ (hheight (capMap hS (center i) v)).2)

/-- The schedule checks and explicit source support bounds for each actual gate. -/
theorem coordinateSourceGate_properties (hS : 0 < S)
    (center : I → Sphere d S) (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro) (hmicroa : micro < a)
    (hsize : 2*a+2*micro ≤ 7*S/40)
    (hslope : (growth+4*m*micro)*(8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start|+growth+4*m*micro+4*micro ≤ S/128)
    (htotal : ∀ x, a ≤ weightTotal (tentFamily hS center (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (tentFamily hS center (2*a)) x).card ≤ m) :
    let q := tentFamily hS center (2*a)
    let Y := fun k ↦ subgraph (fun x ↦ start + TameGrowth.height m growth micro
      (normalizedLayerWeight q color) k x)
    ∀ i,
      (coordinateSourceGate hS center color a growth micro start i).input ⊆ Y (color i).val ∧
      (Y ((color i).val+1) ∩ (coordinateSourceGate hS center color a growth micro start i).support ⊆
        (coordinateSourceGate hS center color a growth micro start i).output) ∧
      ((coordinateSourceGate hS center color a growth micro start i).support ⊆
        ball (center i) (8*a) ×ˢ Icc (-(S/128)) (S/128)) ∧
      Set.InjOn (sourceOffset hS) (coordinateSourceGate hS center color a growth micro start i).support := by
  dsimp only
  let q := tentFamily hS center (2*a)
  have hq : ∀ i x, 0 ≤ q i x := fun i x ↦ tent_nonneg hS (center i) (2*a) x
  have hLip : ∀ i, LipschitzWith 1 (q i) :=
    fun i ↦ tent_lipschitzWith hS (center i) (by linarith : 2*a ≤ S)
  intro i
  let lower := fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  let upper := fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  obtain ⟨hl, hu, hheight⟩ := normalized_shifted_surfaces_bounds hS color (center i) q ha hq
    htotal hLip hoverlap (color i).isLt.le hgrowth hmicro.le start hslope
  have hlowerheight : ∀ v ∈ closedBall 0 (2*a),
      |lower (capMap hS (center i) v)| ≤ S/128-2*micro := by
    intro v _
    linarith [(hheight (capMap hS (center i) v)).1]
  have hupperheight : ∀ v ∈ closedBall 0 (2*a),
      |upper (capMap hS (center i) v)| ≤ S/128-2*micro := by
    intro v _
    linarith [(hheight (capMap hS (center i) v)).2]
  have hsupp : (coordinateSourceGate hS center color a growth micro start i).support ⊆
      ball (center i) (8*a) ×ˢ Icc (-(S/128)) (S/128) := by
    have h := copiedGraphGate_support_subset_source_cylinder (offsetCoordinateHomeomorph hS (center i))
      (offsetCoordinateHomeomorph_symm_lipschitz hS (center i)) 0 (capMap hS (center i))
      lower upper (center i) hmicro.le hlowerheight hupperheight (fun v hv ↦ by
        simpa only [dist_zero_right] using capMap_dist_center_le hS (center i)
          ((mem_closedBall_zero_iff.mp hv).trans hsize))
    intro p hp
    obtain ⟨hbase, hlo, hhi⟩ := h hp
    refine ⟨?_, ?_, ?_⟩
    · change dist p.1 (center i) < 8*a
      have hb := mem_closedBall.mp hbase
      linarith
    · linarith
    · linarith
  refine ⟨?_, ?_, hsupp, ?_⟩
  · have h := copiedGraphGate_input_subset_buffered_subgraph (offsetCoordinateHomeomorph hS (center i))
      (offsetCoordinateHomeomorph_symm_lipschitz hS (center i)) 0 (capMap hS (center i)) lower upper
      (offsetCoordinateHomeomorph_slabInverseBound hS (center i) _ hl) hmicro hsize hlowerheight
    simpa only [coordinateSourceGate, sourceGate, lower, lowerSurface, add_assoc, sub_add_cancel] using h
  · have h := copiedGraphGate_buffered_subgraph_inter_support_subset_output (offsetCoordinateHomeomorph hS (center i))
      (offsetCoordinateHomeomorph_symm_lipschitz hS (center i)) 0 (capMap hS (center i)) lower upper
      (offsetCoordinateHomeomorph_slabInverseBound hS (center i) _ hu) hmicro hsize hupperheight
    simpa only [coordinateSourceGate, sourceGate, upper, upperSurface, ← add_assoc, add_sub_cancel_right] using h
  · apply (sourceOffset_injOn_positive hS).mono
    intro p hp
    have hlow := (hsupp hp).2.1
    change -S < p.2
    linarith

/-- Every new point belongs to a gate of the active color. -/
theorem growth_difference_subset_ownColor_supports (hS : 0 < S)
    (center : I → Sphere d S) (color : I → Fin m) {a growth micro : ℝ}
    (hsmall : 2*a < S) (start : ℝ) (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (k : Fin m) :
    subgraph (fun x ↦ start + TameGrowth.height m growth micro
      (normalizedLayerWeight (tentFamily hS center (2*a)) color) (k.val+1) x) \
    subgraph (fun x ↦ start + TameGrowth.height m growth micro
      (normalizedLayerWeight (tentFamily hS center (2*a)) color) k.val x) ⊆
    {p | ∃ i, color i = k ∧ p ∈ (coordinateSourceGate hS center color a growth micro start i).support} := by
  intro p hp
  let q := tentFamily hS center (2*a)
  have hupper : p.2 ≤ start + TameGrowth.height m growth micro (normalizedLayerWeight q color) (k.val+1) p.1 := hp.1
  have hlower : start + TameGrowth.height m growth micro (normalizedLayerWeight q color) k.val p.1 < p.2 :=
    lt_of_not_ge hp.2
  have hstep : TameGrowth.height m growth micro (normalizedLayerWeight q color) k.val p.1 <
      TameGrowth.height m growth micro (normalizedLayerWeight q color) (k.val+1) p.1 := by linarith
  obtain ⟨i, hi, hqi⟩ := exists_positive_weight_of_height_step q
    (fun i x ↦ tent_nonneg hS (center i) (2*a) x) color hgrowth hmicro k.val p.1 hstep
  obtain ⟨v, hv, hvp⟩ := (tent_pos_iff_mem_capMap_disk hS (center i) hsmall p.1).mp hqi
  refine ⟨i, Fin.ext hi, ?_⟩
  have hband : (v,p.2) ∈ graphBand (closedBall 0 (2*a))
      ((fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘ capMap hS (center i))
      ((fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘ capMap hS (center i)) := by
    refine ⟨ball_subset_closedBall hv, ?_, ?_⟩
    · change start + (TameGrowth.height m growth micro (normalizedLayerWeight q color) (color i).val
        (capMap hS (center i) v)-2*micro) < p.2
      rw [hvp, hi]
      linarith
    · change p.2 ≤ start + (TameGrowth.height m growth micro (normalizedLayerWeight q color) ((color i).val+1)
        (capMap hS (center i) v)+2*micro)
      rw [hvp, hi]
      linarith
  exact copiedGraphGate_band_coverage (offsetCoordinateHomeomorph hS (center i)) 0 (2*a)
    (capMap hS (center i)) _ _ micro ⟨(v,p.2), hband, Prod.ext hvp rfl⟩

/-- Any concrete spherical coordinate partition assembles into its scheduled pass. -/
theorem exists_coordinate_source_circuit (hS : 0 < S)
    (center : I → Sphere d S) (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro) (hmicroa : micro < a)
    (hsize : 2*a+2*micro ≤ 7*S/40)
    (hslope : (growth+4*m*micro)*(8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start|+growth+4*m*micro+4*micro ≤ S/128)
    (htotal : ∀ x, a ≤ weightTotal (tentFamily hS center (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (tentFamily hS center (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j)) :
    ∃ C : Circuit (Sphere d S × ℝ), C.length = m ∧
      C.Transforms {p | p.2 ≤ start} {p | p.2 ≤ start+growth} ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ i,
        L.gate j = coordinateSourceGate hS center color a growth micro start i ∧
        Set.InjOn (sourceOffset hS) (L.gate j).support ∧
        (L.gate j).support ⊆ ball (center i) (8*a) ×ˢ Icc (-(S/128)) (S/128) := by
  let q := tentFamily hS center (2*a)
  let Y := fun k ↦ subgraph (fun x ↦ start + TameGrowth.height m growth micro (normalizedLayerWeight q color) k x)
  let gate := coordinateSourceGate hS center color a growth micro start
  have hprops := coordinateSourceGate_properties hS center color ha hgrowth hmicro hmicroa hsize hslope hdepth htotal hoverlap
  have hdisjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (gate i).support (gate j).support := by
    intro i j hij hc
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hi := (hprops i).2.2.1 hp
    have hj := (hprops j).2.2.1 hq
    have hfar := hsep i j hij hc
    have ht := dist_triangle (center i) p.1 (center j)
    rw [dist_comm (center i) p.1] at ht
    have hi' : dist p.1 (center i) < 8*a := hi.1
    have hj' : dist p.1 (center j) < 8*a := hj.1
    linarith
  let C := GateFamily.coloredCircuit gate color hdisjoint
  have hrun : C.Transforms (Y 0) (Y m) := by
    apply GateFamily.coloredCircuit_transforms gate color hdisjoint Y
    · intro k i hi
      subst k
      exact (hprops i).1
    · intro k i hi
      subst k
      exact (hprops i).2.1
    · intro k
      exact growth_difference_subset_ownColor_supports hS center color (by linarith) start hgrowth hmicro.le k
  have hzero : Y 0 = {p : Sphere d S × ℝ | p.2 ≤ start} := by
    ext p
    simp [Y, subgraph]
  have hlast : Y m = {p : Sphere d S × ℝ | p.2 ≤ start+growth} := by
    ext p
    change p.2 ≤ start + TameGrowth.height m growth micro (normalizedLayerWeight q color) m p.1 ↔ _
    rw [normalized_height_last q color growth micro p.1 (ha.trans_le (htotal p.1))]
    rfl
  refine ⟨C, GateFamily.coloredCircuit_length gate color hdisjoint, ?_, ?_⟩
  · rwa [hzero, hlast] at hrun
  · intro L hL j
    apply GateFamily.coloredCircuit_gate_property gate color hdisjoint
      (P := fun G ↦ ∃ i, G = gate i ∧ Set.InjOn (sourceOffset hS) G.support ∧
        G.support ⊆ ball (center i) (8*a) ×ˢ Icc (-(S/128)) (S/128)) _ hL j
    intro i
    exact ⟨i, rfl, (hprops i).2.2.2, (hprops i).2.2.1⟩

/-- Compactness chooses the actual spherical partition and all gates, giving
a dimension-controlled circuit with no assumed net or gate family. -/
theorem exists_source_circuit (hS : 0 < S) {r micro start : ℝ}
    (hr : 0 < r) (hrS : r ≤ S) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale r)) :
    let m := packingBound d 32
    let a := macroNetScale r
    let growth := scheduleGrowth m a
    ∃ centers : Finset (Sphere d S), ∃ color : centers → Fin m,
      (∀ x, a ≤ weightTotal (tentFamily hS (fun i : centers ↦ (i : Sphere d S)) (2*a)) x) ∧
      (∀ x, (activeWeights (tentFamily hS (fun i : centers ↦ (i : Sphere d S)) (2*a)) x).card ≤ m) ∧
      (∀ i j : centers, i ≠ j → color i = color j → 16*a ≤ dist (i : Sphere d S) (j : Sphere d S)) ∧
      ∃ C : Circuit (Sphere d S × ℝ), C.length = m ∧
        C.Transforms {p | p.2 ≤ start} {p | p.2 ≤ start+growth} ∧
        ∀ L ∈ C, ∀ j : Fin L.count, ∃ i : centers,
          L.gate j = coordinateSourceGate hS (fun i : centers ↦ (i : Sphere d S)) color a growth micro start i ∧
          Set.InjOn (sourceOffset hS) (L.gate j).support ∧
          (L.gate j).support ⊆ ball (i : Sphere d S) (8*a) ×ˢ Icc (-(S/128)) (S/128) := by
  classical
  dsimp only
  let m := packingBound d 32
  let a := macroNetScale r
  let growth := scheduleGrowth m a
  obtain ⟨ha, hg, hma, hslope, hsmall, hsize, hdepth, _⟩ :=
    round_schedule_budgets (one_le_packingBound_thirtyTwo d) hr hrS hmicro.le hmicroMax hstart
  obtain ⟨centers, color, _, _, hsep, _, _, htotal, hoverlap, _⟩ :=
    exists_tent_partition (d := d) hS ha hsmall
  exact ⟨centers, color, htotal, hoverlap, hsep,
    exists_coordinate_source_circuit hS (fun i : centers ↦ (i : Sphere d S)) color
      ha hg.le hmicro hma hsize hslope hdepth htotal hoverlap hsep⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundSphere.coordinateSourceGate_properties,
      ``ExtendibilityPaper.Geometry.RoundSphere.coordinateSourceGate_support_height,
      ``ExtendibilityPaper.Geometry.RoundSphere.coordinateSourceGate_physical_image,
      ``ExtendibilityPaper.Geometry.RoundSphere.growth_difference_subset_ownColor_supports,
      ``ExtendibilityPaper.Geometry.RoundSphere.exists_coordinate_source_circuit,
      ``ExtendibilityPaper.Geometry.RoundSphere.exists_source_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
