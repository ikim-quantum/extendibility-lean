import ExtendibilityPaper.SectionNine.BridgeSlitRimReference

/-! Lift the meridian calculation into the full-dimensional reference ball.
Away from the axis a vector has a unique unit transverse direction. Keeping
that direction and applying the meridian coordinate gives an ambient smooth
coordinate on an open neighborhood of the entire spherical rim. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "P" => ℝ × E

def axialProfile (v : P) : ℂ := ⟨v.1,‖v.2‖⟩
def meridianData (v : P) : ℝ × ℝ := meridian (axialProfile v)
def radialData (v : P) : ℝ × ℝ := (v.1,‖v.2‖-1)
def inverseData (v : P) : ℂ := meridianInv (radialData v)

def ambientRead (v : P) : P :=
  ((meridianData v).1, ((1+(meridianData v).2)/‖v.2‖) • v.2)
def ambientWrite (v : P) : P := ((inverseData v).re,((inverseData v).im/‖v.2‖) • v.2)

omit [InnerProductSpace ℝ E] in
private theorem profile_ne (v : P) : axialProfile v + Complex.I ≠ 0 := by
  intro e
  have eq := congrArg Complex.im e
  simp [axialProfile] at eq
  linarith [norm_nonneg v.2]

omit [InnerProductSpace ℝ E] in
private theorem inv_ne (v : P) (h : 0 < ‖v.2‖) :
    1-(⟨-(radialData v).2,-(radialData v).1⟩:ℂ) ≠ 0 := by
  intro e
  have eq := congrArg Complex.re e
  simp [radialData] at eq
  exact (norm_pos_iff.mp h) eq

private theorem norm_rescale (z : E) (hz : 0 < ‖z‖) {l : ℝ} (hl : 0 ≤ l) :
    ‖(l/‖z‖) • z‖ = l := by
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hl hz.le),div_mul_cancel₀ _ hz.ne']

private theorem smooth_axialProfile {v : P} (h : 0 < ‖v.2‖) : ContDiffAt ℝ ∞ axialProfile v := by
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v
    (contDiffAt_fst.prodMk (contDiffAt_snd.norm ℝ (norm_pos_iff.mp h)))

theorem smooth_ambientRead {v : P} (h : 0 < ‖v.2‖) : ContDiffAt ℝ ∞ ambientRead v := by
  have md : ContDiffAt ℝ ∞ meridianData v := (smooth_meridian (profile_ne v)).comp v (smooth_axialProfile h)
  have nd := contDiffAt_snd.norm ℝ (norm_pos_iff.mp h) (n := ∞)
  exact (contDiffAt_fst.comp v md).prodMk
    (((contDiffAt_const.add (contDiffAt_snd.comp v md)).div nd h.ne').smul contDiffAt_snd)

theorem smooth_ambientWrite {v : P} (h : 0 < ‖v.2‖) : ContDiffAt ℝ ∞ ambientWrite v := by
  have nd : ContDiffAt ℝ ∞ (fun y : P => ‖y.2‖) v :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp h)
  have inv : ContDiffAt ℝ ∞ inverseData v := (smooth_meridianInv (inv_ne v h)).comp v
    (contDiffAt_fst.prodMk (nd.sub contDiffAt_const))
  exact (Complex.reCLM.contDiff.contDiffAt.comp v inv).prodMk
    (((Complex.imCLM.contDiff.contDiffAt.comp v inv).div nd h.ne').smul contDiffAt_snd)

private theorem norm_read {v : P} (h : 0 < ‖v.2‖) (l : 0 ≤ 1+(meridianData v).2) :
    ‖(ambientRead v).2‖ = 1+(meridianData v).2 := norm_rescale _ h l

private theorem norm_write {v : P} (h : 0 < ‖v.2‖) (l : 0 ≤ (inverseData v).im) :
    ‖(ambientWrite v).2‖ = (inverseData v).im := norm_rescale _ h l

private theorem inverseData_read {v : P} (h : 0 < ‖v.2‖) (l : 0 < 1+(meridianData v).2) :
    inverseData (ambientRead v) = axialProfile v := by
  have data : radialData (ambientRead v) = meridianData v := Prod.ext rfl (by
    change ‖(ambientRead v).2‖ - 1 = _; rw [norm_read h l.le]; ring)
  unfold inverseData
  rw [data]
  exact meridianInv_meridian (profile_ne v)

private theorem meridianData_write {v : P} (h : 0 < ‖v.2‖) (l : 0 < (inverseData v).im) :
    meridianData (ambientWrite v) = radialData v := by
  have eq : axialProfile (ambientWrite v) = inverseData v := Complex.ext rfl (norm_write h l.le)
  unfold meridianData
  rw [eq]
  exact meridian_meridianInv (inv_ne v h)

theorem write_read {v : P} (h : 0 < ‖v.2‖) (l : 0 < 1+(meridianData v).2) :
    ambientWrite (ambientRead v) = v := by
  have e := inverseData_read h l
  refine Prod.ext (congrArg Complex.re e) ?_
  change ((inverseData (ambientRead v)).im / ‖(ambientRead v).2‖) •
    (((1+(meridianData v).2)/‖v.2‖) • v.2) = v.2
  rw [e,norm_read h l.le,smul_smul]
  change (‖v.2‖ / _ * (_ / ‖v.2‖)) • v.2 = _
  rw [show ‖v.2‖/(1+(meridianData v).2)*((1+(meridianData v).2)/‖v.2‖)=1 by field_simp,one_smul]

theorem read_write {v : P} (h : 0 < ‖v.2‖) (l : 0 < (inverseData v).im) :
    ambientRead (ambientWrite v) = v := by
  have e := meridianData_write h l
  refine Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) e) ?_
  change ((1+(meridianData (ambientWrite v)).2) / ‖(ambientWrite v).2‖) •
    (((inverseData v).im / ‖v.2‖) • v.2) = v.2
  rw [e,norm_write h l.le,smul_smul]
  change ((1+(‖v.2‖-1)) / _ * (_ / ‖v.2‖)) • v.2 = _
  rw [show (1+(‖v.2‖-1))/(inverseData v).im*((inverseData v).im/‖v.2‖)=1 by field_simp; ring,one_smul]

theorem read_at_rim {v : P} (zero : v.1 = 0) (unit : ‖v.2‖ = 1) : ambientRead v = v := by
  have q : axialProfile v = Complex.I := Complex.ext zero unit
  have md : meridianData v = (0,0) := by simp [meridianData,q,meridian,cayley]
  apply Prod.ext
  · simpa only [ambientRead,md] using zero.symm
  · simp [ambientRead,md,unit]

def readDomain : Set P := {v | 0 < ‖v.2‖ ∧ 0 < 1+(meridianData v).2}
def writeDomain : Set P := {v | 0 < ‖v.2‖ ∧ 0 < (inverseData v).im}

theorem isOpen_readDomain : IsOpen (readDomain : Set P) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have nd : Continuous (fun z : P => ‖z.2‖) := continuous_snd.norm
  have md := (smooth_meridian (profile_ne v)).comp v (smooth_axialProfile hv.1)
  have hc : ContinuousAt (fun z : P => 1+(meridianData z).2) v :=
    continuousAt_const.add (continuous_snd.continuousAt.comp md.continuousAt)
  exact Filter.inter_mem (nd.continuousAt.eventually_const_lt hv.1) (hc.eventually_const_lt hv.2)

omit [InnerProductSpace ℝ E] in
theorem isOpen_writeDomain : IsOpen (writeDomain : Set P) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have nd : Continuous (fun z : P => ‖z.2‖) := continuous_snd.norm
  have rd : Continuous (radialData : P → ℝ × ℝ) := continuous_fst.prodMk (nd.sub continuous_const)
  have hc : ContinuousAt (fun z : P => (inverseData z).im) v :=
    Complex.continuous_im.continuousAt.comp ((smooth_meridianInv (inv_ne v hv.1)).continuousAt.comp rd.continuousAt)
  exact Filter.inter_mem (nd.continuousAt.eventually_const_lt hv.1) (hc.eventually_const_lt hv.2)

private theorem maps_read {v : P} (hv : v ∈ readDomain) : ambientRead v ∈ writeDomain := by
  refine ⟨by rw [norm_read hv.1 hv.2.le]; exact hv.2,?_⟩
  rw [inverseData_read hv.1 hv.2]
  exact hv.1

private theorem maps_write {v : P} (hv : v ∈ writeDomain) : ambientWrite v ∈ readDomain := by
  refine ⟨by rw [norm_write hv.1 hv.2.le]; exact hv.2,?_⟩
  rw [meridianData_write hv.1 hv.2]
  change 0 < 1+(‖v.2‖-1)
  linarith [hv.1]

/-- A single ambient chart covers the full rim, with its ordinary smooth
structure on the uncut ball. -/
def ambientChart : OpenPartialHomeomorph P P where
  toFun := ambientRead
  invFun := ambientWrite
  source := readDomain
  target := writeDomain
  map_source' := fun _ => maps_read
  map_target' := fun _ => maps_write
  left_inv' := fun _ h => write_read h.1 h.2
  right_inv' := fun _ h => read_write h.1 h.2
  open_source := isOpen_readDomain
  open_target := isOpen_writeDomain
  continuousOn_toFun := fun _ h => (smooth_ambientRead h.1).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ h => (smooth_ambientWrite h.1).continuousAt.continuousWithinAt

theorem rim_mem_chart {v : P} (hu : v.1 = 0) (hr : ‖v.2‖ = 1) :
    v ∈ (ambientChart : OpenPartialHomeomorph P P).source := by
  have q : axialProfile v = Complex.I := Complex.ext hu hr
  refine ⟨by rw [hr]; norm_num,?_⟩
  simp [meridianData,q,meridian,cayley]

omit [InnerProductSpace ℝ E] in
/-- The rim-normal coordinate is inward on the physical unit ball. -/
theorem unitBall_iff_inward (v : P) :
    v.1^2+‖v.2‖^2 ≤ 1 ↔ 0 ≤ (meridianData v).2 := by
  change _ ↔ 0 ≤ -(cayley (axialProfile v)).re
  rw [cayley_re,neg_nonneg,div_le_iff₀ (Complex.normSq_pos.mpr (profile_ne v)),zero_mul]
  change _ ↔ v.1^2+‖v.2‖^2-1 ≤ 0
  constructor <;> intro h <;> linarith

end ExtendibilityPaper.SectionNine.BridgeSlitRim

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSlitRim.ambientChart,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.rim_mem_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.unitBall_iff_inward,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_ambientRead,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_ambientWrite] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

