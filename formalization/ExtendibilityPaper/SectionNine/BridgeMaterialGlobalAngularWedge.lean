import ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration

/-! One readout of a transverse material cut along its whole rim.

The physical side is a collar of the rim in angular coordinates `(v, z)`:
`v` is the value of an angular chart of the boundary of the bridge in a
Euclidean space `E`, so its direction `v / ‖v‖` is the angular coordinate
along the rim and its norm is a radial parameter, and `z ≤ 0` is minus the
depth below the boundary. The cut is a function of the radius alone,
`k v = κ ‖v‖`, with `κ` an open partial homeomorphism of the line whose
source consists of positive radii. The material is `z ≤ 0`, the tube is
`k v ≤ z ≤ 0` and the end is `z ≤ min 0 (k v)`.

The reference side is the rim of the round reference in its ordinary rim
coordinates `(x, u)`: `x` is the coordinate across the cutting face, the
direction `u / ‖u‖` is the angular coordinate and `1 - ‖u‖` is minus the
inward distance.

`angularChart` is the open partial homeomorphism

  `(x, u) ↦ (κ⁻¹ (1 - ‖u‖ - x) • u / ‖u‖, 1 - ‖u‖)`

with inverse `(v, z) ↦ (z - κ ‖v‖, (1 - z) • v / ‖v‖)`. It keeps the angular
coordinate and the depth, and reads the coordinate across the face as
`z - k`. Its source and target contain the whole rim. It is smooth with
smooth inverse when `κ` is. No linear frame along the rim and no chart of
the sphere of directions enters: the scalings of the three coordinates are
the same around the rim.

It maps the ball side onto the material, the side `x ≥ 0` onto the tube,
the side `x ≤ 0` onto the end and the cutting face onto the cut. On the two
sheets of the slit it gives the readings `tubeRead` and `endRead`, which
agree exactly on the glued ray and cover the two wedges.

Compatibility. The chart commutes with every linear isometry of `E`, so a
turn of the angular chart turns the readout. A reparametrization of the
radius which matches the two cut functions changes the readout by that
reparametrization of the radius and nothing else. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half plus minus foldPoint)
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
open ExtendibilityPaper.SectionNine.BridgeMaterialWedgeCalibration (minus_foldPoint_of_nonpos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cut function of a radial profile. -/
def radialCut (κ : ℝ → ℝ) (v : E) : ℝ := κ ‖v‖

/-- The value across the cut read from the reference coordinates. -/
def cutLevel (c : ℝ × E) : ℝ := (1 - ‖c.2‖) - c.1

/-- The readout from the rim coordinates of the reference to the angular
collar coordinates of the cut. -/
def angularRead (κ : OpenPartialHomeomorph ℝ ℝ) (c : ℝ × E) : E × ℝ :=
  ((κ.symm (cutLevel c) / ‖c.2‖) • c.2,1 - ‖c.2‖)

/-- The inverse readout. -/
def angularWrite (κ : OpenPartialHomeomorph ℝ ℝ) (y : E × ℝ) : ℝ × E :=
  (y.2 - κ ‖y.1‖,((1 - y.2) / ‖y.1‖) • y.1)

/-- The domain of the readout in the reference. -/
def readDomain (κ : OpenPartialHomeomorph ℝ ℝ) : Set (ℝ × E) :=
  {c | c.2 ≠ 0 ∧ cutLevel c ∈ κ.target}

/-- The domain of the inverse readout in the collar. -/
def writeDomain (κ : OpenPartialHomeomorph ℝ ℝ) : Set (E × ℝ) :=
  {y | ‖y.1‖ ∈ κ.source ∧ y.2 < 1}

variable {κ : OpenPartialHomeomorph ℝ ℝ}

theorem norm_div_smul {u : E} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) : ‖(r / ‖u‖) • u‖ = r := by
  have pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr pos.le),div_mul_cancel₀ _ pos.ne']

omit [InnerProductSpace ℝ E] in
theorem continuous_cutLevel : Continuous (cutLevel : ℝ × E → ℝ) :=
  (continuous_const.sub continuous_snd.norm).sub continuous_fst

omit [InnerProductSpace ℝ E] in
theorem isOpen_readDomain (κ : OpenPartialHomeomorph ℝ ℝ) : IsOpen (readDomain κ : Set (ℝ × E)) :=
  (isOpen_ne.preimage continuous_snd).inter (κ.open_target.preimage continuous_cutLevel)

omit [InnerProductSpace ℝ E] in
theorem isOpen_writeDomain (κ : OpenPartialHomeomorph ℝ ℝ) :
    IsOpen (writeDomain κ : Set (E × ℝ)) :=
  (κ.open_source.preimage continuous_fst.norm).inter (isOpen_lt continuous_snd continuous_const)

/-- The radius of the readout. -/
theorem norm_angularRead_fst (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    ‖(angularRead κ c).1‖ = κ.symm (cutLevel c) :=
  norm_div_smul hc.1 (le_of_lt (pos (κ.map_target hc.2)))

theorem angularRead_snd (c : ℝ × E) : (angularRead κ c).2 = 1 - ‖c.2‖ := rfl

/-- The cut function at the readout is the depth minus the coordinate
across the face. -/
theorem radialCut_angularRead (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    radialCut κ (angularRead κ c).1 = (1 - ‖c.2‖) - c.1 := by
  rw [radialCut,norm_angularRead_fst pos hc]
  exact κ.right_inv hc.2

theorem angularRead_mem (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    angularRead κ c ∈ writeDomain κ := by
  refine ⟨?_,?_⟩
  · rw [norm_angularRead_fst pos hc]
    exact κ.map_target hc.2
  · change 1 - ‖c.2‖ < 1
    linarith [norm_pos_iff.mpr hc.1]

theorem angularWrite_mem (pos : κ.source ⊆ Ioi 0) {y : E × ℝ} (hy : y ∈ writeDomain κ) :
    angularWrite κ y ∈ readDomain κ := by
  have R : 0 < ‖y.1‖ := pos hy.1
  have ne : y.1 ≠ 0 := norm_pos_iff.mp R
  have nu : ‖(angularWrite κ y).2‖ = 1 - y.2 := norm_div_smul ne (by linarith [hy.2])
  refine ⟨?_,?_⟩
  · intro h
    rw [h,norm_zero] at nu
    linarith [hy.2]
  · change (1 - ‖(angularWrite κ y).2‖) - (y.2 - κ ‖y.1‖) ∈ κ.target
    rw [nu]
    have : 1 - (1 - y.2) - (y.2 - κ ‖y.1‖) = κ ‖y.1‖ := by ring
    rw [this]
    exact κ.map_source hy.1

theorem angularWrite_angularRead (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    angularWrite κ (angularRead κ c) = c := by
  have r := norm_angularRead_fst pos hc
  have rpos : 0 < κ.symm (cutLevel c) := pos (κ.map_target hc.2)
  have upos : 0 < ‖c.2‖ := norm_pos_iff.mpr hc.1
  apply Prod.ext
  · change (1 - ‖c.2‖) - κ ‖(angularRead κ c).1‖ = c.1
    rw [r,κ.right_inv hc.2,cutLevel]
    ring
  · change ((1 - (1 - ‖c.2‖)) / ‖(angularRead κ c).1‖) • ((κ.symm (cutLevel c) / ‖c.2‖) • c.2) = c.2
    rw [r,smul_smul]
    have : (1 - (1 - ‖c.2‖)) / κ.symm (cutLevel c) * (κ.symm (cutLevel c) / ‖c.2‖) = 1 := by
      field_simp
      ring
    rw [this,one_smul]

theorem angularRead_angularWrite (pos : κ.source ⊆ Ioi 0) {y : E × ℝ} (hy : y ∈ writeDomain κ) :
    angularRead κ (angularWrite κ y) = y := by
  have R : 0 < ‖y.1‖ := pos hy.1
  have ne : y.1 ≠ 0 := norm_pos_iff.mp R
  have nu : ‖(angularWrite κ y).2‖ = 1 - y.2 := norm_div_smul ne (by linarith [hy.2])
  have level : cutLevel (angularWrite κ y) = κ ‖y.1‖ := by
    change (1 - ‖(angularWrite κ y).2‖) - (y.2 - κ ‖y.1‖) = _
    rw [nu]
    ring
  apply Prod.ext
  · change (κ.symm (cutLevel (angularWrite κ y)) / ‖(angularWrite κ y).2‖) •
      (((1 - y.2) / ‖y.1‖) • y.1) = y.1
    rw [level,κ.left_inv hy.1,nu,smul_smul]
    have : ‖y.1‖ / (1 - y.2) * ((1 - y.2) / ‖y.1‖) = 1 := by
      have : (1:ℝ) - y.2 ≠ 0 := by linarith [hy.2]
      field_simp
    rw [this,one_smul]
  · change 1 - ‖(angularWrite κ y).2‖ = y.2
    rw [nu]
    ring

/-- The readout along the whole rim as an open partial homeomorphism. -/
def angularChart (κ : OpenPartialHomeomorph ℝ ℝ) (pos : κ.source ⊆ Ioi 0) :
    OpenPartialHomeomorph (ℝ × E) (E × ℝ) where
  toFun := angularRead κ
  invFun := angularWrite κ
  source := readDomain κ
  target := writeDomain κ
  map_source' := fun _ h => angularRead_mem pos h
  map_target' := fun _ h => angularWrite_mem pos h
  left_inv' := fun _ h => angularWrite_angularRead pos h
  right_inv' := fun _ h => angularRead_angularWrite pos h
  open_source := isOpen_readDomain κ
  open_target := isOpen_writeDomain κ
  continuousOn_toFun := by
    have level : ContinuousOn (fun c : ℝ × E => κ.symm (cutLevel c)) (readDomain κ) :=
      κ.continuousOn_symm.comp continuous_cutLevel.continuousOn (fun c hc => hc.2)
    have norm : ContinuousOn (fun c : ℝ × E => ‖c.2‖) (readDomain κ) :=
      continuous_snd.norm.continuousOn
    exact ((level.div norm (fun c hc => norm_ne_zero_iff.mpr hc.1)).smul
      continuous_snd.continuousOn).prodMk (continuousOn_const.sub norm)
  continuousOn_invFun := by
    have norm : ContinuousOn (fun y : E × ℝ => ‖y.1‖) (writeDomain κ) :=
      continuous_fst.norm.continuousOn
    have cut : ContinuousOn (fun y : E × ℝ => κ ‖y.1‖) (writeDomain κ) :=
      κ.continuousOn.comp norm (fun y hy => hy.1)
    exact (continuous_snd.continuousOn.sub cut).prodMk
      (((continuousOn_const.sub continuous_snd.continuousOn).div norm
        (fun y hy => (pos hy.1 : 0 < ‖y.1‖).ne')).smul continuous_fst.continuousOn)

theorem angularChart_apply (pos : κ.source ⊆ Ioi 0) (c : ℝ × E) :
    angularChart κ pos c = angularRead κ c := rfl

theorem angularChart_symm_apply (pos : κ.source ⊆ Ioi 0) (y : E × ℝ) :
    (angularChart κ pos).symm y = angularWrite κ y := rfl

/-! ### Smoothness -/

theorem contDiffAt_angularRead (sκ : ContDiffOn ℝ ∞ κ.symm κ.target) {c : ℝ × E}
    (hc : c ∈ readDomain κ) : ContDiffAt ℝ ∞ (angularRead κ) c := by
  have norm : ContDiffAt ℝ ∞ (fun c : ℝ × E => ‖c.2‖) c := contDiffAt_snd.norm ℝ hc.1
  have level : ContDiffAt ℝ ∞ (cutLevel : ℝ × E → ℝ) c :=
    (contDiffAt_const.sub norm).sub contDiffAt_fst
  have inv : ContDiffAt ℝ ∞ (fun c : ℝ × E => κ.symm (cutLevel c)) c :=
    ContDiffAt.comp c (sκ.contDiffAt (κ.open_target.mem_nhds hc.2)) level
  exact ((inv.div norm (norm_ne_zero_iff.mpr hc.1)).smul contDiffAt_snd).prodMk
    (contDiffAt_const.sub norm)

theorem contDiffAt_angularWrite (pos : κ.source ⊆ Ioi 0) (sκ : ContDiffOn ℝ ∞ κ κ.source)
    {y : E × ℝ} (hy : y ∈ writeDomain κ) : ContDiffAt ℝ ∞ (angularWrite κ) y := by
  have R : 0 < ‖y.1‖ := pos hy.1
  have norm : ContDiffAt ℝ ∞ (fun y : E × ℝ => ‖y.1‖) y :=
    contDiffAt_fst.norm ℝ (norm_pos_iff.mp R)
  have cut : ContDiffAt ℝ ∞ (fun y : E × ℝ => κ ‖y.1‖) y :=
    ContDiffAt.comp y (sκ.contDiffAt (κ.open_source.mem_nhds hy.1)) norm
  exact (contDiffAt_snd.sub cut).prodMk
    (((contDiffAt_const.sub contDiffAt_snd).div norm R.ne').smul contDiffAt_fst)

/-! ### The pieces -/

/-- The readout maps the ball side onto the material and the two sides of
the cutting face onto the two wedges of the cut, along the whole rim. -/
theorem angularRead_mem_iff (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    (angularRead κ c ∈ (material : Set (E × ℝ)) ↔ 1 ≤ ‖c.2‖) ∧
    (angularRead κ c ∈ recutTube (radialCut κ) ↔ 0 ≤ c.1 ∧ 1 ≤ ‖c.2‖) ∧
    (angularRead κ c ∈ recutEnd (radialCut κ) ↔ c.1 ≤ 0 ∧ 1 ≤ ‖c.2‖) ∧
    (angularRead κ c ∈ recutFace (radialCut κ) ↔ c.1 = 0 ∧ 1 ≤ ‖c.2‖) := by
  have cut := radialCut_angularRead pos hc
  refine ⟨?_,?_,?_,?_⟩
  · change 1 - ‖c.2‖ ≤ 0 ↔ _
    constructor <;> intro h <;> linarith
  · change (radialCut κ (angularRead κ c).1 ≤ 1 - ‖c.2‖ ∧ 1 - ‖c.2‖ ≤ 0) ↔ _
    rw [cut]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · change (1 - ‖c.2‖ ≤ 0 ∧ 1 - ‖c.2‖ ≤ radialCut κ (angularRead κ c).1) ↔ _
    rw [cut]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · change (1 - ‖c.2‖ = radialCut κ (angularRead κ c).1 ∧ 1 - ‖c.2‖ ≤ 0) ↔ _
    rw [cut]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The readout keeps the angular coordinate. -/
theorem direction_angularRead (pos : κ.source ⊆ Ioi 0) {c : ℝ × E} (hc : c ∈ readDomain κ) :
    ‖(angularRead κ c).1‖⁻¹ • (angularRead κ c).1 = ‖c.2‖⁻¹ • c.2 := by
  have rpos : 0 < κ.symm (cutLevel c) := pos (κ.map_target hc.2)
  rw [norm_angularRead_fst pos hc]
  change (κ.symm (cutLevel c))⁻¹ • ((κ.symm (cutLevel c) / ‖c.2‖) • c.2) = _
  rw [smul_smul]
  congr 1
  field_simp

/-- At a point of the rim the readout is the point of the rim of the cut
with the same angular coordinate. -/
theorem angularRead_rim {R₀ : ℝ} (hR : R₀ ∈ κ.source) (zero : κ R₀ = 0) {c : ℝ × E}
    (across : c.1 = 0) (unit : ‖c.2‖ = 1) :
    c ∈ readDomain κ ∧ angularRead κ c = (R₀ • c.2,0) := by
  have level : cutLevel c = 0 := by rw [cutLevel,across,unit]; ring
  have inv : κ.symm 0 = R₀ := by rw [←zero]; exact κ.left_inv hR
  have ne : c.2 ≠ 0 := by
    intro h
    rw [h,norm_zero] at unit
    norm_num at unit
  refine ⟨⟨ne,by rw [level,←zero]; exact κ.map_source hR⟩,?_⟩
  rw [angularRead,level,inv,unit,div_one,sub_self]

/-! ### Compatibility -/

/-- A turn of the angular coordinate turns the readout. -/
theorem angularRead_isometry (O : E ≃ₗᵢ[ℝ] E) (c : ℝ × E) :
    angularRead κ (c.1,O c.2) = (O (angularRead κ c).1,(angularRead κ c).2) := by
  simp only [angularRead,cutLevel,O.norm_map,map_smul]

theorem mem_readDomain_isometry (O : E ≃ₗᵢ[ℝ] E) (c : ℝ × E) :
    (c.1,O c.2) ∈ readDomain κ ↔ c ∈ readDomain κ := by
  simp only [readDomain,cutLevel,mem_ofPred_eq,O.norm_map,ne_eq,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- Two radial parameters of the same cut. If `μ` maps the radii of the
first onto radii of the second with the same cut value, the two readouts
have the same angular coordinate and depth, and their radii are related by
`μ`. -/
theorem angularRead_reparametrize {κ' : OpenPartialHomeomorph ℝ ℝ} (pos : κ.source ⊆ Ioi 0)
    {μ : ℝ → ℝ} (match_ : ∀ r ∈ κ.source, μ r ∈ κ'.source ∧ κ' (μ r) = κ r) {c : ℝ × E}
    (hc : c ∈ readDomain κ) :
    c ∈ readDomain κ' ∧
      angularRead κ' c =
        ((μ ‖(angularRead κ c).1‖ / ‖(angularRead κ c).1‖) • (angularRead κ c).1,
          (angularRead κ c).2) := by
  have src := κ.map_target hc.2
  obtain ⟨msrc,mval⟩ := match_ _ src
  have level : κ' (μ (κ.symm (cutLevel c))) = cutLevel c := mval.trans (κ.right_inv hc.2)
  have inv : κ'.symm (cutLevel c) = μ (κ.symm (cutLevel c)) := by
    have := κ'.left_inv msrc
    rwa [level] at this
  have rpos : 0 < κ.symm (cutLevel c) := pos src
  have upos : 0 < ‖c.2‖ := norm_pos_iff.mpr hc.1
  refine ⟨⟨hc.1,by rw [←level]; exact κ'.map_source msrc⟩,?_⟩
  rw [norm_angularRead_fst pos hc]
  apply Prod.ext
  · change (κ'.symm (cutLevel c) / ‖c.2‖) • c.2 =
      (μ (κ.symm (cutLevel c)) / κ.symm (cutLevel c)) • ((κ.symm (cutLevel c) / ‖c.2‖) • c.2)
    rw [inv,smul_smul]
    congr 1
    field_simp
  · rfl

/-! ### The two sheets -/

/-- The point of the reference with angular coordinate `θ` and square-root
coordinates `z`. -/
def rimPlace (θ : E) (z : Half) : ℝ × E := (z.1,(1 + z.2.val) • θ)

theorem norm_rimPlace {θ : E} (unit : ‖θ‖ = 1) (z : Half) : ‖(rimPlace θ z).2‖ = 1 + z.2.val := by
  have y0 : (0:ℝ) ≤ z.2.val := z.2.property
  change ‖(1 + z.2.val) • θ‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by linarith),unit,mul_one]

theorem cutLevel_rimPlace {θ : E} (unit : ‖θ‖ = 1) (z : Half) :
    cutLevel (rimPlace θ z) = -z.2.val - z.1 := by
  rw [cutLevel,norm_rimPlace unit]
  change 1 - (1 + z.2.val) - z.1 = _
  ring

theorem rimPlace_mem_iff {θ : E} (unit : ‖θ‖ = 1) (z : Half) :
    rimPlace θ z ∈ readDomain κ ↔ -z.2.val - z.1 ∈ κ.target := by
  have y0 : (0:ℝ) ≤ z.2.val := z.2.property
  have ne : (rimPlace θ z).2 ≠ 0 := by
    intro h
    have n := norm_rimPlace unit z
    rw [h,norm_zero] at n
    linarith
  rw [←cutLevel_rimPlace unit z]
  exact ⟨fun h => h.2,fun h => ⟨ne,h⟩⟩

/-- The readout of a point of the reference in rim coordinates. -/
theorem angularRead_rimPlace {θ : E} (unit : ‖θ‖ = 1) (z : Half) :
    angularRead κ (rimPlace θ z) = (κ.symm (-z.2.val - z.1) • θ,-z.2.val) := by
  have y0 : (0:ℝ) ≤ z.2.val := z.2.property
  rw [angularRead,cutLevel_rimPlace unit,norm_rimPlace unit]
  apply Prod.ext
  · change (κ.symm (-z.2.val - z.1) / (1 + z.2.val)) • ((1 + z.2.val) • θ) = _
    rw [smul_smul,div_mul_cancel₀ _ (by linarith : (1:ℝ) + z.2.val ≠ 0)]
  · change 1 - (1 + z.2.val) = -z.2.val
    ring

/-- The reading of the sheet of the middle disk. -/
def tubeRead (κ : OpenPartialHomeomorph ℝ ℝ) (θ : E) (q : Half) : E × ℝ :=
  angularRead κ (rimPlace θ (plus q))

/-- The reading of the sheet of the end. -/
def endRead (κ : OpenPartialHomeomorph ℝ ℝ) (θ : E) (q : Half) : E × ℝ :=
  angularRead κ (rimPlace θ (minus q))

/-- A point of the reference in rim coordinates is read into the material
at its inward distance, in the tube exactly when its coordinate across the
face is nonnegative and in the end exactly when it is nonpositive. -/
theorem angularRead_rimPlace_mem_iff (pos : κ.source ⊆ Ioi 0) {θ : E} (unit : ‖θ‖ = 1)
    {z : Half} (hz : rimPlace θ z ∈ readDomain κ) :
    angularRead κ (rimPlace θ z) ∈ (material : Set (E × ℝ)) ∧
    (angularRead κ (rimPlace θ z) ∈ recutTube (radialCut κ) ↔ 0 ≤ z.1) ∧
    (angularRead κ (rimPlace θ z) ∈ recutEnd (radialCut κ) ↔ z.1 ≤ 0) ∧
    (angularRead κ (rimPlace θ z) ∈ recutFace (radialCut κ) ↔ z.1 = 0) := by
  have y0 : (0:ℝ) ≤ z.2.val := z.2.property
  have big : 1 ≤ ‖(rimPlace θ z).2‖ := by
    rw [norm_rimPlace unit]
    linarith
  obtain ⟨m,t,e,f⟩ := angularRead_mem_iff pos hz
  exact ⟨m.mpr big,t.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩,
    e.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩,f.trans ⟨fun h => h.1,fun h => ⟨h,big⟩⟩⟩

/-- The two sheets are read into the two wedges, and a point of the sheet of
the middle disk and a point of the sheet of the end have the same reading
exactly when they are the same point of the glued ray with the same
angular coordinate. -/
theorem tubeRead_endRead (pos : κ.source ⊆ Ioi 0) {θ θ' : E} (unit : ‖θ‖ = 1)
    (unit' : ‖θ'‖ = 1) {q q' : Half} (hq : rimPlace θ (plus q) ∈ readDomain κ)
    (hq' : rimPlace θ' (minus q') ∈ readDomain κ) :
    tubeRead κ θ q ∈ recutTube (radialCut κ) ∧ endRead κ θ' q' ∈ recutEnd (radialCut κ) ∧
      (tubeRead κ θ q = endRead κ θ' q' ↔ θ = θ' ∧ q = q' ∧ q.2.val = 0 ∧ q.1 ≤ 0) := by
  refine ⟨(angularRead_rimPlace_mem_iff pos unit hq).2.1.mpr (plus_fst_nonneg q),
    (angularRead_rimPlace_mem_iff pos unit' hq').2.2.1.mpr (minus_fst_nonpos q'),?_⟩
  constructor
  · intro eq
    have place : rimPlace θ (plus q) = rimPlace θ' (minus q') := by
      rw [←angularWrite_angularRead pos hq,←angularWrite_angularRead pos hq']
      exact congrArg (angularWrite κ) eq
    have x : (plus q).1 = (minus q').1 := congrArg (fun c : ℝ × E => c.1) place
    have zero : (plus q).1 = 0 := le_antisymm (x ▸ minus_fst_nonpos q') (plus_fst_nonneg q)
    have zero' : (minus q').1 = 0 := x ▸ zero
    obtain ⟨flat,neg⟩ := ray_of_plus_fst_eq_zero zero
    have n := congrArg (fun c : ℝ × E => ‖c.2‖) place
    simp only [norm_rimPlace unit,norm_rimPlace unit'] at n
    have depth : (plus q).2.val = (minus q').2.val := by linarith
    have root : plus q = minus q' := Prod.ext x (Subtype.ext depth)
    have fold := congrArg foldPoint root
    rw [foldPoint_plus,foldPoint_minus] at fold
    have y0 : (0:ℝ) ≤ (plus q).2.val := (plus q).2.property
    have dir := congrArg (fun c : ℝ × E => c.2) place
    change (1 + (plus q).2.val) • θ = (1 + (minus q').2.val) • θ' at dir
    rw [←depth] at dir
    exact ⟨smul_right_injective E (by linarith : (1:ℝ) + (plus q).2.val ≠ 0) dir,fold,flat,neg⟩
  · rintro ⟨rfl,rfl,flat,neg⟩
    have shape : q = (q.1,⟨0,le_refl (0:ℝ)⟩) := Prod.ext rfl (Subtype.ext flat)
    rw [tubeRead,endRead,shape,plus_eq_minus_of_nonpos _ neg]

/-- Every point of the tube wedge in the collar is the reading of a point of
the sheet of the middle disk. -/
theorem exists_tubeRead (pos : κ.source ⊆ Ioi 0) {y : E × ℝ} (hy : y ∈ writeDomain κ)
    (tube : y ∈ recutTube (radialCut κ)) :
    ∃ (θ : E) (q : Half), ‖θ‖ = 1 ∧ rimPlace θ (plus q) ∈ readDomain κ ∧ tubeRead κ θ q = y := by
  have R : 0 < ‖y.1‖ := pos hy.1
  have across : 0 ≤ y.2 - κ ‖y.1‖ := sub_nonneg.mpr tube.1
  have depth : (0:ℝ) ≤ -y.2 := neg_nonneg.mpr tube.2
  have unit : ‖‖y.1‖⁻¹ • y.1‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ R.ne']
  have place : rimPlace (‖y.1‖⁻¹ • y.1) ((y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) : Half) =
      angularWrite κ y := by
    apply Prod.ext
    · rfl
    change (1 + -y.2) • (‖y.1‖⁻¹ • y.1) = ((1 - y.2) / ‖y.1‖) • y.1
    rw [smul_smul,div_eq_mul_inv,sub_eq_add_neg]
  have root : plus (foldPoint ((y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) : Half)) =
      (y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) := plus_foldPoint across
  refine ⟨‖y.1‖⁻¹ • y.1,foldPoint (y.2 - κ ‖y.1‖,⟨-y.2,depth⟩),unit,?_,?_⟩
  · rw [root,place]
    exact angularWrite_mem pos hy
  · rw [tubeRead,root,place]
    exact angularRead_angularWrite pos hy

/-- Every point of the end wedge in the collar is the reading of a point of
the sheet of the end. -/
theorem exists_endRead (pos : κ.source ⊆ Ioi 0) {y : E × ℝ} (hy : y ∈ writeDomain κ)
    (en : y ∈ recutEnd (radialCut κ)) :
    ∃ (θ : E) (q : Half), ‖θ‖ = 1 ∧ rimPlace θ (minus q) ∈ readDomain κ ∧ endRead κ θ q = y := by
  have R : 0 < ‖y.1‖ := pos hy.1
  have across : y.2 - κ ‖y.1‖ ≤ 0 := sub_nonpos.mpr en.2
  have depth : (0:ℝ) ≤ -y.2 := neg_nonneg.mpr en.1
  have unit : ‖‖y.1‖⁻¹ • y.1‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ R.ne']
  have place : rimPlace (‖y.1‖⁻¹ • y.1) ((y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) : Half) =
      angularWrite κ y := by
    apply Prod.ext
    · rfl
    change (1 + -y.2) • (‖y.1‖⁻¹ • y.1) = ((1 - y.2) / ‖y.1‖) • y.1
    rw [smul_smul,div_eq_mul_inv,sub_eq_add_neg]
  have root : minus (foldPoint ((y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) : Half)) =
      (y.2 - κ ‖y.1‖,⟨-y.2,depth⟩) := minus_foldPoint_of_nonpos across
  refine ⟨‖y.1‖⁻¹ • y.1,foldPoint (y.2 - κ ‖y.1‖,⟨-y.2,depth⟩),unit,?_,?_⟩
  · rw [root,place]
    exact angularWrite_mem pos hy
  · rw [endRead,root,place]
    exact angularRead_angularWrite pos hy

/-- A turn of the angular coordinate turns both readings. -/
theorem tubeRead_isometry (O : E ≃ₗᵢ[ℝ] E) (θ : E) (q : Half) :
    tubeRead κ (O θ) q = (O (tubeRead κ θ q).1,(tubeRead κ θ q).2) ∧
      endRead κ (O θ) q = (O (endRead κ θ q).1,(endRead κ θ q).2) := by
  have turn (z : Half) : rimPlace (O θ) z = ((rimPlace θ z).1,O (rimPlace θ z).2) :=
    Prod.ext rfl (map_smul O _ _).symm
  exact ⟨by rw [tubeRead,turn,angularRead_isometry]; rfl,
    by rw [endRead,turn,angularRead_isometry]; rfl⟩

end ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge
