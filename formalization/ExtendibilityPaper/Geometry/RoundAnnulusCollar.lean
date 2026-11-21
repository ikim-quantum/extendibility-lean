import ExtendibilityPaper.Geometry.RoundAnnulusBoundary

/-! Explicit disjoint inward collars at both boundaries of the round shell. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar

variable (d : ℕ)

def depth (p : Boundary d × EuclideanHalfSpace 1) : ℝ := p.2.val 0

theorem depth_nonneg (p : Boundary d × EuclideanHalfSpace 1) : 0 ≤ depth d p := p.2.property

def half (t : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 (fun _ => t),ht⟩

@[simp] theorem half_val (t : ℝ) (ht : 0 ≤ t) : (half t ht).val 0 = t := rfl

def forward (w : ℝ) (p : Boundary d × EuclideanHalfSpace 1) : Source d :=
  match p.1 with
  | Sum.inl n => (n,projIcc 0 1 zero_le_one (depth d p/w))
  | Sum.inr n => (n,projIcc 0 1 zero_le_one (1-depth d p/w))

def leftBackward (w : ℝ) (hw : 0 ≤ w) (p : Source d) : Boundary d × EuclideanHalfSpace 1 :=
  (Sum.inl p.1,half (w*p.2.val) (mul_nonneg hw p.2.property.1))

def rightBackward (w : ℝ) (hw : 0 ≤ w) (p : Source d) : Boundary d × EuclideanHalfSpace 1 :=
  (Sum.inr p.1,half (w*(1-p.2.val)) (mul_nonneg hw (sub_nonneg.mpr p.2.property.2)))

def backward (w : ℝ) (hw : 0 ≤ w) (p : Source d) : Boundary d × EuclideanHalfSpace 1 :=
  if p.2.val < 1/2 then leftBackward d w hw p else rightBackward d w hw p

def collarTarget (w κ : ℝ) : Set (Source d) :=
  {p | w*p.2.val < κ ∨ w*(1-p.2.val) < κ}

theorem continuous_depth : Continuous (depth d) := by unfold depth; fun_prop

theorem continuous_forward (w : ℝ) : Continuous (forward d w) := by
  let left : RoundBall.Boundary d × EuclideanHalfSpace 1 → Source d := fun p =>
    (p.1,projIcc 0 1 zero_le_one (p.2.val 0/w))
  let right : RoundBall.Boundary d × EuclideanHalfSpace 1 → Source d := fun p =>
    (p.1,projIcc 0 1 zero_le_one (1-p.2.val 0/w))
  have hl : Continuous left := by dsimp only [left]; fun_prop
  have hr : Continuous right := by dsimp only [right]; fun_prop
  have he : forward d w = Sum.elim left right ∘ Homeomorph.sumProdDistrib := by
    funext p
    rcases p with ⟨n,t⟩
    cases n <;> rfl
  rw [he]
  exact (hl.sumElim hr).comp Homeomorph.sumProdDistrib.continuous

theorem continuous_leftBackward (w : ℝ) (hw : 0 ≤ w) : Continuous (leftBackward d w hw) := by
  unfold leftBackward half
  fun_prop

theorem continuous_rightBackward (w : ℝ) (hw : 0 ≤ w) : Continuous (rightBackward d w hw) := by
  unfold rightBackward half
  fun_prop

theorem open_collarTarget (w κ : ℝ) : IsOpen (collarTarget d w κ) :=
  (isOpen_lt (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    continuous_const).union
  (isOpen_lt (continuous_const.mul (continuous_const.sub
    (continuous_subtype_val.comp continuous_snd))) continuous_const)

theorem continuousOn_backward (w κ : ℝ) (hw : 0 ≤ w) (hκ : κ ≤ w/2) :
    ContinuousOn (backward d w hw) (collarTarget d w κ) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  by_cases hl : p.2.val < 1/2
  · apply (continuous_leftBackward d w hw).continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const).mem_nhds hl] with q hq
    exact ite_eq_left hq
  · have hr : 1/2 < p.2.val := by
      rcases hp with hp | hp <;> nlinarith
    apply (continuous_rightBackward d w hw).continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_snd)).mem_nhds hr] with q hq
    exact ite_eq_right (not_lt_of_ge hq.le)

theorem fraction_bounds (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (p : Boundary d × EuclideanHalfSpace 1) (hp : depth d p < κ) :
    0 ≤ depth d p/w ∧ depth d p/w < 1/2 := by
  refine ⟨div_nonneg (depth_nonneg d p) hw.le,(div_lt_iff₀ hw).mpr ?_⟩
  linarith

theorem forward_left_val (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (n : RoundBall.Boundary d) (t : EuclideanHalfSpace 1)
    (hp : depth d (Sum.inl n,t) < κ) :
    (forward d w (Sum.inl n,t)).2.val = t.val 0/w := by
  have hf := fraction_bounds d w κ hw hκ (Sum.inl n,t) hp
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hf.1,by linarith [hf.2]⟩)

theorem forward_right_val (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (n : RoundBall.Boundary d) (t : EuclideanHalfSpace 1)
    (hp : depth d (Sum.inr n,t) < κ) :
    (forward d w (Sum.inr n,t)).2.val = 1-t.val 0/w := by
  have hf := fraction_bounds d w κ hw hκ (Sum.inr n,t) hp
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hf.2],by linarith [hf.1]⟩)

theorem forward_mem_target (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (p : Boundary d × EuclideanHalfSpace 1) (hp : depth d p < κ) :
    forward d w p ∈ collarTarget d w κ := by
  rcases p with ⟨n,t⟩
  cases n with
  | inl n =>
    left
    rw [forward_left_val d w κ hw hκ n t hp,mul_div_cancel₀ _ hw.ne']
    exact hp
  | inr n =>
    right
    rw [forward_right_val d w κ hw hκ n t hp]
    have he : w*(1-(1-t.val 0/w)) = t.val 0 := by field_simp; ring
    rw [he]
    exact hp

theorem backward_mem_source (w κ : ℝ) (hw : 0 ≤ w) (hκ : κ ≤ w/2)
    (p : Source d) (hp : p ∈ collarTarget d w κ) : depth d (backward d w hw p) < κ := by
  unfold backward
  split_ifs with hl
  · change w*p.2.val < κ
    rcases hp with hp | hp
    · exact hp
    · nlinarith
  · change w*(1-p.2.val) < κ
    rcases hp with hp | hp
    · nlinarith
    · exact hp

theorem backward_forward (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (p : Boundary d × EuclideanHalfSpace 1) (hp : depth d p < κ) :
    backward d w hw.le (forward d w p) = p := by
  rcases p with ⟨n,t⟩
  cases n with
  | inl n =>
    have hf := fraction_bounds d w κ hw hκ (Sum.inl n,t) hp
    have hv := forward_left_val d w κ hw hκ n t hp
    rw [backward,ite_eq_left (by rw [hv]; exact hf.2)]
    apply Prod.ext
    · rfl
    · apply EuclideanHalfSpace.ext
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change w*(forward d w (Sum.inl n,t)).2.val = t.val 0
      rw [hv,mul_div_cancel₀ _ hw.ne']
  | inr n =>
    have hf := fraction_bounds d w κ hw hκ (Sum.inr n,t) hp
    have hv := forward_right_val d w κ hw hκ n t hp
    rw [backward,ite_eq_right (by rw [hv]; dsimp only [depth] at hf; linarith [hf.2])]
    apply Prod.ext
    · rfl
    · apply EuclideanHalfSpace.ext
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change w*(1-(forward d w (Sum.inr n,t)).2.val) = t.val 0
      rw [hv]
      field_simp
      ring

theorem forward_backward (w : ℝ) (hw : 0 < w) (p : Source d) :
    forward d w (backward d w hw.le p) = p := by
  unfold backward
  split_ifs
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (projIcc 0 1 zero_le_one (w*p.2.val/w)).val = p.2.val
      rw [mul_div_cancel_left₀ _ hw.ne',projIcc_of_mem zero_le_one p.2.property]
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (projIcc 0 1 zero_le_one (1-w*(1-p.2.val)/w)).val = p.2.val
      rw [mul_div_cancel_left₀ _ hw.ne']
      have he : 1-(1-p.2.val)=p.2.val := by ring
      rw [he,projIcc_of_mem zero_le_one p.2.property]

/-- Both literal inward collar components, disjoint up to any width at most
half the shell thickness. The endpoint κ itself is excluded from the collar. -/
def chart (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2) :
    OpenPartialHomeomorph (Boundary d × EuclideanHalfSpace 1) (Source d) where
  toFun := forward d w
  invFun := backward d w hw.le
  source := {p | depth d p < κ}
  target := collarTarget d w κ
  map_source' := forward_mem_target d w κ hw hκ
  map_target' := backward_mem_source d w κ hw.le hκ
  left_inv' := backward_forward d w κ hw hκ
  right_inv' := fun p _ => forward_backward d w hw p
  open_source := isOpen_lt (continuous_depth d) continuous_const
  open_target := open_collarTarget d w κ
  continuousOn_toFun := (continuous_forward d w).continuousOn
  continuousOn_invFun := continuousOn_backward d w κ hw.le hκ

@[simp] theorem chart_boundary (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2)
    (n : Boundary d) : chart d w κ hw hκ (n,0) = boundaryInclusion d n := by
  have hz : (0 : EuclideanHalfSpace 1).val 0 = 0 := rfl
  cases n <;> simp [chart,forward,depth,boundaryInclusion,outerInclusion,innerInclusion,hz]

section Smooth
variable [NeZero d]

def boundaryProjection : Boundary d → RoundBall.Boundary d := Sum.elim id id
def endpoint : Boundary d → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
def inwardSign : Boundary d → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem contMDiff_boundaryProjection :
    ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (boundaryProjection d) :=
  contMDiff_id.sumElim contMDiff_id

theorem contMDiff_endpoint : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (endpoint d) :=
  contMDiff_const.sumElim contMDiff_const

theorem contMDiff_inwardSign : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (inwardSign d) :=
  contMDiff_const.sumElim contMDiff_const

theorem contMDiff_depth : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (depth d) :=
  ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
    (𝓡∂ 1).contMDiff).comp contMDiff_snd

def fraction (w : ℝ) (p : Boundary d × EuclideanHalfSpace 1) : ℝ :=
  endpoint d p.1 + inwardSign d p.1*(depth d p/w)

theorem contMDiff_fraction (w : ℝ) :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (fraction d w) :=
  ((contMDiff_endpoint d).comp contMDiff_fst).add
    (((contMDiff_inwardSign d).comp contMDiff_fst).mul ((contMDiff_depth d).div_const w))

omit [NeZero d] in
theorem forward_eq_fraction (w : ℝ) (p : Boundary d × EuclideanHalfSpace 1) :
    forward d w p = (boundaryProjection d p.1,projIcc 0 1 zero_le_one (fraction d w p)) := by
  rcases p with ⟨n,t⟩
  cases n <;> simp [forward,boundaryProjection,fraction,endpoint,inwardSign,sub_eq_add_neg]

theorem contMDiffOn_forward (w κ : ℝ) (hw : 0 < w) (hκ : κ ≤ w/2) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (forward d w) {p | depth d p < κ} := by
  have hmem : MapsTo (fraction d w) {p | depth d p < κ} (Icc (0:ℝ) 1) := by
    rintro ⟨n,t⟩ hp
    have hf := fraction_bounds d w κ hw hκ (n,t) hp
    cases n <;> dsimp only [fraction,endpoint,inwardSign,Sum.elim] <;>
      constructor <;> nlinarith [hf.1,hf.2]
  have ht : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun p => projIcc 0 1 zero_le_one (fraction d w p)) {p | depth d p < κ} :=
    contMDiffOn_projIcc.comp (contMDiff_fraction d w).contMDiffOn hmem
  exact ((((contMDiff_boundaryProjection d).comp contMDiff_fst).contMDiffOn).prodMk ht).congr
    (fun p _ => forward_eq_fraction d w p)

theorem contMDiff_leftBackward (w : ℝ) (hw : 0 ≤ w) :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (leftBackward d w hw) := by
  have hs : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun p : Source d => w*p.2.val) :=
    contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hp : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,Fin 1 → ℝ) ∞
      (fun p : Source d => fun _ : Fin 1 => w*p.2.val) :=
    contMDiff_pi_space.mpr (fun _ => hs)
  have hv : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 1) ∞
      (fun p : Source d => (leftBackward d w hw p).2.val) :=
    PiLp.contDiff_toLp.contMDiff.comp hp
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun p : Source d => (leftBackward d w hw p).2) :=
    contMDiffOn_univ.mp (RoundBall.contMDiffOn_into_model (𝓡∂ 1) hv.contMDiffOn)
  exact (ContMDiff.inl.comp contMDiff_fst).prodMk ht

theorem contMDiff_rightBackward (w : ℝ) (hw : 0 ≤ w) :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (rightBackward d w hw) := by
  have hs : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun p : Source d => w*(1-p.2.val)) :=
    contMDiff_const.mul (contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hp : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,Fin 1 → ℝ) ∞
      (fun p : Source d => fun _ : Fin 1 => w*(1-p.2.val)) :=
    contMDiff_pi_space.mpr (fun _ => hs)
  have hv : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 1) ∞
      (fun p : Source d => (rightBackward d w hw p).2.val) :=
    PiLp.contDiff_toLp.contMDiff.comp hp
  have ht : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun p : Source d => (rightBackward d w hw p).2) :=
    contMDiffOn_univ.mp (RoundBall.contMDiffOn_into_model (𝓡∂ 1) hv.contMDiffOn)
  exact (ContMDiff.inr.comp contMDiff_fst).prodMk ht

theorem contMDiffOn_backward (w κ : ℝ) (hw : 0 ≤ w) (hκ : κ ≤ w/2) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (backward d w hw) (collarTarget d w κ) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hl : p.2.val < 1/2
  · apply (contMDiff_leftBackward d w hw p).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const).mem_nhds hl] with q hq
    exact ite_eq_left hq
  · have hr : 1/2 < p.2.val := by
      rcases hp with hp | hp <;> nlinarith
    apply (contMDiff_rightBackward d w hw p).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_snd)).mem_nhds hr] with q hq
    exact ite_eq_right (not_lt_of_ge hq.le)

end Smooth

theorem chart_normal_formula [NeZero d] (center : Ambient d) (L w κ : ℝ)
    (hw : 0 < w) (hκ : κ ≤ w/2) (p : Boundary d × EuclideanHalfSpace 1)
    (hp : p ∈ (chart d w κ hw hκ).source) :
    physicalMap d center L w (chart d w κ hw hκ p) =
      radialBoundaryMap d center L w p.1 - depth d p • normalMap d p.1 := by
  rcases p with ⟨n,t⟩
  cases n with
  | inl n =>
    change center + (L-w*(forward d w (Sum.inl n,t)).2.val) • (n : Ambient d) =
      (center+L • (n : Ambient d)) - depth d (Sum.inl n,t) • (n : Ambient d)
    rw [forward_left_val d w κ hw hκ n t hp,mul_div_cancel₀ _ hw.ne',sub_smul]
    dsimp only [depth]
    abel
  | inr n =>
    change center + (L-w*(forward d w (Sum.inr n,t)).2.val) • (n : Ambient d) =
      (center+(L-w) • (n : Ambient d)) - depth d (Sum.inr n,t) • -(n : Ambient d)
    rw [forward_right_val d w κ hw hκ n t hp]
    have he : L-w*(1-t.val 0/w) = (L-w)+t.val 0 := by field_simp; ring
    rw [he,add_smul,smul_neg,sub_neg_eq_add]
    dsimp only [depth]
    abel

end ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar.chart,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar.chart_boundary,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar.contMDiffOn_forward,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar.contMDiffOn_backward,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.RadialCollar.chart_normal_formula] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
