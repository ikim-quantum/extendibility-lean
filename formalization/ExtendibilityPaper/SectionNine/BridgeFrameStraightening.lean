import ExtendibilityPaper.SectionNine.BridgeFrameLinearization
import ExtendibilityPaper.SectionNine.BridgeFrameCylinder
import ExtendibilityPaper.SectionNine.BridgeFrameIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Straighten a framed tube by running its complete frame along a contracted
parameter interval. Integrating its axial column recovers the core. Starting
from the actual differential of a tube gives its transverse first jet exactly.
If the initial frames are constant in the end collars, the near collar stays
fixed and the far collar follows one moving affine coordinate system. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (A : ℝ → (ℝ × V →L[ℝ] F)) (p : F)

def column (t s : ℝ) := A (frameParameter t s) (1,0)

def integratedCore (t s : ℝ) := p + ∫ u in (0:ℝ)..s, column A t u

private def crossSection (t : ℝ) (x : ℝ × V) := A (frameParameter t x.1) (0,x.2)

def straightTube (t : ℝ) (x : ℝ × V) := integratedCore A p t x.1 + crossSection A t x

omit [CompleteSpace F] in
theorem straightTube_core (t s : ℝ) : straightTube A p t (s,0)=integratedCore A p t s := by
  change integratedCore A p t s + A (frameParameter t s) 0=_
  simp

variable (hA : ContDiff ℝ ∞ A)

include hA

omit [CompleteSpace F] in
private theorem smooth_column : ContDiff ℝ ∞ (Function.uncurry (column A)) :=
  (hA.comp smooth_parameter).clm_apply contDiff_const

omit [CompleteSpace F] in
private theorem smooth_crossSection : ContDiff ℝ ∞ (Function.uncurry (crossSection A)) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => frameParameter z.1 z.2.1) :=
    smooth_parameter.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (hA.comp h).clm_apply (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

omit [CompleteSpace F] in
theorem smooth_straightTube : ContDiff ℝ ∞ (Function.uncurry (straightTube A p)) := by
  have hc : ContDiff ℝ ∞ (Function.uncurry (integratedCore A p)) :=
    contDiff_const.add (smooth_parametric_primitive (smooth_column A hA))
  exact (hc.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add (smooth_crossSection A hA)

private theorem core_velocity (t s : ℝ) :
    HasDerivAt (integratedCore A p t) (column A t s) s := by
  have hv : Continuous (column A t) := (smooth_column A hA).continuous.comp
    (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add p

private def axialDerivative (t s : ℝ) : ℝ × V →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight (column A t s)

private theorem spatialDerivative (t : ℝ) (x : ℝ × V) :
    fderiv ℝ (straightTube A p t) x = axialDerivative A t x.1 + fderiv ℝ (crossSection A t) x := by
  have h := (core_velocity A p hA t x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have he : HasFDerivAt (fun z : ℝ × V => integratedCore A p t z.1) (axialDerivative A t x.1) x :=
    h
  have hk : ContDiff ℝ ∞ (crossSection A t) := (smooth_crossSection A hA).comp
    (contDiff_const.prodMk contDiff_id)
  exact (he.add ((hk.differentiable (by simp) x).hasFDerivAt)).fderiv

theorem straightTube_frame (t s : ℝ) :
    fderiv ℝ (straightTube A p t) (s,0)=A (frameParameter t s) := by
  let T := (0 : ℝ × V →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have h : ContDiff ℝ ∞ (fun x : ℝ × V => A (frameParameter t x.1)) :=
    hA.comp (smooth_parameter.comp (contDiff_const.prodMk contDiff_fst))
  have hd := ((h.differentiable (by simp) (s,0)).hasFDerivAt.clm_apply
    (T.hasFDerivAt (x := (s,0)))).fderiv
  change fderiv ℝ (crossSection A t) (s,0)=_ at hd
  have ht : T (s,0)=0 := rfl
  rw [spatialDerivative A p hA,hd,ht,map_zero,add_zero]
  apply ContinuousLinearMap.ext
  rintro ⟨u,y⟩
  change u • (A (frameParameter t s)) (1,0) + A (frameParameter t s) (0,y) =
    A (frameParameter t s) (u,y)
  rw [←map_smul,←map_add]
  simp

theorem straightTube_regular [FiniteDimensional ℝ V]
    (hreg : ∀ s∈Icc (0:ℝ) 1, Function.Injective (A s)) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (straightTube A p t) (s,y)) :=
  exists_regular_width (smooth_straightTube A p hA)
    (fun t _ s hs => by rw [straightTube_frame A p hA]; exact hreg _ (frameParameter_mem t hs))

private theorem straightTube_collar (t lo s k : ℝ) (y : V)
    (h : ∀ u∈uIcc lo s, A (frameParameter t u)=A k) :
    straightTube A p t (s,y) = integratedCore A p t lo + A k (s-lo,y) := by
  have hc : Continuous (column A t) := (smooth_column A hA).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 lo) (hc.intervalIntegrable lo s)
  have hi : (∫ u in lo..s, column A t u) = (s-lo) • A k (1,0) := by
    rw [← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg (fun B : ℝ × V →L[ℝ] F => B (1,0)) (h u hu)
  rw [hi] at hadd
  simp only [straightTube,integratedCore,crossSection,←hadd,h s right_mem_uIcc,add_assoc]
  rw [←map_smul,←map_add]
  simp

/-- The moving tube and the original near annulus have the same affine
attachment map throughout an entire collar. -/
theorem straightTube_left (hleft : ∀ u≤1/3, A u=A 0) (t s : ℝ) (hs : s∈Icc (0:ℝ) (1/3))
    (y : V) : straightTube A p t (s,y) = p + A 0 (s,y) := by
  rw [straightTube_collar A p hA t 0 s 0 y]
  · simp [integratedCore]
  · intro u hu
    rw [uIcc_of_le hs.1] at hu
    exact frameParameter_left A hleft t u hu.1 (hu.2.trans hs.2)

/-- The entire far collar follows the affine frame at the moving terminal
port. When the frame path is orthogonal in physical coordinates this action
on the attached shell is rigid. -/
theorem straightTube_right (hright : ∀ u, 2/3≤u → A u=A 1)
    (t s : ℝ) (hs : s∈Icc (2/3:ℝ) 1) (y : V) :
    straightTube A p t (s,y) = integratedCore A p t 1 + A (endTime t) (s-1,y) := by
  apply straightTube_collar A p hA
  intro u hu
  rw [uIcc_of_ge hs.2] at hu
  exact frameParameter_right A hright t u (hs.1.trans hu.1)

/-- The affine near-port reduction works on arbitrarily short collars. -/
theorem straightTube_left_interval {a s : ℝ} (ha : a≤1/3) (hs : s∈Icc (0:ℝ) a)
    (hl : ∀ u∈Icc (0:ℝ) a, A u=A 0) (t : ℝ) (y : V) :
    straightTube A p t (s,y)=p+A 0 (s,y) := by
  rw [straightTube_collar A p hA t 0 s 0 y]
  · simp [integratedCore]
  · intro u hu
    rw [uIcc_of_le hs.1] at hu
    exact hl _ (frameParameter_left_interval ha ⟨hu.1,hu.2.trans hs.2⟩ t)

/-- The distal end is carried by a single affine chart on any sufficiently
short material collar, including its differential. -/
theorem straightTube_right_interval {b s : ℝ} (hb : 2/3≤b) (hs : s∈Icc b 1)
    (hr : ∀ u∈Icc b 1, A u=A 1) (t : ℝ) (y : V) :
    straightTube A p t (s,y)=integratedCore A p t 1+A (endTime t) (s-1,y) := by
  apply straightTube_collar A p hA
  intro u hu
  rw [uIcc_of_ge hs.2] at hu
  exact frameParameter_right_interval A hb ⟨hs.1.trans hu.1,hu.2⟩ hr t

omit hA

/-- At the end all of the tube is its one original affine frame. -/
theorem straightTube_end (s : ℝ) (y : V) : straightTube A p 1 (s,y) = p+A 0 (s,y) := by
  simp only [straightTube,integratedCore,column,crossSection,frameParameter_one,
    intervalIntegral.integral_const,sub_zero,add_assoc]
  rw [←map_smul,←map_add]
  simp

/-- Using the actual derivative of an arbitrary smooth tube recovers its
transverse first jet at the initial time. -/
theorem straightTube_of_jet {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (s : ℝ) (y : V) :
    straightTube (fun v => fderiv ℝ g (v,0)) (g (0,0)) 0 (s,y)=transverseJet g (s,y) := by
  have hc (u : ℝ) : HasDerivAt (fun v : ℝ => g (v,0)) (fderiv ℝ g (u,0) (1,0)) u := by
    let j := ContinuousLinearMap.inl ℝ ℝ V
    exact ((hg.differentiable (by simp) (j u)).hasFDerivAt.comp u j.hasFDerivAt).hasDerivAt
  have hcont : Continuous (fun u : ℝ => fderiv ℝ g (u,0) ((1:ℝ),(0:V))) :=
    ((hg.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun u _ => hc u) (hcont.intervalIntegrable _ _)
  simp only [straightTube,integratedCore,crossSection,column,frameParameter_zero,hi,transverseJet]
  abel

omit [CompleteSpace F] in
/-- The full terminal-port motion stays within the maximum original speed
of its starting base. The material axial interval has length one. -/
theorem terminal_port_bound {K : ℝ} (hK : ∀ u∈Icc (0:ℝ) 1, ‖A u (1,0)‖≤K) (t : ℝ) :
    dist (integratedCore A p t 1) p≤K := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := K) (f := column A t) (fun u hu => hK _ (frameParameter_mem t
      (by rw [uIoc_of_le zero_le_one] at hu; exact ⟨hu.1.le,hu.2⟩)))
  simpa [integratedCore,dist_eq_norm] using hi

omit [CompleteSpace F] in
/-- An axial lead providing this margin protects every pair of cap points
throughout the straightening. The bound uses the original velocity and the
radii of the stationary and moving caps. -/
theorem cap_clearance {K L D δ : ℝ} {q x : F} (z : ℝ × V)
    (hK : ∀ u∈Icc (0:ℝ) 1, ‖A u (1,0)‖≤K)
    (hL : ∀ u∈Icc (0:ℝ) 1, ‖A u z‖≤L) (hx : dist x q≤D)
    (hsep : δ+D+K+L≤dist q p) (t : ℝ) :
    δ ≤ dist x (integratedCore A p t 1 + A (endTime t) z) := by
  let c := integratedCore A p t 1
  let y := c+A (endTime t) z
  have hc := terminal_port_bound A p hK t
  have hyt : dist y c≤L := by
    have ht : endTime t∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    simpa [y,dist_eq_norm] using hL _ ht
  have hqp := dist_triangle q x p
  have hpx := dist_triangle x y p
  have hpy := dist_triangle y c p
  rw [dist_comm q x] at hqp
  change dist c p ≤ K at hc
  change δ≤ dist x y
  linarith

omit [CompleteSpace F] in
/-- The lead bound can be chosen from the original frame alone, uniformly
over all radii and all distal material points in a ball of that radius. -/
theorem uniform_cap_clearance (h : Continuous A) :
    ∃ C≥0, ∀ (D r δ : ℝ) (q x : F), dist x q≤D → δ+D+C+C*r≤dist q p →
      ∀ t (z : ℝ × V), ‖z‖≤r → δ≤dist x (integratedCore A p t 1 + A (endTime t) z) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.norm.continuousOn
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  have hb (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ‖A u‖≤C := (hB ⟨u,hu,rfl⟩).trans (le_max_left _ _)
  refine ⟨C,hC,fun D r δ q x hx hs t z hz => cap_clearance A p z ?_ ?_ hx hs t⟩
  · intro u hu
    exact ((A u).le_opNorm _).trans (by simpa [Prod.norm_def] using hb u hu)
  · intro u hu
    exact ((A u).le_opNorm _).trans (mul_le_mul (hb u hu) hz (norm_nonneg _) hC)

/-- The complete original frame read directly from material coordinates. -/
def materialFrame (g : ℝ × V → F) (s : ℝ) := fderiv ℝ g (s,0)

omit [CompleteSpace F] in
theorem smooth_materialFrame {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (materialFrame g) :=
  (hg.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- Contract the actual full material tube in a single jointly smooth
family. The transverse nonlinear residual has zero first jet on the core,
so damping it preserves the rank there throughout the contraction. -/
def straightenMaterial (g : ℝ × V → F) (t : ℝ) (x : ℝ × V) :=
  straightTube (materialFrame g) (g (0,0)) t x + (1-t) • (g x-transverseJet g x)

omit [CompleteSpace F] in
theorem smooth_straightenMaterial {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (straightenMaterial g)) :=
  (smooth_straightTube _ _ (smooth_materialFrame hg)).add
    ((contDiff_const.sub contDiff_fst).smul ((hg.comp contDiff_snd).sub
      ((smooth_transverseJet hg).comp contDiff_snd)))

theorem straightenMaterial_start {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (x : ℝ × V) :
    straightenMaterial g 0 x=g x := by
  rcases x with ⟨s,y⟩
  have h : straightTube (materialFrame g) (g (0,0)) 0 (s,y)=transverseJet g (s,y) :=
    straightTube_of_jet hg s y
  simp [straightenMaterial,h]

theorem straightenMaterial_end (g : ℝ × V → F) (x : ℝ × V) :
    straightenMaterial g 1 x = g (0,0)+fderiv ℝ g (0,0) x := by
  simp only [straightenMaterial,straightTube_end _ _ x.1 x.2,sub_self,zero_smul,add_zero,materialFrame]

omit [CompleteSpace F] in
private theorem residual_derivative {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (t s : ℝ) :
    HasFDerivAt (fun x => (1-t) • (g x - transverseJet g x)) (0 : ℝ × V →L[ℝ] F) (s,0) := by
  have h := ((hg.differentiable (by simp) (s,0)).hasFDerivAt.sub
    (derivative_transverseJet_core hg s)).const_smul (1-t)
  change HasFDerivAt ((1-t) • (g-transverseJet g)) (0 : ℝ × V →L[ℝ] F) (s,0)
  simpa only [sub_self,smul_zero] using h

private theorem straightTube_hasFrame (t s : ℝ) (h : ContDiff ℝ ∞ A) :
    HasFDerivAt (straightTube A p t) (A (frameParameter t s)) (s,0) := by
  have hpair : ContDiff ℝ ∞ (fun x : ℝ × V => (t,x)) := contDiff_const.prodMk contDiff_id
  have hs := (smooth_straightTube A p h).comp hpair
  exact ((hs.differentiable (by simp) (s,0)).hasFDerivAt).congr_fderiv (straightTube_frame A p h t s)

theorem straightenMaterial_frame {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (t s : ℝ) :
    fderiv ℝ (straightenMaterial g t) (s,0)=materialFrame g (frameParameter t s) := by
  have hb := straightTube_hasFrame (materialFrame g) (g (0,0)) t s (smooth_materialFrame hg)
  have hd := (hb.add (residual_derivative hg t s)).fderiv
  change fderiv ℝ (straightTube (materialFrame g) (g (0,0)) t +
    fun x => (1-t) • (g x-transverseJet g x)) (s,0) = _
  simpa only [add_zero] using hd

/-- Every immersed material tube germ admits a regular homotopy to its
initial affine frame on one positive disk width. Its far port is free. -/
theorem regular_straightenMaterial [FiniteDimensional ℝ V] {g : ℝ × V → F}
    (hg : ContDiff ℝ ∞ g) (hreg : ∀ s∈Icc (0:ℝ) 1, Function.Injective (fderiv ℝ g (s,0))) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (straightenMaterial g t) (s,y)) :=
  exists_regular_width (smooth_straightenMaterial hg) (fun t _ s hs => by
    rw [straightenMaterial_frame hg]; exact hreg _ (frameParameter_mem t hs))

omit [CompleteSpace F] in
/-- On an affine transverse attachment germ, the full tube agrees with the
integrated-frame motion pointwise, so both collar formulas apply verbatim. -/
theorem straightenMaterial_on_attachment {g : ℝ × V → F} {x : ℝ × V}
    (hx : transverseJet g x=g x) (t : ℝ) :
    straightenMaterial g t x=straightTube (materialFrame g) (g (0,0)) t x := by
  simp [straightenMaterial,hx]

end ExtendibilityPaper.SectionNine.BridgeFrame
