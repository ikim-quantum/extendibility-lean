import ExtendibilityPaper.SectionNine.BridgeCapPhysicalHandle
import ExtendibilityPaper.SectionNine.BridgeCapRimChart

/-! Smooth coordinates continuing across both attaching hemispheres.
In these coordinates the interiors of the two physical balls occupy the
two half-spaces beyond the ends of the material cylinder, locally along
the entire respective closed faces. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E

/-- A single invertible chart extends the physical parametrization past
both attaching faces and past the lateral wall. -/
theorem physical_handle_chart :
    ∃ e : OpenPartialHomeomorph P P, Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e physicalHandle e.source := by
  apply smooth_chart_around_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
    smooth_physicalHandle physicalHandle_injective
  rintro ⟨u,x⟩ ⟨hu,hx⟩
  let D := fderiv ℝ physicalHandle (u,x)
  have inj : Injective D := physicalHandle_regular (abs_le.mpr hu) (mem_closedBall_zero_iff.mp hx)
  let L := (LinearEquiv.ofBijective D.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  exact ⟨L,rfl⟩

private def scaleAt (r : ℝ) := 2/(1+r^2)
private def spanAt (r : ℝ) := 4-scaleAt r

private def crossingFactor (u r : ℝ) :=
  2*(3-spanAt r)*spanAt r + (1-u)*(spanAt r)^2 +
  (1+u)*r^2*(2*scaleAt r+(1-u^2))

private theorem crossingFactor_pos (r : ℝ) : 0 < crossingFactor 1 r := by
  have eq : crossingFactor 1 r = (4+12*r^2)/(1+r^2)^2 := by
    unfold crossingFactor spanAt scaleAt
    field_simp
    ring
  rw [eq]
  positivity

private theorem crossingFactor_continuous : Continuous (fun p : P => crossingFactor p.1 ‖p.2‖) := by
  unfold crossingFactor spanAt scaleAt
  fun_prop (disch := first | positivity | intro x; positivity)

private theorem cap_equation (s u : ℝ) (hs : s^2=1) (x : E) :
    let p := physicalHandle (u,x)
    (p.1-3*s)^2 + ‖p.2‖^2 - 1 = (1-s*u)*crossingFactor (s*u) ‖x‖ := by
  change (u*spanAt ‖x‖-3*s)^2 + ‖(scaleAt ‖x‖+(1-u^2)) • x‖^2 - 1 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have face : (3-spanAt ‖x‖)^2+(scaleAt ‖x‖*‖x‖)^2=1 := by
    unfold spanAt scaleAt
    field_simp
    ring
  unfold crossingFactor
  linear_combination face - (s^2 + 1)*u^4*‖x‖^2*hs -
    u^2*(spanAt ‖x‖^2 - 2*‖x‖^2*(1+scaleAt ‖x‖))*hs + 9*hs

/-- For either end there are open coordinates across the closed attaching
disk in which membership in the filled cap is precisely the half-space
condition. This also determines the interior side beyond the rim. -/
theorem chart_across_filled_caps :
    ∃ e : OpenPartialHomeomorph P P, Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e physicalHandle e.source ∧
      ∀ s : ℝ, |s|=1 → ∃ U : Set P, IsOpen U ∧ {s} ×ˢ closedBall (0:E) 1 ⊆ U ∧ U ⊆ e.source ∧
        ∀ p ∈ U, (((e p).1-3*s)^2 + ‖(e p).2‖^2 ≤ 1 ↔ 1 ≤ s*p.1) ∧
          (((e p).1-3*s)^2 + ‖(e p).2‖^2 < 1 ↔ 1 < s*p.1) := by
  obtain ⟨e,inc,forward,back,eq⟩ := physical_handle_chart (m:=m)
  refine ⟨e,inc,forward,back,eq,?_⟩
  intro s hs
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  let F (p : P) := crossingFactor (s*p.1) ‖p.2‖
  have cont : Continuous F := crossingFactor_continuous.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  refine ⟨e.source ∩ {p | 0 < F p}, e.open_source.inter (isOpen_lt continuous_const cont),
    ?_,inter_subset_left,?_⟩
  · rintro ⟨u,x⟩ ⟨rfl : u=s,hx⟩
    exact ⟨inc ⟨abs_le.mp hs.le,hx⟩,by simpa [F,←pow_two,sq] using crossingFactor_pos ‖x‖⟩
  · rintro ⟨u,x⟩ ⟨he,hF⟩
    change 0 < crossingFactor (s*u) ‖x‖ at hF
    rw [eq he]
    have ident := cap_equation s u sq x
    dsimp only at ident ⊢
    constructor
    · rw [←sub_nonpos,ident,mul_nonpos_iff]
      simp [not_le.mpr hF,hF.le]
    · rw [←sub_neg,ident,mul_neg_iff]
      simp [hF,not_lt.mpr hF.le]

/-- In the same chart the union of the handle and the two filled caps is
the reentrant corner. The equation holds on an open collar of the entire
attaching face, including points beyond its rim. -/
theorem chart_at_handle_corner :
    ∃ e : OpenPartialHomeomorph P P, Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e physicalHandle e.source ∧
      ∀ s : ℝ, |s|=1 → ∃ U : Set P, IsOpen U ∧ {s} ×ˢ closedBall (0:E) 1 ⊆ U ∧ U ⊆ e.source ∧
        ∀ p ∈ U, (((e p).1-3*s)^2 + ‖(e p).2‖^2 ≤ 1 ↔ 1 ≤ s*p.1) ∧
          (((e p).1-3*s)^2 + ‖(e p).2‖^2 < 1 ↔ 1 < s*p.1) ∧
          (e p ∈ handleBody m ↔ min (‖p.2‖-1) (1-s*p.1) ≤ 0) := by
  obtain ⟨e,inc,se,si,eq,ends⟩ := chart_across_filled_caps (m:=m)
  refine ⟨e,inc,se,si,eq,?_⟩
  intro s hs
  obtain ⟨U,op,face,inside,half⟩ := ends s hs
  have sq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have srcPos : Continuous (fun p : P => s*p.1) := continuous_const.mul continuous_fst
  have tgtPos : Continuous (fun p : P => s*(physicalHandle p).1) :=
    continuous_const.mul smooth_physicalHandle.continuous.fst
  refine ⟨U ∩ ({p | 0 < s*p.1} ∩ {p | 0 < s*(physicalHandle p).1}),
    op.inter ((isOpen_lt continuous_const srcPos).inter (isOpen_lt continuous_const tgtPos)),?_,
    inter_subset_left.trans inside,?_⟩
  · rintro ⟨u,x⟩ ⟨hu,hx⟩
    have h : u=s := hu
    subst u
    refine ⟨face ⟨rfl,hx⟩,by change 0 < s*s; nlinarith,?_⟩
    change 0 < s*(s*(4-2/(1+‖x‖^2)))
    rw [←mul_assoc,←pow_two,sq,one_mul]
    have : 2/(1+‖x‖^2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ‖x‖])
    linarith
  · intro p hp
    have he := inside hp.1
    obtain ⟨closed,opened⟩ := half p hp.1
    refine ⟨closed,opened,?_⟩
    have side {v : ℝ} (hv : 0<s*v) : |v|=s*v := by
      simpa only [abs_mul,hs,one_mul] using abs_of_pos hv
    have phys : |(e p).1|=s*(e p).1 := side (by rw [eq he]; exact hp.2.2)
    have cap : (|(e p).1|-3)^2=((e p).1-3*s)^2 := by
      rw [phys,show s*(e p).1-3=s*((e p).1-3*s) by linear_combination 3*sq,mul_pow,sq,one_mul]
    let B := Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1
    have memHandle : e p ∈ physicalHandle '' B ↔ p ∈ B := by
      constructor
      · rintro ⟨q,hq,hit⟩
        exact e.injOn (inc hq) he ((eq (inc hq)).trans hit) ▸ hq
      · intro h
        exact ⟨p,h,(eq he).symm⟩
    change (_ ∈ physicalHandle '' B ∨ (|(e p).1|-3)^2+‖(e p).2‖^2 ≤ 1) ↔ _
    rw [memHandle,cap,closed]
    change ((p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ closedBall 0 1) ∨ 1 ≤ s*p.1) ↔ _
    rw [mem_Icc,←abs_le,side hp.2.1,mem_closedBall_zero_iff,min_le_iff,sub_nonpos,sub_nonpos]
    rcases le_total 1 (s*p.1) with lo|hi
    · simp [lo]
    · simp [hi]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
