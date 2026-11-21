import ExtendibilityPaper.SectionNine.BridgeDiagonalRimFamily

/-! The diagonal profile of a body from its germ in the tubular chart.

The body is closed and agrees with the capped handle off the image of a
compact core of the corner plane, `|s| ≤ a₀`, `|h| ≤ 1/4` with `a₀ < 1/8`.
At each of its frontier points over the core it has a local defining
function whose derivative along the diagonal of the chart, `τ ↦ z + τ (1,1)`
on the normal disk through the point, is positive. No profile is given and
no other direction is tested.

Then the body is the subgraph `h ≤ B (y,s)` of a function which is jointly
smooth on the product of the rim with the line, and the hypotheses of
`disk_of_diagonal_rim_family` hold. The profile is the exit time of the
diagonal shift of the chart. The shift is a smooth map of the physical
space and the line into the physical space, so the exit time is obtained
from `fibre_exit` over the physical space as base, where it is smooth by
the implicit function theorem on a normed space. The profile is its
composition with the chart on the zero height section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry ReferenceFillet
variable {m : ℕ}
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

namespace DiagonalCorner

/-- The diagonal direction of the corner plane. -/
def diagUp : Ambient 2 := diagPoint (0,1)

theorem diagUp_zero : diagUp 0 = 1 := by rw [diagUp,diagPoint_zero]; norm_num

theorem diagUp_one : diagUp 1 = 1 := by rw [diagUp,diagPoint_one]; norm_num

theorem diagS_add_up (z : Ambient 2) (t : ℝ) : diagS (z + t • diagUp) = diagS z := by
  have c0 : (z + t • diagUp) 0 = z 0 + t * diagUp 0 := by simp
  have c1 : (z + t • diagUp) 1 = z 1 + t * diagUp 1 := by simp
  change ((z + t • diagUp) 0 - (z + t • diagUp) 1) / 2 = (z 0 - z 1) / 2
  rw [c0,c1,diagUp_zero,diagUp_one]
  ring

theorem diagH_add_up (z : Ambient 2) (t : ℝ) : diagH (z + t • diagUp) = diagH z + t := by
  have c0 : (z + t • diagUp) 0 = z 0 + t * diagUp 0 := by simp
  have c1 : (z + t • diagUp) 1 = z 1 + t * diagUp 1 := by simp
  change ((z + t • diagUp) 0 + (z + t • diagUp) 1) / 2 = (z 0 + z 1) / 2 + t
  rw [c0,c1,diagUp_zero,diagUp_one]
  ring

theorem add_up (z : Ambient 2) (t : ℝ) : z + t • diagUp = diagPoint (diagS z,diagH z + t) := by
  have h := diagPoint_diagCoord (z + t • diagUp)
  change diagPoint (diagS (z + t • diagUp),diagH (z + t • diagUp)) = _ at h
  rw [diagS_add_up,diagH_add_up] at h
  exact h.symm

/-- The raw corner in diagonal coordinates. -/
theorem raw_iff_diag (z : Ambient 2) : (z 0 ≤ 0 ∨ z 1 ≤ 0) ↔ diagH z ≤ |diagS z| := by
  rw [le_abs]
  unfold diagH diagS
  constructor
  · rintro (h|h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h|h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem norm_le_of_diag {z : Ambient 2} {S H r : ℝ} (hs : |diagS z| ≤ S) (hh : |diagH z| ≤ H)
    (fit : 2 * (S ^ 2 + H ^ 2) ≤ r ^ 2) (hr : 0 ≤ r) : ‖z‖ ≤ r := by
  have s2 : diagS z ^ 2 ≤ S ^ 2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have h2 : diagH z ^ 2 ≤ H ^ 2 := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
  have bound : ‖z‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_sq_diag]
    linarith
  exact (sq_le_sq₀ (norm_nonneg z) hr).mp bound

/-- The compact core of the corner plane off which the body is the raw
corner. -/
def diagCore (a₀ : ℝ) : Set (Ambient 2) := {z | |diagS z| ≤ a₀ ∧ |diagH z| ≤ 1 / 4}

theorem diagCore_subset_unit {a₀ : ℝ} (ha : a₀ ≤ 1 / 8) :
    diagCore a₀ ⊆ closedBall (0:Ambient 2) 1 := fun z hz =>
  mem_closedBall_zero_iff.mpr
    (norm_le_of_diag (hz.1.trans ha) hz.2 (by norm_num) (by norm_num))

theorem isCompact_diagCore {a₀ : ℝ} (ha : a₀ ≤ 1 / 8) : IsCompact (diagCore a₀) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient 2) 1)
    ((isClosed_le contDiff_diagS.continuous.abs continuous_const).inter
      (isClosed_le contDiff_diagH.continuous.abs continuous_const))
    (diagCore_subset_unit ha)

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The diagonal shift of the tubular chart, as a map of the physical
space. -/
def cornerShift (κ : OpenPartialHomeomorph (Y × Ambient 2) (ℝ × Ambient m)) (q : ℝ × Ambient m)
    (t : ℝ) : ℝ × Ambient m :=
  κ ((κ.symm q).1,(κ.symm q).2 + t • diagUp)

theorem cornerShift_chart (κ : OpenPartialHomeomorph (Y × Ambient 2) P) {y : Y} {z : Ambient 2}
    (hz : ((y,z) : Y × Ambient 2) ∈ κ.source) (t : ℝ) :
    cornerShift κ (κ (y,z)) t = κ (y,z + t • diagUp) := by
  rw [cornerShift,κ.left_inv hz]

/-- The diagonal shift is smooth as a map of the product of the physical
space with the line. -/
theorem contDiffAt_cornerShift (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target) {q : P} {t : ℝ}
    (hq : q ∈ κ.target)
    (hs : (((κ.symm q).1,(κ.symm q).2 + t • diagUp) : Y × Ambient 2) ∈ κ.source) :
    ContDiffAt ℝ ∞ (fun w : P × ℝ => cornerShift κ w.1 w.2) (q,t) := by
  have first : ContMDiff 𝓘(ℝ,P × ℝ) 𝓘(ℝ,P) ∞ (Prod.fst : P × ℝ → P) := contDiff_fst.contMDiff
  have back : ContMDiffAt 𝓘(ℝ,P × ℝ) (I.prod 𝓘(ℝ,Ambient 2)) ∞ (fun w : P × ℝ => κ.symm w.1) (q,t) :=
    ContMDiffAt.comp (g:=κ.symm) (f:=(Prod.fst : P × ℝ → P)) (q,t)
      (inv.contMDiffAt (κ.open_target.mem_nhds hq)) first.contMDiffAt
  have base : ContMDiffAt 𝓘(ℝ,P × ℝ) I ∞ (fun w : P × ℝ => (κ.symm w.1).1) (q,t) :=
    ContMDiffAt.comp (g:=(Prod.fst : Y × Ambient 2 → Y)) (f:=fun w : P × ℝ => κ.symm w.1) (q,t)
      contMDiffAt_fst back
  have fibre : ContMDiffAt 𝓘(ℝ,P × ℝ) 𝓘(ℝ,Ambient 2) ∞ (fun w : P × ℝ => (κ.symm w.1).2) (q,t) :=
    ContMDiffAt.comp (g:=(Prod.snd : Y × Ambient 2 → Ambient 2)) (f:=fun w : P × ℝ => κ.symm w.1)
      (q,t) contMDiffAt_snd back
  have moved : ContDiffAt ℝ ∞ (fun w : P × ℝ => (κ.symm w.1).2 + w.2 • diagUp) (q,t) :=
    (contMDiffAt_iff_contDiffAt.mp fibre).add (contDiffAt_snd.smul contDiffAt_const)
  have pair : ContMDiffAt 𝓘(ℝ,P × ℝ) (I.prod 𝓘(ℝ,Ambient 2)) ∞
      (fun w : P × ℝ => (((κ.symm w.1).1,(κ.symm w.1).2 + w.2 • diagUp) : Y × Ambient 2)) (q,t) :=
    base.prodMk moved.contMDiffAt
  have total : ContMDiffAt 𝓘(ℝ,P × ℝ) 𝓘(ℝ,P) ∞ (fun w : P × ℝ => cornerShift κ w.1 w.2) (q,t) :=
    ContMDiffAt.comp (g:=κ)
      (f:=fun w : P × ℝ => (((κ.symm w.1).1,(κ.symm w.1).2 + w.2 • diagUp) : Y × Ambient 2)) (q,t)
      (smooth.contMDiffAt (κ.open_source.mem_nhds hs)) pair
  exact contMDiffAt_iff_contDiffAt.mp total

variable [CompactSpace Y]

set_option maxHeartbeats 1000000 in
/-- The diagonal profile from the germ of the body. The body is closed and
is the capped handle off the image of the core `|s| ≤ a₀`, `|h| ≤ 1/4`. At
each frontier point over the core it has a local defining function with
positive derivative along the diagonal of the chart. Then there is a
jointly smooth profile on the product of the rim with the line which is
`|s|` for `|s| ≥ 1/8`, is bounded by `1/4` for `|s| ≤ 1/8`, and whose
subgraph is the body on the unit disks. -/
theorem exists_profile_of_transverse_germ (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {a₀ : ℝ} (h0 : 0 ≤ a₀) (ha : a₀ < 1 / 8) {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ diagCore a₀) → (p ∈ Ω ↔ p ∈ handleBody m))
    (sign : ∀ (y : Y) (z : Ambient 2), z ∈ diagCore a₀ → κ (y,z) ∈ frontier Ω → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (κ (y,z)) ∧ (∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ Ω ↔ φ p ≤ 0)) ∧
      0 < deriv (fun τ : ℝ => φ (κ (y,z + τ • diagUp))) 0) :
    ∃ B : Y × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ B ∧
      (∀ y s, 1 / 8 ≤ |s| → B (y,s) = |s|) ∧ (∀ y s, |s| ≤ 1 / 8 → |B (y,s)| ≤ 1 / 4) ∧
      ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 1 → (κ (y,z) ∈ Ω ↔ diagH z ≤ B (y,diagS z)) := by
  classical
  have src {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : ((y,z) : Y × Ambient 2) ∈ κ.source :=
    box ⟨mem_univ _,mem_closedBall_zero_iff.mpr hz⟩
  have unitNorm {z : Ambient 2} (hs : |diagS z| ≤ 1 / 8) (hh : |diagH z| ≤ 7 / 16) : ‖z‖ ≤ 1 :=
    norm_le_of_diag hs hh (by norm_num) (by norm_num)
  have coreUnit := diagCore_subset_unit (a₀:=a₀) ha.le
  have compactCore : IsCompact (κ '' ((univ : Set Y) ×ˢ diagCore a₀)) :=
    (isCompact_univ.prod (isCompact_diagCore ha.le)).image_of_continuousOn
      (κ.continuousOn.mono (fun p hp => src (by
        have := mem_closedBall_zero_iff.mp (coreUnit hp.2)
        linarith)))
  have offImage {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (out : z ∉ diagCore a₀) :
      κ (y,z) ∉ κ '' ((univ : Set Y) ×ˢ diagCore a₀) := by
    rintro ⟨⟨y',z'⟩,hz',eq⟩
    have inner : ‖z'‖ ≤ 2 := by
      have := mem_closedBall_zero_iff.mp (coreUnit hz'.2)
      linarith
    have e := κ.injOn (src inner) (src hz) eq
    have ez : z' = z := congrArg Prod.snd e
    apply out
    rw [←ez]
    exact hz'.2
  have offCore {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) (out : z ∉ diagCore a₀) :
      κ (y,z) ∈ Ω ↔ diagH z ≤ |diagS z| := by
    rw [agree _ (offImage hz out),raw y z hz,raw_iff_diag]
  have coordU {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : cornerU κ (κ (y,z)) = z 0 := by
    change (κ.symm (κ (y,z))).2 0 = z 0
    rw [κ.left_inv (src hz)]
  have coordV {y : Y} {z : Ambient 2} (hz : ‖z‖ ≤ 2) : cornerV κ (κ (y,z)) = z 1 := by
    change (κ.symm (κ (y,z))).2 1 = z 1
    rw [κ.left_inv (src hz)]
  -- the box of the exit time
  let G : Set (Ambient 2) := {z | |diagS z| < 1 / 8 ∧ |diagH z| < 1 / 16}
  have openG : IsOpen G := (isOpen_lt contDiff_diagS.continuous.abs continuous_const).inter
    (isOpen_lt contDiff_diagH.continuous.abs continuous_const)
  have normG {z : Ambient 2} (hz : z ∈ G) : ‖z‖ ≤ 1 :=
    unitNorm hz.1.le (hz.2.le.trans (by norm_num))
  let Γ : Set P := κ '' ((univ : Set Y) ×ˢ G)
  have openΓ : IsOpen Γ := κ.isOpen_image_of_subset_source (isOpen_univ.prod openG)
    (fun p hp => src (by linarith [normG hp.2]))
  have moved {z : Ambient 2} (hz : z ∈ G) {t : ℝ} (ht : t ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)) :
      |diagS (z + t • diagUp)| ≤ 1 / 8 ∧ |diagH (z + t • diagUp)| ≤ 7 / 16 := by
    rw [diagS_add_up,diagH_add_up]
    refine ⟨hz.1.le,?_⟩
    have b := abs_lt.mp hz.2
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have movedNorm {z : Ambient 2} (hz : z ∈ G) {t : ℝ} (ht : t ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)) :
      ‖z + t • diagUp‖ ≤ 1 := unitNorm (moved hz ht).1 (moved hz ht).2
  have shiftEq {y : Y} {z : Ambient 2} (hz : z ∈ G) (t : ℝ) :
      cornerShift κ (κ (y,z)) t = κ (y,z + t • diagUp) :=
    cornerShift_chart κ (src (by linarith [normG hz])) t
  have smoothShift {y : Y} {z : Ambient 2} (hz : z ∈ G) {t : ℝ}
      (ht : t ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)) :
      ContDiffAt ℝ ∞ (fun w : P × ℝ => cornerShift κ w.1 w.2) (κ (y,z),t) := by
    have inSrc : ((y,z) : Y × Ambient 2) ∈ κ.source := src (by linarith [normG hz])
    refine contDiffAt_cornerShift κ smooth inv (κ.map_source inSrc) ?_
    rw [κ.left_inv inSrc]
    exact src (by linarith [movedNorm hz ht])
  let A : Set (P × ℝ) := {w | cornerShift κ w.1 w.2 ∈ Ω}
  have closedA : ∀ q ∈ Γ, ∀ t ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), (q,t) ∈ closure A → (q,t) ∈ A := by
    rintro _ ⟨⟨y,z⟩,⟨-,hz⟩,rfl⟩ t ht hcl
    have h := mem_closure_image (smoothShift (y:=y) hz ht).continuousAt hcl
    have sub : (fun w : P × ℝ => cornerShift κ w.1 w.2) '' A ⊆ Ω := by
      rintro _ ⟨w,hw,rfl⟩
      exact hw
    exact closed.closure_subset_iff.mpr sub h
  obtain ⟨T,rangeT,smoothT,cutT,-⟩ := fibre_exit (Y:=P) openΓ (A:=A) (lo:=-(3 / 8)) (hi:=3 / 8)
    closedA (by
    rintro _ ⟨⟨y,z⟩,⟨-,hz⟩,rfl⟩ t ht fr
    have cont := (smoothShift (y:=y) hz ht).continuousAt
    have memΩ : κ (y,z + t • diagUp) ∈ Ω := by
      rw [←shiftEq hz t]
      exact closedA _ ⟨(y,z),⟨mem_univ _,hz⟩,rfl⟩ t ht fr.1
    have frΩ : κ (y,z + t • diagUp) ∈ frontier Ω := by
      refine ⟨subset_closure memΩ,fun inner => fr.2 ?_⟩
      rw [mem_interior_iff_mem_nhds]
      have inner' : cornerShift κ (κ (y,z)) t ∈ interior Ω := by rw [shiftEq hz t]; exact inner
      filter_upwards [cont.preimage_mem_nhds (isOpen_interior.mem_nhds inner')] with w hw
      have hw' : cornerShift κ w.1 w.2 ∈ interior Ω := hw
      exact (interior_subset hw' : cornerShift κ w.1 w.2 ∈ Ω)
    have zt2 : ‖z + t • diagUp‖ ≤ 2 := by linarith [movedNorm hz ht]
    have germ : ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (κ (y,z + t • diagUp)) ∧
        (∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)), (p ∈ Ω ↔ φ p ≤ 0)) ∧
        0 < deriv (fun τ : ℝ => φ (κ (y,z + t • diagUp + τ • diagUp))) 0 := by
      by_cases core : z + t • diagUp ∈ diagCore a₀
      · exact sign y _ core frΩ
      · -- the body is the raw corner near the point
        have tgt : κ (y,z + t • diagUp) ∈ κ.target := κ.map_source (src zt2)
        have tube : IsOpen (κ '' ((univ : Set Y) ×ˢ ball (0:Ambient 2) 2)) :=
          κ.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
            (fun p hp => box ⟨mem_univ _,ball_subset_closedBall hp.2⟩)
        have inTube : κ (y,z + t • diagUp) ∈ κ '' ((univ : Set Y) ×ˢ ball (0:Ambient 2) 2) :=
          ⟨(y,z + t • diagUp),⟨mem_univ _,mem_ball_zero_iff.mpr
            (lt_of_le_of_lt (movedNorm hz ht) (by norm_num))⟩,rfl⟩
        have rawNear : ∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)),
            (p ∈ Ω ↔ cornerU κ p ≤ 0 ∨ cornerV κ p ≤ 0) := by
          filter_upwards [tube.mem_nhds inTube,
            compactCore.isClosed.isOpen_compl.mem_nhds (offImage zt2 core)] with p hp out
          obtain ⟨⟨y',z'⟩,hz',rfl⟩ := hp
          have n2 : ‖z'‖ ≤ 2 := (mem_ball_zero_iff.mp hz'.2).le
          rw [agree _ out,raw y' z' n2,coordU n2,coordV n2]
        have cU : ContDiffAt ℝ ∞ (cornerU κ) (κ (y,z + t • diagUp)) :=
          (contDiffOn_corner κ inv 0).contDiffAt (κ.open_target.mem_nhds tgt)
        have cV : ContDiffAt ℝ ∞ (cornerV κ) (κ (y,z + t • diagUp)) :=
          (contDiffOn_corner κ inv 1).contDiffAt (κ.open_target.mem_nhds tgt)
        have valueU : cornerU κ (κ (y,z + t • diagUp)) = (z + t • diagUp) 0 := coordU zt2
        have valueV : cornerV κ (κ (y,z + t • diagUp)) = (z + t • diagUp) 1 := coordV zt2
        have rawAt := rawNear.self_of_nhds.mp memΩ
        rw [valueU,valueV] at rawAt
        have nonnegU : 0 ≤ (z + t • diagUp) 0 := by
          by_contra neg
          apply frΩ.2
          rw [mem_interior_iff_mem_nhds]
          have sideNear : ∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)), cornerU κ p < 0 :=
            cU.continuousAt.eventually (Iio_mem_nhds (by rw [valueU]; exact not_le.mp neg))
          filter_upwards [rawNear,sideNear] with p hp hu
          exact hp.mpr (Or.inl hu.le)
        have nonnegV : 0 ≤ (z + t • diagUp) 1 := by
          by_contra neg
          apply frΩ.2
          rw [mem_interior_iff_mem_nhds]
          have sideNear : ∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)), cornerV κ p < 0 :=
            cV.continuousAt.eventually (Iio_mem_nhds (by rw [valueV]; exact not_le.mp neg))
          filter_upwards [rawNear,sideNear] with p hp hv
          exact hp.mpr (Or.inr hv.le)
        have notBoth : ¬ ((z + t • diagUp) 0 = 0 ∧ (z + t • diagUp) 1 = 0) := by
          rintro ⟨e0,e1⟩
          apply core
          have s0 : diagS (z + t • diagUp) = 0 := by
            change ((z + t • diagUp) 0 - (z + t • diagUp) 1) / 2 = 0
            rw [e0,e1]; norm_num
          have hh0 : diagH (z + t • diagUp) = 0 := by
            change ((z + t • diagUp) 0 + (z + t • diagUp) 1) / 2 = 0
            rw [e0,e1]; norm_num
          refine ⟨?_,?_⟩
          · rw [s0,abs_zero]; exact h0
          · change |diagH (z + t • diagUp)| ≤ 1 / 4
            rw [hh0,abs_zero]; norm_num
        have near2 : ∀ᶠ τ in 𝓝 (0:ℝ), ‖z + t • diagUp + τ • diagUp‖ ≤ 2 := by
          have c : Continuous (fun τ : ℝ => ‖z + t • diagUp + τ • diagUp‖) :=
            (continuous_const.add (continuous_id.smul continuous_const)).norm
          have at0 : ‖z + t • diagUp + (0:ℝ) • diagUp‖ < 2 := by
            rw [zero_smul,add_zero]
            exact lt_of_le_of_lt (movedNorm hz ht) (by norm_num)
          exact (c.continuousAt.eventually (Iio_mem_nhds at0)).mono fun τ h => le_of_lt h
        have coordAdd (i : Fin 2) (τ : ℝ) :
            (z + t • diagUp + τ • diagUp) i = (z + t • diagUp) i + τ * diagUp i := by simp
        rcases rawAt with zeroU|zeroV
        · have eU : (z + t • diagUp) 0 = 0 := le_antisymm zeroU nonnegU
          have posV : 0 < (z + t • diagUp) 1 :=
            lt_of_le_of_ne nonnegV (fun h => notBoth ⟨eU,h.symm⟩)
          refine ⟨cornerU κ,cU,?_,?_⟩
          · have sideNear : ∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)), 0 < cornerV κ p :=
              cV.continuousAt.eventually (Ioi_mem_nhds (by rw [valueV]; exact posV))
            filter_upwards [rawNear,sideNear] with p hp hv
            rw [hp]
            exact ⟨fun h => h.resolve_right (not_le.mpr hv),Or.inl⟩
          · have model : HasDerivAt (fun τ : ℝ => (z + t • diagUp) 0 + τ * diagUp 0) 1 0 := by
              have h := ((hasDerivAt_id (0:ℝ)).mul_const (diagUp 0)).const_add ((z + t • diagUp) 0)
              rw [diagUp_zero,mul_one] at h
              simpa [diagUp_zero] using h
            have real : HasDerivAt (fun τ : ℝ => cornerU κ (κ (y,z + t • diagUp + τ • diagUp))) 1 0 := by
              refine model.congr_of_eventuallyEq ?_
              filter_upwards [near2] with τ hτ
              rw [coordU hτ,coordAdd]
            rw [real.deriv]
            norm_num
        · have eV : (z + t • diagUp) 1 = 0 := le_antisymm zeroV nonnegV
          have posU : 0 < (z + t • diagUp) 0 :=
            lt_of_le_of_ne nonnegU (fun h => notBoth ⟨h.symm,eV⟩)
          refine ⟨cornerV κ,cV,?_,?_⟩
          · have sideNear : ∀ᶠ p in 𝓝 (κ (y,z + t • diagUp)), 0 < cornerU κ p :=
              cU.continuousAt.eventually (Ioi_mem_nhds (by rw [valueU]; exact posU))
            filter_upwards [rawNear,sideNear] with p hp hu
            rw [hp]
            exact ⟨fun h => h.resolve_left (not_le.mpr hu),Or.inr⟩
          · have model : HasDerivAt (fun τ : ℝ => (z + t • diagUp) 1 + τ * diagUp 1) 1 0 := by
              have h := ((hasDerivAt_id (0:ℝ)).mul_const (diagUp 1)).const_add ((z + t • diagUp) 1)
              rw [diagUp_one,mul_one] at h
              simpa [diagUp_one] using h
            have real : HasDerivAt (fun τ : ℝ => cornerV κ (κ (y,z + t • diagUp + τ • diagUp))) 1 0 := by
              refine model.congr_of_eventuallyEq ?_
              filter_upwards [near2] with τ hτ
              rw [coordV hτ,coordAdd]
            rw [real.deriv]
            norm_num
    obtain ⟨φ,sφ,loc,up⟩ := germ
    have sφ' : ContDiffAt ℝ ∞ φ (cornerShift κ (κ (y,z)) t) := by rw [shiftEq hz t]; exact sφ
    have loc' : ∀ᶠ p in 𝓝 (cornerShift κ (κ (y,z)) t), (p ∈ Ω ↔ φ p ≤ 0) := by
      rw [shiftEq hz t]; exact loc
    have sψ : ContDiffAt ℝ ∞ (fun w : P × ℝ => φ (cornerShift κ w.1 w.2)) (κ (y,z),t) :=
      ContDiffAt.comp (g:=φ) (f:=fun w : P × ℝ => cornerShift κ w.1 w.2) (κ (y,z),t) sφ'
        (smoothShift hz ht)
    refine ⟨fun w : P × ℝ => φ (cornerShift κ w.1 w.2),sψ,cont.eventually loc',?_⟩
    have dψ := (sψ.differentiableAt (by simp)).hasFDerivAt
    have line : HasDerivAt (fun τ : ℝ => ((κ (y,z),t + τ) : P × ℝ)) (0,1) 0 :=
      (hasDerivAt_const (0:ℝ) (κ (y,z))).prodMk ((hasDerivAt_id (0:ℝ)).const_add t)
    have dψ' : HasFDerivAt (fun w : P × ℝ => φ (cornerShift κ w.1 w.2))
        (fderiv ℝ (fun w : P × ℝ => φ (cornerShift κ w.1 w.2)) (κ (y,z),t))
        ((fun τ : ℝ => ((κ (y,z),t + τ) : P × ℝ)) 0) := by
      change HasFDerivAt _ _ (κ (y,z),t + 0)
      rw [add_zero]
      exact dψ
    have comp := dψ'.comp_hasDerivAt (0:ℝ) line
    have same : ((fun w : P × ℝ => φ (cornerShift κ w.1 w.2)) ∘ fun τ : ℝ => ((κ (y,z),t + τ) : P × ℝ)) =
        fun τ : ℝ => φ (κ (y,z + t • diagUp + τ • diagUp)) := by
      funext τ
      change φ (cornerShift κ (κ (y,z)) (t + τ)) = _
      rw [shiftEq hz (t + τ),add_smul,add_assoc]
    rw [same] at comp
    rw [←comp.deriv]
    exact up)
    (by
    rintro _ ⟨⟨y,z⟩,⟨-,hz⟩,rfl⟩
    have b := abs_lt.mp hz.2
    have ht : -(5 / 16) - diagH z ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) := ⟨by linarith,by linarith⟩
    refine ⟨-(5 / 16) - diagH z,ht,?_⟩
    change cornerShift κ (κ (y,z)) (-(5 / 16) - diagH z) ∈ Ω
    have height : diagH (z + (-(5 / 16) - diagH z) • diagUp) = -(5 / 16) := by
      rw [diagH_add_up]; ring
    rw [shiftEq hz,offCore (by linarith [movedNorm hz ht]) (fun h => by
      have bound : |diagH (z + (-(5 / 16) - diagH z) • diagUp)| ≤ 1 / 4 := h.2
      rw [height] at bound
      have := (abs_le.mp bound).1
      linarith),height]
    linarith [abs_nonneg (diagS (z + (-(5 / 16) - diagH z) • diagUp))])
    (by
    rintro _ ⟨⟨y,z⟩,⟨-,hz⟩,rfl⟩
    have b := abs_lt.mp hz.2
    have ht : 5 / 16 - diagH z ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) := ⟨by linarith,by linarith⟩
    refine ⟨5 / 16 - diagH z,ht,?_⟩
    change ¬ cornerShift κ (κ (y,z)) (5 / 16 - diagH z) ∈ Ω
    have height : diagH (z + (5 / 16 - diagH z) • diagUp) = 5 / 16 := by
      rw [diagH_add_up]; ring
    rw [shiftEq hz,offCore (by linarith [movedNorm hz ht]) (fun h => by
      have bound : |diagH (z + (5 / 16 - diagH z) • diagUp)| ≤ 1 / 4 := h.2
      rw [height] at bound
      have := (abs_le.mp bound).2
      linarith),height,diagS_add_up]
    linarith [hz.1])
  -- the profile on the zero height section
  have baseG {s : ℝ} (hs : |s| < 1 / 8) : diagPoint (s,0) ∈ G := by
    refine ⟨?_,?_⟩
    · rw [diagS_diagPoint]; exact hs
    · rw [diagH_diagPoint,abs_zero]; norm_num
  have baseΓ (y : Y) {s : ℝ} (hs : |s| < 1 / 8) : κ (y,diagPoint (s,0)) ∈ Γ :=
    ⟨(y,diagPoint (s,0)),⟨mem_univ _,baseG hs⟩,rfl⟩
  have cutBase (y : Y) {s : ℝ} (hs : |s| < 1 / 8) {h : ℝ} (hh : h ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)) :
      κ (y,diagPoint (s,h)) ∈ Ω ↔ h ≤ T (κ (y,diagPoint (s,0))) := by
    have c := cutT _ (baseΓ y hs) h hh
    change cornerShift κ (κ (y,diagPoint (s,0))) h ∈ Ω ↔ _ at c
    rw [shiftEq (baseG hs),add_up,diagS_diagPoint,diagH_diagPoint,zero_add] at c
    exact c
  have pointNorm {s h : ℝ} (hs : |s| ≤ 1 / 8) (hh : |h| ≤ 7 / 16) : ‖diagPoint (s,h)‖ ≤ 1 :=
    unitNorm (by rw [diagS_diagPoint]; exact hs) (by rw [diagH_diagPoint]; exact hh)
  have offPoint (y : Y) {s h : ℝ} (hs : |s| ≤ 1 / 8) (hh : |h| ≤ 7 / 16)
      (out : a₀ < |s| ∨ 1 / 4 < |h|) : κ (y,diagPoint (s,h)) ∈ Ω ↔ h ≤ |s| := by
    have notCore : diagPoint (s,h) ∉ diagCore a₀ := by
      intro mem
      have m1 : |diagS (diagPoint (s,h))| ≤ a₀ := mem.1
      have m2 : |diagH (diagPoint (s,h))| ≤ 1 / 4 := mem.2
      rw [diagS_diagPoint] at m1
      rw [diagH_diagPoint] at m2
      rcases out with o|o <;> linarith
    rw [offCore (by linarith [pointNorm hs hh]) notCore,diagS_diagPoint,diagH_diagPoint]
  have Tlow (y : Y) {s : ℝ} (hs : |s| < 1 / 8) : -(1 / 4) ≤ T (κ (y,diagPoint (s,0))) := by
    by_contra low
    have range := rangeT _ (baseΓ y hs)
    set τ := T (κ (y,diagPoint (s,0))) with hτ
    have lt : τ < -(1 / 4) := not_le.mp low
    have mid : (τ + -(1 / 4)) / 2 ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) := ⟨by linarith [range.1],by linarith⟩
    have inside := (offPoint y (h:=(τ + -(1 / 4)) / 2) hs.le
      (abs_le.mpr ⟨by linarith [mid.1],by linarith [mid.2]⟩)
      (Or.inr (by rw [abs_of_neg (by linarith)]; linarith))).mpr (by linarith [abs_nonneg s])
    have := (cutBase y hs mid).mp inside
    linarith
  have Thigh (y : Y) {s : ℝ} (hs : |s| < 1 / 8) : T (κ (y,diagPoint (s,0))) ≤ 1 / 4 := by
    by_contra high
    have range := rangeT _ (baseΓ y hs)
    set τ := T (κ (y,diagPoint (s,0))) with hτ
    have gt : 1 / 4 < τ := not_le.mp high
    have inside := (cutBase y hs range).mpr le_rfl
    have := (offPoint y (h:=τ) hs.le (abs_le.mpr ⟨by linarith [range.1],by linarith [range.2]⟩)
      (Or.inr (by rw [abs_of_pos (by linarith)]; exact gt))).mp inside
    linarith
  have Traw (y : Y) {s : ℝ} (hs : |s| < 1 / 8) (far : a₀ < |s|) :
      T (κ (y,diagPoint (s,0))) = |s| := by
    have range := rangeT _ (baseΓ y hs)
    apply le_antisymm
    · have inside := (cutBase y hs range).mpr le_rfl
      exact (offPoint y (h:=T (κ (y,diagPoint (s,0)))) hs.le
        (abs_le.mpr ⟨by linarith [range.1],by linarith [range.2]⟩) (Or.inl far)).mp inside
    · have memI : |s| ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) := ⟨by linarith [abs_nonneg s],by linarith⟩
      have inside := (offPoint y (h:=|s|) hs.le (by rw [abs_abs]; linarith) (Or.inl far)).mpr le_rfl
      exact (cutBase y hs memI).mp inside
  let B : Y × ℝ → ℝ := fun x => if |x.2| < 1 / 8 then T (κ (x.1,diagPoint (x.2,0))) else |x.2|
  have Bnear (y : Y) {s : ℝ} (hs : |s| < 1 / 8) : B (y,s) = T (κ (y,diagPoint (s,0))) := by
    simp only [B,hs,↓reduceIte]
  have Bfar (y : Y) {s : ℝ} (hs : 1 / 8 ≤ |s|) : B (y,s) = |s| := by
    simp only [B,not_lt.mpr hs,↓reduceIte]
  refine ⟨B,?_,fun y s hs => Bfar y hs,?_,?_⟩
  · intro x
    obtain ⟨y,s⟩ := x
    by_cases hs : |s| < 1 / 8
    · have openS : IsOpen {x : Y × ℝ | |x.2| < 1 / 8} := isOpen_lt continuous_snd.abs continuous_const
      have ev : B =ᶠ[𝓝 ((y,s) : Y × ℝ)] fun x : Y × ℝ => T (κ (x.1,diagPoint (x.2,0))) := by
        filter_upwards [openS.mem_nhds (show ((y,s) : Y × ℝ) ∈ {x : Y × ℝ | |x.2| < 1 / 8} from hs)]
          with x hx
        exact Bnear x.1 hx
      have section_ : ContMDiff (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,Ambient 2)) ∞
          (fun x : Y × ℝ => ((x.1,diagPoint (x.2,0)) : Y × Ambient 2)) :=
        contMDiff_fst.prodMk
          ((contDiff_diagPoint.comp (contDiff_id.prodMk contDiff_const)).comp_contMDiff contMDiff_snd)
      have inSrc : ((y,diagPoint (s,0)) : Y × Ambient 2) ∈ κ.source :=
        src (by linarith [normG (baseG hs)])
      have chart : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,P) ∞
          (fun x : Y × ℝ => κ (x.1,diagPoint (x.2,0))) (y,s) :=
        ContMDiffAt.comp (g:=κ) (f:=fun x : Y × ℝ => ((x.1,diagPoint (x.2,0)) : Y × Ambient 2))
          (y,s) (smooth.contMDiffAt (κ.open_source.mem_nhds inSrc)) section_.contMDiffAt
      have total : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
          (fun x : Y × ℝ => T (κ (x.1,diagPoint (x.2,0)))) (y,s) :=
        ContMDiffAt.comp (g:=T) (f:=fun x : Y × ℝ => κ (x.1,diagPoint (x.2,0))) (y,s)
          (smoothT _ (baseΓ y hs)).contMDiffAt chart
      exact total.congr_of_eventuallyEq ev
    · have far : a₀ < |s| := by linarith [not_lt.mp hs]
      have openS : IsOpen {x : Y × ℝ | a₀ < |x.2|} := isOpen_lt continuous_const continuous_snd.abs
      have ev : B =ᶠ[𝓝 ((y,s) : Y × ℝ)] fun x : Y × ℝ => |x.2| := by
        filter_upwards [openS.mem_nhds (show ((y,s) : Y × ℝ) ∈ {x : Y × ℝ | a₀ < |x.2|} from far)]
          with x hx
        by_cases near : |x.2| < 1 / 8
        · change B (x.1,x.2) = |x.2|
          rw [Bnear x.1 near]
          exact Traw x.1 near hx
        · exact Bfar x.1 (not_lt.mp near)
      have s0 : s ≠ 0 := by
        rintro rfl
        rw [abs_zero] at far
        linarith
      have total : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun x : Y × ℝ => |x.2|) (y,s) :=
        ContMDiffAt.comp (g:=fun r : ℝ => |r|) (f:=(Prod.snd : Y × ℝ → ℝ)) (y,s)
          (contDiffAt_abs (n:=⊤) s0).contMDiffAt contMDiffAt_snd
      exact total.congr_of_eventuallyEq ev
  · intro y s hs
    by_cases near : |s| < 1 / 8
    · rw [Bnear y near]
      exact abs_le.mpr ⟨Tlow y near,Thigh y near⟩
    · rw [Bfar y (not_lt.mp near),abs_abs]
      linarith
  · intro y z hz
    have point : z = diagPoint (diagS z,diagH z) := (diagPoint_diagCoord z).symm
    have sq := norm_sq_diag z
    have one : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    by_cases hs : |diagS z| < 1 / 8
    · rw [Bnear y hs]
      by_cases hh : diagH z ∈ Ioo (-(3 / 8) : ℝ) (3 / 8)
      · have c := cutBase y hs hh
        rw [←point] at c
        exact c
      · have notCore : z ∉ diagCore a₀ := by
          intro mem
          have m2 : |diagH z| ≤ 1 / 4 := mem.2
          exact hh ⟨by linarith [(abs_le.mp m2).1],by linarith [(abs_le.mp m2).2]⟩
        rw [offCore (by linarith) notCore]
        have lowT := Tlow y hs
        have highT := Thigh y hs
        by_cases sign' : diagH z ≤ -(3 / 8)
        · exact iff_of_true (by linarith [abs_nonneg (diagS z)]) (by linarith)
        · have big : 3 / 8 ≤ diagH z := by
            by_contra h
            exact hh ⟨not_le.mp sign',not_le.mp h⟩
          exact iff_of_false (by linarith) (by linarith)
    · have far := not_lt.mp hs
      have notCore : z ∉ diagCore a₀ := by
        intro mem
        have m1 : |diagS z| ≤ a₀ := mem.1
        linarith
      rw [Bfar y far,offCore (by linarith) notCore]

variable [NeZero m]

/-- Disk recognition from the germ of the body in its tubular chart. The
body is closed, is the capped handle off the image of the core `|s| ≤ a₀`,
`|h| ≤ 1/4` with `a₀ < 1/8`, and at each frontier point over the core has a
local defining function with positive derivative along the diagonal of the
chart. No profile is given. The body may add or remove material and may
vary along the rim. -/
theorem disk_of_diagonal_germ (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {a₀ : ℝ} (h0 : 0 ≤ a₀) (ha : a₀ < 1 / 8) {Ω : Set P} (closed : IsClosed Ω)
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ diagCore a₀) → (p ∈ Ω ↔ p ∈ handleBody m))
    (sign : ∀ (y : Y) (z : Ambient 2), z ∈ diagCore a₀ → κ (y,z) ∈ frontier Ω → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (κ (y,z)) ∧ (∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ Ω ↔ φ p ≤ 0)) ∧
      0 < deriv (fun τ : ℝ => φ (κ (y,z + τ • diagUp))) 0) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = Ω := by
  obtain ⟨B,sB,far,near,rounded⟩ :=
    exists_profile_of_transverse_germ κ smooth inv box raw h0 ha closed agree sign
  refine disk_of_diagonal_rim_family κ smooth inv box rimMem rimSurj raw sB le_rfl far near closed
    rounded (fun p hp => agree p (fun h => hp ?_))
  exact image_mono (prod_mono_right (diagCore_subset_unit ha.le)) h

end DiagonalCorner

open DiagonalCorner
variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation from the germ of its capped body in a tubular chart of
the rims: agreement with the capped handle off the core, and one transverse
direction, the diagonal of the chart, at the frontier points over the
core. -/
theorem StandardHandlePresentation.puncturedPresentation_of_diagonal_germ [T2Space M]
    [CompactSpace M] (A : StandardHandlePresentation f)
    (κ : OpenPartialHomeomorph (Y × Ambient 2) P)
    (smooth : ContMDiffOn (I.prod 𝓘(ℝ,Ambient 2)) 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) (I.prod 𝓘(ℝ,Ambient 2)) ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:Ambient 2) 2 ⊆ κ.source)
    (rimMem : ∀ y, κ (y,0) ∈ attachingRims m)
    (rimSurj : ∀ p ∈ attachingRims m, ∃ y, κ (y,0) = p)
    (raw : ∀ (y : Y) (z : Ambient 2), ‖z‖ ≤ 2 → (κ (y,z) ∈ handleBody m ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    {a₀ : ℝ} (h0 : 0 ≤ a₀) (ha : a₀ < 1 / 8)
    (agree : ∀ p, p ∉ κ '' (univ ×ˢ diagCore a₀) → (p ∈ A.cappedBody ↔ p ∈ handleBody m))
    (sign : ∀ (y : Y) (z : Ambient 2), z ∈ diagCore a₀ → κ (y,z) ∈ frontier A.cappedBody →
      ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (κ (y,z)) ∧
      (∀ᶠ p in 𝓝 (κ (y,z)), (p ∈ A.cappedBody ↔ φ p ≤ 0)) ∧
      0 < deriv (fun τ : ℝ => φ (κ (y,z + τ • diagUp))) 0) :
    Nonempty (PuncturedPresentation (m+1) M N) :=
  A.puncturedPresentation_of_disk (disk_of_diagonal_germ κ smooth inv box rimMem rimSurj raw
    h0 ha A.compact_cappedBody.isClosed agree sign)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.contDiffAt_cornerShift,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.exists_profile_of_transverse_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiagonalCorner.disk_of_diagonal_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_diagonal_germ
