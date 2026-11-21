import ExtendibilityPaper.SectionNine.ReverseArmSourceCutHole
import ExtendibilityPaper.SectionNine.ReverseActualArmSource

/-! # The equatorial strip of the doubled source

The model is the product `Y × ℝ` of a Euclidean space with the height
line. The cross-section of the unit body at the height `h` with `|h| < 1`
is the round ball of radius `√(1 - h²)`. Scaling each cross-section to the
unit ball,

`(z,h) ↦ (z / √(1 - h²), h)`,

is a smooth chart of the open slab `|h| < 1` onto itself. It maps the part
of the unit body at heights `|h| < c` onto the product of the closed unit
ball with the open interval `(-c,c)`, and the part of the unit sphere there
onto the product of the unit sphere with that interval.

Two sheets with smooth holes are joined on a round core
`Θ '' closedBall 0 1`. Near the cap of the core about the pole `e` of depth
`ε` the first hole is the exterior of the core, and near the cap about `-e`
the second hole is. Hence near the equatorial band of the sphere both
sheets lie in the core. The strip of the doubled source over the part of
the core at heights `|h| < c ≤ ε` is therefore open, the immersion is
injective on it, and the scaled coordinate is a bijection of the strip onto
the product of the closed unit ball of the horizontal space with `(-c,c)`.
The coordinate is the immersion followed by a smooth chart of the ambient
space. The flat disk at height zero corresponds to the slice at zero. Its
rim, and the whole lateral part of the strip, lies in the boundary of the
source.

The disk cuts the source into two closed halves. Each half lies on one
sheet, the immersion is injective on it, the halves cover the source and
meet exactly in the disk. The image of a half is the outer ball with the
interior of the union of its hole and the closed half of the core removed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseActualArmSource

section Model
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem slab_radicand_pos {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - h ^ 2 := by
  nlinarith [hh.1, hh.2]

theorem slab_sqrt_pos {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) : 0 < Real.sqrt (1 - h ^ 2) :=
  Real.sqrt_pos.mpr (slab_radicand_pos hh)

theorem slab_sqrt_sq {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (slab_radicand_pos hh).le

/-- The scaling of the spherical cross-sections of the unit body to the
unit ball. -/
def slabMap (p : Y × ℝ) : Y × ℝ := ((Real.sqrt (1 - p.2 ^ 2))⁻¹ • p.1, p.2)

/-- The scaling of the unit ball to the cross-sections of the unit body. -/
def slabInverse (q : Y × ℝ) : Y × ℝ := (Real.sqrt (1 - q.2 ^ 2) • q.1, q.2)

theorem slabInverse_slabMap {p : Y × ℝ} (hp : p.2 ∈ Ioo (-1 : ℝ) 1) :
    slabInverse (slabMap p) = p := by
  apply Prod.ext
  · change Real.sqrt (1 - p.2 ^ 2) • ((Real.sqrt (1 - p.2 ^ 2))⁻¹ • p.1) = p.1
    rw [smul_smul, mul_inv_cancel₀ (slab_sqrt_pos hp).ne', one_smul]
  · rfl

theorem slabMap_slabInverse {q : Y × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 1) :
    slabMap (slabInverse q) = q := by
  apply Prod.ext
  · change (Real.sqrt (1 - q.2 ^ 2))⁻¹ • (Real.sqrt (1 - q.2 ^ 2) • q.1) = q.1
    rw [smul_smul, inv_mul_cancel₀ (slab_sqrt_pos hq).ne', one_smul]
  · rfl

theorem contDiffOn_slab_sqrt :
    ContDiffOn ℝ ∞ (fun p : Y × ℝ => Real.sqrt (1 - p.2 ^ 2)) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
  ContDiffOn.sqrt (contDiff_const.sub (contDiff_snd.pow 2)).contDiffOn
    (fun _ hp => (slab_radicand_pos hp.2).ne')

theorem contDiffOn_slabMap : ContDiffOn ℝ ∞ (slabMap (Y := Y)) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
  ((contDiffOn_slab_sqrt.inv (fun _ hp => (slab_sqrt_pos hp.2).ne')).smul
    contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn

theorem contDiffOn_slabInverse :
    ContDiffOn ℝ ∞ (slabInverse (Y := Y)) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
  (contDiffOn_slab_sqrt.smul contDiff_fst.contDiffOn).prodMk contDiff_snd.contDiffOn

/-- The scaling of the cross-sections as a chart of the open slab
`|h| < 1` onto itself. -/
def slabChart : OpenPartialHomeomorph (Y × ℝ) (Y × ℝ) where
  toFun := slabMap
  invFun := slabInverse
  source := univ ×ˢ Ioo (-1 : ℝ) 1
  target := univ ×ˢ Ioo (-1 : ℝ) 1
  map_source' := fun _ hp => ⟨mem_univ _,hp.2⟩
  map_target' := fun _ hq => ⟨mem_univ _,hq.2⟩
  left_inv' := fun _ hp => slabInverse_slabMap hp.2
  right_inv' := fun _ hq => slabMap_slabInverse hq.2
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_univ.prod isOpen_Ioo
  continuousOn_toFun := contDiffOn_slabMap.continuousOn
  continuousOn_invFun := contDiffOn_slabInverse.continuousOn

@[simp] theorem slabChart_apply (p : Y × ℝ) : slabChart p = slabMap p := rfl
@[simp] theorem slabChart_symm_apply (q : Y × ℝ) : slabChart.symm q = slabInverse q := rfl
theorem slabChart_source : (slabChart (Y := Y)).source = univ ×ˢ Ioo (-1 : ℝ) 1 := rfl
theorem slabChart_target : (slabChart (Y := Y)).target = univ ×ˢ Ioo (-1 : ℝ) 1 := rfl

theorem contDiffOn_slabChart : ContDiffOn ℝ ∞ (slabChart (Y := Y)) slabChart.source :=
  contDiffOn_slabMap

theorem contDiffOn_slabChart_symm : ContDiffOn ℝ ∞ (slabChart (Y := Y)).symm slabChart.target :=
  contDiffOn_slabInverse

/-- At heights `|h| < 1` the unit body is the part where the scaled
horizontal coordinate has norm at most one. -/
theorem mem_unitBody_iff_slab {p : Y × ℝ} (hp : |p.2| < 1) :
    p ∈ unitBody ↔ ‖(slabMap p).1‖ ≤ 1 := by
  have hh : p.2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have s := slab_sqrt_pos hh
  have sq := slab_sqrt_sq hh
  change ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ↔ ‖(Real.sqrt (1 - p.2 ^ 2))⁻¹ • p.1‖ ≤ 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s, mul_one,
    ← sq_le_sq₀ (norm_nonneg _) s.le, sq]
  constructor <;> intro h <;> linarith

/-- At heights `|h| < 1` the unit sphere is the part where the scaled
horizontal coordinate has norm one. -/
theorem unitSphere_iff_slab {p : Y × ℝ} (hp : |p.2| < 1) :
    ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ↔ ‖(slabMap p).1‖ = 1 := by
  have hh : p.2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hp
  have s := slab_sqrt_pos hh
  have sq := slab_sqrt_sq hh
  change ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ↔ ‖(Real.sqrt (1 - p.2 ^ 2))⁻¹ • p.1‖ = 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_eq_iff_eq_mul₀ s.ne', mul_one,
    ← sq_eq_sq₀ (norm_nonneg _) s.le, sq]
  constructor <;> intro h <;> linarith

/-- The scaling maps the part of the unit body at heights `|h| < c` onto
the product of the closed unit ball with the interval `(-c,c)`. -/
theorem slabMap_image_unitBody {c : ℝ} (hc1 : c ≤ 1) :
    slabMap '' (unitBody (Y := Y) ∩ {p | |p.2| < c}) = closedBall (0 : Y) 1 ×ˢ Ioo (-c) c := by
  ext q
  constructor
  · rintro ⟨p,⟨hb,hh⟩,rfl⟩
    have hh' : |p.2| < c := hh
    refine ⟨?_,abs_lt.mp hh'⟩
    rw [mem_closedBall_zero_iff]
    exact (mem_unitBody_iff_slab (hh'.trans_le hc1)).mp hb
  · rintro ⟨hq1,hq2⟩
    have hh : |q.2| < c := abs_lt.mpr hq2
    have h1 : q.2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hh.trans_le hc1)
    have small : |(slabInverse q).2| < 1 := hh.trans_le hc1
    refine ⟨slabInverse q,⟨?_,hh⟩,slabMap_slabInverse h1⟩
    rw [mem_unitBody_iff_slab small, slabMap_slabInverse h1]
    exact mem_closedBall_zero_iff.mp hq1

/-- The scaling maps the part of the unit sphere at heights `|h| < c` onto
the product of the unit sphere with the interval `(-c,c)`. -/
theorem slabMap_image_unitSphere {c : ℝ} (hc1 : c ≤ 1) :
    slabMap '' ({p : Y × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1} ∩ {p | |p.2| < c}) =
      sphere (0 : Y) 1 ×ˢ Ioo (-c) c := by
  ext q
  constructor
  · rintro ⟨p,⟨hb,hh⟩,rfl⟩
    have hh' : |p.2| < c := hh
    refine ⟨?_,abs_lt.mp hh'⟩
    rw [mem_sphere_zero_iff_norm]
    exact (unitSphere_iff_slab (hh'.trans_le hc1)).mp hb
  · rintro ⟨hq1,hq2⟩
    have hh : |q.2| < c := abs_lt.mpr hq2
    have h1 : q.2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hh.trans_le hc1)
    have small : |(slabInverse q).2| < 1 := hh.trans_le hc1
    refine ⟨slabInverse q,⟨?_,hh⟩,slabMap_slabInverse h1⟩
    change ‖(slabInverse q).1‖ ^ 2 + (slabInverse q).2 ^ 2 = 1
    rw [unitSphere_iff_slab small, slabMap_slabInverse h1]
    exact mem_sphere_zero_iff_norm.mp hq1

end Model

section Source
variable {d : ℕ} [NeZero d]

/-- Two sheets with smooth holes joined on a round core. Near the cap of
the core about `e` of depth `ε` the first hole is the exterior of the core,
and near the cap about `-e` the second hole is. -/
structure EquatorData (P : SheetPair d) (G : Bool → SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d) (ε : ℝ) : Prop where
  sheet : ∀ k, P.sheet k = closedBall P.center P.radius \ interior (G k).image
  core : Θ '' closedBall 0 1 = P.core
  upper : CapExterior (G false) Θ e ε
  lower : CapExterior (G true) Θ (-e) ε

/-- The strip of the source over the part of the core at heights
`|h| < c`. -/
def strip (P : SheetPair d) (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (e : Ambient d) (c : ℝ) : Set P.Source :=
  P.physical ⁻¹' (Θ '' {b | ‖b‖ ≤ 1 ∧ |⟪e,b⟫_ℝ| < c})

/-- The cut disk of the source: the part over the flat disk of the core at
height zero. -/
def equatorDisk (P : SheetPair d) (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (e : Ambient d) : Set P.Source :=
  P.physical ⁻¹' (Θ '' {b | ‖b‖ ≤ 1 ∧ ⟪e,b⟫_ℝ = 0})

/-- The two closed halves of the source. The first is the first sheet off
the open upper half of the core, the second is the second sheet off the
open lower half. -/
def half (P : SheetPair d) (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (e : Ambient d) : Bool → Set P.Source
  | false => range (P.embed false) ∩ {p | P.physical p ∉ Θ '' {b | ‖b‖ ≤ 1 ∧ 0 < ⟪e,b⟫_ℝ}}
  | true => range (P.embed true) ∩ {p | P.physical p ∉ Θ '' {b | ‖b‖ ≤ 1 ∧ ⟪e,b⟫_ℝ < 0}}

/-- Near the cap the complement of the core lies in the open hole. -/
theorem capExterior_open {H : SmoothDiskEmbedding d}
    {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {n : Ambient d} {ε : ℝ}
    (X : CapExterior H Θ n ε) :
    ∃ U : Set (Ambient d), IsOpen U ∧
      (∀ u : Ambient d, ‖u‖ = 1 → -ε ≤ ⟪n,u⟫_ℝ → Θ u ∈ U) ∧
      ∀ x ∈ U, x ∉ Θ '' closedBall 0 1 → x ∈ interior H.image := by
  obtain ⟨U,openU,cap,extU⟩ := X.exterior
  refine ⟨U,openU,cap,fun x hx out => ?_⟩
  have closed : IsClosed (Θ '' closedBall (0 : Ambient d) 1) :=
    ((isCompact_closedBall _ _).image Θ.continuous).isClosed
  exact interior_maximal extU (openU.sdiff closed) ⟨hx,out⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- The interior of the union of a hole with the closed half of the core
on the side of its cap is the open hole together with the part of the core
strictly on that side. -/
theorem interior_union_halfCore {H : SmoothDiskEmbedding d}
    {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {n : Ambient d} (hn : ‖n‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (X : CapExterior H Θ n ε) :
    interior (H.image ∪ Θ '' {b | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪n,b⟫_ℝ}) =
      interior H.image ∪ Θ '' {b | ‖b‖ ≤ 1 ∧ 0 < ⟪n,b⟫_ℝ} := by
  obtain ⟨U,openU,cap,extU⟩ := X.exterior
  have closedSet : IsClosed {b : Ambient d | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪n,b⟫_ℝ} :=
    (isClosed_le continuous_norm continuous_const).and
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have closedHalf : IsClosed (Θ '' {b : Ambient d | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪n,b⟫_ℝ}) :=
    Θ.toHomeomorph.isClosedMap _ closedSet
  apply Subset.antisymm
  · intro x hx
    by_cases far : x ∈ Θ '' {b : Ambient d | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪n,b⟫_ℝ}
    · obtain ⟨b,⟨hb,hh⟩,rfl⟩ := far
      rcases hh.eq_or_lt with zero | pos
      · exfalso
        have cont : Continuous fun t : ℝ => Θ ((1 - t) • b - (t / 2) • n) :=
          Θ.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).sub
            ((continuous_id.div_const 2).smul continuous_const))
        have lim : Tendsto (fun t : ℝ => Θ ((1 - t) • b - (t / 2) • n)) (𝓝[>] (0 : ℝ))
            (𝓝 (Θ b)) := by
          have h := cont.tendsto 0
          simp only [sub_zero, one_smul, zero_div, zero_smul] at h
          exact h.mono_left nhdsWithin_le_nhds
        have ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            Θ ((1 - t) • b - (t / 2) • n) ∈
              interior (H.image ∪ Θ '' {b : Ambient d | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪n,b⟫_ℝ}) ∧
              t ∈ Ioo (0 : ℝ) 1 := by
          filter_upwards [lim.eventually (isOpen_interior.mem_nhds hx),
            Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht t1
          exact ⟨ht,t1⟩
        obtain ⟨t,hin,t0,t1⟩ := ev.exists
        have norm : ‖(1 - t) • b - (t / 2) • n‖ < 1 := by
          have tri := norm_sub_le ((1 - t) • b) ((t / 2) • n)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2), hn, mul_one] at tri
          nlinarith
        have height : ⟪n,(1 - t) • b - (t / 2) • n⟫_ℝ < 0 := by
          rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hn, ← zero]
          nlinarith
        rcases interior_subset hin with inH | ⟨b'',⟨_,hh''⟩,eq⟩
        · exact disjoint_left.mp X.disjoint inH
            ⟨(1 - t) • b - (t / 2) • n,mem_ball_zero_iff.mpr norm,rfl⟩
        · rw [Θ.injective eq] at hh''
          linarith
      · exact Or.inr ⟨b,⟨hb,pos⟩,rfl⟩
    · left
      exact interior_maximal (fun y hy => (interior_subset hy.1).resolve_right hy.2)
        (isOpen_interior.sdiff closedHalf) ⟨hx,far⟩
  · rintro x (hx | ⟨b,⟨hb,pos⟩,rfl⟩)
    · exact interior_mono subset_union_left hx
    · have openPos : IsOpen {b : Ambient d | 0 < ⟪n,b⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have openBall : IsOpen {b : Ambient d | ‖b‖ < 1} :=
        isOpen_lt continuous_norm continuous_const
      have openO : IsOpen (Θ '' ({b : Ambient d | ‖b‖ < 1} ∩ {b | 0 < ⟪n,b⟫_ℝ}) ∪
          (U ∩ Θ '' {b : Ambient d | 0 < ⟪n,b⟫_ℝ})) :=
        (Θ.toHomeomorph.isOpenMap _ (openBall.inter openPos)).union
          (openU.inter (Θ.toHomeomorph.isOpenMap _ openPos))
      refine interior_maximal ?_ openO ?_
      · rintro y (⟨b',⟨lt,pos'⟩,rfl⟩ | ⟨hU,b',pos',rfl⟩)
        · exact Or.inr ⟨b',⟨le_of_lt lt,le_of_lt pos'⟩,rfl⟩
        · by_cases hb' : ‖b'‖ ≤ 1
          · exact Or.inr ⟨b',⟨hb',le_of_lt pos'⟩,rfl⟩
          · left
            apply extU
            refine ⟨hU,?_⟩
            rintro ⟨b'',hb'',eq⟩
            rw [Θ.injective eq] at hb''
            exact hb' (mem_closedBall_zero_iff.mp hb'')
      · rcases hb.lt_or_eq with lt | unit
        · exact Or.inl ⟨b,⟨lt,pos⟩,rfl⟩
        · exact Or.inr ⟨cap b unit (by linarith),b,pos,rfl⟩

/-- The immersion is injective over the core. -/
theorem injOn_physical_core (P : SheetPair d) : InjOn P.physical (P.physical ⁻¹' P.core) := by
  intro p hp p' _ eq
  obtain ⟨j,x,rfl⟩ := P.exists_embed p
  obtain ⟨j',y,rfl⟩ := P.exists_embed p'
  exact (P.embed_eq_iff x y).mpr ⟨eq,Or.inr hp⟩

/-- The immersion is injective on each sheet. -/
theorem injOn_physical_range (P : SheetPair d) (k : Bool) :
    InjOn P.physical (range (P.embed k)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
  exact congrArg (P.embed k) (Subtype.ext eq)

variable {P : SheetPair d} {G : Bool → SmoothDiskEmbedding d}
  {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {e : Ambient d} {ε : ℝ}

namespace EquatorData
variable (D : EquatorData P G Θ e ε)
include D

/-- The cap data of the sheet `k`, about the pole `e` for the first sheet
and `-e` for the second. -/
theorem cap (k : Bool) : CapExterior (G k) Θ (cond k (-e) e) ε := by
  cases k
  · exact D.upper
  · exact D.lower

theorem core_mem_sheet (k : Bool) {b : Ambient d} (hb : ‖b‖ ≤ 1) : Θ b ∈ P.sheet k := by
  apply P.core_sheet k
  rw [← D.core]
  exact ⟨b,mem_closedBall_zero_iff.mpr hb,rfl⟩

/-- Near the cap of its hole a sheet lies in the core. -/
theorem sheet_near_cap (k : Bool) :
    ∃ U : Set (Ambient d), IsOpen U ∧
      (∀ u : Ambient d, ‖u‖ = 1 → -ε ≤ ⟪cond k (-e) e,u⟫_ℝ → Θ u ∈ U) ∧
      ∀ x ∈ U, x ∈ P.sheet k → x ∈ Θ '' closedBall 0 1 := by
  obtain ⟨U,openU,capU,inU⟩ := capExterior_open (D.cap k)
  refine ⟨U,openU,capU,fun x hx hs => ?_⟩
  by_contra out
  have mem := (D.sheet k).subset hs
  exact mem.2 (inU x hx out)

theorem strip_subset_core (c : ℝ) : strip P Θ e c ⊆ P.physical ⁻¹' P.core := by
  rintro p ⟨b,⟨hb,_⟩,eq⟩
  change P.physical p ∈ P.core
  rw [← eq, ← D.core]
  exact ⟨b,mem_closedBall_zero_iff.mpr hb,rfl⟩

/-- The strip at heights `|h| < c ≤ ε` is open in the source. -/
theorem isOpen_strip {c : ℝ} (hcε : c ≤ ε) : IsOpen (strip P Θ e c) := by
  obtain ⟨U₁,open₁,cap₁,in₁⟩ := D.sheet_near_cap false
  obtain ⟨U₂,open₂,cap₂,in₂⟩ := D.sheet_near_cap true
  have openBand : IsOpen {b : Ambient d | |⟪e,b⟫_ℝ| < c} :=
    isOpen_lt (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const
  have openBall : IsOpen {b : Ambient d | ‖b‖ < 1} := isOpen_lt continuous_norm continuous_const
  have openW : IsOpen (Θ '' ({b : Ambient d | ‖b‖ < 1} ∩ {b | |⟪e,b⟫_ℝ| < c}) ∪
      (U₁ ∩ U₂ ∩ Θ '' {b : Ambient d | |⟪e,b⟫_ℝ| < c})) :=
    (Θ.toHomeomorph.isOpenMap _ (openBall.inter openBand)).union
      ((open₁.inter open₂).inter (Θ.toHomeomorph.isOpenMap _ openBand))
  have eq : strip P Θ e c = P.physical ⁻¹' (Θ '' ({b : Ambient d | ‖b‖ < 1} ∩
      {b | |⟪e,b⟫_ℝ| < c}) ∪ (U₁ ∩ U₂ ∩ Θ '' {b : Ambient d | |⟪e,b⟫_ℝ| < c})) := by
    ext p
    constructor
    · rintro ⟨b,⟨hb,hh⟩,eq⟩
      refine mem_preimage.mpr ?_
      rw [← eq]
      rcases hb.lt_or_eq with lt | unit
      · exact Or.inl ⟨b,⟨lt,hh⟩,rfl⟩
      · have h2 := abs_lt.mp hh
        refine Or.inr ⟨⟨cap₁ b unit ?_,cap₂ b unit ?_⟩,b,hh,rfl⟩
        · change -ε ≤ ⟪e,b⟫_ℝ
          linarith
        · change -ε ≤ ⟪-e,b⟫_ℝ
          rw [inner_neg_left]
          linarith
    · rintro (⟨b,⟨lt,hh⟩,eq⟩ | ⟨⟨h₁,h₂⟩,b,hh,eq⟩)
      · exact ⟨b,⟨le_of_lt lt,hh⟩,eq⟩
      · obtain ⟨k,x,rfl⟩ := P.exists_embed p
        have val : Θ b = x.val := eq
        have inCore : x.val ∈ Θ '' closedBall 0 1 := by
          cases k
          · exact in₁ _ h₁ x.property
          · exact in₂ _ h₂ x.property
        obtain ⟨b',hb',eq'⟩ := inCore
        have same : b' = b := Θ.injective (eq'.trans val.symm)
        subst same
        exact ⟨b',⟨mem_closedBall_zero_iff.mp hb',hh⟩,eq⟩
  rw [eq]
  exact openW.preimage P.continuous_physical

/-- The immersion is injective on the strip. -/
theorem injOn_strip (c : ℝ) : InjOn P.physical (strip P Θ e c) :=
  (injOn_physical_core P).mono (D.strip_subset_core c)

end EquatorData

section Chart
variable (Θ) (e) (he : ‖e‖ = 1)

/-- The chart of the ambient space which in the round coordinates of the
core scales the cross-sections orthogonal to the pole to the unit ball. -/
def stripChart : OpenPartialHomeomorph (Ambient d) (normalHyperplane e × ℝ) :=
  Θ.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    ((normalFrame e he).symm.toHomeomorph.toOpenPartialHomeomorph.trans slabChart)

theorem stripChart_apply (x : Ambient d) :
    stripChart Θ e he x = slabMap ((normalFrame e he).symm (Θ.symm x)) := rfl

theorem stripChart_symm_apply (q : normalHyperplane e × ℝ) :
    (stripChart Θ e he).symm q = Θ (normalFrame e he (slabInverse q)) := rfl

theorem mem_stripChart_source {x : Ambient d} :
    x ∈ (stripChart Θ e he).source ↔ |⟪e,Θ.symm x⟫_ℝ| < 1 := by
  constructor
  · intro h
    exact abs_lt.mpr h.2.2.2
  · intro h
    exact ⟨mem_univ _,mem_univ _,mem_univ _,abs_lt.mp h⟩

theorem mem_stripChart_target {q : normalHyperplane e × ℝ} :
    q ∈ (stripChart Θ e he).target ↔ |q.2| < 1 := by
  constructor
  · intro h
    exact abs_lt.mpr h.1.1.2
  · intro h
    exact ⟨⟨⟨mem_univ _,abs_lt.mp h⟩,mem_univ _⟩,mem_univ _⟩

theorem contDiffOn_stripChart :
    ContDiffOn ℝ ∞ (stripChart Θ e he) (stripChart Θ e he).source := by
  have inner : ContDiff ℝ ∞ fun x : Ambient d => (normalFrame e he).symm (Θ.symm x) :=
    (normalFrame e he).symm.contDiff.comp Θ.symm.contMDiff.contDiff
  exact contDiffOn_slabMap.comp inner.contDiffOn
    (fun x hx => ⟨mem_univ _,abs_lt.mp ((mem_stripChart_source Θ e he).mp hx)⟩)

theorem contDiffOn_stripChart_symm :
    ContDiffOn ℝ ∞ (stripChart Θ e he).symm (stripChart Θ e he).target := by
  have outer : ContDiff ℝ ∞ fun z : normalHyperplane e × ℝ => Θ (normalFrame e he z) :=
    Θ.contMDiff.contDiff.comp (normalFrame e he).contDiff
  exact outer.comp_contDiffOn (contDiffOn_slabInverse.mono
    (fun q hq => ⟨mem_univ _,abs_lt.mp ((mem_stripChart_target Θ e he).mp hq)⟩))

variable (P)

/-- The coordinate of the strip: the horizontal part of the round
coordinate of the core scaled to the unit ball, and the height. -/
def stripCoord (p : P.Source) : normalHyperplane e × ℝ :=
  slabMap ((normalFrame e he).symm (Θ.symm (P.physical p)))

/-- The strip coordinate is the immersion followed by the ambient chart. -/
theorem stripCoord_eq (p : P.Source) :
    stripCoord P Θ e he p = stripChart Θ e he (P.physical p) := rfl

theorem stripCoord_snd (p : P.Source) :
    (stripCoord P Θ e he p).2 = ⟪e,Θ.symm (P.physical p)⟫_ℝ := rfl

variable {P} {Θ} {e}

/-- The image of the strip lies in the domain of the ambient chart. -/
theorem physical_strip_subset_source {c : ℝ} (hc1 : c ≤ 1) :
    P.physical '' strip P Θ e c ⊆ (stripChart Θ e he).source := by
  rintro _ ⟨p,⟨b,⟨_,hh⟩,eq⟩,rfl⟩
  rw [mem_stripChart_source, ← eq, Θ.symm_apply_apply]
  exact hh.trans_le hc1

/-- The strip coordinate is a bijection of the strip at heights `|h| < c`
onto the product of the closed unit ball of the horizontal space with the
interval `(-c,c)`. -/
theorem bijOn_stripCoord (D : EquatorData P G Θ e ε) {c : ℝ} (hc1 : c ≤ 1) :
    BijOn (stripCoord P Θ e he) (strip P Θ e c)
      (closedBall (0 : normalHyperplane e) 1 ×ˢ Ioo (-c) c) := by
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨b,⟨hb,hh⟩,eq⟩
    have sym : Θ.symm (P.physical p) = b := by rw [← eq, Θ.symm_apply_apply]
    have mem : (normalFrame e he).symm b ∈
        unitBody ∩ {q : normalHyperplane e × ℝ | |q.2| < c} := by
      refine ⟨?_,hh⟩
      change ‖((normalFrame e he).symm b).1‖ ^ 2 + ((normalFrame e he).symm b).2 ^ 2 ≤ 1
      rw [normalFrame_symm_norm_sq]
      nlinarith [norm_nonneg b]
    have img := mem_image_of_mem slabMap mem
    rw [slabMap_image_unitBody hc1] at img
    change slabMap ((normalFrame e he).symm (Θ.symm (P.physical p))) ∈ _
    rw [sym]
    exact img
  · intro p hp p' hp' eq
    apply D.injOn_strip c hp hp'
    exact (stripChart Θ e he).injOn (physical_strip_subset_source he hc1 ⟨p,hp,rfl⟩)
      (physical_strip_subset_source he hc1 ⟨p',hp',rfl⟩) eq
  · intro q hq
    rw [← slabMap_image_unitBody hc1] at hq
    obtain ⟨z,⟨hz,hh⟩,rfl⟩ := hq
    have hb : ‖normalFrame e he z‖ ≤ 1 := by
      have h1 : ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1 := hz
      rw [← normalFrame_norm_sq e he] at h1
      nlinarith [norm_nonneg (normalFrame e he z)]
    have height : ⟪e,normalFrame e he z⟫_ℝ = z.2 := by
      rw [← normalFrame_symm_snd e he, ContinuousLinearEquiv.symm_apply_apply]
    have hh' : |z.2| < c := hh
    refine ⟨P.embed false ⟨Θ (normalFrame e he z),D.core_mem_sheet false hb⟩,?_,?_⟩
    · exact ⟨normalFrame e he z,⟨hb,by rw [height]; exact hh'⟩,rfl⟩
    · change slabMap ((normalFrame e he).symm (Θ.symm (Θ (normalFrame e he z)))) = slabMap z
      rw [Θ.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The strip coordinate maps the cut disk onto the slice at height zero
over the closed unit ball. -/
theorem stripCoord_image_equatorDisk (D : EquatorData P G Θ e ε) :
    stripCoord P Θ e he '' equatorDisk P Θ e =
      closedBall (0 : normalHyperplane e) 1 ×ˢ {(0 : ℝ)} := by
  have bij := bijOn_stripCoord he D (le_refl (1 : ℝ))
  ext q
  constructor
  · rintro ⟨p,⟨b,⟨hb,hh⟩,eq⟩,rfl⟩
    have inStrip : p ∈ strip P Θ e 1 := ⟨b,⟨hb,by rw [hh, abs_zero]; exact one_pos⟩,eq⟩
    refine ⟨(bij.mapsTo inStrip).1,?_⟩
    change (stripCoord P Θ e he p).2 = 0
    rw [stripCoord_snd, ← eq, Θ.symm_apply_apply]
    exact hh
  · rintro ⟨hq1,hq2⟩
    have zero : q.2 = 0 := hq2
    have mem : q ∈ closedBall (0 : normalHyperplane e) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨hq1,by rw [zero]; constructor <;> norm_num⟩
    obtain ⟨p,⟨b,⟨hb,_⟩,eq⟩,rfl⟩ := bij.surjOn mem
    refine ⟨p,⟨b,⟨hb,?_⟩,eq⟩,rfl⟩
    have snd := stripCoord_snd P Θ e he p
    rw [← eq, Θ.symm_apply_apply] at snd
    rw [← snd]
    exact zero

end Chart

namespace EquatorData
variable (D : EquatorData P G Θ e ε)
include D

/-- The two halves cover the source. -/
theorem half_union : half P Θ e false ∪ half P Θ e true = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases inCore : P.physical p ∈ P.core
  · have both : p ∈ range (P.embed false) ∩ range (P.embed true) := by
      rw [P.range_embed_inter]
      exact inCore
    rw [← D.core] at inCore
    obtain ⟨b,_,eq⟩ := inCore
    rcases le_total ⟪e,b⟫_ℝ 0 with low | high
    · left
      refine ⟨both.1,?_⟩
      rintro ⟨b',⟨_,pos⟩,eq'⟩
      rw [Θ.injective (eq'.trans eq.symm)] at pos
      linarith
    · right
      refine ⟨both.2,?_⟩
      rintro ⟨b',⟨_,neg⟩,eq'⟩
      rw [Θ.injective (eq'.trans eq.symm)] at neg
      linarith
  · have off (s : Set (Ambient d)) (hs : s ⊆ closedBall 0 1) : P.physical p ∉ Θ '' s := by
      intro h
      apply inCore
      rw [← D.core]
      exact image_mono hs h
    obtain ⟨k,x,rfl⟩ := P.exists_embed p
    cases k
    · left
      exact ⟨⟨x,rfl⟩,off _ (fun b hb => mem_closedBall_zero_iff.mpr hb.1)⟩
    · right
      exact ⟨⟨x,rfl⟩,off _ (fun b hb => mem_closedBall_zero_iff.mpr hb.1)⟩

/-- The two halves meet exactly in the cut disk. -/
theorem half_inter : half P Θ e false ∩ half P Θ e true = equatorDisk P Θ e := by
  ext p
  constructor
  · rintro ⟨⟨r₁,n₁⟩,⟨r₂,n₂⟩⟩
    have inCore : P.physical p ∈ P.core := by
      have both : p ∈ range (P.embed false) ∩ range (P.embed true) := ⟨r₁,r₂⟩
      rw [P.range_embed_inter] at both
      exact both
    rw [← D.core] at inCore
    obtain ⟨b,hb,eq⟩ := inCore
    have hb' := mem_closedBall_zero_iff.mp hb
    refine ⟨b,⟨hb',?_⟩,eq⟩
    apply le_antisymm
    · by_contra h
      exact n₁ ⟨b,⟨hb',not_le.mp h⟩,eq⟩
    · by_contra h
      exact n₂ ⟨b,⟨hb',not_le.mp h⟩,eq⟩
  · rintro ⟨b,⟨hb,zero⟩,eq⟩
    have inCore : P.physical p ∈ P.core := by
      rw [← eq, ← D.core]
      exact ⟨b,mem_closedBall_zero_iff.mpr hb,rfl⟩
    have both : p ∈ range (P.embed false) ∩ range (P.embed true) := by
      rw [P.range_embed_inter]
      exact inCore
    refine ⟨⟨both.1,?_⟩,⟨both.2,?_⟩⟩
    · rintro ⟨b',⟨_,pos⟩,eq'⟩
      rw [Θ.injective (eq'.trans eq.symm)] at pos
      linarith
    · rintro ⟨b',⟨_,neg⟩,eq'⟩
      rw [Θ.injective (eq'.trans eq.symm)] at neg
      linarith

/-- The immersion is injective on each half. -/
theorem injOn_half (k : Bool) : InjOn P.physical (half P Θ e k) := by
  cases k
  · exact (injOn_physical_range P false).mono inter_subset_left
  · exact (injOn_physical_range P true).mono inter_subset_left

/-- The image of the first half is the outer ball with the interior of the
union of the first hole and the closed upper half of the core removed. -/
theorem physical_image_half_false (he : ‖e‖ = 1) (hε : 0 ≤ ε) :
    P.physical '' half P Θ e false = closedBall P.center P.radius \
      interior ((G false).image ∪ Θ '' {b | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪e,b⟫_ℝ}) := by
  rw [interior_union_halfCore he hε D.upper]
  ext z
  constructor
  · rintro ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
    have mem := (D.sheet false).subset x.property
    exact ⟨mem.1,fun h => h.elim mem.2 hx⟩
  · rintro ⟨hz,hn⟩
    have mem : z ∈ P.sheet false := by
      rw [D.sheet false]
      exact ⟨hz,fun h => hn (Or.inl h)⟩
    exact ⟨P.embed false ⟨z,mem⟩,⟨⟨⟨z,mem⟩,rfl⟩,fun h => hn (Or.inr h)⟩,rfl⟩

/-- The image of the second half is the outer ball with the interior of
the union of the second hole and the closed lower half of the core
removed. -/
theorem physical_image_half_true (he : ‖e‖ = 1) (hε : 0 ≤ ε) :
    P.physical '' half P Θ e true = closedBall P.center P.radius \
      interior ((G true).image ∪ Θ '' {b | ‖b‖ ≤ 1 ∧ ⟪e,b⟫_ℝ ≤ 0}) := by
  have s1 : {b : Ambient d | ‖b‖ ≤ 1 ∧ ⟪e,b⟫_ℝ ≤ 0} = {b | ‖b‖ ≤ 1 ∧ 0 ≤ ⟪-e,b⟫_ℝ} := by
    ext b
    simp only [mem_ofPred_eq, inner_neg_left, neg_nonneg]
  have s2 : {b : Ambient d | ‖b‖ ≤ 1 ∧ ⟪e,b⟫_ℝ < 0} = {b | ‖b‖ ≤ 1 ∧ 0 < ⟪-e,b⟫_ℝ} := by
    ext b
    simp only [mem_ofPred_eq, inner_neg_left, neg_pos]
  rw [s1, interior_union_halfCore ((norm_neg e).trans he) hε D.lower, ← s2]
  ext z
  constructor
  · rintro ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
    have mem := (D.sheet true).subset x.property
    exact ⟨mem.1,fun h => h.elim mem.2 hx⟩
  · rintro ⟨hz,hn⟩
    have mem : z ∈ P.sheet true := by
      rw [D.sheet true]
      exact ⟨hz,fun h => hn (Or.inl h)⟩
    exact ⟨P.embed true ⟨z,mem⟩,⟨⟨⟨z,mem⟩,rfl⟩,fun h => hn (Or.inr h)⟩,rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- At a point of the unit sphere of the core in the cap of the hole `k`
the defining function of that hole has the value one, unless the point is
on the outer sphere. -/
theorem hole_eq_one_or_outer (k : Bool) {b : Ambient d} (unit : ‖b‖ = 1)
    (inCap : -ε ≤ ⟪cond k (-e) e,b⟫_ℝ) :
    P.hole k (Θ b) = 1 ∨ ‖Θ b - P.center‖ = P.radius := by
  have inSheet : Θ b ∈ P.sheet k := D.core_mem_sheet k (le_of_eq unit)
  have reg := (SmoothHoledBall.mem_literalRegion_iff (g := P.hole k) (w := 1) (c := P.center)
    (L := P.radius) (Θ b)).mp inSheet
  by_contra h
  obtain ⟨h1,h2⟩ := not_or.mp h
  have big : 1 < P.hole k (Θ b) := lt_of_le_of_ne reg.2 (Ne.symm h1)
  have inner : ‖Θ b - P.center‖ < P.radius := lt_of_le_of_ne reg.1 h2
  obtain ⟨U,openU,capU,inU⟩ := capExterior_open (D.cap k)
  have openO : IsOpen ({z : Ambient d | 1 < P.hole k z} ∩ {z | ‖z - P.center‖ < P.radius}) :=
    (isOpen_lt continuous_const (P.smooth k).continuous).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have lim : Tendsto (fun t : ℝ => Θ (t • b)) (𝓝[>] (1 : ℝ)) (𝓝 (Θ b)) := by
    have h : Tendsto (fun t : ℝ => Θ (t • b)) (𝓝 (1 : ℝ)) (𝓝 (Θ ((1 : ℝ) • b))) :=
      (Θ.continuous.comp (continuous_id.smul continuous_const)).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ),
      Θ (t • b) ∈ ({z : Ambient d | 1 < P.hole k z} ∩ {z | ‖z - P.center‖ < P.radius}) ∩ U ∧
        1 < t := by
    filter_upwards [lim.eventually ((openO.inter openU).mem_nhds
      ⟨⟨big,inner⟩,capU b unit inCap⟩), self_mem_nhdsWithin] with t ht t1
    exact ⟨ht,t1⟩
  obtain ⟨t,⟨hO,hU⟩,t1⟩ := ev.exists
  have out : Θ (t • b) ∉ Θ '' closedBall 0 1 := by
    rintro ⟨b',hb',eq⟩
    rw [Θ.injective eq] at hb'
    have le := mem_closedBall_zero_iff.mp hb'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), unit, mul_one] at le
    linarith
  have inG := inU _ hU out
  have inSheet' : Θ (t • b) ∈ P.sheet k :=
    (SmoothHoledBall.mem_literalRegion_iff (g := P.hole k) (w := 1) (c := P.center)
      (L := P.radius) (Θ (t • b))).mpr ⟨le_of_lt hO.2,le_of_lt hO.1⟩
  rw [D.sheet k] at inSheet'
  exact inSheet'.2 inG

/-- The lateral part of the strip lies in the boundary of the source: a
point over the unit sphere of the core at a height `|h| ≤ ε` is a boundary
point. -/
theorem isBoundaryPoint_lateral {p : P.Source} {b : Ambient d}
    (eq : P.physical p = Θ b) (unit : ‖b‖ = 1) (band : |⟪e,b⟫_ℝ| ≤ ε) :
    letI := P.atlas.chartedSpace
    (𝓡∂ d).IsBoundaryPoint p := by
  let _ := P.atlas.chartedSpace
  obtain ⟨i,_,iff⟩ := P.isBoundaryPoint_iff p
  refine iff.mpr ?_
  rw [eq]
  apply D.hole_eq_one_or_outer i unit
  have h2 := abs_le.mp band
  cases i
  · change -ε ≤ ⟪e,b⟫_ℝ
    linarith
  · change -ε ≤ ⟪-e,b⟫_ℝ
    rw [inner_neg_left]
    linarith

/-- The rim of the cut disk lies in the boundary of the source. -/
theorem isBoundaryPoint_rim (hε : 0 ≤ ε) {p : P.Source} (hp : p ∈ equatorDisk P Θ e)
    (rim : ‖Θ.symm (P.physical p)‖ = 1) :
    letI := P.atlas.chartedSpace
    (𝓡∂ d).IsBoundaryPoint p := by
  obtain ⟨b,⟨_,zero⟩,eq⟩ := hp
  have unit : ‖b‖ = 1 := by
    rw [← eq, Θ.symm_apply_apply] at rim
    exact rim
  exact D.isBoundaryPoint_lateral eq.symm unit (by rw [zero, abs_zero]; exact hε)

end EquatorData

end Source

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.slabChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_slabChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_slabChart_symm,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.mem_unitBody_iff_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.unitSphere_iff_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.slabMap_image_unitBody,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.slabMap_image_unitSphere,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.interior_union_halfCore,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.isOpen_strip,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.injOn_strip,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.stripChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_stripChart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.contDiffOn_stripChart_symm,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.physical_strip_subset_source,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.bijOn_stripCoord,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.stripCoord_image_equatorDisk,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.half_union,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.half_inter,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.injOn_half,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.physical_image_half_false,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.physical_image_half_true,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.isBoundaryPoint_lateral,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.EquatorData.isBoundaryPoint_rim] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.bijOn_stripCoord
