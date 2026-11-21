import ExtendibilityPaper.SectionNine.ReverseActualArmMarks
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness
import ExtendibilityPaper.Geometry.FixedBoundaryNormalFamily

/-! The level of a tame disk.

A smooth disk which is tame as an embedded hypersurface at radius `τ` has
a regular defining function. Its unit level normal agrees at each boundary
point with the chosen unit normal of the disk up to sign. Hence the normal
tube of the level is injective to depth `τ` on both sides, and the
derivative of the level normal along the level is bounded by `1/τ`. These
are the tube and shape inputs of the tameness of a holed ball. No bound is
lost: the radius is the tame radius of the disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d)

/-- The unit level of the defining function is the boundary sphere. -/
theorem diskFunction_level : {z | diskFunction G z=1}=range G.boundaryMap := by
  have closed := (diskFunction_spec G).2.1
  have opened := (diskFunction_spec G).2.2.1
  rw [G.boundaryMap_range_eq_frontier,frontier,G.isClosed_image.closure_eq,←opened,←closed]
  ext z
  constructor
  · intro h
    have eq : diskFunction G z=1 := h
    exact ⟨le_of_eq eq,fun lt : diskFunction G z<1 => absurd eq (ne_of_lt lt)⟩
  · rintro ⟨le,nlt⟩
    have le' : diskFunction G z≤1 := le
    have nlt' : ¬ diskFunction G z<1 := nlt
    exact le_antisymm le' (not_lt.mp nlt')

theorem diskFunction_boundary (x : RoundBall.Boundary d) : diskFunction G (G.boundaryMap x)=1 := by
  have mem : G.boundaryMap x ∈ {z | diskFunction G z=1} := by
    rw [diskFunction_level]
    exact mem_range_self x
  exact mem

/-- The unit normal of the disk given by its level normal. -/
def levelNormal : G.toImmersedRegion.UnitNormal :=
  G.regularLevelNormal (diskFunction_spec G).1 (diskFunction_boundary G)
    (fun z hz => (diskFunction_spec G).2.2.2 z hz)

theorem levelNormal_map (x : RoundBall.Boundary d) :
    (levelNormal G).map x=SmoothLevel.normal (diskFunction G) (G.boundaryMap x) := rfl

/-- The level normal is a chosen unit normal of the disk up to sign. -/
theorem levelNormal_sign (ν : G.toImmersedRegion.UnitNormal) (x : RoundBall.Boundary d) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ SmoothLevel.normal (diskFunction G) (G.boundaryMap x)=σ • ν.map x := by
  rcases ν.eq_or_eq_neg_of_orthogonal x ((levelNormal G).map x) ((levelNormal G).norm_one x)
    (fun v => (levelNormal G).orthogonal x v) with h|h
  · exact ⟨1,Or.inl rfl,by rw [one_smul]; exact h⟩
  · exact ⟨-1,Or.inr rfl,by rw [neg_one_smul]; exact h⟩

/-- The normal tube of the level of a disk is injective to the depth of
the normal tube of the disk. -/
theorem level_tube_injOn {τ : ℝ} (ν : G.toImmersedRegion.UnitNormal)
    (tube : InjOn (WorkingCollar.normalTube G.toImmersedRegion ν) (univ ×ˢ Ioo (-τ) τ)) :
    InjOn (NormalTube.normalMap (Subtype.val : {x : Ambient d // diskFunction G x=1} → Ambient d)
      (fun x => SmoothLevel.normal (diskFunction G) x.val)) (univ ×ˢ Ioo (-τ) τ) := by
  rintro ⟨⟨z,hz⟩,t⟩ ⟨_,ht⟩ ⟨⟨z',hz'⟩,t'⟩ ⟨_,ht'⟩ eq
  have mz : z ∈ range G.boundaryMap := by rw [←diskFunction_level]; exact hz
  have mz' : z' ∈ range G.boundaryMap := by rw [←diskFunction_level]; exact hz'
  obtain ⟨x,rfl⟩ := mz
  obtain ⟨y,rfl⟩ := mz'
  obtain ⟨σ,hσ,nx⟩ := levelNormal_sign G ν x
  obtain ⟨σ',hσ',ny⟩ := levelNormal_sign G ν y
  change G.boundaryMap x+t • SmoothLevel.normal (diskFunction G) (G.boundaryMap x)=
    G.boundaryMap y+t' • SmoothLevel.normal (diskFunction G) (G.boundaryMap y) at eq
  rw [nx,ny,smul_smul,smul_smul] at eq
  have ht : t ∈ Ioo (-τ) τ := ht
  have ht' : t' ∈ Ioo (-τ) τ := ht'
  have m₁ : t*σ ∈ Ioo (-τ) τ := by
    rcases hσ with rfl|rfl
    · rw [mul_one]; exact ht
    · rw [mul_neg_one]; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have m₂ : t'*σ' ∈ Ioo (-τ) τ := by
    rcases hσ' with rfl|rfl
    · rw [mul_one]; exact ht'
    · rw [mul_neg_one]; exact ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
  have same := tube (show ((x,t*σ) : RoundBall.Boundary d × ℝ) ∈ _ from ⟨mem_univ _,m₁⟩)
    (show ((y,t'*σ') : RoundBall.Boundary d × ℝ) ∈ _ from ⟨mem_univ _,m₂⟩) eq
  obtain ⟨xy,prod⟩ := Prod.mk.inj same
  subst xy
  have unit : ν.map x≠0 := by
    intro zero
    have one := ν.norm_one x
    rw [zero,norm_zero] at one
    exact zero_ne_one one
  have signs : σ=σ' := by
    have diff : (σ-σ') • ν.map x=0 := by rw [sub_smul,←nx,←ny,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right unit)
  subst signs
  have σne : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have tt : t=t' := mul_right_cancel₀ σne prod
  subst tt
  rfl

/-- The level normal of a disk varies along the level at most as fast as
the curvature bound of the disk allows. -/
theorem level_shape {τ : ℝ} (ν : G.toImmersedRegion.UnitNormal)
    (curv : G.toImmersedRegion.CurvatureBound ν τ) (z : Ambient d) (hz : diskFunction G z=1)
    (v : Ambient d) (hv : fderiv ℝ (diskFunction G) z v=0) :
    τ*‖fderiv ℝ (SmoothLevel.normal (diskFunction G)) z v‖≤‖v‖ := by
  have mz : z ∈ range G.boundaryMap := by rw [←diskFunction_level]; exact hz
  obtain ⟨x,rfl⟩ := mz
  obtain ⟨σ,hσ,nx⟩ := levelNormal_sign G ν x
  have σne : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  -- The vector is tangent to the boundary.
  have orthLevel : inner ℝ (SmoothLevel.normal (diskFunction G) (G.boundaryMap x)) v=0 :=
    SmoothLevel.normal_orthogonal (diskFunction G) (G.boundaryMap x) hv
  have orth : inner ℝ (ν.map x) v=0 := by
    rw [nx,real_inner_smul_left] at orthLevel
    exact (mul_eq_zero.mp orthLevel).resolve_left σne
  let z' : normalHyperplane (ν.map x) :=
    ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr orth⟩
  obtain ⟨w,hw⟩ :=
    (G.toImmersedRegion.projectedBoundaryDerivative_bijective ν x x (by simp)).surjective z'
  have tangent : G.toImmersedRegion.boundaryDerivative x w=v := by
    have he := congrArg Subtype.val hw
    dsimp only [projectedBoundaryDerivative] at he
    rw [G.toImmersedRegion.projectedBoundary_mfderiv ν x x] at he
    have hzero : inner ℝ (ν.map x) (G.toImmersedRegion.boundaryDerivative x w)=0 := by
      rw [real_inner_comm]
      exact ν.orthogonal x w
    simpa only [ContinuousLinearMap.comp_apply,coe_projectionToHyperplane,
      horizontalProjection_apply,hzero,zero_smul,sub_zero] using he
  -- The derivative of the level normal along the tangent.
  have chain : fderiv ℝ (SmoothLevel.normal (diskFunction G)) (G.boundaryMap x) v=
      (levelNormal G).derivative x w := by
    have h := G.regularLevelNormal_derivative (diskFunction_spec G).1 (diskFunction_boundary G)
      (fun z hz => (diskFunction_spec G).2.2.2 z hz) x
    change (levelNormal G).derivative x=_ at h
    rw [h,←tangent]
    rfl
  -- The sign is locally constant.
  have cont : Continuous fun y : RoundBall.Boundary d =>
      inner ℝ ((levelNormal G).map y) (ν.map y) :=
    (levelNormal G).map.contMDiff.continuous.inner ν.map.contMDiff.continuous
  have value (y : RoundBall.Boundary d) (ρ : ℝ)
      (h : (levelNormal G).map y=ρ • ν.map y) :
      inner ℝ ((levelNormal G).map y) (ν.map y)=ρ := by
    rw [h,real_inner_smul_left,real_inner_self_eq_norm_sq,ν.norm_one y]
    ring
  have norms : ‖(levelNormal G).derivative x w‖=‖ν.derivative x w‖ := by
    rcases hσ with rfl|rfl
    · have at0 : (0 : ℝ) < inner ℝ ((levelNormal G).map x) (ν.map x) := by
        rw [value x 1 nx]; norm_num
      have pos : ∀ᶠ y in 𝓝 x, 0 < inner ℝ ((levelNormal G).map y) (ν.map y) :=
        cont.continuousAt.eventually (lt_mem_nhds at0)
      have same : ((levelNormal G).map : RoundBall.Boundary d → Ambient d) =ᶠ[𝓝 x] ν.map := by
        filter_upwards [pos] with y hy
        obtain ⟨ρ,hρ,ny⟩ := levelNormal_sign G ν y
        rcases hρ with rfl|rfl
        · have e : (levelNormal G).map y=(1 : ℝ) • ν.map y := ny
          rw [one_smul] at e; exact e
        · rw [value y (-1) ny] at hy
          linarith
      have der := same.mfderiv_eq (I:=𝓡 (d-1)) (I':=𝓡 d)
      change (levelNormal G).derivative x=ν.derivative x at der
      rw [der]
    · have at0 : inner ℝ ((levelNormal G).map x) (ν.map x) < (0 : ℝ) := by
        rw [value x (-1) nx]; norm_num
      have neg : ∀ᶠ y in 𝓝 x, inner ℝ ((levelNormal G).map y) (ν.map y) < 0 :=
        cont.continuousAt.eventually (gt_mem_nhds at0)
      have same : ((levelNormal G).map : RoundBall.Boundary d → Ambient d) =ᶠ[𝓝 x]
          -(ν.map : RoundBall.Boundary d → Ambient d) := by
        filter_upwards [neg] with y hy
        obtain ⟨ρ,hρ,ny⟩ := levelNormal_sign G ν y
        rcases hρ with rfl|rfl
        · rw [value y 1 ny] at hy
          linarith
        · change (levelNormal G).map y= -ν.map y
          rw [←neg_one_smul ℝ (ν.map y)]
          exact ny
      have der := same.mfderiv_eq (I:=𝓡 (d-1)) (I':=𝓡 d)
      rw [mfderiv_neg] at der
      change (levelNormal G).derivative x= -ν.derivative x at der
      rw [der,neg_apply,norm_neg]
  rw [chain,norms,←tangent]
  exact curv x w

end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.level_tube_injOn,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.level_shape] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.level_shape
