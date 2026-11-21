import ExtendibilityPaper.SectionNine.BridgeCapRimExtension
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Marked faces in the boundary sphere of a smooth disk from ambient data.

A smooth map into the ambient space whose values lie on the boundary of a
smooth disk `D` lifts to a smooth map into the boundary sphere of the source
of `D`. The lift is the composition with the inverse of an open smooth chart
which extends `D` across its rim. Regularity of the lift follows from the
chain rule alone.

For the closed unit ball the ambient map is only used on the closed ball:
it is smooth within the closed ball, injective there, and its derivative
within the closed ball is injective. Nothing is assumed off the closed face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.MarkedFace
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

section Lift
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

omit [NeZero m] in
/-- A smooth map into the boundary of a smooth disk is a smooth map into
the boundary sphere of its source. -/
theorem lift_to_boundary [IsManifold J ∞ X] (D : SmoothDiskEmbedding (m+1)) {κ : X → V}
    (sκ : ContMDiff J (𝓡 (m+1)) ∞ κ) (onD : ∀ x, κ x∈range D.boundaryMap) :
    ∃ f : X → Sph, ContMDiff J (𝓡 m) ∞ f ∧ ∀ x, D.boundaryMap (f x)=κ x := by
  obtain ⟨e,cover,-,inverse,agree⟩ := BridgeSpine.chart_of_disk_embedding D
  have value (n : Sph) : D.boundaryMap n=e n.val := by
    rw [agree (sphere_subset_closedBall n.property)]
    exact (D.ambientMap_coe (RoundBall.boundaryInclusion (m+1) n)).symm
  have back (x : X) : κ x∈e.target ∧ e.symm (κ x)∈sphere (0:V) 1 ∧ e (e.symm (κ x))=κ x := by
    obtain ⟨n,hn⟩ := onD x
    have src : n.val∈e.source := cover (sphere_subset_closedBall n.property)
    rw [←hn,value n]
    exact ⟨e.map_source src,by rw [e.left_inv src]; exact n.property,by rw [e.left_inv src]⟩
  have smooth : ContMDiff J (𝓡 (m+1)) ∞ (e.symm ∘ κ) :=
    inverse.contMDiffOn.comp_contMDiff sκ fun x => (back x).1
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  refine ⟨Set.codRestrict (e.symm ∘ κ) (sphere (0:V) 1) fun x => (back x).2.1,
    smooth.codRestrict_sphere _,fun x => ?_⟩
  rw [value]
  exact (back x).2.2

omit [NeZero m] in
/-- A lift through the boundary map of a disk is regular wherever the
ambient map is. -/
theorem lift_regular (D : SmoothDiskEmbedding (m+1)) {κ : X → V} {f : X → Sph}
    (sf : ContMDiff J (𝓡 m) ∞ f) (eq : ∀ x, D.boundaryMap (f x)=κ x) {x : X}
    (reg : Injective (mfderiv J (𝓡 (m+1)) κ x)) : Injective (mfderiv J (𝓡 m) f x) := by
  have comp : κ=D.boundaryMap ∘ f := funext fun y => (eq y).symm
  have chain := mfderiv_comp x (D.boundaryMap.contMDiff.mdifferentiableAt (x := f x) (by simp))
    (sf.mdifferentiableAt (x := x) (by simp))
  rw [comp,chain] at reg
  exact fun v w same => reg (congrArg (mfderiv (𝓡 m) (𝓡 (m+1)) D.boundaryMap (f x)) same)

end Lift

/-- A map which is smooth within the closed unit ball restricts to a smooth
map of the closed ball as a manifold with boundary, and its differential is
the derivative within the closed ball on the tangent vectors of the ball. -/
theorem restrict_closedBall {ι : Ambient m → V} (sι : ContDiffOn ℝ ∞ ι (closedBall 0 1)) :
    ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (fun x : RoundBall.Source m => ι x.val) ∧
      ∀ x : RoundBall.Source m, Injective (fderivWithin ℝ ι (closedBall 0 1) x.val) →
        Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) (fun x : RoundBall.Source m => ι x.val) x) := by
  have smooth : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (ι ∘ fun x : RoundBall.Source m => x.val) :=
    sι.contMDiffOn.comp_contMDiff (RoundBall.contMDiff_coe m) fun x => x.property
  refine ⟨smooth,fun x reg => ?_⟩
  have inner := ((RoundBall.contMDiff_coe m).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  let B : Set (Ambient m) := closedBall 0 1
  have outer : HasMFDerivWithinAt (𝓡 m) (𝓡 (m+1)) ι B x.val (fderivWithin ℝ ι B x.val) :=
    ((sι x.val x.property).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasMFDerivWithinAt
  have maps : (univ : Set (RoundBall.Source m)) ⊆ (fun y : RoundBall.Source m => y.val) ⁻¹' B :=
    fun y _ => y.property
  have whole := (outer.comp x inner.hasMFDerivWithinAt maps).hasMFDerivAt Filter.univ_mem
  change Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) (ι ∘ fun x : RoundBall.Source m => x.val) x)
  rw [whole.mfderiv]
  exact reg.comp (RoundBall.mfderiv_coe_injective m x)

/-- **The marked face of an ambient germ.** A map into the ambient space
which is smooth within the closed unit ball of the model, injective there,
with injective derivative within the closed ball, and which sends the
closed ball into the boundary of the smooth disk `D`, is `D.boundaryMap`
after an injective smooth regular map of the closed ball into the boundary
sphere of the source of `D`. No value off the closed ball is used. -/
theorem marked_face_of_germ (D : SmoothDiskEmbedding (m+1)) {ι : Ambient m → V}
    (sι : ContDiffOn ℝ ∞ ι (closedBall 0 1)) (inj : InjOn ι (closedBall 0 1))
    (reg : ∀ x∈closedBall (0 : Ambient m) 1, Injective (fderivWithin ℝ ι (closedBall 0 1) x))
    (onD : ι '' closedBall 0 1 ⊆ range D.boundaryMap) :
    ∃ f : RoundBall.Source m → Sph, ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) ∧ (∀ x, D.boundaryMap (f x)=ι x.val) ∧
      D.boundaryMap '' range f=ι '' closedBall 0 1 := by
  obtain ⟨sκ,regκ⟩ := restrict_closedBall sι
  obtain ⟨f,sf,eq⟩ := lift_to_boundary D sκ fun x => onD ⟨x.val,x.property,rfl⟩
  refine ⟨f,sf,fun x y same => ?_,fun x => lift_regular D sf eq (regκ x (reg x.val x.property)),
    eq,?_⟩
  · have val := inj x.property y.property ((eq x).symm.trans ((congrArg D.boundaryMap same).trans (eq y)))
    exact Subtype.ext val
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x.val,x.property,(eq x).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨f ⟨x,hx⟩,mem_range_self _,eq ⟨x,hx⟩⟩

/-- The marked face of an ambient map which is smooth and regular near the
closed ball. Its derivative within the closed ball is its derivative,
since the closed ball is uniquely differentiable. -/
theorem marked_face_of_smooth (D : SmoothDiskEmbedding (m+1)) {ι : Ambient m → V} {U : Set (Ambient m)}
    (openU : IsOpen U) (cover : closedBall 0 1 ⊆ U) (sι : ContDiffOn ℝ ∞ ι U)
    (inj : InjOn ι (closedBall 0 1))
    (reg : ∀ x∈closedBall (0 : Ambient m) 1, Injective (fderiv ℝ ι x))
    (onD : ι '' closedBall 0 1 ⊆ range D.boundaryMap) :
    ∃ f : RoundBall.Source m → Sph, ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) ∧ (∀ x, D.boundaryMap (f x)=ι x.val) ∧
      D.boundaryMap '' range f=ι '' closedBall 0 1 := by
  refine marked_face_of_germ D (sι.mono cover) inj (fun x hx => ?_) onD
  have unique : UniqueDiffWithinAt ℝ (closedBall (0 : Ambient m) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0,mem_ball_self one_pos⟩) x hx
  have diff : DifferentiableAt ℝ ι x :=
    (sι.contDiffAt (openU.mem_nhds (cover hx))).differentiableAt (by simp)
  have eq : fderivWithin ℝ ι (closedBall (0 : Ambient m) 1) x=fderiv ℝ ι x :=
    diff.fderivWithin unique
  exact (congrArg (fun T : Ambient m →L[ℝ] V => Injective T) eq).mpr (reg x hx)

/-- The marked face of a smooth injective immersion of a space which is
linearly isometric to the model. The closed unit ball of that space is
parametrized by the standard closed ball. -/
theorem marked_face_of_immersion (D : SmoothDiskEmbedding (m+1)) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : Ambient m ≃ₗᵢ[ℝ] W) {ι : W → V}
    (sι : ContDiff ℝ ∞ ι) (inj : InjOn ι (closedBall 0 1))
    (reg : ∀ w∈closedBall (0 : W) 1, Injective (fderiv ℝ ι w))
    (onD : ι '' closedBall 0 1 ⊆ range D.boundaryMap) :
    ∃ f : RoundBall.Source m → Sph, ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) ∧ (∀ x, D.boundaryMap (f x)=ι (L x.val)) ∧
      D.boundaryMap '' range f=ι '' closedBall 0 1 := by
  have ball : L '' closedBall (0 : Ambient m) 1=closedBall (0 : W) 1 := by
    rw [L.image_closedBall,map_zero]
  have mem {x : Ambient m} (hx : x∈closedBall (0 : Ambient m) 1) : L x∈closedBall (0 : W) 1 :=
    ball ▸ mem_image_of_mem L hx
  have sL : ContDiff ℝ ∞ L := L.toContinuousLinearEquiv.contDiff
  obtain ⟨f,sf,injf,regf,eq,image⟩ := marked_face_of_smooth D (ι := ι ∘ L) isOpen_univ
    (subset_univ _) (sι.comp sL).contDiffOn
    (fun x hx y hy same => L.injective (inj (mem hx) (mem hy) same))
    (fun x hx => by
      have dι := (sι.differentiable (by simp) (L x)).hasFDerivAt
      have dL := (L.toContinuousLinearEquiv : Ambient m →L[ℝ] W).hasFDerivAt (x := x)
      have eq : fderiv ℝ (ι ∘ L) x=
          (fderiv ℝ ι (L x)).comp (L.toContinuousLinearEquiv : Ambient m →L[ℝ] W) :=
        (dι.comp x dL).fderiv
      exact (congrArg (fun T : Ambient m →L[ℝ] V => Injective T) eq).mpr
        ((reg _ (mem hx)).comp L.injective))
    (by rw [image_comp,ball]; exact onD)
  exact ⟨f,sf,injf,regf,eq,by rw [image,image_comp,ball]⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MarkedFace
