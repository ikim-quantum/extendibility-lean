import ExtendibilityPaper.SectionNine.BridgeFaceTransition
import ExtendibilityPaper.SectionNine.BridgeSphericalCornerChart

/-! Bodies rounded in face charts of the capped handle: the reference chart
discharged, the physical faces, and the source of a handle presentation.

The reference tubular chart of `disk_of_face_atlas_rounding` is the
explicit chart over the two rim spheres, so for the capped handle of
dimension at least two no chart remains in the hypotheses: the datum is a
finite family of face charts alone.

The wall function and the cap function form one face chart on the band of
the two rim heights off the axis. The body test in that chart is stated
with the differentials of the two physical faces: at each frontier point
near the rims the differential of a local defining function is within a
tilt of a nonnegative combination of the differentials of the wall and of
the cap. The radius and the tilt are constants of the dimension.

A monotone function of the two functions of a face chart, at any scale,
has differential exactly in the cone, with coefficients the scaled partial
derivatives. This is the operation of rounding in the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
namespace FaceTransition

/-! ### The operation of rounding in a face chart -/

/-- The differential of a function of the two scaled functions of a face
chart lies in the span of their differentials, with coefficients the scaled
partial derivatives of the profile. -/
theorem fderiv_scaled_profile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : ℝ × ℝ → ℝ} {U' V' : X → ℝ} {q : X} (a : ℝ)
    (dψ : DifferentiableAt ℝ ψ (a * U' q,a * V' q)) (dU : DifferentiableAt ℝ U' q)
    (dV : DifferentiableAt ℝ V' q) :
    fderiv ℝ (fun p => ψ (a * U' p,a * V' p)) q =
      (a * fderiv ℝ ψ (a * U' q,a * V' q) (1,0)) • fderiv ℝ U' q +
        (a * fderiv ℝ ψ (a * U' q,a * V' q) (0,1)) • fderiv ℝ V' q := by
  ext v
  have h := RimChart.fderiv_profile_comp (U':=fun p => a * U' p) (V':=fun p => a * V' p) dψ
    (dU.hasFDerivAt.const_mul a) (dV.hasFDerivAt.const_mul a) v
  rw [h]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

variable {n : ℕ}
local notation "X" => ℝ × Ambient (n+1)
attribute [local instance] SphericalCorner.finrankFact

/-! ### The reference chart discharged -/

/-- Disk recognition for a body rounded in a finite family of face charts
of the capped handle. The reference is the explicit chart over the two rim
spheres, so no tubular chart, base coordinate or normal disk appears in the
statement. -/
theorem disk_of_face_atlas {ι : Type*} [Finite ι] {O C : ι → Set X} {U' V' : ι → X → ℝ}
    (openO : ∀ i, IsOpen (O i)) (compactC : ∀ i, IsCompact (C i)) (CO : ∀ i, C i ⊆ O i)
    (CK : ∀ i, C i ⊆ attachingRims (n+1))
    (sU : ∀ i, ContDiffOn ℝ 1 (U' i) (O i)) (sV : ∀ i, ContDiffOn ℝ 1 (V' i) (O i))
    (same : ∀ i, ∀ q ∈ O i, (q ∈ handleBody (n+1) ↔ U' i q ≤ 0 ∨ V' i q ≤ 0))
    (zero : ∀ i, ∀ p ∈ C i, U' i p = 0 ∧ V' i p = 0)
    (regular : ∀ i, ∀ p ∈ C i, fderiv ℝ (U' i) p ≠ 0 ∧ fderiv ℝ (V' i) p ≠ 0) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ (∀ i, thickening δ (C i) ⊆ O i) ∧
      ∀ Ω : Set X, IsClosed Ω → ∀ η : ℝ, η < δ →
      (∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) →
      (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
        ∃ i, q ∈ thickening δ (C i) ∧ ∃ (φ : X → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧
          (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          ‖fderiv ℝ φ q - (α • fderiv ℝ (U' i) q + β • fderiv ℝ (V' i) q)‖ ≤ θ * (α + β)) →
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω :=
  disk_of_face_atlas_rounding (I:=𝓡 n) (SphericalCorner.chart n)
    SphericalCorner.contMDiffOn_chart SphericalCorner.contMDiffOn_chart_symm
    SphericalCorner.closedBall_subset_source
    (fun y => SphericalCorner.image_zero_section (n:=n) ▸ mem_image_of_mem _ ⟨mem_univ y,rfl⟩)
    (fun p hp => by
      rw [← SphericalCorner.image_zero_section] at hp
      obtain ⟨⟨y,z⟩,⟨-,hz⟩,eq⟩ := hp
      obtain rfl : z = 0 := hz
      exact ⟨y,eq⟩)
    (fun y z hz => SphericalCorner.chart_mem_handleBody y (by linarith))
    openO compactC CO CK sU sV same zero regular

/-- The same for bodies made by the operation of rounding in the charts.
At each frontier point near the rims the body is, near the point, the
nonpositive set of a function `ψ (a U', a V')` of the two functions of one
chart, at a scale `a > 0`. The profile `ψ` has nonnegative partial
derivatives with positive sum at the point. The chart, the profile and the
scale may all change from point to point. -/
theorem disk_of_face_atlas_profiles {ι : Type*} [Finite ι] {O C : ι → Set X}
    {U' V' : ι → X → ℝ}
    (openO : ∀ i, IsOpen (O i)) (compactC : ∀ i, IsCompact (C i)) (CO : ∀ i, C i ⊆ O i)
    (CK : ∀ i, C i ⊆ attachingRims (n+1))
    (sU : ∀ i, ContDiffOn ℝ ∞ (U' i) (O i)) (sV : ∀ i, ContDiffOn ℝ ∞ (V' i) (O i))
    (same : ∀ i, ∀ q ∈ O i, (q ∈ handleBody (n+1) ↔ U' i q ≤ 0 ∨ V' i q ≤ 0))
    (zero : ∀ i, ∀ p ∈ C i, U' i p = 0 ∧ V' i p = 0)
    (regular : ∀ i, ∀ p ∈ C i, fderiv ℝ (U' i) p ≠ 0 ∧ fderiv ℝ (V' i) p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ω : Set X, IsClosed Ω → ∀ η : ℝ, η < δ →
      (∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) →
      (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
        ∃ i, q ∈ thickening δ (C i) ∧ ∃ (ψ : ℝ × ℝ → ℝ) (a : ℝ), 0 < a ∧ ContDiff ℝ ∞ ψ ∧
          0 ≤ fderiv ℝ ψ (a * U' i q,a * V' i q) (1,0) ∧
          0 ≤ fderiv ℝ ψ (a * U' i q,a * V' i q) (0,1) ∧
          0 < fderiv ℝ ψ (a * U' i q,a * V' i q) (1,0) +
            fderiv ℝ ψ (a * U' i q,a * V' i q) (0,1) ∧
          ∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ ψ (a * U' i p,a * V' i p) ≤ 0)) →
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω := by
  obtain ⟨δ,θ,hδ,hθ,inO,main⟩ := disk_of_face_atlas openO compactC CO CK
    (fun i => (sU i).of_le (by simp)) (fun i => (sV i).of_le (by simp)) same zero regular
  refine ⟨δ,hδ,fun Ω closed η hη agree germ => main Ω closed η hη agree ?_⟩
  intro q fr near
  obtain ⟨i,hi,ψ,a,ha,sψ,p1,p2,sum,loc⟩ := germ q fr near
  have hO := inO i hi
  have cU : ContDiffAt ℝ ∞ (U' i) q := (sU i).contDiffAt ((openO i).mem_nhds hO)
  have cV : ContDiffAt ℝ ∞ (V' i) q := (sV i).contDiffAt ((openO i).mem_nhds hO)
  have smoothφ : ContDiffAt ℝ ∞ (fun p : X => ψ (a * U' i p,a * V' i p)) q :=
    sψ.contDiffAt.comp q ((contDiffAt_const.mul cU).prodMk (contDiffAt_const.mul cV))
  refine ⟨i,hi,fun p : X => ψ (a * U' i p,a * V' i p),
    a * fderiv ℝ ψ (a * U' i q,a * V' i q) (1,0),a * fderiv ℝ ψ (a * U' i q,a * V' i q) (0,1),
    smoothφ,loc,mul_nonneg ha.le p1,mul_nonneg ha.le p2,?_,?_⟩
  · rw [← mul_add]
    exact mul_pos ha sum
  · rw [fderiv_scaled_profile a (sψ.differentiable (by simp) _)
      (cU.differentiableAt (by simp)) (cV.differentiableAt (by simp)),sub_self,norm_zero]
    exact mul_nonneg hθ.le (by rw [← mul_add]; exact (mul_pos ha sum).le)

/-! ### The physical faces -/

/-- The band of the two rim heights off the axis, on which the wall and the
cap are a face chart. -/
def faceBand (n : ℕ) : Set (ℝ × Ambient (n+1)) := {q | abs (|q.1| - 3) < 1 / 4 ∧ q.2 ≠ 0}

theorem isOpen_faceBand : IsOpen (faceBand n) :=
  (isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem rim_height {p : X} (hp : p ∈ attachingRims (n+1)) : |p.1| = 3 ∧ ‖p.2‖ = 1 := by
  refine ⟨?_,mem_sphere_zero_iff_norm.mp hp.2⟩
  rcases hp.1 with h|h
  · rw [h]
    norm_num
  · rw [mem_singleton_iff.mp h]
    norm_num

theorem rims_subset_faceBand : attachingRims (n+1) ⊆ faceBand n := by
  intro p hp
  obtain ⟨height,radius⟩ := rim_height hp
  refine ⟨?_,?_⟩
  · rw [height]
    norm_num
  · intro h
    rw [h,norm_zero] at radius
    exact zero_ne_one radius

theorem faceBand_height_ne {q : X} (hq : q ∈ faceBand n) : q.1 ≠ 0 := by
  intro h
  have band := hq.1
  rw [h] at band
  norm_num at band

theorem faces_zero {p : X} (hp : p ∈ attachingRims (n+1)) : wallFun p = 0 ∧ capFun p = 0 := by
  obtain ⟨height,radius⟩ := rim_height hp
  have sq : (p.1 / 3)^2 = 1 := by
    rw [div_pow,← sq_abs,height]
    norm_num
  constructor
  · unfold wallFun
    rw [radius,sq]
    norm_num
  · unfold capFun
    rw [radius,height]
    norm_num

theorem faces_regular {p : X} (hp : p ∈ attachingRims (n+1)) :
    fderiv ℝ (wallFun : X → ℝ) p ≠ 0 ∧ fderiv ℝ (capFun : X → ℝ) p ≠ 0 := by
  obtain ⟨height,radius⟩ := rim_height hp
  have ht : p.1 ≠ 0 := by
    intro h
    rw [h,abs_zero] at height
    norm_num at height
  have w := wall_radial p.1 p.2
  have c := cap_radial ht p.2
  rw [radius] at w c
  constructor
  · intro h
    rw [h] at w
    norm_num at w
  · intro h
    rw [h] at c
    norm_num at c

/-- The radius and the tilt of the physical face chart. -/
theorem exists_physical_face_constants (n : ℕ) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ Ω : Set (ℝ × Ambient (n+1)), IsClosed Ω → ∀ η : ℝ, η < δ →
      (∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) →
      (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
        ∃ (φ : ℝ × Ambient (n+1) → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧
          (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          ‖fderiv ℝ φ q - (α • fderiv ℝ wallFun q + β • fderiv ℝ capFun q)‖ ≤ θ * (α + β)) →
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] (ℝ × Ambient (n+1)), Z '' closedBall 0 1 = Ω := by
  obtain ⟨δ,θ,hδ,hθ,-,main⟩ := disk_of_face_atlas (n:=n) (ι:=Unit)
    (O:=fun _ => faceBand n) (C:=fun _ => attachingRims (n+1))
    (U':=fun _ => wallFun) (V':=fun _ => capFun)
    (fun _ => isOpen_faceBand) (fun _ => ReferenceFillet.isCompact_attachingRims)
    (fun _ => rims_subset_faceBand) (fun _ => subset_rfl)
    (fun _ => contDiff_wallFun.contDiffOn.of_le (by simp))
    (fun _ q hq => ((contDiffAt_capFun (faceBand_height_ne hq)).of_le (by simp)).contDiffWithinAt)
    (fun _ q hq => SphericalCorner.handleBody_iff_wall_or_cap hq.1)
    (fun _ p hp => faces_zero hp) (fun _ p hp => faces_regular hp)
  refine ⟨δ,θ,hδ,hθ,fun Ω closed η hη agree germ => main Ω closed η hη agree ?_⟩
  intro q fr near
  exact ⟨(),cthickening_subset_thickening' hδ hη _ near,germ q fr near⟩

/-- The radius of the physical face chart. -/
def faceRadius (n : ℕ) : ℝ := (exists_physical_face_constants n).choose

/-- The tilt of the physical face chart. -/
def faceTilt (n : ℕ) : ℝ := (exists_physical_face_constants n).choose_spec.choose

theorem faceRadius_pos (n : ℕ) : 0 < faceRadius n :=
  (exists_physical_face_constants n).choose_spec.choose_spec.1

theorem faceTilt_pos (n : ℕ) : 0 < faceTilt n :=
  (exists_physical_face_constants n).choose_spec.choose_spec.2.1

/-- Disk recognition by the two physical faces. A closed body which is the
capped handle off a closed metric neighborhood of the rims of radius less
than `faceRadius n`, and which at each of its frontier points in that
neighborhood has a local defining function whose differential is within
the tilt `faceTilt n` of a nonnegative combination of the differentials of
the wall function and the cap function, is the image of the closed unit
ball under a global diffeomorphism. -/
theorem disk_of_physical_face_rounding {Ω : Set X} (closed : IsClosed Ω) {η : ℝ}
    (hη : η < faceRadius n)
    (agree : ∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1)))
    (germ : ∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
      ∃ (φ : X → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧
        (∀ᶠ p in 𝓝 q, (p ∈ Ω ↔ φ p ≤ 0)) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
        ‖fderiv ℝ φ q - (α • fderiv ℝ wallFun q + β • fderiv ℝ capFun q)‖ ≤
          faceTilt n * (α + β)) :
    ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω :=
  (exists_physical_face_constants n).choose_spec.choose_spec.2.2 Ω closed η hη agree germ

end FaceTransition

/-! ### The source of a handle presentation -/

variable {n : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace ((n+1)+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (((n+1)+1)-1)) N] [T2Space M] [CompactSpace M]
  {f : ImmersedRegion ((n+1)+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is rounded with respect to the two
physical faces: it is the capped handle off a small closed neighborhood of
the rims, and at its frontier points there the differential of a local
defining function is within the tilt of the cone of the differentials of
the wall and the cap. -/
theorem StandardHandlePresentation.puncturedPresentation_of_physical_faces
    (A : StandardHandlePresentation (m:=n+1) f) {η : ℝ} (hη : η < FaceTransition.faceRadius n)
    (agree : ∀ p, p ∉ cthickening η (attachingRims (n+1)) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody (n+1)))
    (germ : ∀ q ∈ frontier A.cappedBody, q ∈ cthickening η (attachingRims (n+1)) →
      ∃ (φ : ℝ × Ambient (n+1) → ℝ) (α β : ℝ), ContDiffAt ℝ ∞ φ q ∧
        (∀ᶠ p in 𝓝 q, (p ∈ A.cappedBody ↔ φ p ≤ 0)) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
        ‖fderiv ℝ φ q - (α • fderiv ℝ wallFun q + β • fderiv ℝ capFun q)‖ ≤
          FaceTransition.faceTilt n * (α + β)) :
    Nonempty (PuncturedPresentation ((n+1)+1) M N) :=
  A.puncturedPresentation_of_disk
    (FaceTransition.disk_of_physical_face_rounding A.compact_cappedBody.isClosed hη agree germ)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.disk_of_face_atlas,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.disk_of_face_atlas_profiles,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FaceTransition.disk_of_physical_face_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_physical_faces] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
