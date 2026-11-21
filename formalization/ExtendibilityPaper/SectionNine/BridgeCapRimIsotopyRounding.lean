import ExtendibilityPaper.SectionNine.BridgeCapBoundaryLocalRounding
import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyExtension

/-! Disk recognition for rim roundings in corrected coordinates.

The radial derivative test of `disk_of_boundary_local_rounding` is stated
in the fixed axial and transverse coordinates. Here the test direction at a
frontier point is the image of the radial direction under a diffeomorphism
which is the identity off the two seam bands and near the axis. The
boundary may then fold with respect to the fixed transverse rays.

The correction can be given by local data only: a smooth map on an open
neighborhood of a compact set inside the bands and off the axis, regular on
the compact set and equal to the identity on the rest of the neighborhood.
It need not be injective, and no map of the whole space is supplied. Two
bodies which agree off the compact set and correspond under the local map
on it are then related by a diffeomorphism of the whole space supported in
the compact set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- A bijection which is the identity off the narrow bands preserves every
wider band. -/
theorem band_of_supported (Θ : P ≃ₘ[ℝ] P) {δ : ℝ} (hd : 0<δ)
    (band : ∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) (p : P) :
    abs (|(Θ p).1|-3)<2*δ ↔ abs (|p.1|-3)<2*δ := by
  constructor
  · intro near
    by_contra far
    have fixed : Θ p=p := band p.1 p.2 (by linarith [not_lt.mp far])
    exact far (fixed ▸ near)
  · intro near
    by_contra far
    have fixed : Θ (Θ p)=Θ p := band (Θ p).1 (Θ p).2 (by linarith [not_lt.mp far])
    exact far ((Θ.injective fixed).symm ▸ near)

/-- A compact set off the axis stays a positive distance from it. -/
theorem axis_clearance {K : Set P} (compact : IsCompact K) (offAxis : ∀ p∈K, p.2≠0) :
    ∃ η : ℝ, 0<η ∧ ∀ p∈K, η<‖p.2‖ := by
  rcases K.eq_empty_or_nonempty with rfl|nonempty
  · exact ⟨1,one_pos,fun p hp => (notMem_empty p hp).elim⟩
  obtain ⟨q,hq,least⟩ := compact.exists_isMinOn nonempty
    (continuous_snd.norm : Continuous fun p : P => ‖p.2‖).continuousOn
  have pos : 0<‖q.2‖ := norm_pos_iff.mpr (offAxis q hq)
  exact ⟨‖q.2‖/2,half_pos pos,fun p hp => (half_lt_self pos).trans_le (least hp)⟩

/-- Smooth equivalence of two rim bodies from local data. The bodies agree
off a compact set `K` inside the bands and off the axis. On an open
neighborhood `U` of `K` a smooth map `ψ` is regular on `K`, is the identity
on `U` off `K`, and matches membership in the two bodies at the points of
`K`. Then a diffeomorphism of the whole space, equal to `ψ` on `U` and to
the identity off `K`, carries the first body onto the second. -/
theorem rounding_equivalence_of_local_correction {Ω₀ Ω : Set P} {δ : ℝ}
    {U K : Set P} (openU : IsOpen U) (compactK : IsCompact K) (sub : K⊆U)
    (inBand : ∀ p∈K, abs (|p.1|-3)<δ) (offAxis : ∀ p∈K, p.2≠0)
    {ψ : P → P} (smooth : ContDiffOn ℝ ∞ ψ U) (collar : ∀ x∈U, x∉K → ψ x=x)
    (regular : ∀ x∈K, Injective (fderiv ℝ ψ x))
    (same : ∀ x, x∉K → (x∈Ω ↔ x∈Ω₀)) (local_mem : ∀ x∈K, (ψ x∈Ω ↔ x∈Ω₀)) :
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω ∧ (∀ x∈U, Θ x=ψ x) ∧ (∀ x, x∉K → Θ x=x) ∧
      (∀ x, Θ x∈K ↔ x∈K) ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x) := by
  obtain ⟨Θ,onU,off,preserve⟩ := @RimIsotopy.ambient_extension (ℝ × Ambient m) _ _ _ U K openU
    compactK sub ψ smooth collar regular
  obtain ⟨η,hη,clear⟩ := axis_clearance compactK offAxis
  refine ⟨Θ,?_,onU,off,preserve,?_,η,hη,?_⟩
  · apply RimIsotopy.image_eq_of_supported Θ off same
    intro x hx
    rw [onU x (sub hx)]
    exact local_mem x hx
  · intro t x far
    exact off (t,x) fun mem => (not_lt.mpr far) (inBand (t,x) mem)
  · intro t x near
    refine off (t,x) fun mem => ?_
    have far : η<‖x‖ := clear (t,x) mem
    exact (not_lt.mpr near) far

/-- A body carried from a boundary-local rounding by a supported correction
is a disk, with the correction absorbed in the chart. -/
theorem disk_of_supported_image {Ω₀ Ω : Set P} {δ : ℝ} (Θ : P ≃ₘ[ℝ] P) (image : Θ '' Ω₀=Ω)
    (band : ∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x))
    (axis : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x))
    (reference : ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω₀ ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) :
    ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m) := by
  obtain ⟨η,hη,core⟩ := axis
  obtain ⟨D,H,body,fixed,⟨η',hη',core'⟩,ref⟩ := reference
  refine ⟨D,H.trans Θ,?_,?_,⟨min η η',lt_min hη hη',?_⟩,ref⟩
  · have step : (D.trans (H.trans Θ)) '' closedBall 0 1=Θ '' ((D.trans H) '' closedBall 0 1) :=
      image_comp (⇑Θ) (⇑(D.trans H)) (closedBall 0 1)
    rw [step,body,image]
  · intro t x far
    change Θ (H (t,x))=(t,x)
    rw [fixed t x far,band t x far]
  · intro t x near
    change Θ (H (t,x))=(t,x)
    rw [core' t x (near.trans (min_le_right _ _)),core t x (near.trans (min_le_left _ _))]

/-- Any two bodies recognized with a common reference chart differ by a
diffeomorphism supported in the bands and off the axis. -/
theorem supported_equivalence_of_common_reference {Ω₁ Ω₂ : Set P} {δ : ℝ} (D : V ≃ₘ[ℝ] P)
    (H₁ H₂ : P ≃ₘ[ℝ] P) (body₁ : (D.trans H₁) '' closedBall 0 1=Ω₁)
    (body₂ : (D.trans H₂) '' closedBall 0 1=Ω₂)
    (fixed₁ : ∀ t x, δ≤abs (|t|-3) → H₁ (t,x)=(t,x))
    (fixed₂ : ∀ t x, δ≤abs (|t|-3) → H₂ (t,x)=(t,x))
    (core₁ : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H₁ (t,x)=(t,x))
    (core₂ : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H₂ (t,x)=(t,x)) :
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₁=Ω₂ ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x) := by
  obtain ⟨η₁,h₁,c₁⟩ := core₁
  obtain ⟨η₂,h₂,c₂⟩ := core₂
  have back {t : ℝ} {x : E} (eq : H₁ (t,x)=(t,x)) : H₁.symm (t,x)=(t,x) := by
    rw [←eq,H₁.symm_apply_apply,eq]
  refine ⟨H₁.symm.trans H₂,?_,?_,min η₁ η₂,lt_min h₁ h₂,?_⟩
  · rw [←body₁,←body₂]
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨z,hz,?_⟩
      change H₂ (D z)=H₂ (H₁.symm (H₁ (D z)))
      rw [H₁.symm_apply_apply]
    · rintro ⟨z,hz,rfl⟩
      refine ⟨_,⟨z,hz,rfl⟩,?_⟩
      change H₂ (H₁.symm (H₁ (D z)))=H₂ (D z)
      rw [H₁.symm_apply_apply]
  · intro t x far
    change H₂ (H₁.symm (t,x))=(t,x)
    rw [back (fixed₁ t x far),fixed₂ t x far]
  · intro t x near
    change H₂ (H₁.symm (t,x))=(t,x)
    rw [back (c₁ t x (near.trans (min_le_left _ _))),c₂ t x (near.trans (min_le_right _ _))]

/-- The image of a boundary-local rounding under a supported correction
passes the derivative test in the corrected coordinates. Together with
`disk_of_corrected_boundary_local_rounding` this identifies the corrected
test for `Θ` with the radial test on the preimage under `Θ`. -/
theorem corrected_boundary_of_image (Θ : P ≃ₘ[ℝ] P) {Ω₀ : Set P} {δ : ℝ} (hd : 0<δ)
    (band : ∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x))
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x) :
    ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier (Θ '' Ω₀) → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Θ '' Ω₀ ↔ φ z≤0)) ∧
      0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2)) := by
  intro q near fr
  have fr' : q∈Θ.toHomeomorph '' frontier Ω₀ := by
    rw [Θ.toHomeomorph.image_frontier]
    exact fr
  obtain ⟨⟨t,x⟩,hp,rfl⟩ := fr'
  change abs (|(Θ (t,x)).1|-3)<2*δ at near
  have near' : abs (|t|-3)<2*δ := (band_of_supported Θ hd band (t,x)).mp near
  obtain ⟨φ,sφ,loc,outward⟩ := boundary t x near' hp
  change ∃ φ : P → ℝ, ContDiffAt ℝ ∞ φ (Θ (t,x)) ∧ (∀ᶠ z in 𝓝 (Θ (t,x)), (z∈Θ '' Ω₀ ↔ φ z≤0)) ∧
    0<fderiv ℝ φ (Θ (t,x)) (fderiv ℝ Θ (Θ.symm (Θ (t,x))) (0,(Θ.symm (Θ (t,x))).2))
  rw [Θ.symm_apply_apply]
  have back : Θ.symm (Θ (t,x))=(t,x) := Θ.symm_apply_apply _
  have smoothΘ : ContDiff ℝ ∞ Θ := Θ.contDiff
  have smoothS : ContDiff ℝ ∞ Θ.symm := Θ.symm.contDiff
  have sφ' : ContDiffAt ℝ ∞ φ (Θ.symm (Θ (t,x))) := by rw [back]; exact sφ
  have tend : Tendsto Θ.symm (𝓝 (Θ (t,x))) (𝓝 (t,x)) := by
    have h := Θ.symm.continuous.continuousAt (x:=Θ (t,x))
    rwa [ContinuousAt,back] at h
  refine ⟨φ ∘ Θ.symm,sφ'.comp (Θ (t,x)) smoothS.contDiffAt,?_,?_⟩
  · filter_upwards [tend.eventually loc] with z hz
    change z∈Θ '' Ω₀ ↔ φ (Θ.symm z)≤0
    rw [←hz]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [Θ.symm_apply_apply]
    · intro h
      exact ⟨Θ.symm z,h,Θ.apply_symm_apply z⟩
  · have dφ : HasFDerivAt φ (fderiv ℝ φ (t,x)) (t,x) :=
      (sφ.differentiableAt (by simp)).hasFDerivAt
    have dφ' : HasFDerivAt φ (fderiv ℝ φ (t,x)) (Θ.symm (Θ (t,x))) := by rw [back]; exact dφ
    have dΘ : HasFDerivAt Θ (fderiv ℝ Θ (t,x)) (t,x) :=
      (smoothΘ.differentiable (by simp) (t,x)).hasFDerivAt
    have dS : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm (Θ (t,x))) (Θ (t,x)) :=
      (smoothS.differentiable (by simp) (Θ (t,x))).hasFDerivAt
    have round := dS.comp (t,x) dΘ
    rw [show (⇑Θ.symm ∘ ⇑Θ)=id from funext Θ.symm_apply_apply] at round
    have inverse : (fderiv ℝ Θ.symm (Θ (t,x))).comp (fderiv ℝ Θ (t,x))=
        ContinuousLinearMap.id ℝ (ℝ × Ambient m) :=
      round.unique (hasFDerivAt_id (𝕜:=ℝ) ((t,x) : ℝ × Ambient m))
    have undo : fderiv ℝ Θ.symm (Θ (t,x)) (fderiv ℝ Θ (t,x) (0,x))=(0,x) := by
      have h := DFunLike.congr_fun inverse ((0:ℝ),x)
      exact h
    rw [(dφ'.comp (Θ (t,x)) dS).fderiv]
    change 0<fderiv ℝ φ (t,x) (fderiv ℝ Θ.symm (Θ (t,x)) (fderiv ℝ Θ (t,x) (0,x)))
    rw [undo]
    have chain := (dφ.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
    change 0<fderiv ℝ (φ ∘ fun y => (t,y)) x x at outward
    rw [chain] at outward
    exact outward

variable [NeZero m]

/-- Disk recognition with the derivative test in corrected coordinates.
`Θ` is a diffeomorphism which is the identity off the seam bands and near
the axis. At each frontier point `q` of a band the body is locally the
nonpositive set of a smooth function whose derivative at `q` is positive
along the image under `Θ` of the transverse radial vector at `Θ⁻¹ q`. For
`Θ` the identity this is `disk_of_boundary_local_rounding`. The frontier is
not assumed to be a graph over the fixed transverse rays. -/
theorem disk_of_corrected_boundary_local_rounding (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4) (Θ : P ≃ₘ[ℝ] P)
    (band : ∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x))
    (axis : ∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x))
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω)
    (boundary : ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier Ω → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Ω ↔ φ z≤0)) ∧
      0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2))) :
    ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m) := by
  obtain ⟨η,hη,core⟩ := axis
  have smoothΘ : ContDiff ℝ ∞ Θ := Θ.contDiff
  obtain ⟨D,H,body,fixed,⟨η',hη',core'⟩,reference⟩ := disk_of_boundary_local_rounding
    (Θ ⁻¹' Ω) (Θ.toHomeomorph.isCompact_preimage.mpr compact) hd small
    (fun t x far => by
      change Θ (t,x)∈Ω ↔ _
      rw [band t x far]
      exact outside t x far)
    (fun t near => by
      have eq : interior (Θ ⁻¹' Ω)=Θ ⁻¹' interior Ω := (Θ.toHomeomorph.preimage_interior Ω).symm
      rw [eq]
      change Θ (t,0)∈interior Ω
      rw [core t 0 (by rw [norm_zero]; exact hη.le)]
      exact center t near)
    (fun t x near fr => by
      have eq : frontier (Θ ⁻¹' Ω)=Θ ⁻¹' frontier Ω := (Θ.toHomeomorph.preimage_frontier Ω).symm
      rw [eq] at fr
      have fr' : Θ (t,x)∈frontier Ω := fr
      have near' : abs (|(Θ (t,x)).1|-3)<2*δ := (band_of_supported Θ hd band (t,x)).mpr near
      obtain ⟨φ,sφ,loc,outward⟩ := boundary (Θ (t,x)) near' fr'
      rw [Θ.symm_apply_apply] at outward
      refine ⟨φ ∘ Θ,sφ.comp (t,x) smoothΘ.contDiffAt,
        Θ.continuous.continuousAt.eventually loc,?_⟩
      have dφ : DifferentiableAt ℝ φ (Θ (t,x)) := sφ.differentiableAt (by simp)
      have dΘ : DifferentiableAt ℝ Θ (t,x) := smoothΘ.differentiable (by simp) (t,x)
      have chain := ((dφ.hasFDerivAt.comp (t,x) dΘ.hasFDerivAt).comp x
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
      change fderiv ℝ ((φ ∘ Θ) ∘ fun y => (t,y)) x x>0
      rw [chain]
      exact outward)
  have axisBoth : ∀ t x, ‖x‖ ≤ min η η' → (H.trans Θ) (t,x)=(t,x) := by
    intro t x near
    change Θ (H (t,x))=(t,x)
    rw [core' t x (near.trans (min_le_right _ _)),core t x (near.trans (min_le_left _ _))]
  refine ⟨D,H.trans Θ,?_,?_,⟨min η η',lt_min hη hη',axisBoth⟩,reference⟩
  · have step : (D.trans (H.trans Θ)) '' closedBall 0 1=Θ '' ((D.trans H) '' closedBall 0 1) :=
      image_comp (⇑Θ) (⇑(D.trans H)) (closedBall 0 1)
    rw [step,body]
    exact image_preimage_eq Ω Θ.surjective
  · intro t x far
    change Θ (H (t,x))=(t,x)
    rw [fixed t x far,band t x far]

/-- Disk recognition for a rounding given by a local replacement of a
boundary-local rounding. The reference body `Ω₀` satisfies the hypotheses of
`disk_of_boundary_local_rounding`. The body `Ω` agrees with it off a compact
set `K` inside the bands and off the axis, and on a neighborhood of `K` it
is the image of `Ω₀` under a regular smooth map which is the identity near
the edge of the neighborhood. The frontier of `Ω` may fold with respect to
the transverse rays, and the local map is not assumed injective. -/
theorem disk_of_locally_corrected_rounding (Ω₀ Ω : Set P) (compact : IsCompact Ω₀) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω₀)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x)
    {U K : Set P} (openU : IsOpen U) (compactK : IsCompact K) (sub : K⊆U)
    (inBand : ∀ p∈K, abs (|p.1|-3)<δ) (offAxis : ∀ p∈K, p.2≠0)
    {ψ : P → P} (smooth : ContDiffOn ℝ ∞ ψ U) (collar : ∀ x∈U, x∉K → ψ x=x)
    (regular : ∀ x∈K, Injective (fderiv ℝ ψ x))
    (same : ∀ x, x∉K → (x∈Ω ↔ x∈Ω₀)) (local_mem : ∀ x∈K, (ψ x∈Ω ↔ x∈Ω₀)) :
    (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
    IsCompact Ω ∧ ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m) := by
  obtain ⟨Θ,image,-,off,-,band,axis⟩ := rounding_equivalence_of_local_correction (δ:=δ) openU
    compactK sub inBand offAxis smooth collar regular same local_mem
  refine ⟨disk_of_supported_image Θ image band axis
    (disk_of_boundary_local_rounding Ω₀ compact hd small outside center boundary),
    image ▸ compact.image Θ.continuous,?_⟩
  intro t x far
  rw [same _ fun mem => (not_lt.mpr far) (inBand _ mem)]
  exact outside t x far

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
