import ExtendibilityPaper.SectionNine.ReverseArmSourceCutModel
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-! # The hole of a cut piece is a smoothly embedded disk

A core is given in ambient coordinates in which it is the round closed
unit ball: a diffeomorphism `Θ` of the ambient space with
`Θ '' closedBall 0 1` the core. A hole `G`, a smoothly embedded disk, lies
outside the open core. Near the cap of the core about a pole `e`, namely
the image of the part of the unit sphere at height at least `-ε`, the hole
is the whole exterior of the core: an open set `U` contains the cap and
every point of `U` off the core belongs to the hole.

The indentation of the unit ball is carried to the ambient ball by the
orthogonal frame of the pole. It moves a point outside the open unit ball
only close to the cap, hence only where the hole is the exterior of the
core. Conjugated by `Θ` and applied to `G` it gives a new smoothly embedded
disk `I`. No disk recognition is used: `I` is the image of `G` under a
diffeomorphism of the ambient space.

The new hole contains `G` and lies in the union of `G` with the core. Off
the core its interior is the interior of `G`. In the core its interior is
exactly the complement of the cut ball: the cut ball, which is the unit
ball below the height `-c` with a rounded corner, stays material, and the
rest of the core is removed. So removing the open hole `I` from a sheet
`Y \ interior G` that contains the core leaves the sheet off the core
together with the cut ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) (he : ‖e‖ = 1)

theorem normalFrame_norm_sq (p : normalHyperplane e × ℝ) :
    ‖normalFrame e he p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  have hz : ⟪(p.1 : E),e⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.1.property
  rw [normalFrame_apply, norm_add_sq_real, inner_smul_right, hz, norm_smul, he]
  simp

theorem normalFrame_symm_snd (x : E) : ((normalFrame e he).symm x).2 = ⟪e,x⟫_ℝ := rfl

theorem normalFrame_symm_norm_sq (x : E) :
    ‖((normalFrame e he).symm x).1‖ ^ 2 + ((normalFrame e he).symm x).2 ^ 2 = ‖x‖ ^ 2 := by
  rw [← normalFrame_norm_sq e he, ContinuousLinearEquiv.apply_symm_apply]

/-- The unit ball cut at the height `-c` along the pole `e`, with the
corner rounded at the scale `η`. -/
def cutBall (c η : ℝ) : Set E := {x | (normalFrame e he).symm x ∈ cutBody c η}

theorem cutBall_subset_closedBall (c η : ℝ) : cutBall e he c η ⊆ closedBall 0 1 := by
  intro x hx
  have h : ‖((normalFrame e he).symm x).1‖ ^ 2 + ((normalFrame e he).symm x).2 ^ 2 ≤ 1 := hx.1
  rw [normalFrame_symm_norm_sq] at h
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

/-- The cut ball lies below the height `-c`. -/
theorem cutBall_height {c η : ℝ} (hη : 0 < η) (hc : c ≤ 1) {x : E} (hx : x ∈ cutBall e he c η) :
    ⟪e,x⟫_ℝ ≤ -c :=
  cutBody_height hη hc hx

/-- The unit ball below the height `-c - η` belongs to the cut ball. -/
theorem mem_cutBall_of_low {c η : ℝ} {x : E} (hx : ‖x‖ ≤ 1) (low : ⟪e,x⟫_ℝ ≤ -c - η) :
    x ∈ cutBall e he c η := by
  refine mem_cutBody_of_low ?_ low
  change ‖((normalFrame e he).symm x).1‖ ^ 2 + ((normalFrame e he).symm x).2 ^ 2 ≤ 1
  rw [normalFrame_symm_norm_sq]
  nlinarith [norm_nonneg x]

/-- Inside the ball of squared radius `1 - 2 η` the cut ball is exactly the
half below the height `-c`: its face there is the flat disk at that
height. -/
theorem mem_cutBall_flat_iff {c η : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hc1 : c ≤ 1) {x : E}
    (small : ‖x‖ ^ 2 ≤ 1 - 2 * η) : x ∈ cutBall e he c η ↔ ⟪e,x⟫_ℝ ≤ -c := by
  apply mem_cutBody_flat_iff hη hc hc1
  rw [normalFrame_symm_norm_sq]
  exact small

theorem isClosed_cutBall {c η : ℝ} (hθ : c + η < 1) : IsClosed (cutBall e he c η) :=
  (isClosed_cutBody hθ).preimage (normalFrame e he).symm.continuous

variable [FiniteDimensional ℝ E]

/-- The indentation of the round unit ball about the pole `e`. A
diffeomorphism of the ambient space maps the closed unit ball onto the cut
ball. Outside the open unit ball it moves a point only if its height along
`e` exceeds `-ε` and its norm is less than `1 + ρ`. -/
theorem exists_ball_indentation {ε ρ c η : ℝ} (hε2 : ε ≤ 1 / 2) (hρ : 0 < ρ) (hc : 0 < c)
    (hη : 0 < η) (hθ : c + η ≤ ε / 4) :
    ∃ Φ : E ≃ₘ[ℝ] E, Φ '' closedBall 0 1 = cutBall e he c η ∧
      ∀ p : E, 1 ≤ ‖p‖ → (1 + ρ ≤ ‖p‖ ∨ ⟪e,p⟫_ℝ ≤ -ε) → Φ p = p := by
  obtain ⟨H,image,fix⟩ := exists_cut_indentation (Y := normalHyperplane e) hε2 hρ hc hη hθ
  let N := normalFrame e he
  let Φ : E ≃ₘ[ℝ] E := N.symm.toDiffeomorph.trans (H.trans N.toDiffeomorph)
  have apply (p : E) : Φ p = N (H (N.symm p)) := rfl
  refine ⟨Φ,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      change N.symm (Φ p) ∈ cutBody c η
      rw [apply, N.symm_apply_apply, ← image]
      refine ⟨N.symm p,?_,rfl⟩
      change ‖(N.symm p).1‖ ^ 2 + (N.symm p).2 ^ 2 ≤ 1
      rw [normalFrame_symm_norm_sq]
      have := mem_closedBall_zero_iff.mp hp
      nlinarith [norm_nonneg p]
    · intro hx
      have mem : N.symm x ∈ H '' unitBody := by
        rw [image]
        exact hx
      obtain ⟨z,hz,eq⟩ := mem
      refine ⟨N z,?_,?_⟩
      · rw [mem_closedBall_zero_iff]
        have h1 : ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 1 := hz
        rw [← normalFrame_norm_sq e he] at h1
        nlinarith [norm_nonneg (N z)]
      · rw [apply, N.symm_apply_apply, eq, N.apply_symm_apply]
  · intro p out far
    rw [apply]
    have keep : H (N.symm p) = N.symm p := by
      apply fix
      · rw [normalFrame_symm_norm_sq]
        nlinarith
      · rcases far with big | low
        · left
          rw [normalFrame_symm_norm_sq]
          nlinarith
        · exact Or.inr low
    rw [keep, N.apply_symm_apply]

end Frame

section Sets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set identities of an indentation. A homeomorphism `Φ` maps the
closed unit ball onto a subset `M` of it. A set `G` misses the open unit
ball and contains every point outside the open ball which `Φ` moves, in
its interior if the point is outside the closed ball. Then the image of
`G` contains `G`, lies in the union of `G` with the closed ball, has the
interior of `G` off the closed ball, and inside the closed ball its
interior is the complement of `M`. -/
theorem indentation_sets (Φ : E ≃ₜ E) {M G : Set E} (hM : Φ '' closedBall 0 1 = M)
    (hMB : M ⊆ closedBall 0 1) (hG : Disjoint G (ball 0 1))
    (moved : ∀ p, 1 ≤ ‖p‖ → Φ p ≠ p → p ∈ G)
    (moved' : ∀ p, 1 < ‖p‖ → Φ p ≠ p → p ∈ interior G) :
    G ⊆ Φ '' G ∧ Φ '' G ⊆ G ∪ closedBall 0 1 ∧ Disjoint (interior (Φ '' G)) M ∧
      closedBall 0 1 \ M ⊆ interior (Φ '' G) ∧
      ∀ q, q ∉ closedBall (0 : E) 1 → (q ∈ interior (Φ '' G) ↔ q ∈ interior G) := by
  have ballOpen : Φ '' ball 0 1 ⊆ ball 0 1 := by
    have sub : Φ '' ball 0 1 ⊆ closedBall 0 1 :=
      (image_mono ball_subset_closedBall).trans (hM.subset.trans hMB)
    have op : IsOpen (Φ '' ball (0 : E) 1) := Φ.isOpenMap _ isOpen_ball
    have h := interior_maximal sub op
    rwa [interior_closedBall _ one_ne_zero] at h
  have notBall {p : E} (hp : p ∈ G) : 1 ≤ ‖p‖ := by
    by_contra h
    exact disjoint_left.mp hG hp (mem_ball_zero_iff.mpr (not_le.mp h))
  have interiorImage : interior (Φ '' G) = Φ '' interior G := (Φ.image_interior G).symm
  have interiorOut {p : E} (hp : p ∈ interior G) : 1 < ‖p‖ := by
    by_contra h
    have inClosure : p ∈ closure (ball (0 : E) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr (not_lt.mp h)
    obtain ⟨z,hz,zb⟩ := mem_closure_iff.mp inClosure _ isOpen_interior hp
    exact disjoint_left.mp hG (interior_subset hz) zb
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    refine ⟨Φ.symm q,?_,Φ.apply_symm_apply q⟩
    by_cases same : Φ (Φ.symm q) = Φ.symm q
    · rw [Φ.apply_symm_apply] at same
      rw [← same]
      exact hq
    · by_cases out : 1 ≤ ‖Φ.symm q‖
      · exact moved _ out same
      · exfalso
        have inBall : Φ.symm q ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr (not_le.mp out)
        have img : q ∈ ball (0 : E) 1 := by
          have := ballOpen ⟨Φ.symm q,inBall,rfl⟩
          rwa [Φ.apply_symm_apply] at this
        exact disjoint_left.mp hG hq img
  · rintro _ ⟨p,hp,rfl⟩
    by_cases same : Φ p = p
    · rw [same]
      exact Or.inl hp
    · by_cases out : 1 < ‖Φ p‖
      · have again : Φ (Φ p) ≠ Φ p := fun h => same (Φ.injective h)
        exact Or.inl (moved _ out.le again)
      · exact Or.inr (mem_closedBall_zero_iff.mpr (not_lt.mp out))
  · rw [interiorImage]
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ hq
    rw [← hM] at hq
    obtain ⟨b,hb,eq⟩ := hq
    rw [Φ.injective eq] at hb
    exact absurd (mem_closedBall_zero_iff.mp hb) (not_le.mpr (interiorOut hp))
  · rintro q ⟨hq,hqM⟩
    rw [interiorImage]
    refine ⟨Φ.symm q,?_,Φ.apply_symm_apply q⟩
    have out : 1 < ‖Φ.symm q‖ := by
      by_contra h
      apply hqM
      rw [← hM]
      exact ⟨Φ.symm q,mem_closedBall_zero_iff.mpr (not_lt.mp h),Φ.apply_symm_apply q⟩
    apply moved' _ out
    rw [Φ.apply_symm_apply]
    intro same
    rw [← same] at out
    exact absurd (mem_closedBall_zero_iff.mp hq) (not_le.mpr out)
  · intro q hq
    have qout : 1 < ‖q‖ := not_le.mp fun h => hq (mem_closedBall_zero_iff.mpr h)
    rw [interiorImage]
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases same : Φ p = p
      · rw [same]
        exact hp
      · exact moved' _ qout fun h => same (Φ.injective h)
    · intro hqG
      refine ⟨Φ.symm q,?_,Φ.apply_symm_apply q⟩
      by_cases same : Φ (Φ.symm q) = Φ.symm q
      · rw [Φ.apply_symm_apply] at same
        rw [← same]
        exact hqG
      · by_cases out : 1 < ‖Φ.symm q‖
        · exact moved' _ out same
        · exfalso
          apply hq
          apply hMB
          rw [← hM]
          exact ⟨Φ.symm q,mem_closedBall_zero_iff.mpr (not_lt.mp out),Φ.apply_symm_apply q⟩

end Sets

section Hole
variable {d : ℕ} [NeZero d]

/-- The data of a hole which near a cap of a round core is the exterior of
the core. The core is `Θ '' closedBall 0 1`, the pole is `e`, and the cap
is the image of the unit sphere at heights at least `-ε`. -/
structure CapExterior (G : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d) (ε : ℝ) : Prop where
  disjoint : Disjoint G.image (Θ '' ball 0 1)
  exterior : ∃ U : Set (Ambient d), IsOpen U ∧
    (∀ u : Ambient d, ‖u‖ = 1 → -ε ≤ ⟪e,u⟫_ℝ → Θ u ∈ U) ∧ U \ Θ '' closedBall 0 1 ⊆ G.image

theorem CapExterior.mono {G : SmoothDiskEmbedding d}
    {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {e : Ambient d} {ε ε' : ℝ}
    (X : CapExterior G Θ e ε) (h : ε' ≤ ε) : CapExterior G Θ e ε' := by
  obtain ⟨U,openU,cap,ext⟩ := X.exterior
  exact ⟨X.disjoint,U,openU,fun u hu hh => cap u hu (by linarith),ext⟩

/-- The relation between a hole `G` and its enlargement `I` by the part of
the round core off the material set `M`. -/
structure CutHole (G I : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (M : Set (Ambient d)) : Prop where
  sub : G.image ⊆ I.image
  inCore : I.image ⊆ G.image ∪ Θ '' closedBall 0 1
  kept : Disjoint (interior I.image) (Θ '' M)
  removed : Θ '' (closedBall 0 1 \ M) ⊆ interior I.image
  off : ∀ x, x ∉ Θ '' closedBall 0 1 → (x ∈ interior I.image ↔ x ∈ interior G.image)

/-- In the core the interior of the enlarged hole is the complement of the
material set. -/
theorem CutHole.interior_inter_core {G I : SmoothDiskEmbedding d}
    {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {M : Set (Ambient d)}
    (H : CutHole G I Θ M) :
    interior I.image ∩ Θ '' closedBall 0 1 = Θ '' (closedBall 0 1 \ M) := by
  apply Subset.antisymm
  · rintro _ ⟨hI,b,hb,rfl⟩
    refine ⟨b,⟨hb,fun hM => ?_⟩,rfl⟩
    exact disjoint_left.mp H.kept hI ⟨b,hM,rfl⟩
  · intro x hx
    exact ⟨H.removed hx,image_mono sdiff_subset hx⟩

/-- The cut piece. If a set `Y` contains the core, removing the enlarged
open hole from `Y` leaves the part of the sheet `Y \ interior G` off the
core together with the material set of the core. -/
theorem CutHole.cutPiece_eq {G I : SmoothDiskEmbedding d}
    {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {M : Set (Ambient d)}
    (H : CutHole G I Θ M) (hMB : M ⊆ closedBall 0 1) {Y : Set (Ambient d)}
    (core : Θ '' closedBall 0 1 ⊆ Y) :
    Y \ interior I.image = ((Y \ interior G.image) \ Θ '' closedBall 0 1) ∪ Θ '' M := by
  ext x
  constructor
  · rintro ⟨hY,hI⟩
    by_cases hx : x ∈ Θ '' closedBall 0 1
    · obtain ⟨b,hb,rfl⟩ := hx
      by_cases hM : b ∈ M
      · exact Or.inr ⟨b,hM,rfl⟩
      · exact absurd (H.removed ⟨b,⟨hb,hM⟩,rfl⟩) hI
    · exact Or.inl ⟨⟨hY,fun h => hI ((H.off x hx).mpr h)⟩,hx⟩
  · rintro (⟨⟨hY,hG⟩,hx⟩ | hM)
    · exact ⟨hY,fun h => hG ((H.off x hx).mp h)⟩
    · exact ⟨core (image_mono hMB hM),fun h => disjoint_left.mp H.kept h hM⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- The enlarged hole of a cut piece. Let the hole `G` be the exterior of
the round core near the cap about `e` of depth `ε ≤ 1/2`, and let
`4 (c + η) ≤ ε`. Then there is a smoothly embedded disk `I`, the image of
`G` under a diffeomorphism of the ambient space, such that

* `I` contains `G` and lies in the union of `G` with the core;
* off the core the interior of `I` is the interior of `G`;
* the cut ball in the core is disjoint from the interior of `I`;
* the rest of the core lies in the interior of `I`. -/
theorem exists_enlarged_hole (G : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d) (he : ‖e‖ = 1)
    {ε c η : ℝ} (hε2 : ε ≤ 1 / 2) (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ ε / 4)
    (X : CapExterior G Θ e ε) :
    ∃ (I : SmoothDiskEmbedding d) (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞),
      I = G.postcompose Ψ ∧ CutHole G I Θ (cutBall e he c η) := by
  obtain ⟨U,openU,cap,exterior⟩ := X.exterior
  have hε : 0 < ε := by linarith
  -- the cap in the coordinates of the core
  let K : Set (Ambient d) := {u | ‖u‖ = 1 ∧ -ε ≤ ⟪e,u⟫_ℝ}
  have compactK : IsCompact K := by
    apply (isCompact_closedBall (0 : Ambient d) 1).of_isClosed_subset
    · have c1 : IsClosed {u : Ambient d | ‖u‖ = 1} := isClosed_eq continuous_norm continuous_const
      have c2 : IsClosed {u : Ambient d | -ε ≤ ⟪e,u⟫_ℝ} :=
        isClosed_le continuous_const (continuous_const.inner continuous_id)
      exact c1.inter c2
    · intro u hu
      exact mem_closedBall_zero_iff.mpr hu.1.le
  have openPre : IsOpen (Θ ⁻¹' U) := openU.preimage Θ.continuous
  obtain ⟨δ,δpos,thick⟩ := compactK.exists_thickening_subset_open openPre
    (fun u hu => cap u hu.1 hu.2)
  obtain ⟨Φ,image,fix⟩ := exists_ball_indentation e he hε2 δpos hc hη hθ
  -- the hole in the coordinates of the core
  let G' : Set (Ambient d) := Θ ⁻¹' G.image
  have closedG' : IsClosed G' := G.isClosed_image.preimage Θ.continuous
  have movedU : ∀ p : Ambient d, 1 ≤ ‖p‖ → Φ p ≠ p → Θ p ∈ U := by
    intro p out ne
    have near : ‖p‖ < 1 + δ := by
      by_contra h
      exact ne (fix p out (Or.inl (not_lt.mp h)))
    have high : -ε < ⟪e,p⟫_ℝ := by
      by_contra h
      exact ne (fix p out (Or.inr (not_lt.mp h)))
    have ppos : 0 < ‖p‖ := by linarith
    apply thick
    rw [mem_thickening_iff]
    refine ⟨‖p‖⁻¹ • p,⟨?_,?_⟩,?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ppos.ne']
    · rw [inner_smul_right]
      have inv1 : ‖p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ out
      have invpos : 0 < ‖p‖⁻¹ := inv_pos.mpr ppos
      rcases le_or_gt 0 ⟪e,p⟫_ℝ with nn | neg
      · have := mul_nonneg invpos.le nn
        linarith
      · nlinarith
    · have eq : p - ‖p‖⁻¹ • p = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ out)), sub_mul, one_mul,
        inv_mul_cancel₀ ppos.ne']
      linarith
  have outside : ∀ p : Ambient d, 1 < ‖p‖ → Θ p ∈ U → p ∈ G' := by
    intro p out hp
    apply exterior
    refine ⟨hp,?_⟩
    rintro ⟨b,hb,eq⟩
    rw [Θ.injective eq] at hb
    exact absurd (mem_closedBall_zero_iff.mp hb) (not_le.mpr out)
  have moved' : ∀ p : Ambient d, 1 < ‖p‖ → Φ p ≠ p → p ∈ interior G' := by
    intro p out ne
    have openSet : IsOpen ({p : Ambient d | 1 < ‖p‖} ∩ Θ ⁻¹' U) :=
      (isOpen_lt continuous_const continuous_norm).inter openPre
    exact interior_maximal (fun z hz => outside z hz.1 hz.2) openSet ⟨out,movedU p out.le ne⟩
  have moved : ∀ p : Ambient d, 1 ≤ ‖p‖ → Φ p ≠ p → p ∈ G' := by
    intro p out ne
    rcases out.eq_or_lt with unit | big
    · -- a moved point of the unit sphere is a limit of exterior points of `U`
      have hpU := movedU p out ne
      have lim : Tendsto (fun t : ℝ => t • p) (𝓝[>] (1 : ℝ)) (𝓝 p) := by
        have h : Tendsto (fun t : ℝ => t • p) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • p)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      have ev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), t • p ∈ G' := by
        filter_upwards [lim.eventually (openPre.mem_nhds hpU), self_mem_nhdsWithin] with t ht t1
        have t1' : (1 : ℝ) < t := t1
        apply outside _ _ ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← unit, mul_one]
        exact t1'
      exact closedG'.mem_of_tendsto lim ev
    · exact interior_subset (moved' p big ne)
  have hG' : Disjoint G' (ball (0 : Ambient d) 1) := by
    apply disjoint_left.mpr
    intro p hp hb
    exact disjoint_left.mp X.disjoint hp ⟨p,hb,rfl⟩
  obtain ⟨s1,s2,s3,s4,s5⟩ := indentation_sets Φ.toHomeomorph image
    (cutBall_subset_closedBall e he c η) hG' moved moved'
  let Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ := Θ.symm.trans (Φ.trans Θ)
  have applyΨ (x : Ambient d) : Ψ x = Θ (Φ (Θ.symm x)) := rfl
  have imageI : (G.postcompose Ψ).image = Θ '' (Φ '' G') := by
    rw [SmoothDiskEmbedding.postcompose_image]
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      refine ⟨Φ (Θ.symm g),⟨Θ.symm g,?_,rfl⟩,rfl⟩
      change Θ (Θ.symm g) ∈ G.image
      rw [Θ.apply_symm_apply]
      exact hg
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      refine ⟨Θ p,hp,?_⟩
      rw [applyΨ, Θ.symm_apply_apply]
  have interiorI : interior (G.postcompose Ψ).image = Θ '' interior (Φ '' G') := by
    rw [imageI]
    exact (Θ.toHomeomorph.image_interior _).symm
  have interiorG : interior G.image = Θ '' interior G' := by
    have eq : G.image = Θ '' G' := (image_preimage_eq _ Θ.surjective).symm
    rw [eq]
    exact (Θ.toHomeomorph.image_interior _).symm
  refine ⟨G.postcompose Ψ,Ψ,rfl,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [imageI]
    exact ⟨Θ.symm x,s1 (show Θ (Θ.symm x) ∈ G.image by rwa [Θ.apply_symm_apply]),
      Θ.apply_symm_apply x⟩
  · rw [imageI]
    rintro _ ⟨q,hq,rfl⟩
    rcases s2 hq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨q,h,rfl⟩
  · rw [interiorI]
    apply disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ ⟨m,hm,eq⟩
    rw [Θ.injective eq] at hm
    exact disjoint_left.mp s3 hq hm
  · rw [interiorI]
    exact image_mono s4
  · intro x hx
    have hq : Θ.symm x ∉ closedBall (0 : Ambient d) 1 := fun h =>
      hx ⟨Θ.symm x,h,Θ.apply_symm_apply x⟩
    rw [interiorI, interiorG]
    constructor
    · rintro ⟨q,hq',rfl⟩
      rw [Θ.symm_apply_apply] at hq
      exact ⟨q,(s5 q hq).mp hq',rfl⟩
    · rintro ⟨q,hq',rfl⟩
      rw [Θ.symm_apply_apply] at hq
      exact ⟨q,(s5 q hq).mpr hq',rfl⟩

end Hole

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_ball_indentation,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.mem_cutBall_flat_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.indentation_sets,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_enlarged_hole,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.CutHole.interior_inter_core,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.CutHole.cutPiece_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_enlarged_hole
