import ExtendibilityPaper.SectionNine.ReverseArmSourceCutCollar
import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessShape
import ExtendibilityPaper.SectionNine.ReverseEquatorialHalfBall

/-! # The two cut holes of the completed arms

The core of the completed arms is the inward parallel disk `J` of a tame
smooth disk `F`. If `Ψ` is a diffeomorphism of the ambient space that
carries the closed unit ball onto `F`, the unit sphere onto its boundary
and the closed hemisphere about a pole onto the marked patch of that pole,
then `Ψ` followed by the inward motion of `F` carries the closed unit ball
onto `J`. In these coordinates the core is round.

A hole of a completed arm lies between the sharp normal tubes of height
`a` over a controlled cap and over its flat part. The control of the cap
gives a positive distance `s` such that every boundary point closer than
`s` to the marked patch lies in the flat part. Hence the flat part
contains the image of a spherical cap that passes the equator by a
positive depth `ε`, and near the corresponding cap of `J` the hole is the
whole exterior of `J`: there the hole is the tube of heights between `-a`
and `a`, and the points of `F` deeper than `a` belong to `J`. This is the
hypothesis `CapExterior` of the indentation. It is derived here for the
actual holes. No disk is recognized.

For the two completed arms this gives two smoothly embedded disks `Iu` and
`Il`, each the image of the original hole under a diffeomorphism of the
ambient space. The first is the hole `Gu` together with the part of the
core off the cut ball below the height `-c`. The second is `Gl` together
with the part of the core off the cut ball above the height `c`. After
either enlarged open hole is removed, the arm consists of its part off the
core and of the corresponding cut ball. The two cut balls are disjoint.
Each enlarged hole has the collar of its marked face, with the full face
over the closed unit disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness

section Depth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open set containing a closed hemisphere of the unit sphere contains
the spherical cap that passes the equator by some positive depth. -/
theorem exists_cap_depth (e : E) {O : Set E} (hO : IsOpen O)
    (cap : ∀ u : E, ‖u‖ = 1 → 0 ≤ ⟪e,u⟫_ℝ → u ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ u : E, ‖u‖ = 1 → -ε ≤ ⟪e,u⟫_ℝ → u ∈ O := by
  let A : Set E := sphere 0 1 ∩ Oᶜ
  have compactA : IsCompact A := (isCompact_sphere 0 1).inter_right hO.isClosed_compl
  by_cases ne : A.Nonempty
  · obtain ⟨u₀,hu₀,hmax⟩ := compactA.exists_isMaxOn ne
      (continuous_const.inner continuous_id : Continuous fun u : E => ⟪e,u⟫_ℝ).continuousOn
    have neg : ⟪e,u₀⟫_ℝ < 0 := by
      by_contra h
      exact hu₀.2 (cap u₀ (mem_sphere_zero_iff_norm.mp hu₀.1) (not_lt.mp h))
    refine ⟨min (-⟪e,u₀⟫_ℝ / 2) (1 / 2),lt_min (by linarith) (by norm_num),min_le_right _ _,?_⟩
    intro u hu height
    by_contra hcon
    have mem : u ∈ A := ⟨mem_sphere_zero_iff_norm.mpr hu,hcon⟩
    have le : ⟪e,u⟫_ℝ ≤ ⟪e,u₀⟫_ℝ := hmax mem
    have := min_le_left (-⟪e,u₀⟫_ℝ / 2) (1 / 2)
    linarith
  · refine ⟨1 / 2,by norm_num,le_rfl,fun u hu _ => ?_⟩
    by_contra hcon
    exact ne ⟨u,mem_sphere_zero_iff_norm.mpr hu,hcon⟩

end Depth

section Cap
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ s ρ η : ℝ}

/-- The distance in the control of a cap is positive when the separation
is. -/
theorem capControl_distance_pos (ha : 0 < a) (hδ : 0 < δ) (K : CapControl F n hn a δ s ρ η) :
    0 < s := by
  rcases K.s_nonneg.eq_or_lt with zero | pos
  · have m := K.margin
    rw [← zero] at m
    have : 0 < 2 * a * δ + δ ^ 2 := by positivity
    linarith
  · exact pos

/-- A boundary point closer than the control distance to the marked patch
lies in the flat part of the cap. -/
theorem capControl_flat_of_near (K : CapControl F n hn a δ s ρ η) (p : Boundary d)
    (near : infDist (F.boundaryMap p) (nearPatch F n) < s) :
    ∃ v : normalHyperplane n, ‖v‖ ^ 2 ≤ ρ ^ 2 * (1 - η) ∧ inverseStereoSphere n hn v = p := by
  by_contra hcon
  have far := K.far p fun v hv eq => hcon ⟨v,hv,eq⟩
  linarith

/-- The round coordinates of the inward core. A diffeomorphism that carries
the closed unit ball onto the disk, followed by the inward motion of the
disk, carries the closed unit ball onto the inward core. -/
theorem core_chart_image (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R / 4) (hab : |-a| ≤ R / 4)
    (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hball : Ψ '' closedBall 0 1 = F.image) :
    (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) '' closedBall 0 1 =
      (F.smoothInnerDisk normal hR hTube ha haR hc).image := by
  rw [F.smoothInnerDisk_image normal hR hTube ha haR hc]
  change (F.smoothOutwardMotion normal hR hTube (-a) hab ∘ Ψ) '' closedBall 0 1 = _
  rw [image_comp, hball]
  exact F.smoothInwardMotion_image normal hR hTube ha haR

/-- A hole which misses the interior of a round core misses the image of
the open unit ball. -/
theorem disjoint_ball_of_core (G J : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hΘ : Θ '' closedBall 0 1 = J.image) (h : Disjoint J.image (interior G.image)) :
    Disjoint G.image (Θ '' ball 0 1) := by
  have eq : Θ '' ball 0 1 = interior J.image := by
    rw [← hΘ, ← interior_closedBall (0 : Ambient d) one_ne_zero]
    exact Θ.toHomeomorph.image_interior _
  rw [eq]
  apply disjoint_left.mpr
  intro x hxG hxJ
  rw [← G.closure_interior_image] at hxG
  obtain ⟨z,hzJ,hzG⟩ := mem_closure_iff.mp hxG _ isOpen_interior hxJ
  exact disjoint_left.mp h (interior_subset hzJ) hzG

include hTube in
/-- Near the cap of the inward core the hole of a completed arm is the
exterior of the core. The cap passes the equator of the round coordinates
by a positive depth. -/
theorem capExterior_of_sandwich (hR : 0 < R) (ha : 0 < a) (h8 : 8 * a ≤ R) (hδ : 0 < δ)
    (K : CapControl F n hn a δ s ρ η) (G : SmoothDiskEmbedding d)
    (S : HoleSandwich F normal n hn a ρ η G.image)
    (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hball : Ψ '' closedBall 0 1 = F.image)
    (hsphere : Ψ '' sphere 0 1 = range F.boundaryMap)
    (hcap : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪n,x⟫_ℝ} = nearPatch F n) (hab : |-a| ≤ R / 4)
    (disjoint : Disjoint G.image
      ((Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) '' ball 0 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      CapExterior G (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) n ε := by
  have haR : a ≤ R / 4 := by linarith
  have aR : a < R := by linarith
  have hs : 0 < s := capControl_distance_pos F n hn ha hδ K
  have core := core_chart_image F normal hTube hc hR ha haR hab Ψ hball
  rw [F.smoothInnerDisk_image normal hR hTube ha haR hc] at core
  have apply (u : Ambient d) :
      (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u =
        F.smoothOutwardMotion normal hR hTube (-a) hab (Ψ u) := rfl
  -- the depth of the cap
  have contg : Continuous fun u : Ambient d => infDist (Ψ u) (nearPatch F n) :=
    (continuous_infDist_pt _).comp Ψ.continuous
  obtain ⟨ε,εpos,ε2,capε⟩ := exists_cap_depth n
    (isOpen_lt contg continuous_const : IsOpen {u : Ambient d | infDist (Ψ u) (nearPatch F n) < s})
    (fun u hu pos => by
      have mem : Ψ u ∈ nearPatch F n := by
        rw [← hcap]
        exact ⟨u,⟨hu,pos⟩,rfl⟩
      change infDist (Ψ u) (nearPatch F n) < s
      rw [infDist_zero_of_mem mem]
      exact hs)
  -- the neighborhood of the cap
  let ec := F.ambientNormalChart normal n hn hc hTube
  let N := normalFrame n hn
  let W : Set (Ambient d) :=
    {z | infDist (F.stereographicBoundaryParam n hn (N.symm z).1) (nearPatch F n) < s}
  have openW : IsOpen W :=
    isOpen_lt ((continuous_infDist_pt _).comp
      ((F.contDiff_stereographicBoundaryParam n hn).continuous.comp
        (continuous_fst.comp N.symm.continuous))) continuous_const
  refine ⟨ε,εpos,ε2,disjoint,interior F.image ∩ (ec.target ∩ ec.symm ⁻¹' W),
    isOpen_interior.inter (ec.isOpen_inter_preimage_symm openW),?_,?_⟩
  · intro u hu height
    have gu : infDist (Ψ u) (nearPatch F n) < s := capε u hu height
    obtain ⟨p,hp⟩ : Ψ u ∈ range F.boundaryMap := by
      rw [← hsphere]
      exact ⟨u,mem_sphere_zero_iff_norm.mpr hu,rfl⟩
    rw [← hp] at gu
    obtain ⟨v,hv,rfl⟩ := capControl_flat_of_near F n hn K p gu
    have val : (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u =
        F.boundaryMap (inverseStereoSphere n hn v) -
          a • (F.outwardNormal normal hR hTube).map (inverseStereoSphere n hn v) := by
      rw [apply, ← hp]
      exact F.smoothInnerDisk_boundaryMap normal hR hTube ha haR hc (inverseStereoSphere n hn v)
    obtain ⟨t,ht,eqT⟩ : ∃ t : ℝ, |t| = a ∧
        (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u =
          F.stereographicNormalMap normal n hn (v,t) := by
      rw [val, F.outwardNormal_apply normal hR hTube]
      split_ifs
      · refine ⟨a,abs_of_pos ha,?_⟩
        change _ = F.boundaryMap (inverseStereoSphere n hn v) +
          a • normal.map (inverseStereoSphere n hn v)
        rw [smul_neg, sub_neg_eq_add]
      · refine ⟨-a,by rw [abs_neg, abs_of_pos ha],?_⟩
        change _ = F.boundaryMap (inverseStereoSphere n hn v) +
          (-a) • normal.map (inverseStereoSphere n hn v)
        rw [neg_smul, sub_eq_add_neg]
    have src : N (v,t) ∈ ec.source := by
      rw [SmoothDiskEmbedding.ambientNormalChart_source]
      change |(N.symm (N (v,t))).2| < R
      rw [N.symm_apply_apply, ht]
      exact aR
    have img : ec (N (v,t)) =
        (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u := by
      rw [SmoothDiskEmbedding.ambientNormalChart_apply, N.symm_apply_apply, eqT]
    refine ⟨?_,?_,?_⟩
    · have mem : (Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u ∈
          F.innerCore a := by
        rw [← core]
        exact ⟨u,mem_closedBall_zero_iff.mpr hu.le,rfl⟩
      rw [F.innerCore_eq_interior_sdiff ha] at mem
      exact mem.1
    · rw [← img]
      exact ec.map_source src
    · change infDist (F.stereographicBoundaryParam n hn (N.symm (ec.symm
        ((Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc)) u))).1)
          (nearPatch F n) < s
      rw [← img, ec.left_inv src, N.symm_apply_apply]
      exact gu
  · rintro x ⟨⟨hint,htarget,hnear⟩,hcore⟩
    rw [core] at hcore
    have zsrc : ec.symm x ∈ ec.source := ec.map_target htarget
    have xeq : ec (ec.symm x) = x := ec.right_inv htarget
    obtain ⟨v,hvdef⟩ : ∃ v, v = (N.symm (ec.symm x)).1 := ⟨_,rfl⟩
    obtain ⟨t,htdef⟩ : ∃ t, t = (N.symm (ec.symm x)).2 := ⟨_,rfl⟩
    have tR : |t| < R := by
      rw [SmoothDiskEmbedding.ambientNormalChart_source] at zsrc
      rw [htdef]
      exact zsrc
    have xT : F.stereographicNormalMap normal n hn (v,t) = x := by
      rw [hvdef, htdef]
      exact xeq
    have near' : infDist (F.boundaryMap (inverseStereoSphere n hn v)) (nearPatch F n) < s := by
      rw [hvdef]
      exact hnear
    obtain ⟨v',hv',eq⟩ := capControl_flat_of_near F n hn K (inverseStereoSphere n hn v) near'
    have vv : v' = v := F.stereographicBoundaryParam_injective n hn (congrArg F.boundaryMap eq)
    rw [vv] at hv'
    have inCollar : x ∈ thickening a (range F.boundaryMap) := by
      by_contra h
      apply hcore
      rw [F.innerCore_eq_interior_sdiff ha]
      exact ⟨hint,h⟩
    have ta : |t| < a := by
      have lt := (mem_thickening_iff_infDist_lt
        ⟨_,mem_range_self (inverseStereoSphere n hn v)⟩).mp inCollar
      rw [← xT] at lt
      change infDist (WorkingCollar.normalTube F.toImmersedRegion normal
        (inverseStereoSphere n hn v,t)) (range F.boundaryMap) < a at lt
      rwa [tube_infDist F normal hTube _ t tR] at lt
    apply S.inner
    exact ⟨(v,t),⟨hv',⟨(abs_lt.mp ta).1.le,(abs_lt.mp ta).2.le⟩⟩,xT⟩

end Cap

section Arms
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ s₁ ρ₁ η₁ s₂ ρ₂ η₂ : ℝ}

local notation "e" => (EuclideanSpace.single i (1:ℝ) : Ambient d)

/-- The two cut balls about opposite poles are disjoint. -/
theorem cutBall_disjoint {c η : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hη : 0 < η) :
    Disjoint (cutBall e (norm_pole i) c η) (cutBall (-e) (norm_neg_pole i) c η) := by
  apply disjoint_left.mpr
  intro x h1 h2
  have l1 := cutBall_height e (norm_pole i) hη hc1 h1
  have l2 := cutBall_height (-e) (norm_neg_pole i) hη hc1 h2
  rw [inner_neg_left] at l2
  linarith

include hTube in
/-- The two cut holes of the completed arms. Let `Gu` and `Gl` be the holes
of the completed arms of a tame disk `F`, lying between the sharp tubes of
their controlled caps, and let `Ψ` be a half-ball chart of `F`. Then in
the round coordinates `Θ` of the core there are a depth `c`, a rounding
`η` and two smoothly embedded disks `Iu` and `Il`, images of `Gu` and `Gl`
under diffeomorphisms of the ambient space, which enlarge the two holes by
the parts of the core off the cut balls about the two poles. -/
theorem exists_arm_cut_holes (hR : 0 < R) (ha : 0 < a) (h8 : 8 * a ≤ R) (hδ : 0 < δ)
    (Ku : CapControl F e (norm_pole i) a δ s₁ ρ₁ η₁)
    (Kl : CapControl F (-e) (norm_neg_pole i) a δ s₂ ρ₂ η₂)
    (Gu Gl : SmoothDiskEmbedding d)
    (Su : HoleSandwich F normal e (norm_pole i) a ρ₁ η₁ Gu.image)
    (Sl : HoleSandwich F normal (-e) (norm_neg_pole i) a ρ₂ η₂ Gl.image)
    {q : Configuration (Ambient d)}
    (CA : CompletedArms F i a δ
      (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R / 4) hc) q Gu Gl)
    (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hball : Ψ '' closedBall 0 1 = F.image)
    (hsphere : Ψ '' sphere 0 1 = range F.boundaryMap)
    (hupper : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪e,x⟫_ℝ} = F.upperPatch i)
    (hlower : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪-e,x⟫_ℝ} = F.lowerPatch i) :
    ∃ (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (c η : ℝ)
      (Iu Il : SmoothDiskEmbedding d),
      Θ '' closedBall 0 1 = q.C ∧ 0 < c ∧ c ≤ 1 / 16 ∧ 0 < η ∧ η ≤ 1 / 16 ∧
      (∃ Ξ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞, Iu = Gu.postcompose Ξ) ∧
      (∃ Ξ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞, Il = Gl.postcompose Ξ) ∧
      CutHole Gu Iu Θ (cutBall e (norm_pole i) c η) ∧
      CutHole Gl Il Θ (cutBall (-e) (norm_neg_pole i) c η) ∧
      (∃ col, FaceCollar Iu Θ (cutBall e (norm_pole i) c η) col) ∧
      (∃ col, FaceCollar Il Θ (cutBall (-e) (norm_neg_pole i) c η) col) := by
  have haR : a ≤ R / 4 := by linarith
  have hab : |-a| ≤ R / 4 := by rwa [abs_neg, abs_of_pos ha]
  have hJ := CA.occupied.image
  obtain ⟨Θ,hΘdef⟩ : ∃ Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
      Θ = Ψ.trans (F.smoothOutwardDiffeomorph normal hR hTube (-a) hab hc) := ⟨_,rfl⟩
  have core : Θ '' closedBall 0 1 =
      (F.smoothInnerDisk normal hR hTube ha haR hc).image := by
    rw [hΘdef]
    exact core_chart_image F normal hTube hc hR ha haR hab Ψ hball
  have coreC : Θ '' closedBall 0 1 = q.C := core.trans hJ
  have closedSupp : q.C ⊆ closure q.support :=
    fun x hx => subset_closure (Or.inl (Or.inl (Or.inr hx)))
  have du : Disjoint (F.smoothInnerDisk normal hR hTube ha haR hc).image (interior Gu.image) := by
    rw [hJ]
    apply disjoint_left.mpr
    intro x hx hG
    have mem : x ∈ closure q.support \ interior Gu.image := by
      rw [CA.lower_arm _ subset_rfl]
      exact Or.inr hx
    exact mem.2 hG
  have dl : Disjoint (F.smoothInnerDisk normal hR hTube ha haR hc).image (interior Gl.image) := by
    rw [hJ]
    apply disjoint_left.mpr
    intro x hx hG
    have mem : x ∈ closure q.support \ interior Gl.image := by
      rw [CA.upper_arm _ subset_rfl]
      exact Or.inr hx
    exact mem.2 hG
  have capU : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪e,x⟫_ℝ} = nearPatch F e := by
    rw [nearPatch_pole]
    exact hupper
  have capL : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪-e,x⟫_ℝ} = nearPatch F (-e) := by
    rw [nearPatch_neg_pole]
    exact hlower
  obtain ⟨ε₁,ε₁pos,_,X₁⟩ := capExterior_of_sandwich F normal e (norm_pole i) hTube hc hR ha h8 hδ
    Ku Gu Su Ψ hball hsphere capU hab
    (by rw [← hΘdef]; exact disjoint_ball_of_core Gu _ Θ core du)
  obtain ⟨ε₂,ε₂pos,_,X₂⟩ := capExterior_of_sandwich F normal (-e) (norm_neg_pole i) hTube hc hR ha
    h8 hδ Kl Gl Sl Ψ hball hsphere capL hab
    (by rw [← hΘdef]; exact disjoint_ball_of_core Gl _ Θ core dl)
  rw [← hΘdef] at X₁ X₂
  obtain ⟨ε,hεdef⟩ : ∃ ε : ℝ, ε = min (min ε₁ ε₂) (1 / 2) := ⟨_,rfl⟩
  have εpos : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min ε₁pos ε₂pos) (by norm_num)
  have ε2 : ε ≤ 1 / 2 := hεdef ▸ min_le_right _ _
  have le₁ : ε ≤ ε₁ := hεdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have le₂ : ε ≤ ε₂ := hεdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Iu,Ξu,eu,Hu⟩ := exists_enlarged_hole Gu Θ e (norm_pole i) ε2
    (show (0 : ℝ) < ε / 8 by positivity) (show (0 : ℝ) < ε / 8 by positivity)
    (show ε / 8 + ε / 8 ≤ ε / 4 by linarith) (X₁.mono le₁)
  obtain ⟨Il,Ξl,el,Hl⟩ := exists_enlarged_hole Gl Θ (-e) (norm_neg_pole i) ε2
    (show (0 : ℝ) < ε / 8 by positivity) (show (0 : ℝ) < ε / 8 by positivity)
    (show ε / 8 + ε / 8 ≤ ε / 4 by linarith) (X₂.mono le₂)
  have colu := exists_face_collar Gu Iu Θ e (norm_pole i) ε2
    (show (0 : ℝ) < ε / 8 by positivity) (show (0 : ℝ) < ε / 8 by positivity)
    (show ε / 8 + ε / 8 ≤ ε / 4 by linarith) (X₁.mono le₁) Hu
  have coll := exists_face_collar Gl Il Θ (-e) (norm_neg_pole i) ε2
    (show (0 : ℝ) < ε / 8 by positivity) (show (0 : ℝ) < ε / 8 by positivity)
    (show ε / 8 + ε / 8 ≤ ε / 4 by linarith) (X₂.mono le₂) Hl
  exact ⟨Θ,ε / 8,ε / 8,Iu,Il,coreC,by positivity,by linarith,by positivity,by linarith,
    ⟨Ξu,eu⟩,⟨Ξl,el⟩,Hu,Hl,colu,coll⟩

end Arms

section Pieces
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a δ : ℝ} {J Gu Gl Iu Il : SmoothDiskEmbedding d} {q : Configuration (Ambient d)}
variable {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {Mu Ml : Set (Ambient d)}

/-- The first cut arm. After the enlarged open hole is removed, the first
completed arm consists of the material outside the support, the closure of
`B` off the core, and the material part of the core. -/
theorem lower_cut_arm (CA : CompletedArms F i a δ J q Gu Gl) (coreC : Θ '' closedBall 0 1 = q.C)
    (H : CutHole Gu Iu Θ Mu) (hM : Mu ⊆ closedBall 0 1) {Y : Set (Ambient d)}
    (hY : closure q.support ⊆ Y) :
    Y \ interior Iu.image = (((Y \ q.support) ∪ closure q.B) \ q.C) ∪ Θ '' Mu := by
  have core : Θ '' closedBall 0 1 ⊆ Y := by
    rw [coreC]
    exact fun x hx => hY (subset_closure (Or.inl (Or.inl (Or.inr hx))))
  rw [H.cutPiece_eq hM core, CA.lower_arm Y hY, coreC]
  congr 1
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

/-- The second cut arm, with the closure of `D`. -/
theorem upper_cut_arm (CA : CompletedArms F i a δ J q Gu Gl) (coreC : Θ '' closedBall 0 1 = q.C)
    (H : CutHole Gl Il Θ Ml) (hM : Ml ⊆ closedBall 0 1) {Y : Set (Ambient d)}
    (hY : closure q.support ⊆ Y) :
    Y \ interior Il.image = (((Y \ q.support) ∪ closure q.D) \ q.C) ∪ Θ '' Ml := by
  have core : Θ '' closedBall 0 1 ⊆ Y := by
    rw [coreC]
    exact fun x hx => hY (subset_closure (Or.inl (Or.inl (Or.inr hx))))
  rw [H.cutPiece_eq hM core, CA.upper_arm Y hY, coreC]
  congr 1
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

end Pieces

section Marked
variable {n : ℕ}

/-- The half-ball chart of a marked equatorial cut satisfies the hypotheses
on the round coordinates of the disk. -/
theorem markedCut_chart {F : SmoothDiskEmbedding (n+1)} {width clearance : ℝ}
    (M : ReverseEquatorialHalf.MarkedEquatorialCut F width clearance) :
    M.halfChart '' closedBall 0 1 = F.image ∧
      M.halfChart '' sphere 0 1 = range F.boundaryMap ∧
      M.halfChart '' {x | ‖x‖ = 1 ∧
        0 ≤ ⟪(EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1)),x⟫_ℝ} =
          F.upperPatch (Fin.last n) ∧
      M.halfChart '' {x | ‖x‖ = 1 ∧
        0 ≤ ⟪-(EuclideanSpace.single (Fin.last n) (1:ℝ) : Ambient (n+1)),x⟫_ℝ} =
          F.lowerPatch (Fin.last n) := by
  refine ⟨M.half_ball,M.half_sphere,?_,?_⟩
  · rw [← M.half_upperCap]
    congr 1
    ext x
    simp [EuclideanSpace.inner_single_left]
  · rw [← M.half_lowerCap]
    congr 1
    ext x
    simp [EuclideanSpace.inner_single_left]

end Marked

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_cap_depth,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.core_chart_image,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.capExterior_of_sandwich,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.cutBall_disjoint,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_arm_cut_holes,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.lower_cut_arm,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.upper_cut_arm,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.markedCut_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_arm_cut_holes
