import ExtendibilityPaper.SectionNine.MergingNativeContact

/-!
# The contact is in the open caps, with a margin

For a `NativeContactChart` whose polar collars have the cap radius of the
height `a`:

* `NativeContactChart.cap_interior`: a point of the boundary sphere whose
  image is in the slab of cut `j` above the diagonal level `-b/96` is
  `stdCap q a y` with `y` in the *open* unit ball. The set of such
  parameters is open, because the slab condition is open and the boundary
  map is continuous, and it is contained in the closed unit ball, because
  the boundary map is injective.
* `NativeContactChart.cut_interior`: every contact point of the rounded
  middle with the tight end `j` has ball chart value
  `polarCollar q (capRadius a) (0,y)` with `‖y‖ < 1`.
* `NativeContactChart.contact_height`: at every contact point the height of
  the ball chart over the pole of its cap is larger than `a`.
* `NativeContactChart.exists_height_margin`: one height `h > a` below the
  heights of all contact points of both ends. The contact sets are compact.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)

omit [NeZero m] in
/-- Inside the chart ball of the cap radius the height over the pole is
larger than the cap height. -/
theorem height_gt_of_norm_lt_capRadius (q : Sph) {a : ℝ} (lo : -1 < a) (hi : a < 1) {y : E}
    (hy : ‖y‖ < BridgeSpine.TubeFaces.capRadius a) :
    a < ⟪q.val,((chartAt E q).symm y).val⟫_ℝ := by
  rw [BridgeSpine.TubeFaces.chart_height]
  have pos : 0 < ‖y‖^2 + 4 := by positivity
  have ratio : 0 ≤ (1 - a)/(1 + a) := div_nonneg (by linarith) (by linarith)
  have sq : ‖y‖^2 < 4*((1 - a)/(1 + a)) := by
    have h := mul_self_lt_mul_self (norm_nonneg y) hy
    unfold BridgeSpine.TubeFaces.capRadius at h
    have e : 2*√((1 - a)/(1 + a))*(2*√((1 - a)/(1 + a))) = 4*((1 - a)/(1 + a)) := by
      have := Real.mul_self_sqrt ratio
      nlinarith
    rw [e] at h
    nlinarith
  rw [lt_div_iff₀ pos]
  have one : 0 < 1 + a := by linarith
  have h2 : ‖y‖^2*(1 + a) < 4*(1 - a) := by
    have := mul_lt_mul_of_pos_right sq one
    rw [mul_assoc,div_mul_cancel₀ _ one.ne'] at this
    exact this
  nlinarith

variable {Dm' : SmoothDiskEmbedding (m+1)} {pole₀ : RoundBall.Boundary (m+1)} {a : ℝ}
  (lo : -1 < a) (hi : a < 1) {Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  (B : NativeContactChart F i ν hs tube O I Q Dm' pole₀ a
    (BridgeSpine.TubeFaces.capRadius_pos lo hi) Ψ')
include H B

/-- **The slab part of the boundary above the level `-b/96` is in the open
cap.** -/
theorem NativeContactChart.cap_interior (j : Bool) {n : Sph}
    (slab : Dm'.boundaryMap n ∈ cutSlabRegion F i ν hs tube j b (b/32))
    (level : -b/96 < seamTop F outN outTube b (Dm'.boundaryMap n) + b/16 -
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Dm'.boundaryMap n)) :
    ∃ y ∈ Metric.ball (0:E) 1,
      n = BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y := by
  have ρpos : 0 < BridgeSpine.TubeFaces.capRadius a := BridgeSpine.TubeFaces.capRadius_pos lo hi
  obtain ⟨Oa,memO,openO⟩ : ∃ S : Set (Ambient (m+1)),
      (∀ x, x ∈ S ↔ x ∈ cutSlabRegion F i ν hs tube j b (b/32) ∧
        -b/96 < seamTop F outN outTube b x + b/16 -
          seamWall F outN outTube (F.boundaryMap '' rim i j) b x) ∧ IsOpen S :=
    ⟨_,fun _ => Iff.rfl,
      (continuousOn_slab F i ν hs tube H j (le_refl (b/32))).isOpen_inter_preimage
        (isOpen_cutSlabRegion_of_le F i ν hs tube H j le_rfl)
        (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))⟩
  have value : ∀ y : E, sphereChart Ψ' (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a • y) =
      Dm'.boundaryMap (BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y) :=
    fun y => sphereChart_eq B.agree _
  obtain ⟨G,memG,openG⟩ : ∃ S : Set E,
      (∀ y, y ∈ S ↔ Dm'.boundaryMap
        (BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y) ∈ Oa) ∧
      IsOpen S := by
    have scale : Continuous (fun y : Ambient m => BridgeSpine.TubeFaces.capRadius a • y) :=
      continuous_const_smul (BridgeSpine.TubeFaces.capRadius a)
    refine ⟨(fun y : E => sphereChart Ψ' (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a • y)) ⁻¹' Oa,fun y => ?_,
      openO.preimage (contDiff_sphereChart.continuous.comp scale)⟩
    change sphereChart Ψ' (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a • y) ∈ Oa ↔ _
    rw [value y]
  have inCap : ∀ k : Sph, Dm'.boundaryMap k ∈ Oa →
      a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,k.val⟫_ℝ := by
    intro k hk
    have fr : Dm'.boundaryMap k ∈ frontier Dm'.image := by
      rw [← Dm'.boundaryMap_range_eq_frontier]
      exact mem_range_self k
    obtain ⟨k',hk',eq⟩ := B.margin j ⟨fr,(memO _).mp hk⟩
    have same : k' = k := Dm'.boundaryMap_injective eq
    rw [← same]
    exact hk'
  have capImage := BridgeSpine.TubeFaces.stdCap_image (BridgeSpine.TubeFaces.facePole pole₀ j)
    lo hi
  have stdInj : ∀ y y' : E,
      BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y =
        BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y' → y = y' := by
    intro y y' eq
    have eq2 := (value y).trans ((congrArg Dm'.boundaryMap eq).trans (value y').symm)
    exact smul_right_injective E ρpos.ne' (sphereChart_injective eq2)
  have subG : G ⊆ closedBall (0:E) 1 := by
    intro y hy
    have cap := inCap _ ((memG y).mp hy)
    have mem : BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a y ∈
        BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a '' closedBall 0 1 := by
      rw [capImage]
      exact cap
    obtain ⟨y',hy',eq⟩ := mem
    rw [← stdInj y' y eq]
    exact hy'
  have inner : G ⊆ Metric.ball (0:E) 1 := by
    have h := interior_maximal subG openG
    rw [interior_closedBall _ one_ne_zero] at h
    exact h
  have hn : n ∈ BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a ''
      closedBall 0 1 := by
    rw [capImage]
    exact inCap n ((memO _).mpr ⟨slab,level⟩)
  obtain ⟨y,-,rfl⟩ := hn
  exact ⟨y,inner ((memG y).mpr ((memO _).mpr ⟨slab,level⟩)),rfl⟩

/-- **Every contact point is in the open unit disk of the polar collar of
its cap.** -/
theorem NativeContactChart.cut_interior (hc : c ≤ 1/128) (j : Bool) {x : Q.Bridge}
    (hx : x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image) :
    ∃ y ∈ Metric.ball (0:E) 1, ballChart Q Ψ' x =
      BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
        (BridgeSpine.TubeFaces.capRadius a) (BridgeSpine.TubeFaces.capRadius_pos lo hi) (0,y) := by
  have hb := H.hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨u,⟨fr,slab,level⟩,rfl⟩ := B.contact_level j ⟨hx.2,hx.1⟩
  rw [← Dm'.boundaryMap_range_eq_frontier] at fr
  obtain ⟨n,hn⟩ := fr
  have level' : -(c*b) ≤ seamTop F outN outTube b u.val + b/16 -
      seamWall F outN outTube (F.boundaryMap '' rim i j) b u.val := level
  rw [← hn] at slab level'
  obtain ⟨y,hy,rfl⟩ := B.cap_interior F i ν hs tube H O I Q lo hi j slab (by linarith)
  refine ⟨y,hy,?_⟩
  change Ψ'.symm u.val = _
  rw [← hn,← diffeo_boundary B.agree,Ψ'.symm_apply_apply,polarCollar_zero]
  rfl

/-- At a contact point the height of the ball chart over the pole of its
cap is larger than `a`. -/
theorem NativeContactChart.contact_height (hc : c ≤ 1/128) (j : Bool) {x : Q.Bridge}
    (hx : x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image) :
    a < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,ballChart Q Ψ' x⟫_ℝ := by
  have ρpos := BridgeSpine.TubeFaces.capRadius_pos lo hi
  obtain ⟨y,hy,eq⟩ := B.cut_interior F i ν hs tube H O I Q lo hi hc j hx
  rw [eq,polarCollar_zero]
  apply height_gt_of_norm_lt_capRadius _ lo hi
  rw [norm_smul,Real.norm_of_nonneg ρpos.le]
  rw [mem_ball_zero_iff] at hy
  nlinarith

/-- **A uniform height margin of the contact.** -/
theorem NativeContactChart.exists_height_margin (hc : c ≤ 1/128) :
    ∃ h : ℝ, a < h ∧ ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
      nativeMiddle Q Dm'.image,
      h ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,ballChart Q Ψ' x⟫_ℝ := by
  have each : ∀ j, ∃ h : ℝ, a < h ∧ ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
      nativeMiddle Q Dm'.image,
      h ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,ballChart Q Ψ' x⟫_ℝ := by
    intro j
    have compact : IsCompact (nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
        nativeMiddle Q Dm'.image) := ((B.closed_end j).inter B.closed_middle).isCompact
    have cont : Continuous (fun x : Q.Bridge =>
        ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,ballChart Q Ψ' x⟫_ℝ) :=
      continuous_const.inner (Ψ'.symm.continuous.comp Q.continuous_phys)
    by_cases ne : (nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
        nativeMiddle Q Dm'.image).Nonempty
    · obtain ⟨x₀,hx₀,least⟩ := compact.exists_isMinOn ne cont.continuousOn
      exact ⟨_,B.contact_height F i ν hs tube H O I Q lo hi hc j hx₀,fun x hx => least hx⟩
    · exact ⟨a + 1,by linarith,fun x hx => (ne ⟨x,hx⟩).elim⟩
  obtain ⟨h0,g0,p0⟩ := each false
  obtain ⟨h1,g1,p1⟩ := each true
  refine ⟨min h0 h1,lt_min g0 g1,fun j x hx => ?_⟩
  cases j
  · exact (min_le_left _ _).trans (p0 x hx)
  · exact (min_le_right _ _).trans (p1 x hx)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.height_gt_of_norm_lt_capRadius,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.cap_interior,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.cut_interior,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.contact_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_height_margin] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_height_margin
