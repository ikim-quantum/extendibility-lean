import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialCap
import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialCompression
import ExtendibilityPaper.SectionNine.ReverseEquatorMaterialGluing
import ExtendibilityPaper.SectionNine.BridgeCapStandardEnd

/-! # The inside-out chart of a holed ball which fixes the cap side of a round core

A round outer ball contains a smooth hole `G` and a round core
`Θ '' closedBall 0 1` which misses the open hole. Near the cap of the core
about a pole `n`, of depth `ε ≤ 1/2`, the hole is the whole exterior of the
core. Then there is a smooth chart `β` of the ambient space on a
neighbourhood of the shell between the outer ball and the hole such that

* `β` maps the shell onto the core with the interior of a smooth disk `H`
  removed, and `H` lies in the open core;
* `β` is the identity on the core points of height greater than `-ε`.

So `β` turns the shell inside out into the core: the hole boundary is
mapped onto the sphere of the core and the outer sphere onto the boundary
of `H`, while the part of the core next to the cap is not moved.

The chart is built from three maps. The reversed annulus chart of the
shell, normalized on the collar of the cap, agrees with a diffeomorphism
which preserves the unit ball on a thin collar `[0,δ) × closedBall 0 1` of
the cap along the rays from the opposite pole. This is the normalization
of a standard end, applied to the cap collar in the hole coordinates and
in the coordinates of the unit ball. The compression of the unit ball
along the same rays moves every point of height greater than `-ε` into
that thin collar and fixes the complement of the open unit ball. The
chart is the normalized chart conjugated by the compression.

For a sheet pair with a round core whose two holes are the exterior of the
core near two opposite caps this gives the two inside-out charts of the
gluing theorem, and hence the unmarked presentation of the doubled source
as the core with two open smooth disks removed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseActualArmSource

section Fix
variable {E : Type*} [NormedAddCommGroup E]

/-- An injective map which fixes the complement of the open unit ball
preserves the open unit ball. -/
theorem norm_lt_one_of_fix {f : E → E} (inj : Injective f) (fix : ∀ p : E, 1 ≤ ‖p‖ → f p = p)
    {p : E} (hp : ‖p‖ < 1) : ‖f p‖ < 1 := by
  by_contra h
  have again : f (f p) = f p := fix _ (not_lt.mp h)
  have same : f p = p := inj again
  rw [same] at h
  exact h hp

/-- An injective map which fixes the complement of the open unit ball
preserves the closed unit ball. -/
theorem norm_le_one_of_fix {f : E → E} (inj : Injective f) (fix : ∀ p : E, 1 ≤ ‖p‖ → f p = p)
    {p : E} (hp : ‖p‖ ≤ 1) : ‖f p‖ ≤ 1 := by
  rcases hp.lt_or_eq with lt | eq
  · exact (norm_lt_one_of_fix inj fix lt).le
  · rw [fix p eq.ge]
    exact hp

end Fix

section Chart
variable {m : ℕ} [NeZero m]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The inside-out chart of a holed ball. The hole `G` lies in the open
round ball of radius `L`, the round core `Θ '' closedBall 0 1` lies in the
same open ball, and near the cap of the core about `n` of depth `ε ≤ 1/2`
the hole is the exterior of the core. Then a smooth chart of the ambient
space on a neighbourhood of the shell maps the shell onto the core with
the interior of a smooth disk removed, the disk lies in the open core, and
the chart is the identity on the core points of height greater than
`-ε`. -/
theorem exists_insideOut_chart (center : Ambient (m+1)) {L : ℝ} (hL : 0 < L)
    (G : SmoothDiskEmbedding (m+1)) (holeInside : G.image ⊆ ball center L)
    (Θ : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞)
    (coreInside : Θ '' closedBall 0 1 ⊆ ball center L)
    (n : Ambient (m+1)) (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (X : CapExterior G Θ n ε) :
    ∃ (β : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1))) (H : SmoothDiskEmbedding (m+1)),
      ContDiffOn ℝ ∞ β β.source ∧ ContDiffOn ℝ ∞ β.symm β.target ∧
      closedBall center L \ interior G.image ⊆ β.source ∧
      β '' (closedBall center L \ interior G.image) = Θ '' closedBall 0 1 \ interior H.image ∧
      H.image ⊆ Θ '' ball 0 1 ∧
      ∀ b ∈ closedBall (0 : Ambient (m+1)) 1, -ε < ⟪n,b⟫_ℝ → β (Θ b) = Θ b := by
  -- the outer ball and the radius of the cap
  let F : SmoothDiskEmbedding (m+1) := SmoothDiskEmbedding.round center L hL
  have hF : F.image = closedBall center L := SmoothDiskEmbedding.round_image _ _ _
  have nested : G.image ⊆ interior F.image := by
    rw [hF, interior_closedBall _ hL.ne']
    exact holeInside
  have d0 : 0 < 1 - ε := by linarith
  have ratio : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) d0
  obtain ⟨r,hrdef⟩ : ∃ r : ℝ, r = Real.sqrt ((1 + ε) / (1 - ε)) := ⟨_,rfl⟩
  have hr : 0 < r := hrdef ▸ Real.sqrt_pos.mpr ratio
  have hr2 : r ^ 2 = (1 + ε) / (1 - ε) := by rw [hrdef, Real.sq_sqrt ratio.le]
  have rim : 2 / (1 + r ^ 2) - 1 = -ε := by
    rw [hr2]
    field_simp
    ring
  -- the collar of the cap in the coordinates of the unit ball and of the hole
  obtain ⟨c₀,hc₀⟩ : ∃ c₀ : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      c₀ = capCollar n hn r hr := ⟨_,rfl⟩
  let c : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) :=
    c₀.trans Θ.toHomeomorph.toOpenPartialHomeomorph
  have capply (p : ℝ × Ambient m) : c p = Θ (c₀ p) := rfl
  have cover₀ : {0} ×ˢ closedBall (0 : Ambient m) 1 ⊆ c₀.source := by
    rw [hc₀]
    exact capCollar_cover n hn r hr
  have cover : {0} ×ˢ closedBall (0 : Ambient m) 1 ⊆ c.source := fun p hp => ⟨cover₀ hp,trivial⟩
  have sc₀ : ContDiffOn ℝ ∞ c₀ c₀.source := by
    rw [hc₀]
    exact contDiffOn_capCollar n hn r hr
  have sic₀ : ContDiffOn ℝ ∞ c₀.symm c₀.target := by
    rw [hc₀]
    exact contDiffOn_capCollar_symm n hn r hr
  have sc : ContDiffOn ℝ ∞ c c.source :=
    Θ.contDiff.comp_contDiffOn (sc₀.mono fun _ h => h.1)
  have sic : ContDiffOn ℝ ∞ c.symm c.target :=
    sic₀.comp Θ.symm.contDiff.contDiffOn (fun _ h => h.2)
  have face₀ : ∀ x ∈ closedBall (0 : Ambient m) 1, ‖c₀ (0,x)‖ = 1 := by
    intro x _
    rw [hc₀]
    exact capCollar_face n hn r hr x
  have inside₀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Ambient m) : ‖c₀ (t,x)‖ < 1 := by
    rw [hc₀]
    exact capCollar_inside n hn r hr ht.1 ht.2 x
  have faceHeight : ∀ x ∈ closedBall (0 : Ambient m) 1, -ε ≤ ⟪n,c₀ (0,x)⟫_ℝ := by
    intro x hx
    have := capCollar_face_height n hn r hr hx
    rw [rim] at this
    rw [hc₀]
    exact this
  have face : ∀ x ∈ closedBall (0 : Ambient m) 1, c (0,x) ∈ frontier G.image :=
    fun x hx => CapExterior.mem_frontier X (face₀ x hx) (faceHeight x hx)
  have incidence : ∀ x ∈ closedBall (0 : Ambient m) 1,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), c (t,x) ∉ interior G.image := by
    intro x _
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht hint
    exact disjoint_left.mp X.disjoint (interior_subset hint)
      ⟨c₀ (t,x),mem_ball_zero_iff.mpr (inside₀ ht x),rfl⟩
  have side₀ : ∀ x ∈ closedBall (0 : Ambient m) 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖c₀ (t,x)‖ ≤ 1 := by
    intro x _
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact (inside₀ ht x).le
  -- the normalized reversed chart of the shell and the placement of the unit ball
  obtain ⟨j,A,_,W,sj,sj',shellSrc,shellImg,_,_,_,capA,openW,faceW,_,_,_,matchB,agree⟩ :=
    normalize_standard_end F G nested c cover sc sic face incidence 1 abs_one
  obtain ⟨A₂,W₂,openW₂,faceW₂,_,capA₂,_,matchA₂,_⟩ :=
    place_closed_face_at_port c₀ cover₀ sc₀ sic₀ face₀
      (closed_face_orientation c₀ cover₀ sc₀ sic₀ face₀ side₀)
      (isCompact_empty (X := Ambient (m+1))) (empty_subset _) 1 abs_one
  -- a thin collar on which both normalizations hold
  have subWW : ({0} : Set ℝ) ×ˢ closedBall (0 : Ambient m) 1 ⊆ W ∩ W₂ :=
    fun p hp => ⟨faceW hp,faceW₂ hp⟩
  obtain ⟨u,v,openu,_,zu,ballv,prod⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : Ambient m) 1) (openW.inter openW₂) subWW
  obtain ⟨δ₀,δ₀pos,ballu⟩ := Metric.isOpen_iff.mp openu 0 (zu rfl)
  obtain ⟨δ,hδdef⟩ : ∃ δ : ℝ, δ = min δ₀ ε := ⟨_,rfl⟩
  have δpos : 0 < δ := hδdef ▸ lt_min δ₀pos hε
  have δle₀ : δ ≤ δ₀ := hδdef ▸ min_le_left _ _
  have δleε : δ ≤ ε := hδdef ▸ min_le_right _ _
  have thin : ∀ p : ℝ × Ambient m, 0 ≤ p.1 → p.1 < δ → p.2 ∈ closedBall (0 : Ambient m) 1 →
      p ∈ W ∧ p ∈ W₂ := by
    intro p h0 h1 h2
    apply prod
    refine ⟨ballu ?_,ballv h2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  -- the compression of the unit ball into the thin collar
  obtain ⟨Φ,fixΦ,compΦ⟩ := exists_ball_compression n hn hε hε2 δpos δleε
  have fixΦ' : ∀ p : Ambient (m+1), 1 ≤ ‖p‖ → Φ.symm p = p := by
    intro p hp
    have := congrArg Φ.symm (fixΦ p hp)
    rw [Φ.symm_apply_apply] at this
    exact this.symm
  let χ : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞ :=
    Θ.symm.trans (Φ.trans Θ)
  have χapply (x : Ambient (m+1)) : χ x = Θ (Φ (Θ.symm x)) := rfl
  have χsymm (x : Ambient (m+1)) : χ.symm x = Θ (Φ.symm (Θ.symm x)) := rfl
  let D : Diffeomorph 𝓘(ℝ,ℝ × Ambient m) (𝓡 (m+1)) (ℝ × Ambient m) (Ambient (m+1)) ∞ :=
    A₂.symm.trans (Θ.trans χ.symm)
  have Dapply (w : ℝ × Ambient m) : D w = χ.symm (Θ (A₂.symm w)) := rfl
  have DA₂ (z : Ambient (m+1)) : D (A₂ z) = Θ (Φ.symm z) := by
    rw [Dapply, A₂.symm_apply_apply, χsymm, Θ.symm_apply_apply]
  let β : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)) :=
    (χ.toHomeomorph.toOpenPartialHomeomorph.trans j).trans D.toHomeomorph.toOpenPartialHomeomorph
  have βapply (z : Ambient (m+1)) : β z = D (j (χ z)) := rfl
  have sβ : ContDiffOn ℝ ∞ β β.source := by
    change ContDiffOn ℝ ∞ (D ∘ (j ∘ χ)) β.source
    exact D.contDiff.comp_contDiffOn (sj.comp χ.contDiff.contDiffOn (fun z hz => hz.1.2))
  have sβ' : ContDiffOn ℝ ∞ β.symm β.target := by
    change ContDiffOn ℝ ∞ (χ.symm ∘ (j.symm ∘ D.symm)) β.target
    exact χ.symm.contDiff.comp_contDiffOn
      (sj'.comp D.symm.contDiff.contDiffOn (fun w hw => hw.2.1))
  -- the compression preserves the shell
  let S : Set (Ambient (m+1)) := closedBall center L \ interior G.image
  have hS : F.image \ interior G.image = S := by rw [hF]
  have ballS : Θ '' ball (0 : Ambient (m+1)) 1 ⊆ S := by
    rintro _ ⟨b,hb,rfl⟩
    refine ⟨ball_subset_closedBall (coreInside ⟨b,ball_subset_closedBall hb,rfl⟩),fun hint => ?_⟩
    exact disjoint_left.mp X.disjoint (interior_subset hint) ⟨b,hb,rfl⟩
  have χS {x : Ambient (m+1)} (hx : x ∈ S) : χ x ∈ S := by
    by_cases hb : ‖Θ.symm x‖ < 1
    · exact ballS ⟨Φ (Θ.symm x),mem_ball_zero_iff.mpr (norm_lt_one_of_fix Φ.injective fixΦ hb),rfl⟩
    · rw [χapply, fixΦ _ (not_lt.mp hb), Θ.apply_symm_apply]
      exact hx
  have χS' {x : Ambient (m+1)} (hx : x ∈ S) : χ.symm x ∈ S := by
    by_cases hb : ‖Θ.symm x‖ < 1
    · exact ballS ⟨Φ.symm (Θ.symm x),
        mem_ball_zero_iff.mpr (norm_lt_one_of_fix Φ.symm.injective fixΦ' hb),rfl⟩
    · rw [χsymm, fixΦ' _ (not_lt.mp hb), Θ.apply_symm_apply]
      exact hx
  have χimage : χ '' S = S :=
    Subset.antisymm (image_subset_iff.mpr fun x hx => χS hx)
      (fun x hx => ⟨χ.symm x,χS' hx,χ.apply_symm_apply x⟩)
  -- the two placements have the same round cap
  have capEq : A '' closedBall (0 : Ambient (m+1)) 1 = A₂ '' closedBall (0 : Ambient (m+1)) 1 := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨A₂.symm (A z),?_,A₂.apply_symm_apply _⟩
      rw [← capA₂ (A₂.symm (A z)), A₂.apply_symm_apply]
      exact (capA z).mpr hz
    · rintro ⟨z,hz,rfl⟩
      refine ⟨A.symm (A₂ z),?_,A.apply_symm_apply _⟩
      rw [← capA (A.symm (A₂ z)), A.apply_symm_apply]
      exact (capA₂ z).mpr hz
  have intA : A '' ball (0 : Ambient (m+1)) 1 = interior (A '' closedBall (0 : Ambient (m+1)) 1) := by
    have := A.toHomeomorph.image_interior (closedBall (0 : Ambient (m+1)) 1)
    rw [interior_closedBall _ one_ne_zero] at this
    exact this
  have intA₂ : A₂ '' ball (0 : Ambient (m+1)) 1 =
      interior (A₂ '' closedBall (0 : Ambient (m+1)) 1) := by
    have := A₂.toHomeomorph.image_interior (closedBall (0 : Ambient (m+1)) 1)
    rw [interior_closedBall _ one_ne_zero] at this
    exact this
  have ballEq : A '' ball (0 : Ambient (m+1)) 1 = A₂ '' ball (0 : Ambient (m+1)) 1 := by
    rw [intA, intA₂, capEq]
  have Dcore : D '' (A₂ '' closedBall (0 : Ambient (m+1)) 1) = Θ '' closedBall 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [DA₂]
      exact ⟨Φ.symm z,mem_closedBall_zero_iff.mpr
        (norm_le_one_of_fix Φ.symm.injective fixΦ' (mem_closedBall_zero_iff.mp hz)),rfl⟩
    · rintro _ ⟨b,hb,rfl⟩
      refine ⟨A₂ (Φ b),⟨Φ b,mem_closedBall_zero_iff.mpr
        (norm_le_one_of_fix Φ.injective fixΦ (mem_closedBall_zero_iff.mp hb)),rfl⟩,?_⟩
      rw [DA₂, Φ.symm_apply_apply]
  have Dball : D '' (A₂ '' ball (0 : Ambient (m+1)) 1) = Θ '' ball 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [DA₂]
      exact ⟨Φ.symm z,mem_ball_zero_iff.mpr
        (norm_lt_one_of_fix Φ.symm.injective fixΦ' (mem_ball_zero_iff.mp hz)),rfl⟩
    · rintro _ ⟨b,hb,rfl⟩
      refine ⟨A₂ (Φ b),⟨Φ b,mem_ball_zero_iff.mpr
        (norm_lt_one_of_fix Φ.injective fixΦ (mem_ball_zero_iff.mp hb)),rfl⟩,?_⟩
      rw [DA₂, Φ.symm_apply_apply]
  -- the removed disk
  let T : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞ := A.trans D
  let H : SmoothDiskEmbedding (m+1) :=
    (SmoothDiskEmbedding.round (0 : Ambient (m+1)) (1 / 2) (by norm_num)).postcompose T
  have Himage : H.image = D '' (A '' closedBall (0 : Ambient (m+1)) (1 / 2)) := by
    change ((SmoothDiskEmbedding.round (0 : Ambient (m+1)) (1 / 2) (by norm_num)).postcompose T).image
      = _
    rw [SmoothDiskEmbedding.postcompose_image, SmoothDiskEmbedding.round_image]
    exact image_comp D A _
  have Hinterior : interior H.image =
      D '' interior (A '' closedBall (0 : Ambient (m+1)) (1 / 2)) := by
    rw [Himage]
    exact (D.toHomeomorph.image_interior _).symm
  refine ⟨β,H,sβ,sβ',?_,?_,?_,?_⟩
  · intro x hx
    have mem : χ x ∈ F.image \ interior G.image := by
      rw [hS]
      exact χS hx
    exact ⟨⟨trivial,shellSrc mem⟩,trivial⟩
  · have step : β '' S = D '' (j '' (χ '' S)) := by
      change (D ∘ (j ∘ χ)) '' S = _
      rw [image_comp, image_comp]
    change β '' S = _
    rw [step, χimage, ← hS, shellImg, image_sdiff (f := ⇑D) D.injective, capEq, Dcore, Hinterior]
  · rw [Himage, ← Dball, ← ballEq]
    exact image_mono (image_mono (closedBall_subset_ball (by norm_num)))
  · intro b hb high
    obtain ⟨c1,c2,c3⟩ := compΦ b (mem_closedBall_zero_iff.mp hb) high
    obtain ⟨p,p0,p1,p2,eq⟩ := exists_capCollar_eq n hn r hr hε (by linarith) hr2 c1 c2 c3
    rw [← hc₀] at eq
    obtain ⟨pW,pW₂⟩ := thin p p0 p1 p2
    have hj := (agree p pW p2).2
    have key : j (Θ (Φ b)) = A₂ (Φ b) := by
      have e1 : c p = Θ (Φ b) := by rw [capply, eq]
      rw [← e1, hj, matchB p pW, ← matchA₂ p pW₂ p2, eq]
    rw [βapply, χapply, Θ.symm_apply_apply, key, DA₂, Φ.symm_apply_apply]

end Chart

section Pair
variable {m : ℕ} [NeZero m] (P : SheetPair (m+1)) (G : Bool → SmoothDiskEmbedding (m+1))
  (Θ : Diffeomorph (𝓡 (m+1)) (𝓡 (m+1)) (Ambient (m+1)) (Ambient (m+1)) ∞)
  (e : Ambient (m+1))

/-- The inside-out charts of the two sheets of a sheet pair with a round
core whose holes are the exterior of the core near the caps about `e` and
`-e` of depth `ε ≤ 1/2`. -/
theorem exists_insideOut (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (sheet : ∀ k, P.sheet k = closedBall P.center P.radius \ interior (G k).image)
    (core : Θ '' closedBall 0 1 = P.core) (coreInside : P.core ⊆ ball P.center P.radius)
    (holeInside : ∀ k, (G k).image ⊆ ball P.center P.radius)
    (upper : CapExterior (G false) Θ e ε) (lower : CapExterior (G true) Θ (-e) ε) (k : Bool) :
    ∃ (β : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1))) (H : SmoothDiskEmbedding (m+1)),
      InsideOut P Θ e ε k β H := by
  have coreIn : Θ '' closedBall 0 1 ⊆ ball P.center P.radius := core ▸ coreInside
  cases k
  · obtain ⟨β,H,s,s',src,img,ins,fix⟩ := exists_insideOut_chart P.center P.radius_pos (G false)
      (holeInside false) Θ coreIn e he hε hε2 upper
    refine ⟨β,H,s,s',?_,?_,ins,?_⟩
    · rw [sheet false]
      exact src
    · rw [sheet false]
      exact img
    · intro b hb high
      apply fix b hb
      rwa [sheetSign_false, one_mul] at high
  · obtain ⟨β,H,s,s',src,img,ins,fix⟩ := exists_insideOut_chart P.center P.radius_pos (G true)
      (holeInside true) Θ coreIn (-e) (by rw [norm_neg]; exact he) hε hε2 lower
    refine ⟨β,H,s,s',?_,?_,ins,?_⟩
    · rw [sheet true]
      exact src
    · rw [sheet true]
      exact img
    · intro b hb high
      apply fix b hb
      rw [sheetSign_true] at high
      rw [inner_neg_left]
      linarith

/-- The unmarked presentation of the doubled source of a sheet pair with a
round core. The sheets are the outer ball with the open holes removed, the
core and the holes lie in the open outer ball, the core is round in the
coordinates `Θ`, and the holes are the exterior of the core near the caps
about `e` and `-e` of depth `ε ≤ 1/2`. Then the source is embedded onto the
core with two open smooth disks removed, by a smooth immersion for its
halfspace atlas. -/
theorem exists_puncturedPresentation_of_caps (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (sheet : ∀ k, P.sheet k = closedBall P.center P.radius \ interior (G k).image)
    (core : Θ '' closedBall 0 1 = P.core) (coreInside : P.core ⊆ ball P.center P.radius)
    (holeInside : ∀ k, (G k).image ⊆ ball P.center P.radius)
    (upper : CapExterior (G false) Θ e ε) (lower : CapExterior (G true) Θ (-e) ε) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    ∃ Q : PuncturedPresentation (m+1) P.Source P.atlas.Boundary, Q.body.image = P.core := by
  choose β H I using exists_insideOut P G Θ e he hε hε2 sheet core coreInside holeInside upper lower
  obtain ⟨Q,body,_⟩ := exists_puncturedPresentation P G Θ e hε le_rfl sheet core upper lower β H I
  exact ⟨Q,body⟩

end Pair

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_insideOut_chart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_insideOut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_puncturedPresentation_of_caps] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_puncturedPresentation_of_caps
