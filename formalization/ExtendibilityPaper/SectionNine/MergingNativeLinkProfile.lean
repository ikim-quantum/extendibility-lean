import ExtendibilityPaper.SectionNine.MergingNativeLinkSlab

/-!
# The raised middle and the everted ends in profile form

* `exists_smooth_inverse`: a smooth surjective function of the line with
  positive derivative has a smooth inverse with positive derivative.
* `exists_recut_inverse`: the inverse `g` of the height shift
  `t ↦ t - recutDrop (8β) (3β) (5β) t` of the raising motion.
* `WallProfile`: the properties of the wall function of an end column
  which `SlabProfile` asks for: continuity, positivity on the annular part,
  smoothness near the rim zone `-κ ≤ W`, regularity at the zeros.
* `SlabProfileUnion m`: the union of two smooth disks in slab position
  which have the profile form `SlabProfile` in the box is a smooth disk.
  This proposition is stated, not proved, here.
* `EndColumn.slabProfile`: the raised middle and the everted end `j` of
  `EndColumn.exists_slab_triple` have the profile form with
  `σ₁ t = -(g (g (-(t + 5β))))` and `σ₂ t = -(t + 5β)`.
* `EndColumn.exists_body_of_profile`: `EndColumn.exists_body` with
  `SlabProfileUnion m` in place of `DiskSlabUnion m`, given `WallProfile`
  for both ends.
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

/-- **The inverse of a smooth surjective function of the line with positive
derivative.** -/
theorem exists_smooth_inverse {s s' : ℝ → ℝ} (hd : ∀ t, HasDerivAt s (s' t) t)
    (pos : ∀ t, 0 < s' t) (smooth : ContDiff ℝ ∞ s) (surj : Surjective s) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, s (g y) = y) ∧ (∀ t, g (s t) = t) ∧
      ∀ y, 0 < deriv g y := by
  have mono : StrictMono s := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact pos t
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective s mono surj
  let h : ℝ ≃ₜ ℝ := e.toHomeomorph
  have coe : (h : ℝ → ℝ) = s := rfl
  have sg : ContDiff ℝ ∞ (h.symm : ℝ → ℝ) :=
    h.contDiff_symm_deriv (f' := s') (fun x => (pos x).ne')
      (fun x => by
        rw [coe]
        exact hd x)
      (by
        rw [coe]
        exact smooth)
  have right : ∀ y, s (h.symm y) = y := fun y => h.apply_symm_apply y
  have left : ∀ t, h.symm (s t) = t := fun t => h.symm_apply_apply t
  refine ⟨h.symm,sg,right,left,fun y => ?_⟩
  have dg : HasDerivAt (h.symm : ℝ → ℝ) (deriv (h.symm : ℝ → ℝ) y) y :=
    ((sg.differentiable (by simp)) y).hasDerivAt
  have comp : HasDerivAt (s ∘ (h.symm : ℝ → ℝ)) (s' (h.symm y) * deriv (h.symm : ℝ → ℝ) y) y :=
    HasDerivAt.comp y (hd (h.symm y)) dg
  have idd : HasDerivAt (s ∘ (h.symm : ℝ → ℝ)) 1 y :=
    (hasDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall fun z => right z)
  have eq := comp.unique idd
  have prod : 0 < s' (h.symm y) * deriv (h.symm : ℝ → ℝ) y := by
    rw [eq]
    exact one_pos
  exact (mul_pos_iff_of_pos_left (pos (h.symm y))).mp prod

/-- **The inverse of the height shift of the raising motion.** It is smooth
with positive derivative, it is the only solution of the shift equation,
and it preserves every interval `(-η,η)` with `20β < η`. -/
theorem exists_recut_inverse {β η : ℝ} (hβ : 0 < β) (hη : 20*β < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y, g y - recutDrop (8*β) (3*β) (5*β) (g y) = y) ∧
      (∀ t t', t' - recutDrop (8*β) (3*β) (5*β) t' = t → t' = g t) ∧
      (∀ y, 0 < deriv g y) ∧ ∀ y ∈ Ioo (-η) η, g y ∈ Ioo (-η) η := by
  have hw : (0:ℝ) < 3*β := by positivity
  have hk : (0:ℝ) ≤ 8*β := by positivity
  have hℓ : (0:ℝ) ≤ 5*β := by positivity
  have hℓw : 5*β ≤ 7/4*(3*β) := by linarith
  let s : ℝ → ℝ := fun t => t - recutDrop (8*β) (3*β) (5*β) t
  have hd : ∀ t, HasDerivAt s (1 - recutSlope (8*β) (3*β) (5*β) t) t := fun t =>
    (hasDerivAt_id' t).sub (hasDerivAt_recutDrop t)
  have pos : ∀ t, 0 < 1 - recutSlope (8*β) (3*β) (5*β) t := fun t => by
    linarith [recutSlope_le (k := 8*β) hw hℓ hℓw t]
  have smooth : ContDiff ℝ ∞ s := contDiff_id.sub (contDiff_recutDrop _ _ _)
  have surj : Surjective s := by
    intro t
    obtain ⟨t',-,-,eq⟩ := exists_recutShift_eq (k := 8*β) hw hk hℓ (θ := 1) zero_le_one le_rfl t
    rw [one_mul] at eq
    exact ⟨t',eq⟩
  have mono : StrictMono s := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact pos t
  obtain ⟨g,sg,right,left,gpos⟩ := exists_smooth_inverse hd pos smooth surj
  have top : s η = η := by
    change η - recutDrop (8*β) (3*β) (5*β) η = η
    rw [recutDrop_of_ge hw hk (by linarith),sub_zero]
  have bot : s (-η) = -η := by
    change -η - recutDrop (8*β) (3*β) (5*β) (-η) = -η
    rw [recutDrop_of_le hw hk (by linarith),sub_zero]
  refine ⟨g,sg,right,fun t t' eq => ?_,gpos,fun y hy => ⟨?_,?_⟩⟩
  · rw [← eq]
    exact (left t').symm
  · by_contra no
    have le := mono.monotone (not_lt.mp no)
    rw [right y,bot] at le
    linarith [hy.1]
  · by_contra no
    have le := mono.monotone (not_lt.mp no)
    rw [right y,top] at le
    linarith [hy.2]

variable {m : ℕ}

/-- The wall function `W` of an end column, in the cross-section of the
collar: continuous, positive on the annular part, smooth on an open set
which contains the rim zone `-κ ≤ W` of the ball of radius `R`, and regular
at its zeros in that ball. -/
structure WallProfile (W : Ambient m → ℝ) (R R' κ : ℝ) : Prop where
  continuous : Continuous W
  pos : ∀ v, R < ‖v‖ → ‖v‖ ≤ R' → 0 < W v
  smooth : ∃ Ω : Set (Ambient m), IsOpen Ω ∧ {v | ‖v‖ ≤ R ∧ -κ ≤ W v} ⊆ Ω ∧
    ContDiffOn ℝ ∞ W Ω
  regular : ∀ v, ‖v‖ ≤ R → W v = 0 → fderiv ℝ W v ≠ 0

/-- **The union of two smooth disks in slab position with the profile form
is a smooth disk.** This proposition is stated, not proved. -/
def SlabProfileUnion (m : ℕ) : Prop :=
  ∀ (D₁ D₂ : SmoothDiskEmbedding (m+1)) (Φ : Ambient m × ℝ → Ambient (m+1)) (R r h h₀ : ℝ),
    SlabPosition D₁.image D₂.image Φ R r h h₀ →
    (∃ (ε η : ℝ) (σ₁ σ₂ : ℝ → ℝ) (W : Ambient m → ℝ),
      SlabProfile D₁.image D₂.image Φ R r h ε η σ₁ σ₂ W) →
    ∃ D : SmoothDiskEmbedding (m+1), D.image = D₁.image ∪ D₂.image

/-- The plain union statement gives the union statement with the profile
form. -/
theorem slabProfileUnion_of_diskSlabUnion (union : DiskSlabUnion m) : SlabProfileUnion m :=
  fun D₁ D₂ Φ R r h h₀ S _ => union D₁ D₂ Φ R r h h₀ S

section Two
variable {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {q : Bool → Ambient (m+1)} {g₀ g₁ : ℝ}
  {δ : Bool → ℝ} {Oo Dd Tt : Bool → Set (Ambient (m+1))}
  {Φ : Bool → Ambient m × ℝ → Ambient (m+1)} {β ε η : ℝ} {R R' : Bool → ℝ}
  {W : Bool → Ambient m → ℝ}
  (col : ∀ j, EndColumn Ψ (q j) g₀ g₁ (δ j) (Oo j) (Dd j) (Tt j) (Φ j) β ε η (R j) (R' j) (W j))
  (apart : Disjoint (Oo false) (Oo true)) (flip : q true = -q false)
include col apart flip

/-- **The profile form of the raised middle and an everted end.** The lower
height function is the reflected double inverse of the height shift of the
raising motion and the upper height function is the reflected height, both
at the height shifted by `5β`. -/
theorem EndColumn.slabProfile {κ : ℝ} (hκ : 3*ε ≤ κ) (j : Bool)
    (wall : WallProfile (W j) (R j) (R' j) κ) {B E : Set (Ambient (m+1))}
    {Φb : Ambient m × ℝ → Ambient (m+1)}
    (S : SlabPosition B E Φb (R j) ((R' j - R j)/4) (5*β + ε/2) (β/2))
    {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g)
    (right : ∀ y, g y - recutDrop (8*β) (3*β) (5*β) (g y) = y)
    (uniq : ∀ t t', t' - recutDrop (8*β) (3*β) (5*β) t' = t → t' = g t)
    (gpos : ∀ y, 0 < deriv g y) (maps : ∀ y ∈ Ioo (-η) η, g y ∈ Ioo (-η) η)
    (inB : ∀ v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb (v,t) ∈ B ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -(t + 5*β) ∧ ∃ t'' ∈ Ioo (-η) η,
          t'' - recutDrop (8*β) (3*β) (5*β) t'' = t' ∧ smoothMax ε (-t'') (W j v) ≤ 0))
    (inE : ∀ v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb (v,t) ∈ E ↔ smoothMax ε (-(t + 5*β)) (W j v) ≤ 0)) :
    SlabProfile B E Φb (R j) ((R' j - R j)/4) (5*β + ε/2) ε κ
      (fun t => -(g (g (-(t + 5*β))))) (fun t => -(t + 5*β)) (W j) := by
  have hβ := (col j).hβ
  have hε := (col j).hε
  have hεβ := (col j).hεβ
  have hη := (col j).hη
  have hR' := (col j).hR'
  have su : ContDiff ℝ ∞ (fun t : ℝ => -(t + 5*β)) := (contDiff_id.add contDiff_const).neg
  exact
    { hε := hε
      hη := hκ
      continuousW := wall.continuous
      wall := fun v hv => ⟨fun le => by
        by_contra far
        have := wall.pos v (not_le.mp far) (by linarith)
        linarith,fun hv' => (col j).wall v hv'⟩
      smoothW := wall.smooth
      regularW := wall.regular
      smooth₁ := (sg.comp (sg.comp su)).neg
      increasing := by
        intro t _
        have du : HasDerivAt (fun t : ℝ => -(t + 5*β)) (-1) t :=
          ((hasDerivAt_id t).add_const (5*β)).neg
        have d1 : HasDerivAt g (deriv g (-(t + 5*β))) (-(t + 5*β)) :=
          ((sg.differentiable (by simp)) _).hasDerivAt
        have d2 : HasDerivAt g (deriv g (g (-(t + 5*β)))) (g (-(t + 5*β))) :=
          ((sg.differentiable (by simp)) _).hasDerivAt
        have c1 : HasDerivAt (fun t : ℝ => g (-(t + 5*β))) (deriv g (-(t + 5*β)) * -1) t :=
          HasDerivAt.comp t d1 du
        have c2 : HasDerivAt (fun t : ℝ => g (g (-(t + 5*β))))
            (deriv g (g (-(t + 5*β))) * (deriv g (-(t + 5*β)) * -1)) t :=
          HasDerivAt.comp t d2 c1
        have c3 : HasDerivAt (fun t : ℝ => -(g (g (-(t + 5*β)))))
            (-(deriv g (g (-(t + 5*β))) * (deriv g (-(t + 5*β)) * -1))) t := c2.neg
        rw [c3.deriv]
        have := mul_pos (gpos (g (-(t + 5*β)))) (gpos (-(t + 5*β)))
        linarith
      smooth₂ := su
      decreasing := by
        intro t _
        have du : HasDerivAt (fun t : ℝ => -(t + 5*β)) (-1) t :=
          ((hasDerivAt_id t).add_const (5*β)).neg
        rw [du.deriv]
        norm_num
      lower := by
        intro v t hv ht
        by_cases hvR : ‖v‖ ≤ R j
        · rw [inB v t hvR ht]
          constructor
          · rintro ⟨t',ht',eq,t'',ht'',eq'',le⟩
            have e1 : t' = g (-(t + 5*β)) := uniq _ _ eq
            have e2 : t'' = g t' := uniq _ _ eq''
            rw [e2,e1] at le
            exact le
          · intro le
            have i1 : -(t + 5*β) ∈ Ioo (-η) η := ⟨by linarith [ht.2],by linarith [ht.1]⟩
            exact ⟨g (-(t + 5*β)),maps _ i1,right _,g (g (-(t + 5*β))),maps _ (maps _ i1),
              right _,le⟩
        · refine iff_of_false (fun h => hvR (S.lower v t hv ht h).1) (not_le.mpr ?_)
          exact (wall.pos v (not_le.mp hvR) (by linarith)).trans_le (le_smoothMax_right hε _ _)
      upper := by
        intro v t hv ht
        by_cases hvR : ‖v‖ ≤ R j
        · exact inE v t hvR ht
        · refine iff_of_false (fun h => hvR (S.upper v t hv ht h).1) (not_le.mpr ?_)
          exact (wall.pos v (not_le.mp hvR) (by linarith)).trans_le (le_smoothMax_right hε _ _) }

/-- **The union of the closed unit ball, the two everted end materials and
the two everted outer complements is a smooth disk**, given the union of
two smooth disks in slab position with the profile form. -/
theorem EndColumn.exists_body_of_profile (union : SlabProfileUnion m) {κ : ℝ}
    (hκ : 3*ε ≤ κ) (wall : ∀ j, WallProfile (W j) (R j) (R' j) κ)
    (Dm : SmoothDiskEmbedding (m+1))
    (hM : Dm.image = Ψ '' closedBall (0 : Ambient (m+1)) 1)
    (Dk : Bool → SmoothDiskEmbedding (m+1)) (hDk : ∀ j, (Dk j).image = Dd j) :
    ∃ body : SmoothDiskEmbedding (m+1), body.image =
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' Tt false ∪ closedBall (0 : Ambient (m+1)) 1 ∪
        linkEv Ψ (q true) g₀ g₁ (δ true) '' Tt true) ∪
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' (interior (Oo false))ᶜ ∪
        {sphereInv (squeeze (q false) g₀ g₁ (0 : Ambient (m+1)))}) ∪
      (linkEv Ψ (q true) g₀ g₁ (δ true) '' (interior (Oo true))ᶜ ∪
        {sphereInv (squeeze (q true) g₀ g₁ (0 : Ambient (m+1)))}) := by
  have hβ := (col false).hβ
  have hη := (col false).hη
  obtain ⟨Bp,E,Φb,S,apartE,offBox,inB,inE,ident⟩ :=
    EndColumn.exists_slab_triple col apart flip Dm hM Dk hDk
  obtain ⟨g,sg,right,uniq,gpos,maps⟩ := exists_recut_inverse hβ hη
  have P : ∀ j, SlabProfile Bp.image (E j).image (Φb j) (R j) ((R' j - R j)/4) (5*β + ε/2) ε κ
      (fun t => -(g (g (-(t + 5*β))))) (fun t => -(t + 5*β)) (W j) := fun j =>
    EndColumn.slabProfile col apart flip hκ j (wall j) (S j) sg right uniq gpos maps (inB j) (inE j)
  obtain ⟨D₁,hD₁⟩ := union Bp (E false) (Φb false) _ _ _ _ (S false) ⟨_,_,_,_,_,P false⟩
  have S₂ : SlabPosition D₁.image (E true).image (Φb true) (R true) ((R' true - R true)/4)
      (5*β + ε/2) (β/2) := by
    rw [hD₁]
    exact (S true).union_lower apartE offBox
  have P₂ : SlabProfile D₁.image (E true).image (Φb true) (R true) ((R' true - R true)/4)
      (5*β + ε/2) ε κ (fun t => -(g (g (-(t + 5*β))))) (fun t => -(t + 5*β)) (W true) := by
    rw [hD₁]
    exact (P true).union_lower offBox
  obtain ⟨D₂,hD₂⟩ := union D₁ (E true) (Φb true) _ _ _ _ S₂ ⟨_,_,_,_,_,P₂⟩
  refine ⟨D₂,?_⟩
  rw [hD₂,hD₁]
  exact ident

end Two

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_smooth_inverse,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_recut_inverse,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slabProfileUnion_of_diskSlabUnion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.slabProfile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_body_of_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
