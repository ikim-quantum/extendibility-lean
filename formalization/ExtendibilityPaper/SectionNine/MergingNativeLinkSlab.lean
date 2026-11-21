import ExtendibilityPaper.SectionNine.MergingNativeLinkRaise
import ExtendibilityPaper.SectionNine.MergingNativeDiskSlabUnion

/-!
# The two everted ends in slab position over the raised middle

For a ball middle `Ψ '' closedBall 0 1` with two ends in the form
`EndColumn`, with opposite poles:

* `linkEv`: the eversion of one end in the ambient coordinates of the ball
  chart; `linkGlue`: the ball chart on the middle and the eversion of the
  nearer end off it; `linkChart`: the same in one collar.
* `EndColumn.exists_end_disk`: the everted complement of the interior of
  the filling of an end, with one point, is a smooth disk `E j`.
* `EndColumn.glue_regularOn`, `EndColumn.glue_injective`: `linkGlue` of the
  raised middle of `EndColumn.exists_raised_middle` is a smooth disk `B⁺`.
* `EndColumn.exists_box_chart`, `EndColumn.slabPosition`: `B⁺` and `E j`
  are in `SlabPosition` in a box chart, equal to `linkChart` on the box.
* `EndColumn.exists_slab_triple`: the three disks `B⁺`, `E false`,
  `E true` with both slab positions, the disjointness statements of
  `disk_union_three`, the exact description of `B⁺` and of `E j` in each
  box column over the ball, and the image of the union.
* `EndColumn.exists_body`: given `DiskSlabUnion m`, a smooth disk whose
  image is the closed unit ball, the two everted end materials and the two
  everted outer complements with their points.

Nothing is assumed beyond `EndColumn` for both ends, the disjointness of
the outer sets, the opposite poles, and `DiskSlabUnion m` in the last
statement.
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

section Evert
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : X} {g₀ g₁ δ : ℝ}
  (P : EvertParams q g₀ g₁ δ)
include P

/-- Where the push does not enter the open unit ball the eversion is smooth
with injective differential. -/
theorem EvertParams.evert_regular_of_le {x : X} (h : 1 ≤ ‖pushOut q g₀ g₁ δ x‖) :
    ContDiffAt ℝ ∞ (evert q g₀ g₁ δ) x ∧ Injective (fderiv ℝ (evert q g₀ g₁ δ) x) := by
  have hp : pushOut q g₀ g₁ δ x ≠ 0 := P.pushOut_ne_zero h
  have inv : ‖sphereInv (pushOut q g₀ g₁ δ x)‖ ≤ 1 := by
    rw [norm_sphereInv]
    exact inv_le_one_of_one_le₀ h
  have ne := P.squeeze_ne_zero inv
  have s1 : ContDiffAt ℝ ∞ (pushOut q g₀ g₁ δ) x := P.contDiff_pushOut.contDiffAt
  have s2 : ContDiffAt ℝ ∞ (fun y => sphereInv (pushOut q g₀ g₁ δ y)) x :=
    ContDiffAt.comp x (contDiffAt_sphereInv hp) s1
  have s3 : ContDiffAt ℝ ∞ (fun y => squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ y))) x :=
    ContDiffAt.comp x P.contDiff_squeeze.contDiffAt s2
  have s4 : ContDiffAt ℝ ∞
      (fun y => sphereInv (squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ y)))) x :=
    ContDiffAt.comp x (contDiffAt_sphereInv ne) s3
  have r1 := P.pushOut_regular x
  have r2 : Injective (fderiv ℝ (fun y => sphereInv (pushOut q g₀ g₁ δ y)) x) :=
    linkComp_fderiv_injective ((contDiffAt_sphereInv hp).differentiableAt (by simp))
      (s1.differentiableAt (by simp)) (sphereInv_fderiv_injective hp) r1
  have r3 : Injective
      (fderiv ℝ (fun y => squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ y))) x) :=
    linkComp_fderiv_injective (g := squeeze q g₀ g₁)
      (f := fun y => sphereInv (pushOut q g₀ g₁ δ y))
      ((P.contDiff_squeeze.differentiable (by simp)) _)
      (s2.differentiableAt (by simp)) (P.squeeze_regular _) r2
  have r4 : Injective (fderiv ℝ
      (fun y => sphereInv (squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ y)))) x) :=
    linkComp_fderiv_injective (g := sphereInv)
      (f := fun y => squeeze q g₀ g₁ (sphereInv (pushOut q g₀ g₁ δ y)))
      ((contDiffAt_sphereInv ne).differentiableAt (by simp))
      (s3.differentiableAt (by simp)) (sphereInv_fderiv_injective ne) r3
  exact ⟨s4,r4⟩

end Evert

theorem bool_eq_not {j j' : Bool} (ne : ¬j' = j) : j' = !j := by
  cases j <;> cases j'
  · exact absurd rfl ne
  · rfl
  · rfl
  · exact absurd rfl ne

variable {m : ℕ}

/-- The eversion in the ambient coordinates of the ball chart `Ψ`. -/
def linkEv (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : Ambient (m+1)) (g₀ g₁ δ : ℝ)
    (y : Ambient (m+1)) : Ambient (m+1) :=
  evert q g₀ g₁ δ (Ψ.symm y)

open Classical in
/-- The ball chart on the middle; off the middle the eversion of the end
`true` on the set `Ot` and the eversion of the end `false` elsewhere. -/
def linkGlue (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : Bool → Ambient (m+1)) (g₀ g₁ : ℝ)
    (δ : Bool → ℝ) (Ot : Set (Ambient (m+1))) (y : Ambient (m+1)) : Ambient (m+1) :=
  if y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 then Ψ.symm y
  else if y ∈ Ot then linkEv Ψ (q true) g₀ g₁ (δ true) y
  else linkEv Ψ (q false) g₀ g₁ (δ false) y

open Classical in
/-- The ball chart on the middle and the eversion off it, in a collar. -/
def linkChart (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : Ambient (m+1)) (g₀ g₁ δ : ℝ)
    (Φ : Ambient m × ℝ → Ambient (m+1)) (p : Ambient m × ℝ) : Ambient (m+1) :=
  if Φ p ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 then Ψ.symm (Φ p)
  else linkEv Ψ q g₀ g₁ δ (Φ p)

theorem mem_ballImage_iff (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (y : Ambient (m+1)) :
    y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 ↔ ‖Ψ.symm y‖ ≤ 1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Ψ.symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hx
  · intro h
    exact ⟨Ψ.symm y,mem_closedBall_zero_iff.mpr h,Ψ.apply_symm_apply y⟩

theorem isClosed_ballImage (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) :
    IsClosed (Ψ '' closedBall (0 : Ambient (m+1)) 1) :=
  ((isCompact_closedBall 0 1).image Ψ.continuous).isClosed

section Formulas
variable {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {q : Bool → Ambient (m+1)} {q₁ : Ambient (m+1)}
  {g₀ g₁ δ₁ : ℝ} {δ : Bool → ℝ} {Ot : Set (Ambient (m+1))}
  {Φ : Ambient m × ℝ → Ambient (m+1)}

theorem linkGlue_of_mem {y : Ambient (m+1)} (h : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    linkGlue Ψ q g₀ g₁ δ Ot y = Ψ.symm y := by
  unfold linkGlue
  simp only [h,↓reduceIte]

theorem linkGlue_of_true {y : Ambient (m+1)} (h : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1)
    (hO : y ∈ Ot) : linkGlue Ψ q g₀ g₁ δ Ot y = linkEv Ψ (q true) g₀ g₁ (δ true) y := by
  unfold linkGlue
  simp only [h,hO,↓reduceIte]

theorem linkGlue_of_false {y : Ambient (m+1)} (h : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1)
    (hO : y ∉ Ot) : linkGlue Ψ q g₀ g₁ δ Ot y = linkEv Ψ (q false) g₀ g₁ (δ false) y := by
  unfold linkGlue
  simp only [h,hO,↓reduceIte]

theorem linkChart_of_mem {p : Ambient m × ℝ}
    (h : Φ p ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    linkChart Ψ q₁ g₀ g₁ δ₁ Φ p = Ψ.symm (Φ p) := by
  unfold linkChart
  simp only [h,↓reduceIte]

theorem linkChart_of_not_mem {p : Ambient m × ℝ}
    (h : Φ p ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    linkChart Ψ q₁ g₀ g₁ δ₁ Φ p = linkEv Ψ q₁ g₀ g₁ δ₁ (Φ p) := by
  unfold linkChart
  simp only [h,↓reduceIte]

end Formulas

/-! ### One end -/

section One
variable {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {q : Ambient (m+1)} {g₀ g₁ δ : ℝ}
  {Oj Dj Tj : Set (Ambient (m+1))} {Φ : Ambient m × ℝ → Ambient (m+1)} {β ε η R R' : ℝ}
  {W : Ambient m → ℝ} (C : EndColumn Ψ q g₀ g₁ δ Oj Dj Tj Φ β ε η R R' W)
include C

/-- A point off the middle is pushed out of the closed unit ball. -/
theorem EndColumn.off_push {y : Ambient (m+1)}
    (out : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    1 < ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖ := by
  apply C.params.one_lt_pushOut
  by_contra le
  exact out ((mem_ballImage_iff Ψ y).mpr (not_lt.mp le))

/-- A point off the interior of the filling is not pushed into the open
unit ball. -/
theorem EndColumn.front {y : Ambient (m+1)} (hy : y ∉ interior Dj) :
    1 ≤ ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖ := by
  by_contra lt
  obtain ⟨v,-,-,hid,one⟩ := C.unit y hy (not_le.mp lt).le
  rw [C.params.pushOut_of_mem_evertId hid,one] at lt
  exact lt le_rfl

theorem EndColumn.ev_of_id {y : Ambient (m+1)} (h : Ψ.symm y ∈ evertId q g₁ δ) :
    linkEv Ψ q g₀ g₁ δ y = Ψ.symm y :=
  C.params.evert_of_mem_evertId h

theorem EndColumn.ev_norm {y : Ambient (m+1)}
    (out : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    1 < ‖linkEv Ψ q g₀ g₁ δ y‖ ∧ 0 < ⟪q,linkEv Ψ q g₀ g₁ δ y⟫_ℝ :=
  C.params.evert_outside (C.off_push out)

theorem EndColumn.ev_injOn {y y' : Ambient (m+1)} (h : 1 ≤ ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖)
    (h' : 1 ≤ ‖pushOut q g₀ g₁ δ (Ψ.symm y')‖)
    (eq : linkEv Ψ q g₀ g₁ δ y = linkEv Ψ q g₀ g₁ δ y') : y = y' :=
  Ψ.symm.injective (C.params.evert_injOn h h' eq)

theorem EndColumn.ev_regular {y : Ambient (m+1)} (h : 1 ≤ ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖) :
    ContDiffAt ℝ ∞ (linkEv Ψ q g₀ g₁ δ) y ∧ Injective (fderiv ℝ (linkEv Ψ q g₀ g₁ δ) y) := by
  obtain ⟨s,r⟩ := C.params.evert_regular_of_le h
  have sΨ : ContDiffAt ℝ ∞ (Ψ.symm : Ambient (m+1) → Ambient (m+1)) y :=
    Ψ.symm.contDiff.contDiffAt
  constructor
  · change ContDiffAt ℝ ∞ (fun z => evert q g₀ g₁ δ (Ψ.symm z)) y
    exact ContDiffAt.comp (g := evert q g₀ g₁ δ) (f := Ψ.symm) y s sΨ
  · change Injective (fderiv ℝ (fun z => evert q g₀ g₁ δ (Ψ.symm z)) y)
    exact linkComp_fderiv_injective (s.differentiableAt (by simp))
      (sΨ.differentiableAt (by simp)) r (diffeomorph_fderiv_injective Ψ.symm y)

/-- A point of the cutting slice is not in the interior of the middle. -/
theorem EndColumn.face_not_interior {v : Ambient m} (hv : ‖v‖ ≤ R) :
    Φ (v,0) ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) := by
  intro hint
  have hη : 0 < η := by linarith [C.hη,C.hβ]
  have cont : ContinuousAt (fun s : ℝ => Φ (v,s)) 0 :=
    (C.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), Φ (v,s) ∈ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) :=
    (cont.eventually (isOpen_interior.mem_nhds hint)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 η := Ioo_mem_nhdsGT hη
  obtain ⟨s,sM,sI⟩ := (ev.and pos).exists
  have neg := (C.middle v hv s ⟨by linarith [sI.1],sI.2⟩).mp (interior_subset sM)
  linarith [(le_smoothMax_left C.hε s (W v)).trans neg,sI.1]

/-- **The everted exterior of the filling of an end is a smooth disk.** -/
theorem EndColumn.exists_end_disk (D : SmoothDiskEmbedding (m+1)) (hD : D.image = Dj) :
    ∃ E : SmoothDiskEmbedding (m+1), E.image = linkEv Ψ q g₀ g₁ δ '' (interior Dj)ᶜ ∪
      {sphereInv (squeeze q g₀ g₁ (0 : Ambient (m+1)))} := by
  subst hD
  obtain ⟨K₀,hK₀⟩ := exists_disk_comp D Ψ.symm (fun y _ => Ψ.symm.contDiff.contDiffAt)
    (fun y _ => diffeomorph_fderiv_injective Ψ.symm y) Ψ.symm.injective.injOn
  have Kfront : frontier K₀.image = Ψ.symm '' frontier D.image := disk_comp_frontier hK₀
  have Kint : interior K₀.image = Ψ.symm '' interior D.image :=
    disk_comp_interior hK₀ Ψ.symm.injective.injOn
  obtain ⟨E,hE⟩ := C.params.exists_everted_exterior K₀ (by
      intro p hp
      rw [Kfront] at hp
      obtain ⟨y,hy,rfl⟩ := hp
      exact C.front hy.2) (by
      obtain ⟨y,hy,lt⟩ := C.inner
      exact ⟨Ψ.symm y,by rw [Kint]; exact ⟨y,hy,rfl⟩,lt⟩)
  refine ⟨E,?_⟩
  have bij : Bijective (Ψ.symm : Ambient (m+1) → Ambient (m+1)) :=
    ⟨Ψ.symm.injective,Ψ.symm.surjective⟩
  rw [hE,Kint,← image_compl_eq bij,image_image]
  rfl

/-- **The collar chart is smooth with injective differential** from the
depth `ε` under the cut, up to the radius `R'`. -/
theorem EndColumn.chart_regular {v : Ambient m} (hv : ‖v‖ ≤ R') {t : ℝ} (lo : -ε < t)
    (hi : t ≤ 20*β) :
    ContDiffAt ℝ ∞ (linkChart Ψ q g₀ g₁ δ Φ) (v,t) ∧
      Injective (fderiv ℝ (linkChart Ψ q g₀ g₁ δ Φ) (v,t)) := by
  have hβ := C.hβ
  have hε := C.hε
  have hεβ := C.hεβ
  have hη := C.hη
  have tI : t ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
  have tB : t ∈ Icc (-(20*β)) (20*β) := ⟨by linarith,hi⟩
  have contΦ : ContinuousAt Φ (v,t) := C.smooth.continuous.continuousAt
  have sΦ : ContDiffAt ℝ ∞ Φ (v,t) := C.smooth.contDiffAt
  have closedM := isClosed_ballImage Ψ
  have inside : linkChart Ψ q g₀ g₁ δ Φ =ᶠ[𝓝 ((v,t) : Ambient m × ℝ)] (fun p => Ψ.symm (Φ p)) →
      ContDiffAt ℝ ∞ (linkChart Ψ q g₀ g₁ δ Φ) (v,t) ∧
        Injective (fderiv ℝ (linkChart Ψ q g₀ g₁ δ Φ) (v,t)) := by
    intro near
    have sΨ : ContDiffAt ℝ ∞ (Ψ.symm : Ambient (m+1) → Ambient (m+1)) (Φ (v,t)) :=
      Ψ.symm.contDiff.contDiffAt
    have sm : ContDiffAt ℝ ∞ (fun p => Ψ.symm (Φ p)) ((v,t) : Ambient m × ℝ) :=
      ContDiffAt.comp (g := Ψ.symm) (f := Φ) (v,t) sΨ sΦ
    refine ⟨sm.congr_of_eventuallyEq near,?_⟩
    rw [near.fderiv_eq]
    exact linkComp_fderiv_injective (sΨ.differentiableAt (by simp))
      (sΦ.differentiableAt (by simp)) (diffeomorph_fderiv_injective Ψ.symm _)
      (C.immersion v t tI)
  by_cases hM : Φ (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · have hvR : ‖v‖ ≤ R := by
      by_contra far
      exact (C.annulus v (not_le.mp far) hv t tB).2 hM
    by_cases hint : Φ (v,t) ∈ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1)
    · apply inside
      filter_upwards [contΦ.eventually (isOpen_interior.mem_nhds hint)] with p hp
      exact linkChart_of_mem (interior_subset hp)
    · have neg := (C.middle v hvR t tI).mp hM
      have t0 : t ≤ 0 := (le_smoothMax_left hε t _).trans neg
      have hid := C.contactId v hvR t ⟨lo.le,t0⟩ ⟨subset_closure hM,hint⟩
      apply inside
      have contΨ : ContinuousAt (fun p => Ψ.symm (Φ p)) ((v,t) : Ambient m × ℝ) :=
        Ψ.symm.continuous.continuousAt.comp contΦ
      filter_upwards [contΨ.eventually ((isOpen_evertId q g₁ δ).mem_nhds hid)] with p hp
      by_cases pM : Φ p ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
      · exact linkChart_of_mem pM
      · rw [linkChart_of_not_mem pM]
        exact C.ev_of_id hp
  · obtain ⟨se,re⟩ := C.ev_regular (C.off_push hM).le
    have near : linkChart Ψ q g₀ g₁ δ Φ =ᶠ[𝓝 ((v,t) : Ambient m × ℝ)]
        (fun p => linkEv Ψ q g₀ g₁ δ (Φ p)) := by
      filter_upwards [contΦ.eventually (closedM.isOpen_compl.mem_nhds hM)] with p hp
      exact linkChart_of_not_mem hp
    have sm : ContDiffAt ℝ ∞ (fun p => linkEv Ψ q g₀ g₁ δ (Φ p)) ((v,t) : Ambient m × ℝ) :=
      ContDiffAt.comp (g := linkEv Ψ q g₀ g₁ δ) (f := Φ) (v,t) se sΦ
    refine ⟨sm.congr_of_eventuallyEq near,?_⟩
    rw [near.fderiv_eq]
    exact linkComp_fderiv_injective (se.differentiableAt (by simp))
      (sΦ.differentiableAt (by simp)) re (C.immersion v t tI)

/-- The collar chart is injective on the collar. -/
theorem EndColumn.chart_injOn : InjOn (linkChart Ψ q g₀ g₁ δ Φ) (univ ×ˢ Ioo (-η) η) := by
  intro p hp p' hp' eq
  apply C.injOn hp hp'
  by_cases h : Φ p ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 <;>
    by_cases h' : Φ p' ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · rw [linkChart_of_mem h,linkChart_of_mem h'] at eq
    exact Ψ.symm.injective eq
  · rw [linkChart_of_mem h,linkChart_of_not_mem h'] at eq
    have n1 := (mem_ballImage_iff Ψ _).mp h
    rw [eq] at n1
    exact absurd n1 (not_le.mpr (C.ev_norm h').1)
  · rw [linkChart_of_not_mem h,linkChart_of_mem h'] at eq
    have n1 := (mem_ballImage_iff Ψ _).mp h'
    rw [← eq] at n1
    exact absurd n1 (not_le.mpr (C.ev_norm h).1)
  · rw [linkChart_of_not_mem h,linkChart_of_not_mem h'] at eq
    exact C.ev_injOn (C.off_push h).le (C.off_push h').le eq

/-- **A collar chart value is in the everted end exactly when the collar
point is off the interior of the filling.** -/
theorem EndColumn.chart_mem_end {v : Ambient m} (hv : ‖v‖ ≤ R') {t : ℝ}
    (ht : t ∈ Icc (-(20*β)) (20*β)) :
    linkChart Ψ q g₀ g₁ δ Φ (v,t) ∈ linkEv Ψ q g₀ g₁ δ '' (interior Dj)ᶜ ∪
        {sphereInv (squeeze q g₀ g₁ (0 : Ambient (m+1)))} ↔ Φ (v,t) ∉ interior Dj := by
  have hβ := C.hβ
  have hε := C.hε
  have hη := C.hη
  have tI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  constructor
  · by_cases hM : Φ (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
    · rw [linkChart_of_mem hM]
      have n1 := (mem_ballImage_iff Ψ _).mp hM
      rintro (⟨y,hy,eq⟩|pt)
      · rw [← eq] at n1
        obtain ⟨v',-,-,hid,-⟩ := C.unit y hy (C.params.pushOut_le_of_evert_le n1)
        rw [C.ev_of_id hid] at eq
        rw [← Ψ.symm.injective eq]
        exact hy
      · rw [mem_singleton_iff.mp pt] at n1
        linarith [C.params.pole_point.1]
    · rw [linkChart_of_not_mem hM]
      rintro (⟨y,hy,eq⟩|pt)
      · rw [← C.ev_injOn (C.front hy) (C.off_push hM).le eq]
        exact hy
      · exact (C.params.evert_ne_pole_point (C.off_push hM).le (mem_singleton_iff.mp pt)).elim
  · intro out
    left
    by_cases hM : Φ (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
    · have hvR : ‖v‖ ≤ R := by
        by_contra far
        exact out (C.annulus v (not_le.mp far) hv t ht).1
      have neg := (C.middle v hvR t tI).mp hM
      have fill : smoothMax ε (-t) (W v) ≤ 0 :=
        not_lt.mp fun h => out ((C.filling v hvR t tI).mpr h)
      obtain ⟨t0,-⟩ := (CutReassembly.rounded_inter_iff hε).mp ⟨neg,fill⟩
      subst t0
      have hid := C.contactId v hvR 0 ⟨by linarith,le_rfl⟩
        ⟨subset_closure hM,C.face_not_interior hvR⟩
      refine ⟨Φ (v,0),out,?_⟩
      rw [linkChart_of_mem hM]
      exact C.ev_of_id hid
    · exact ⟨Φ (v,t),out,(linkChart_of_not_mem hM).symm⟩

/-- **The box chart of an end.** A smooth map of the whole product which,
on the closed box of radius `R + (R' - R)/4` and half height `5β + ε/2`, is
the collar chart at the height shifted by `5β`, with injective
differential. -/
theorem EndColumn.exists_box_chart :
    ∃ Φb : Ambient m × ℝ → Ambient (m+1), ContDiff ℝ ∞ Φb ∧
      ∀ p ∈ closedBall (0 : Ambient m) (R + (R' - R)/4) ×ˢ Icc (-(5*β + ε/2)) (5*β + ε/2),
        Φb p = linkChart Ψ q g₀ g₁ δ Φ (p.1,p.2 + 5*β) ∧ Injective (fderiv ℝ Φb p) := by
  have hβ := C.hβ
  have hε := C.hε
  have hεβ := C.hεβ
  have hη := C.hη
  have hR := C.hR
  have hR' := C.hR'
  let bV : ContDiffBump (0 : Ambient m) :=
    ⟨R + 2*((R' - R)/4),R + 3*((R' - R)/4),by linarith,by linarith⟩
  let bT : ContDiffBump (5*β : ℝ) :=
    ⟨5*β + ε/2 + ε/8,5*β + ε/2 + ε/4,by linarith,by linarith⟩
  let ξ : Ambient m × ℝ → Ambient (m+1) := fun p =>
    (bV p.1 * bT p.2) • linkChart Ψ q g₀ g₁ δ Φ p
  have sb : ContDiff ℝ ∞ (fun p : Ambient m × ℝ => bV p.1 * bT p.2) :=
    (bV.contDiff.comp contDiff_fst).mul (bT.contDiff.comp contDiff_snd)
  have sξ : ContDiff ℝ ∞ ξ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨v,t⟩
    by_cases inΩ : ‖v‖ < R' ∧ -ε < t ∧ t < 20*β
    · exact sb.contDiffAt.smul (C.chart_regular inΩ.1.le inΩ.2.1 inΩ.2.2.le).1
    · have zero : ξ =ᶠ[𝓝 ((v,t) : Ambient m × ℝ)] fun _ => (0 : Ambient (m+1)) := by
        by_cases far : R' ≤ ‖v‖
        · have op : IsOpen {p : Ambient m × ℝ | R + 3*((R' - R)/4) < ‖p.1‖} :=
            isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
          filter_upwards [op.mem_nhds (show R + 3*((R' - R)/4) < ‖v‖ by linarith)] with p hp
          have hp' : R + 3*((R' - R)/4) < ‖p.1‖ := hp
          have z : bV p.1 = 0 := bV.zero_of_le_dist (by
            rw [dist_zero_right]
            exact hp'.le)
          change (bV p.1 * bT p.2) • linkChart Ψ q g₀ g₁ δ Φ p = 0
          rw [z,zero_mul,zero_smul]
        · by_cases low : t ≤ -ε
          · have op : IsOpen {p : Ambient m × ℝ | p.2 < -(3*ε/4)} :=
              isOpen_lt continuous_snd continuous_const
            filter_upwards [op.mem_nhds (show t < -(3*ε/4) by linarith)] with p hp
            have hp' : p.2 < -(3*ε/4) := hp
            have z : bT p.2 = 0 := bT.zero_of_le_dist (by
              rw [Real.dist_eq,abs_of_neg (by linarith)]
              change 5*β + ε/2 + ε/4 ≤ -(p.2 - 5*β)
              linarith)
            change (bV p.1 * bT p.2) • linkChart Ψ q g₀ g₁ δ Φ p = 0
            rw [z,mul_zero,zero_smul]
          · have high : 20*β ≤ t := by
              by_contra h
              exact inΩ ⟨not_le.mp far,not_le.mp low,not_le.mp h⟩
            have op : IsOpen {p : Ambient m × ℝ | 13*β < p.2} :=
              isOpen_lt continuous_const continuous_snd
            filter_upwards [op.mem_nhds (show 13*β < t by linarith)] with p hp
            have hp' : 13*β < p.2 := hp
            have z : bT p.2 = 0 := bT.zero_of_le_dist (by
              rw [Real.dist_eq,abs_of_pos (by linarith)]
              change 5*β + ε/2 + ε/4 ≤ p.2 - 5*β
              linarith)
            change (bV p.1 * bT p.2) • linkChart Ψ q g₀ g₁ δ Φ p = 0
            rw [z,mul_zero,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq zero
  have sshift : ContDiff ℝ ∞ (fun p : Ambient m × ℝ => ((p.1,p.2 + 5*β) : Ambient m × ℝ)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have sback : ContDiff ℝ ∞ (fun p : Ambient m × ℝ => ((p.1,p.2 - 5*β) : Ambient m × ℝ)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  refine ⟨fun p => ξ (p.1,p.2 + 5*β),sξ.comp sshift,?_⟩
  rintro ⟨v,t⟩ ⟨hv,ht⟩
  rw [mem_closedBall_zero_iff] at hv
  have near : (fun p : Ambient m × ℝ => ξ (p.1,p.2 + 5*β)) =ᶠ[𝓝 ((v,t) : Ambient m × ℝ)]
      fun p => linkChart Ψ q g₀ g₁ δ Φ (p.1,p.2 + 5*β) := by
    have op1 : IsOpen {p : Ambient m × ℝ | ‖p.1‖ < R + 2*((R' - R)/4)} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have op2 : IsOpen {p : Ambient m × ℝ | |p.2| < 5*β + ε/2 + ε/8} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [op1.mem_nhds (show ‖v‖ < R + 2*((R' - R)/4) by linarith),
      op2.mem_nhds (show |t| < 5*β + ε/2 + ε/8 by
        rw [abs_lt]
        constructor <;> linarith [ht.1,ht.2])] with p h1 h2
    have h1' : ‖p.1‖ < R + 2*((R' - R)/4) := h1
    have h2' : |p.2| < 5*β + ε/2 + ε/8 := h2
    have b1 : bV p.1 = 1 := bV.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]
      exact h1'.le)
    have b2 : bT (p.2 + 5*β) = 1 := bT.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq]
      have e : p.2 + 5*β - 5*β = p.2 := by ring
      rw [e]
      exact h2'.le)
    change (bV p.1 * bT (p.2 + 5*β)) • linkChart Ψ q g₀ g₁ δ Φ (p.1,p.2 + 5*β) = _
    rw [b1,b2,one_mul,one_smul]
  refine ⟨near.eq_of_nhds,?_⟩
  rw [near.fderiv_eq]
  have reg := C.chart_regular (v := v) (t := t + 5*β) (by linarith) (by linarith [ht.1])
    (by linarith [ht.2])
  exact linkComp_fderiv_injective (g := linkChart Ψ q g₀ g₁ δ Φ)
    (f := fun p : Ambient m × ℝ => ((p.1,p.2 + 5*β) : Ambient m × ℝ))
    (reg.1.differentiableAt (by simp)) ((sshift.differentiable (by simp)) _) reg.2
    (injective_fderiv_of_leftInverse
      (g := fun p : Ambient m × ℝ => ((p.1,p.2 - 5*β) : Ambient m × ℝ))
      ((sshift.differentiable (by simp)) _)
      ((sback.differentiable (by simp)) _)
      (Eventually.of_forall fun z => by simp))

end One

/-! ### Both ends -/

/-- A set which contains the middle, is below a graph in both collars
between the heights `6β` and `10β`, misses the annular parts of the collars
and has no other new point. -/
structure RaisedMiddle (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (Φ : Bool → Ambient m × ℝ → Ambient (m+1)) (β ε η : ℝ) (R R' : Bool → ℝ)
    (S : Set (Ambient (m+1))) : Prop where
  sup : Ψ '' closedBall (0 : Ambient (m+1)) 1 ⊆ S
  rest : ∀ y ∈ S, y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
    ∃ j v, ‖v‖ ≤ R j ∧ ∃ t ∈ Ioc (-ε) (10*β), Φ j (v,t) = y
  cols : ∀ j v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η S v (10*β) (6*β)
  ann : ∀ j v, R j < ‖v‖ → ‖v‖ ≤ R' j → ∀ t ∈ Icc (-(20*β)) (20*β), Φ j (v,t) ∉ S

section Two
variable {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {q : Bool → Ambient (m+1)} {g₀ g₁ : ℝ}
  {δ : Bool → ℝ} {Oo Dd Tt : Bool → Set (Ambient (m+1))}
  {Φ : Bool → Ambient m × ℝ → Ambient (m+1)} {β ε η : ℝ} {R R' : Bool → ℝ}
  {W : Bool → Ambient m → ℝ}
  (col : ∀ j, EndColumn Ψ (q j) g₀ g₁ (δ j) (Oo j) (Dd j) (Tt j) (Φ j) β ε η (R j) (R' j) (W j))
  (apart : Disjoint (Oo false) (Oo true)) (flip : q true = -q false)
include col apart flip

theorem EndColumn.pole_neg {j j' : Bool} (ne : j ≠ j') : q j' = -q j := by
  cases j <;> cases j'
  · exact absurd rfl ne
  · exact flip
  · rw [flip,neg_neg]
  · exact absurd rfl ne

theorem EndColumn.glue_of_end (j : Bool) {y : Ambient (m+1)}
    (h : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1) (hO : y ∈ Oo j) :
    linkGlue Ψ q g₀ g₁ δ (Oo true) y = linkEv Ψ (q j) g₀ g₁ (δ j) y := by
  cases j
  · exact linkGlue_of_false h (fun ht => disjoint_left.mp apart hO ht)
  · exact linkGlue_of_true h hO

/-- Off the middle the glued map is the eversion of one end, and the point
is not in the outer set of the other end. -/
theorem EndColumn.glue_off {y : Ambient (m+1)}
    (h : y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    ∃ j, linkGlue Ψ q g₀ g₁ δ (Oo true) y = linkEv Ψ (q j) g₀ g₁ (δ j) y ∧ y ∉ Oo (!j) := by
  by_cases hO : y ∈ Oo true
  · exact ⟨true,linkGlue_of_true h hO,fun hf => disjoint_left.mp apart hf hO⟩
  · exact ⟨false,linkGlue_of_false h hO,hO⟩

/-- **The glued map is injective.** -/
theorem EndColumn.glue_injective : Injective (linkGlue Ψ q g₀ g₁ δ (Oo true)) := by
  intro y y' eq
  by_cases h : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 <;>
    by_cases h' : y' ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · rw [linkGlue_of_mem h,linkGlue_of_mem h'] at eq
    exact Ψ.symm.injective eq
  · obtain ⟨j',e',-⟩ := EndColumn.glue_off col apart flip h'
    rw [linkGlue_of_mem h,e'] at eq
    have n1 := (mem_ballImage_iff Ψ _).mp h
    rw [eq] at n1
    exact absurd n1 (not_le.mpr ((col j').ev_norm h').1)
  · obtain ⟨j,e,-⟩ := EndColumn.glue_off col apart flip h
    rw [linkGlue_of_mem h',e] at eq
    have n1 := (mem_ballImage_iff Ψ _).mp h'
    rw [← eq] at n1
    exact absurd n1 (not_le.mpr ((col j).ev_norm h).1)
  · obtain ⟨j,e,-⟩ := EndColumn.glue_off col apart flip h
    obtain ⟨j',e',-⟩ := EndColumn.glue_off col apart flip h'
    rw [e,e'] at eq
    by_cases same : j = j'
    · subst same
      exact (col j).ev_injOn ((col j).off_push h).le ((col j).off_push h').le eq
    · have p1 := ((col j).ev_norm h).2
      have p2 := ((col j').ev_norm h').2
      rw [← eq,EndColumn.pole_neg col apart flip same,inner_neg_left] at p2
      linarith

/-- The collar chart of an end is the glued map of the collar. -/
theorem EndColumn.chart_glue (j : Bool) {v : Ambient m} (hv : ‖v‖ ≤ R' j) {t : ℝ}
    (ht : t ∈ Icc (-(20*β)) (20*β)) :
    linkChart Ψ (q j) g₀ g₁ (δ j) (Φ j) (v,t) =
      linkGlue Ψ q g₀ g₁ δ (Oo true) (Φ j (v,t)) := by
  by_cases hM : Φ j (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · rw [linkChart_of_mem hM,linkGlue_of_mem hM]
  · rw [linkChart_of_not_mem hM,EndColumn.glue_of_end col apart flip j hM
      (EndColumn.box_outer col apart j hv ht)]

/-- **A glued value in the everted end `j`.** Either the point is a point
of the flat face of the middle, or it is off the middle, off the interior of
the filling of end `j`, and off the outer set of the other end. -/
theorem EndColumn.glue_end_cases (j : Bool) (y : Ambient (m+1))
    (hy : linkGlue Ψ q g₀ g₁ δ (Oo true) y ∈
      linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ ∪
        {sphereInv (squeeze (q j) g₀ g₁ (0 : Ambient (m+1)))}) :
    (y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 ∧ ∃ v, ‖v‖ ≤ R j ∧ Φ j (v,0) = y) ∨
      (y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 ∧ y ∉ interior (Dd j) ∧
        linkGlue Ψ q g₀ g₁ δ (Oo true) y = linkEv Ψ (q j) g₀ g₁ (δ j) y ∧ y ∉ Oo (!j)) := by
  by_cases yM : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · left
    refine ⟨yM,?_⟩
    rw [linkGlue_of_mem yM] at hy
    have n1 := (mem_ballImage_iff Ψ y).mp yM
    rcases hy with ⟨y',hy',eq⟩|pt
    · rw [← eq] at n1
      obtain ⟨v,hv,rfl,hid,-⟩ := (col j).unit y' hy' ((col j).params.pushOut_le_of_evert_le n1)
      rw [(col j).ev_of_id hid] at eq
      exact ⟨v,hv,Ψ.symm.injective eq⟩
    · rw [mem_singleton_iff.mp pt] at n1
      linarith [(col j).params.pole_point.1]
  · right
    obtain ⟨j',e,side⟩ := EndColumn.glue_off col apart flip yM
    have posE : 0 < ⟪q j,linkGlue Ψ q g₀ g₁ δ (Oo true) y⟫_ℝ := by
      rcases hy with ⟨y',hy',eq⟩|pt
      · rw [← eq]
        exact (col j).params.evert_height_pos ((col j).front hy')
      · rw [mem_singleton_iff.mp pt]
        exact (col j).params.pole_point.2
    have same : j' = j := by
      by_contra ne
      have pos' := ((col j').ev_norm yM).2
      rw [e,EndColumn.pole_neg col apart flip ne,inner_neg_left] at posE
      linarith
    rw [same] at e side
    refine ⟨yM,?_,e,side⟩
    rw [e] at hy
    rcases hy with ⟨y',hy',eq⟩|pt
    · rw [← (col j).ev_injOn ((col j).front hy') ((col j).off_push yM).le eq]
      exact hy'
    · exact ((col j).params.evert_ne_pole_point ((col j).off_push yM).le
        (mem_singleton_iff.mp pt)).elim

/-- **The glued map is regular on the raised middle.** -/
theorem EndColumn.glue_regularOn {S : Set (Ambient (m+1))}
    (RM : RaisedMiddle Ψ Φ β ε η R R' S) : RegularOn (linkGlue Ψ q g₀ g₁ δ (Oo true)) S := by
  have hβ := (col false).hβ
  have hε := (col false).hε
  have hεβ := (col false).hεβ
  have hη := (col false).hη
  have closedM := isClosed_ballImage Ψ
  let K : Bool → Set (Ambient (m+1)) := fun j =>
    Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-ε) (10*β))
  have closedK : ∀ j, IsClosed (K j) := fun j =>
    (((isCompact_closedBall 0 (R j)).prod isCompact_Icc).image
      (col j).smooth.continuous).isClosed
  have KO : ∀ j, K j ⊆ Oo j := by
    rintro j _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    exact (col j).outer v (mem_closedBall_zero_iff.mp hv) t
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have inK : ∀ {z : Ambient (m+1)}, z ∈ S → z ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
      ∃ j, z ∈ K j := by
    intro z zS zM
    obtain ⟨j,v,hv,t,ht,rfl⟩ := RM.rest z zS zM
    exact ⟨j,(v,t),⟨mem_closedBall_zero_iff.mpr hv,⟨ht.1.le,ht.2⟩⟩,rfl⟩
  intro y hy
  by_cases hM : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
  · refine ⟨Ψ.symm,Ψ.symm.contDiff.contDiffAt,diffeomorph_fderiv_injective Ψ.symm y,?_⟩
    have key : ∀ j, ∀ᶠ z in 𝓝 y, z ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 → z ∈ K j →
        linkEv Ψ (q j) g₀ g₁ (δ j) z = Ψ.symm z := by
      intro j
      by_cases hK : y ∈ K j
      · by_cases hint : y ∈ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1)
        · filter_upwards [isOpen_interior.mem_nhds hint] with z hz zM
          exact (zM (interior_subset hz)).elim
        · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := hK
          rw [mem_closedBall_zero_iff] at hv
          have tI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
          have t0 : t ≤ 0 :=
            (le_smoothMax_left hε t _).trans (((col j).middle v hv t tI).mp hM)
          have hid := (col j).contactId v hv t ⟨ht.1,t0⟩ ⟨subset_closure hM,hint⟩
          filter_upwards [Ψ.symm.continuous.continuousAt.eventually
            ((isOpen_evertId (q j) g₁ (δ j)).mem_nhds hid)] with z hz _ _
          exact (col j).ev_of_id hz
      · filter_upwards [(closedK j).isOpen_compl.mem_nhds hK] with z hz _ zK
        exact (hz zK).elim
    filter_upwards [key false,key true] with z kf kt zS
    by_cases zM : z ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
    · exact linkGlue_of_mem zM
    · obtain ⟨j,zK⟩ := inK zS zM
      rw [EndColumn.glue_of_end col apart flip j zM (KO j zK)]
      cases j
      · exact kf zM zK
      · exact kt zM zK
  · obtain ⟨j,yK⟩ := inK hy hM
    obtain ⟨se,re⟩ := (col j).ev_regular ((col j).off_push hM).le
    refine ⟨linkEv Ψ (q j) g₀ g₁ (δ j),se,re,?_⟩
    have notK : y ∉ K (!j) := fun h =>
      disjoint_left.mp (EndColumn.outer_disjoint col apart j) (KO j yK) (KO (!j) h)
    filter_upwards [closedM.isOpen_compl.mem_nhds hM,
      (closedK (!j)).isOpen_compl.mem_nhds notK] with z zM zK zS
    obtain ⟨j',zK'⟩ := inK zS zM
    have same : j' = j := by
      by_contra ne
      have e : j' = !j := bool_eq_not ne
      rw [e] at zK'
      exact zK zK'
    rw [same] at zK'
    exact EndColumn.glue_of_end col apart flip j zM (KO j zK')

/-- **The raised middle and the everted end `j` in slab position.** -/
theorem EndColumn.slabPosition (j : Bool) {S : Set (Ambient (m+1))}
    (RM : RaisedMiddle Ψ Φ β ε η R R' S) {Φb : Ambient m × ℝ → Ambient (m+1)}
    (sΦb : ContDiff ℝ ∞ Φb)
    (box : ∀ p ∈ closedBall (0 : Ambient m) (R j + (R' j - R j)/4) ×ˢ
        Icc (-(5*β + ε/2)) (5*β + ε/2),
      Φb p = linkChart Ψ (q j) g₀ g₁ (δ j) (Φ j) (p.1,p.2 + 5*β) ∧
        Injective (fderiv ℝ Φb p)) :
    SlabPosition (linkGlue Ψ q g₀ g₁ δ (Oo true) '' S)
      (linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ ∪
        {sphereInv (squeeze (q j) g₀ g₁ (0 : Ambient (m+1)))})
      Φb (R j) ((R' j - R j)/4) (5*β + ε/2) (β/2) := by
  have hβ := (col j).hβ
  have hε := (col j).hε
  have hεβ := (col j).hεβ
  have hη := (col j).hη
  have hR := (col j).hR
  have hR' := (col j).hR'
  have Ginj := EndColumn.glue_injective col apart flip
  have boxMem : ∀ {v : Ambient m} {t : ℝ}, ‖v‖ ≤ R j + (R' j - R j)/4 →
      t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) → ((v,t) : Ambient m × ℝ) ∈
        closedBall (0 : Ambient m) (R j + (R' j - R j)/4) ×ˢ Icc (-(5*β + ε/2)) (5*β + ε/2) :=
    fun hv ht => ⟨mem_closedBall_zero_iff.mpr hv,ht⟩
  have wide : ∀ {t : ℝ}, t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      t + 5*β ∈ Icc (-(20*β)) (20*β) := fun ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have open' : ∀ {t : ℝ}, t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) → t + 5*β ∈ Ioo (-η) η :=
    fun ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have boxEq : ∀ {v : Ambient m} {t : ℝ}, ‖v‖ ≤ R j + (R' j - R j)/4 →
      t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      Φb (v,t) = linkGlue Ψ q g₀ g₁ δ (Oo true) (Φ j (v,t + 5*β)) := fun hv ht =>
    (box _ (boxMem hv ht)).1.trans
      (EndColumn.chart_glue col apart flip j (by linarith) (wide ht))
  have memS : ∀ {v : Ambient m} {t : ℝ}, ‖v‖ ≤ R j + (R' j - R j)/4 →
      t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb (v,t) ∈ linkGlue Ψ q g₀ g₁ δ (Oo true) '' S ↔ Φ j (v,t + 5*β) ∈ S) := fun hv ht => by
    rw [boxEq hv ht]
    exact Ginj.mem_set_image
  have memE : ∀ {v : Ambient m} {t : ℝ}, ‖v‖ ≤ R j + (R' j - R j)/4 →
      t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb (v,t) ∈ linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ ∪
          {sphereInv (squeeze (q j) g₀ g₁ (0 : Ambient (m+1)))} ↔
        Φ j (v,t + 5*β) ∉ interior (Dd j)) := fun hv ht => by
    rw [(box _ (boxMem hv ht)).1]
    exact (col j).chart_mem_end (by linarith) (wide ht)
  exact
    { hR := hR
      hr := by linarith
      hh₀ := by linarith
      hh := by linarith
      smooth := sΦb
      inj := by
        rintro ⟨v,t⟩ ⟨hv,ht⟩ ⟨v',t'⟩ ⟨hv',ht'⟩ eq
        rw [mem_closedBall_zero_iff] at hv hv'
        rw [(box _ (boxMem hv ht)).1,(box _ (boxMem hv' ht')).1] at eq
        have pair := (col j).chart_injOn
          (show ((v,t + 5*β) : Ambient m × ℝ) ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η from
            ⟨trivial,open' ht⟩)
          (show ((v',t' + 5*β) : Ambient m × ℝ) ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η from
            ⟨trivial,open' ht'⟩) eq
        have e1 : v = v' := congrArg Prod.fst pair
        have e2 : t + 5*β = t' + 5*β := congrArg Prod.snd pair
        rw [e1,add_right_cancel e2]
      regular := fun p hp => (box p hp).2
      lower := by
        intro v t hv ht mem
        have inS := (memS hv ht).mp mem
        have hvR : ‖v‖ ≤ R j := by
          by_contra far
          exact RM.ann j v (not_le.mp far) (by linarith) _ (wide ht) inS
        obtain ⟨top,below⟩ := (RM.cols j v hvR).1 _ (open' ht) inS
        refine ⟨hvR,by linarith,fun t' ht' => ?_⟩
        have ht'' : t' ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) := ⟨ht'.1,ht'.2.trans ht.2⟩
        exact (memS hv ht'').mpr (below _ (open' ht'') (by linarith [ht'.2]))
      upper := by
        intro v t hv ht mem
        have out := (memE hv ht).mp mem
        have hvR : ‖v‖ ≤ R j := by
          by_contra far
          exact out ((col j).annulus v (not_le.mp far) (by linarith) _ (wide ht)).1
        have fill : smoothMax ε (-(t + 5*β)) (W j v) ≤ 0 :=
          not_lt.mp fun h => out (((col j).filling v hvR _ (open' ht)).mpr h)
        have t0 : -(t + 5*β) ≤ 0 := (le_smoothMax_left hε _ _).trans fill
        refine ⟨hvR,by linarith,fun t' ht' => ?_⟩
        have ht'' : t' ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) := ⟨ht.1.trans ht'.1,ht'.2⟩
        apply (memE hv ht'').mpr
        intro inD
        have pos := ((col j).filling v hvR _ (open' ht'')).mp inD
        have le := smoothMax_mono_left hε
          (show -(t' + 5*β) ≤ -(t + 5*β) by linarith [ht'.1]) (W j v)
        linarith
      slab := by
        intro v t hv ht
        have ht' : t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) :=
          ⟨by linarith [ht.1],by linarith [ht.2]⟩
        have hv' : ‖v‖ ≤ R j + (R' j - R j)/4 := by linarith
        constructor
        · exact (memS hv' ht').mpr ((RM.cols j v hv).2 _ (open' ht') (by linarith [ht.2]))
        · apply (memE hv' ht').mpr
          intro inD
          have pos := ((col j).filling v hv _ (open' ht')).mp inD
          have le := CutReassembly.smoothMax_nonpos_of_deep hε
            (show -(t + 5*β) ≤ 0 by linarith [ht.1]) ((col j).wall v hv)
            (Or.inl (show -(t + 5*β) ≤ -ε by linarith [ht.1]))
          linarith
      meet := by
        rintro z ⟨⟨y,yS,rfl⟩,zE⟩
        rcases EndColumn.glue_end_cases col apart flip j y zE with
          ⟨-,v,hv,rfl⟩|⟨yM,yD,-,yO⟩
        · have ht : -(5*β) ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) := ⟨by linarith,by linarith⟩
          refine ⟨(v,-(5*β)),⟨mem_closedBall_zero_iff.mpr hv,ht⟩,?_⟩
          rw [boxEq (by linarith) ht]
          have e : -(5*β) + 5*β = 0 := by ring
          rw [e]
        · obtain ⟨j',v,hv,t,ht,rfl⟩ := RM.rest y yS yM
          have tB : t ∈ Icc (-(20*β)) (20*β) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
          have same : j' = j := by
            by_contra ne
            have e : j' = !j := bool_eq_not ne
            rw [e] at hv
            apply yO
            rw [e]
            exact (col (!j)).outer v hv t ⟨by linarith [tB.1],by linarith [tB.2]⟩
          subst same
          have tI : t ∈ Ioo (-η) η := ⟨by linarith [tB.1],by linarith [tB.2]⟩
          have fill : smoothMax ε (-t) (W j' v) ≤ 0 :=
            not_lt.mp fun h => yD (((col j').filling v hv t tI).mpr h)
          have t0 : -t ≤ 0 := (le_smoothMax_left hε _ _).trans fill
          have ht' : t - 5*β ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) :=
            ⟨by linarith,by linarith [ht.2]⟩
          refine ⟨(v,t - 5*β),⟨mem_closedBall_zero_iff.mpr hv,ht'⟩,?_⟩
          rw [boxEq (by linarith) ht']
          have e : t - 5*β + 5*β = t := by ring
          rw [e] }

/-- **The raised middle and the two everted ends as three smooth disks.**
The raised middle `Bp` is in slab position with each everted end `E j` in
the box chart `Φb j`; the first end is disjoint from the second and from the
second box; in the box over the ball of radius `R j` the raised middle is
the rounded region of the middle at the height raised twice and the end is
the rounded region at the reflected height; and the union of the three disks
is the closed unit ball with the two everted end materials and the two
everted outer complements. -/
theorem EndColumn.exists_slab_triple (Dm : SmoothDiskEmbedding (m+1))
    (hM : Dm.image = Ψ '' closedBall (0 : Ambient (m+1)) 1)
    (Dk : Bool → SmoothDiskEmbedding (m+1)) (hDk : ∀ j, (Dk j).image = Dd j) :
    ∃ (Bp : SmoothDiskEmbedding (m+1)) (E : Bool → SmoothDiskEmbedding (m+1))
      (Φb : Bool → Ambient m × ℝ → Ambient (m+1)),
      (∀ j, SlabPosition Bp.image (E j).image (Φb j) (R j) ((R' j - R j)/4)
        (5*β + ε/2) (β/2)) ∧
      Disjoint (E false).image (E true).image ∧
      Disjoint (E false).image
        (Φb true '' (closedBall (0 : Ambient m) (R true + (R' true - R true)/4) ×ˢ
          Icc (-(5*β + ε/2)) (5*β + ε/2))) ∧
      (∀ j v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
        (Φb j (v,t) ∈ Bp.image ↔ ∃ t' ∈ Ioo (-η) η,
          t' - recutDrop (8*β) (3*β) (5*β) t' = -(t + 5*β) ∧ ∃ t'' ∈ Ioo (-η) η,
            t'' - recutDrop (8*β) (3*β) (5*β) t'' = t' ∧
              smoothMax ε (-t'') (W j v) ≤ 0)) ∧
      (∀ j v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
        (Φb j (v,t) ∈ (E j).image ↔ smoothMax ε (-(t + 5*β)) (W j v) ≤ 0)) ∧
      Bp.image ∪ (E false).image ∪ (E true).image =
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' Tt false ∪ closedBall (0 : Ambient (m+1)) 1 ∪
        linkEv Ψ (q true) g₀ g₁ (δ true) '' Tt true) ∪
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' (interior (Oo false))ᶜ ∪
        {sphereInv (squeeze (q false) g₀ g₁ (0 : Ambient (m+1)))}) ∪
      (linkEv Ψ (q true) g₀ g₁ (δ true) '' (interior (Oo true))ᶜ ∪
        {sphereInv (squeeze (q true) g₀ g₁ (0 : Ambient (m+1)))}) := by
  have hβ := (col false).hβ
  have hε := (col false).hε
  have hεβ := (col false).hεβ
  have hη := (col false).hη
  obtain ⟨Dp,sup,rest,cols,ann,prof⟩ := EndColumn.exists_raised_middle col apart Dm hM
  have RM : RaisedMiddle Ψ Φ β ε η R R' Dp.image := ⟨sup,rest,cols,ann⟩
  obtain ⟨Bp,hBp⟩ := exists_disk_comp_local Dp (linkGlue Ψ q g₀ g₁ δ (Oo true))
    (EndColumn.glue_regularOn col apart flip RM) (EndColumn.glue_injective col apart flip).injOn
  have Bimg : Bp.image = linkGlue Ψ q g₀ g₁ δ (Oo true) '' Dp.image := disk_comp_image hBp
  choose E hE using fun j => (col j).exists_end_disk (Dk j) (hDk j)
  choose Φb sΦb box using fun j => (col j).exists_box_chart
  have S : ∀ j, SlabPosition Bp.image (E j).image (Φb j) (R j) ((R' j - R j)/4)
      (5*β + ε/2) (β/2) := by
    intro j
    rw [Bimg,hE j]
    exact EndColumn.slabPosition col apart flip j RM (sΦb j) (box j)
  have height : ∀ j, ∀ z ∈ (E j).image, 0 < ⟪q j,z⟫_ℝ := by
    intro j z hz
    rw [hE j] at hz
    rcases hz with ⟨y,hy,rfl⟩|pt
    · exact (col j).params.evert_height_pos ((col j).front hy)
    · rw [mem_singleton_iff.mp pt]
      exact (col j).params.pole_point.2
  have apartE : Disjoint (E false).image (E true).image := by
    rw [disjoint_left]
    intro z hf ht
    have p1 := height false z hf
    have p2 := height true z ht
    rw [flip,inner_neg_left] at p2
    linarith
  have offBox : Disjoint (E false).image
      (Φb true '' (closedBall (0 : Ambient m) (R true + (R' true - R true)/4) ×ˢ
        Icc (-(5*β + ε/2)) (5*β + ε/2))) := by
    rw [disjoint_left]
    rintro _ hf ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    have hv' := mem_closedBall_zero_iff.mp hv
    have hR' := (col true).hR'
    have tB : t + 5*β ∈ Icc (-(20*β)) (20*β) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have vR : ‖v‖ ≤ R' true := by linarith
    have inO : Φ true (v,t + 5*β) ∈ Oo true := EndColumn.box_outer col apart true vR tB
    rw [(box true (v,t) ⟨hv,ht⟩).1,EndColumn.chart_glue col apart flip true vR tB,
      hE false] at hf
    rcases EndColumn.glue_end_cases col apart flip false _ hf with ⟨-,v',hv',eq⟩|⟨-,-,-,yO⟩
    · have inF : Φ false (v',0) ∈ Oo false :=
        (col false).outer v' hv' 0 ⟨by linarith,by linarith⟩
      rw [eq] at inF
      exact disjoint_left.mp apart inF inO
    · exact yO inO
  have Ginj := EndColumn.glue_injective col apart flip
  have inB : ∀ j v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb j (v,t) ∈ Bp.image ↔ Φ j (v,t + 5*β) ∈ Dp.image) := by
    intro j v t hv ht
    have hR' := (col j).hR'
    have hv' : ‖v‖ ≤ R j + (R' j - R j)/4 := by linarith
    have eq : Φb j (v,t) = linkGlue Ψ q g₀ g₁ δ (Oo true) (Φ j (v,t + 5*β)) :=
      (box j (v,t) ⟨mem_closedBall_zero_iff.mpr hv',ht⟩).1.trans
        (EndColumn.chart_glue col apart flip j (by linarith)
          ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    rw [Bimg,eq]
    exact Ginj.mem_set_image
  have inE : ∀ j v t, ‖v‖ ≤ R j → t ∈ Icc (-(5*β + ε/2)) (5*β + ε/2) →
      (Φb j (v,t) ∈ (E j).image ↔ smoothMax ε (-(t + 5*β)) (W j v) ≤ 0) := by
    intro j v t hv ht
    have hR' := (col j).hR'
    have hv' : ‖v‖ ≤ R j + (R' j - R j)/4 := by linarith
    have tI : t + 5*β ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have eq : Φb j (v,t) = linkChart Ψ (q j) g₀ g₁ (δ j) (Φ j) (v,t + 5*β) :=
      (box j (v,t) ⟨mem_closedBall_zero_iff.mpr hv',ht⟩).1
    rw [hE j,eq,(col j).chart_mem_end (by linarith : ‖v‖ ≤ R' j)
      ⟨by linarith [ht.1],by linarith [ht.2]⟩,(col j).filling v hv _ tI,not_lt]
  refine ⟨Bp,E,Φb,S,apartE,offBox,?_,inE,?_⟩
  · intro j v t hv ht
    rw [inB j v t hv ht]
    exact prof j v hv _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [Bimg,hE false,hE true]
  have hX : linkGlue Ψ q g₀ g₁ δ (Oo true) '' Dp.image ⊆
      linkEv Ψ (q false) g₀ g₁ (δ false) '' Tt false ∪ closedBall (0 : Ambient (m+1)) 1 ∪
        linkEv Ψ (q true) g₀ g₁ (δ true) '' Tt true := by
    rintro _ ⟨y,yS,rfl⟩
    by_cases yM : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
    · rw [linkGlue_of_mem yM]
      exact Or.inl (Or.inr (mem_closedBall_zero_iff.mpr ((mem_ballImage_iff Ψ y).mp yM)))
    · obtain ⟨j,v,hv,t,ht,rfl⟩ := rest y yS yM
      have inT : Φ j (v,t) ∈ Tt j := (col j).tube v hv t ⟨ht.1,by linarith [ht.2]⟩ yM
      rw [EndColumn.glue_of_end col apart flip j yM ((col j).sub inT)]
      cases j
      · exact Or.inl (Or.inl ⟨_,inT,rfl⟩)
      · exact Or.inr ⟨_,inT,rfl⟩
  have hA : ∀ j, linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ ⊆
      linkEv Ψ (q j) g₀ g₁ (δ j) '' Tt j ∪
        linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Oo j))ᶜ := by
    rintro j _ ⟨y,yD,rfl⟩
    by_cases yO : y ∈ interior (Oo j)
    · exact Or.inl ⟨y,(col j).shell ⟨interior_subset yO,yD⟩,rfl⟩
    · exact Or.inr ⟨y,yO,rfl⟩
  have hB : closedBall (0 : Ambient (m+1)) 1 ⊆ linkGlue Ψ q g₀ g₁ δ (Oo true) '' Dp.image := by
    intro x hx
    have xM : Ψ x ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 := ⟨x,hx,rfl⟩
    refine ⟨Ψ x,sup xM,?_⟩
    rw [linkGlue_of_mem xM,Ψ.symm_apply_apply]
  have hT : ∀ j, linkEv Ψ (q j) g₀ g₁ (δ j) '' Tt j ⊆
      linkGlue Ψ q g₀ g₁ δ (Oo true) '' Dp.image ∪
        linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ := by
    rintro j _ ⟨y,yT,rfl⟩
    by_cases yD : y ∈ interior (Dd j)
    · left
      obtain ⟨v,hv,t,ht,rfl,notInt⟩ := (col j).ends y yT yD
      have tI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have inS : Φ j (v,t) ∈ Dp.image := (cols j v hv).2 t tI (by linarith [ht.2])
      refine ⟨_,inS,?_⟩
      by_cases yM : Φ j (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1
      · rw [linkGlue_of_mem yM]
        have t0 : t ≤ 0 := (le_smoothMax_left hε t _).trans (((col j).middle v hv t tI).mp yM)
        exact ((col j).ev_of_id
          ((col j).contactId v hv t ⟨ht.1,t0⟩ ⟨subset_closure yM,notInt⟩)).symm
      · exact EndColumn.glue_of_end col apart flip j yM ((col j).sub yT)
    · exact Or.inr ⟨y,yD,rfl⟩
  have hH : ∀ j, linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Oo j))ᶜ ⊆
      linkEv Ψ (q j) g₀ g₁ (δ j) '' (interior (Dd j))ᶜ := by
    rintro j _ ⟨y,yO,rfl⟩
    exact ⟨y,fun yD => yO ((col j).nested (interior_subset yD)),rfl⟩
  apply Subset.antisymm
  · rintro z ((hz|(hz|hz))|(hz|hz))
    · exact Or.inl (Or.inl (hX hz))
    · rcases hA false hz with h|h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr hz))
    · rcases hA true hz with h|h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hz)
  · rintro z ((((hz|hz)|hz)|(hz|hz))|(hz|hz))
    · rcases hT false hz with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl (hB hz))
    · rcases hT true hz with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (hH false hz)))
    · exact Or.inl (Or.inr (Or.inr hz))
    · exact Or.inr (Or.inl (hH true hz))
    · exact Or.inr (Or.inr hz)

/-- **The union of the closed unit ball, the two everted end materials and
the two everted outer complements is a smooth disk**, given
`DiskSlabUnion m`. -/
theorem EndColumn.exists_body (union : DiskSlabUnion m) (Dm : SmoothDiskEmbedding (m+1))
    (hM : Dm.image = Ψ '' closedBall (0 : Ambient (m+1)) 1)
    (Dk : Bool → SmoothDiskEmbedding (m+1)) (hDk : ∀ j, (Dk j).image = Dd j) :
    ∃ body : SmoothDiskEmbedding (m+1), body.image =
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' Tt false ∪ closedBall (0 : Ambient (m+1)) 1 ∪
        linkEv Ψ (q true) g₀ g₁ (δ true) '' Tt true) ∪
      (linkEv Ψ (q false) g₀ g₁ (δ false) '' (interior (Oo false))ᶜ ∪
        {sphereInv (squeeze (q false) g₀ g₁ (0 : Ambient (m+1)))}) ∪
      (linkEv Ψ (q true) g₀ g₁ (δ true) '' (interior (Oo true))ᶜ ∪
        {sphereInv (squeeze (q true) g₀ g₁ (0 : Ambient (m+1)))}) := by
  obtain ⟨Bp,E,Φb,S,apartE,offBox,-,-,ident⟩ :=
    EndColumn.exists_slab_triple col apart flip Dm hM Dk hDk
  obtain ⟨body,hbody⟩ := disk_union_three union Bp (E false) (E true) (S false) (S true)
    apartE offBox
  exact ⟨body,hbody.trans ident⟩

end Two

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_regular_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_end_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.chart_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.chart_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.chart_mem_end,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_box_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.glue_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.glue_end_cases,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.glue_regularOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.slabPosition,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_slab_triple,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_body] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
