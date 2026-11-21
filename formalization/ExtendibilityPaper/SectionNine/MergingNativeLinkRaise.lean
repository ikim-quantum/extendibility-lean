import ExtendibilityPaper.SectionNine.MergingNativeRecut
import ExtendibilityPaper.SectionNine.MergingNativeLinkExterior

/-!
# The raised middle

A ball middle `Ψ '' closedBall 0 1` with two ends, each seen in a product
collar `Φ j` on `Ambient m × (-η,η)` in which the middle is the region
`smoothMax ε t (W v) ≤ 0` over the ball of radius `R j` (`EndColumn`), is
raised in both collars: there is a smooth disk which contains the middle,
which in each collar is the region below a graph, contains every collar
point of height at most `6β` and no collar point of height above `10β`, and
which has no other new point (`exists_raised_middle`).

The raised middle is the middle followed by four re-cut motions, two in
each collar, each in the collar reflected in its height (`exists_raise`).
The motions are those of `MergingNativeRecutTransfer`; nothing is assumed
about them.

* `ColumnBelow`: in one collar line a set is below a height, contains the
  segment below each of its points, and contains the line below a second
  height.
* `exists_raise`: the motion of one collar. It raises both heights of
  `ColumnBelow` by `5β` and changes no point off the cylinder of the
  collar.
* `EndColumn`: the data of one end.
* `exists_raised_middle`.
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

/-- The differential of a composition of two maps with injective
differentials is injective. -/
theorem linkComp_fderiv_injective {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {f : X → Y} {x : X} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (ig : Injective (fderiv ℝ g (f x)))
    (jf : Injective (fderiv ℝ f x)) : Injective (fderiv ℝ (fun y => g (f y)) x) := by
  have he : fderiv ℝ (fun y => g (f y)) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [he]
  exact ig.comp jf

/-- The smooth maximum is monotone in its first argument. -/
theorem smoothMax_mono_left {ε : ℝ} (hε : 0 < ε) {u u' : ℝ} (h : u ≤ u') (v : ℝ) :
    smoothMax ε u v ≤ smoothMax ε u' v := by
  unfold smoothMax
  have step : (u - v)/ε ≤ (u' - v)/ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have := mul_le_mul_of_nonneg_left (monotone_softPlus step) hε.le
  linarith

variable {m : ℕ}

/-- In the collar line of `v` the set `S` is below the height `a₀`, contains
the segment below each of its points, and contains the line below the
height `a₁`. -/
def ColumnBelow (Φ : Ambient m × ℝ → Ambient (m+1)) (η : ℝ) (S : Set (Ambient (m+1)))
    (v : Ambient m) (a₀ a₁ : ℝ) : Prop :=
  (∀ t ∈ Ioo (-η) η, Φ (v,t) ∈ S → t ≤ a₀ ∧ ∀ t' ∈ Ioo (-η) η, t' ≤ t → Φ (v,t') ∈ S) ∧
    ∀ t ∈ Ioo (-η) η, t ≤ a₁ → Φ (v,t) ∈ S

/-- **The raising motion of one collar.** A map of the ambient space which
sends smooth disks to smooth disks, changes no set off the cylinder of
radius `R` when the set misses the annular part of the collar, and raises by
`5β` every set which is below a graph in the collar lines over the ball of
radius `R`. -/
theorem exists_raise {Φ : Ambient m × ℝ → Ambient (m+1)} {β η R R' : ℝ}
    (smooth : ContDiff ℝ ∞ Φ) (injOn : InjOn Φ (univ ×ˢ Ioo (-η) η))
    (immersion : ∀ v, ∀ t ∈ Ioo (-η) η, Injective (fderiv ℝ Φ (v,t)))
    (hβ : 0 < β) (hη : 20*β < η) (hR : 0 < R) (hR' : R < R') :
    ∃ Θ : Ambient (m+1) → Ambient (m+1),
      (∀ D : SmoothDiskEmbedding (m+1), ∃ D' : SmoothDiskEmbedding (m+1),
        D'.image = Θ '' D.image) ∧
      (∀ S : Set (Ambient (m+1)),
        (∀ v : Ambient m, R < ‖v‖ → ‖v‖ ≤ R' → ∀ t ∈ Icc (-(20*β)) (20*β), Φ (v,t) ∉ S) →
        ∀ y, y ∉ Φ '' (closedBall (0 : Ambient m) R ×ˢ Icc (-(20*β)) (20*β)) →
          (y ∈ Θ '' S ↔ y ∈ S)) ∧
      (∀ (S : Set (Ambient (m+1))) (v : Ambient m) (a₀ a₁ : ℝ), ‖v‖ ≤ R →
        a₁ ∈ Icc (-(8*β)) (8*β) → ColumnBelow Φ η S v a₀ a₁ →
        ColumnBelow Φ η (Θ '' S) v (a₀ + 5*β) (a₁ + 5*β) ∧
          ∀ t ∈ Ioo (-η) η, Φ (v,t) ∈ S → Φ (v,t) ∈ Θ '' S) ∧
      ∀ (S : Set (Ambient (m+1))) (v : Ambient m), ‖v‖ ≤ R → ∀ τ ∈ Ioo (-η) η,
        (Φ (v,τ) ∈ Θ '' S ↔ ∃ t' ∈ Ioo (-η) η,
          t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ Φ (v,-t') ∈ S) := by
  classical
  let Φr : Ambient m × ℝ → Ambient (m+1) := fun p => Φ (p.1,-p.2)
  have flipS : ContDiff ℝ ∞ (fun p : Ambient m × ℝ => ((p.1,-p.2) : Ambient m × ℝ)) :=
    contDiff_fst.prodMk contDiff_snd.neg
  have hΦr : ContDiff ℝ ∞ Φr := smooth.comp flipS
  have negI : ∀ {t : ℝ}, t ∈ Ioo (-η) η → -t ∈ Ioo (-η) η := fun h =>
    ⟨by linarith [h.2],by linarith [h.1]⟩
  have injr : InjOn Φr (univ ×ˢ Ioo (-η) η) := by
    rintro ⟨v,t⟩ ⟨-,ht⟩ ⟨v',t'⟩ ⟨-,ht'⟩ eq
    have same := injOn (show ((v,-t) : Ambient m × ℝ) ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η from
      ⟨trivial,negI ht⟩) (show ((v',-t') : Ambient m × ℝ) ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η
      from ⟨trivial,negI ht'⟩) eq
    have e1 : v = v' := congrArg Prod.fst same
    have e2 : -t = -t' := congrArg Prod.snd same
    rw [e1,neg_injective e2]
  have immr : ∀ p ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η, Injective (fderiv ℝ Φr p) := by
    rintro ⟨v,t⟩ ⟨-,ht⟩
    apply linkComp_fderiv_injective (g := Φ)
      (f := fun p : Ambient m × ℝ => ((p.1,-p.2) : Ambient m × ℝ))
    · exact (smooth.differentiable (by simp)) _
    · exact (flipS.differentiable (by simp)) _
    · exact immersion v (-t) (negI ht)
    · exact injective_fderiv_of_leftInverse
        (g := fun p : Ambient m × ℝ => ((p.1,-p.2) : Ambient m × ℝ))
        ((flipS.differentiable (by simp)) _) ((flipS.differentiable (by simp)) _)
        (Eventually.of_forall fun z => by simp)
  have hfin : Module.finrank ℝ (Ambient m × ℝ) = Module.finrank ℝ (Ambient (m+1)) := by
    simp [Ambient]
  obtain ⟨e,hes,val,hesm,heism⟩ := CutUndo.exists_chart_of_injOn_immersion hfin hΦr
    (isOpen_univ.prod isOpen_Ioo) injr immr
  let w : ContDiffBump (0 : Ambient m) := ⟨R,R',hR,hR'⟩
  have coe : (e : Ambient m × ℝ → Ambient (m+1)) = Φr := funext val
  have P : RecutData e (w : Ambient m → ℝ) (8*β) (3*β) (5*β) η R R' :=
    { src := hes
      se := hesm
      si := heism
      immersion := fun p hp => by
        rw [coe]
        rw [hes] at hp
        exact immr p hp
      hw := by positivity
      hk := by positivity
      hη := by linarith
      hℓ := by positivity
      hℓw := by linarith
      sν := w.contDiff
      ν0 := fun v => w.nonneg
      ν1 := fun v => w.le_one
      one := fun v hv => w.one_of_mem_closedBall (by
        rw [mem_closedBall,dist_zero_right]
        exact hv)
      zero := fun v hv => w.zero_of_le_dist (by
        rw [dist_zero_right]
        exact hv) }
  have ksum : 8*β + 4*(3*β) = 20*β := by ring
  have eΦ : ∀ (v : Ambient m) (t : ℝ), e (v,t) = Φ (v,-t) := fun v t => val (v,t)
  have cyl : e '' (closedBall (0 : Ambient m) R ×ˢ Icc (-(20*β)) (20*β)) =
      Φ '' (closedBall (0 : Ambient m) R ×ˢ Icc (-(20*β)) (20*β)) := by
    ext y
    constructor
    · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      exact ⟨(v,-t),⟨hv,⟨by linarith [ht.2],by linarith [ht.1]⟩⟩,(eΦ v t).symm⟩
    · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      refine ⟨(v,-t),⟨hv,⟨by linarith [ht.2],by linarith [ht.1]⟩⟩,?_⟩
      rw [eΦ,neg_neg]
  refine ⟨recutMotion e (w : Ambient m → ℝ) (8*β) (3*β) (5*β),?_,?_,?_,?_⟩
  · intro D
    obtain ⟨D',hD'⟩ := exists_disk_comp D (recutMotion e (w : Ambient m → ℝ) (8*β) (3*β) (5*β))
      (fun y _ => P.contDiffAt y) (fun y _ => P.regular y) P.injective.injOn
    exact ⟨D',disk_comp_image hD'⟩
  · intro S ann y hy
    have key := P.mem_image_off Sᶜ (y := y) (fun v h1 h2 t ht => by
        rw [ksum] at ht
        rw [eΦ]
        exact ann v h1 h2 (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩) (by
        rw [ksum,cyl]
        exact hy)
    rw [image_compl_eq P.bijective] at key
    exact not_iff_not.mp key
  · intro S v a₀ a₁ hv ha₁ col
    have hw : (0:ℝ) < 3*β := by positivity
    have hk : (0:ℝ) ≤ 8*β := by positivity
    have hℓ : (0:ℝ) ≤ 5*β := by positivity
    have hℓw : 5*β ≤ 7/4*(3*β) := by linarith
    have mono := recutShift_strictMono (k := 8*β) hw hℓ hℓw (θ := 1) zero_le_one le_rfl
    have char : ∀ τ ∈ Ioo (-η) η,
        (Φ (v,τ) ∈ recutMotion e (w : Ambient m → ℝ) (8*β) (3*β) (5*β) '' S ↔
          ∃ t' ∈ Ioo (-η) η, t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ Φ (v,-t') ∈ S) := by
      intro τ hτ
      have h := P.mem_image_column S hv (negI hτ)
      rw [eΦ v (-τ),neg_neg] at h
      rw [h]
      constructor
      · rintro ⟨t',ht',eq,hS⟩
        exact ⟨t',ht',eq,by rw [← eΦ]; exact hS⟩
      · rintro ⟨t',ht',eq,hS⟩
        exact ⟨t',ht',eq,by rw [eΦ]; exact hS⟩
    have solve : ∀ τ ∈ Ioo (-η) η, ∃ t' ∈ Ioo (-η) η, -τ ≤ t' ∧
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ := by
      intro τ hτ
      obtain ⟨t',lo,hi,eq⟩ := exists_recutShift_eq (k := 8*β) hw hk hℓ (θ := 1) zero_le_one le_rfl
        (-τ)
      rw [one_mul] at eq
      refine ⟨t',⟨by linarith [hτ.2],?_⟩,lo,eq⟩
      by_cases big : 8*β + 4*(3*β) ≤ t'
      · rw [recutDrop_of_ge hw hk big,sub_zero] at eq
        rw [eq]
        linarith [hτ.1]
      · linarith [not_le.mp big]
    have shiftLe : ∀ {t₁ t₂ : ℝ}, t₁ - recutDrop (8*β) (3*β) (5*β) t₁ ≤
        t₂ - recutDrop (8*β) (3*β) (5*β) t₂ → t₁ ≤ t₂ := by
      intro t₁ t₂ h
      by_contra lt
      have := mono (not_le.mp lt)
      simp only [one_mul] at this
      linarith
    obtain ⟨down,full⟩ := col
    refine ⟨⟨fun τ hτ mem => ?_,fun τ hτ le => ?_⟩,fun τ hτ mem => ?_⟩
    · obtain ⟨t',ht',eq,hS⟩ := (char τ hτ).mp mem
      obtain ⟨top,below⟩ := down (-t') (negI ht') hS
      refine ⟨?_,fun τ₂ hτ₂ le₂ => ?_⟩
      · have := recutDrop_le (k := 8*β) (w := 3*β) hℓ t'
        linarith
      · obtain ⟨t₂,ht₂,-,eq₂⟩ := solve τ₂ hτ₂
        have order : t' ≤ t₂ := shiftLe (by rw [eq,eq₂]; linarith)
        exact (char τ₂ hτ₂).mpr ⟨t₂,ht₂,eq₂,below (-t₂) (negI ht₂) (by linarith)⟩
    · obtain ⟨t₂,ht₂,-,eq₂⟩ := solve τ hτ
      have plateau : recutDrop (8*β) (3*β) (5*β) (-a₁) = 5*β :=
        recutDrop_of_mem hw (by linarith [ha₁.2]) (by linarith [ha₁.1])
      have order : -a₁ ≤ t₂ := shiftLe (by rw [eq₂,plateau]; linarith)
      exact (char τ hτ).mpr ⟨t₂,ht₂,eq₂,full (-t₂) (negI ht₂) (by linarith)⟩
    · obtain ⟨t₂,ht₂,lo,eq₂⟩ := solve τ hτ
      exact (char τ hτ).mpr ⟨t₂,ht₂,eq₂,(down τ hτ mem).2 (-t₂) (negI ht₂) (by linarith)⟩
  · intro S v hv τ hτ
    have h := P.mem_image_column S hv (negI hτ)
    rw [eΦ v (-τ),neg_neg] at h
    rw [h]
    constructor
    · rintro ⟨t',ht',eq,hS⟩
      exact ⟨t',ht',eq,by rw [← eΦ]; exact hS⟩
    · rintro ⟨t',ht',eq,hS⟩
      exact ⟨t',ht',eq,by rw [eΦ]; exact hS⟩

/-- **The data of one end over a ball middle.** The middle is
`Ψ '' closedBall 0 1`; the end has the outer set `Oj`, the filling `Dj` and
the material `Tj`; the eversion has the parameters `q g₀ g₁ δ`; `Φ` is a
product collar of height `η` across the cut, in which the middle and the
filling are the two rounded regions of the wall function `W` over the ball
of radius `R`, and the annular part up to the radius `R'` is in the
filling. -/
structure EndColumn (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : Ambient (m+1)) (g₀ g₁ δ : ℝ)
    (Oj Dj Tj : Set (Ambient (m+1))) (Φ : Ambient m × ℝ → Ambient (m+1))
    (β ε η R R' : ℝ) (W : Ambient m → ℝ) : Prop where
  params : EvertParams q g₀ g₁ δ
  hβ : 0 < β
  hε : 0 < ε
  hεβ : ε ≤ 4*β
  hη : 20*β < η
  hR : 0 < R
  hR' : R < R'
  smooth : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ (univ ×ˢ Ioo (-η) η)
  immersion : ∀ v, ∀ t ∈ Ioo (-η) η, Injective (fderiv ℝ Φ (v,t))
  wall : ∀ v, ‖v‖ ≤ R → W v ≤ 0
  /-- The middle in the collar. -/
  middle : ∀ v, ‖v‖ ≤ R → ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 ↔ smoothMax ε t (W v) ≤ 0)
  /-- The interior of the filling in the collar. -/
  filling : ∀ v, ‖v‖ ≤ R → ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ interior Dj ↔ 0 < smoothMax ε (-t) (W v))
  /-- Past the wall the collar is in the filling and off the middle. -/
  annulus : ∀ v, R < ‖v‖ → ‖v‖ ≤ R' → ∀ t ∈ Icc (-(20*β)) (20*β),
    Φ (v,t) ∈ interior Dj ∧ Φ (v,t) ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1
  outer : ∀ v, ‖v‖ ≤ R → ∀ t ∈ Ioo (-η) η, Φ (v,t) ∈ Oj
  /-- The boundary of the middle in the collar, from the depth `ε` under the
  cut, is in the identity region of the eversion. -/
  contactId : ∀ v, ‖v‖ ≤ R → ∀ t ∈ Icc (-ε) 0,
    Φ (v,t) ∈ frontier (Ψ '' closedBall (0 : Ambient (m+1)) 1) →
      Ψ.symm (Φ (v,t)) ∈ evertId q g₁ δ
  /-- A point off the interior of the filling which the push does not send
  out of the closed ball is a point of the flat face. -/
  unit : ∀ y, y ∉ interior Dj → ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖ ≤ 1 →
    ∃ v, ‖v‖ ≤ R ∧ Φ (v,0) = y ∧ Ψ.symm y ∈ evertId q g₁ δ ∧ ‖Ψ.symm y‖ = 1
  inner : ∃ y ∈ interior Dj, ‖pushOut q g₀ g₁ δ (Ψ.symm y)‖ < 1
  /-- The material of the end in the interior of the filling is in the
  collar, within `ε` of the cut, off the interior of the middle. -/
  ends : ∀ y ∈ Tj, y ∈ interior Dj → ∃ v, ‖v‖ ≤ R ∧ ∃ t ∈ Icc (-ε) ε, Φ (v,t) = y ∧
    y ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1)
  /-- The collar off the middle, from the depth `ε` under the cut, is
  material of the end. -/
  tube : ∀ v, ‖v‖ ≤ R → ∀ t ∈ Ioo (-ε) η,
    Φ (v,t) ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 → Φ (v,t) ∈ Tj
  shell : Oj \ interior Dj ⊆ Tj
  sub : Tj ⊆ Oj
  nested : Dj ⊆ interior Oj

section Raised
variable {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {q : Bool → Ambient (m+1)} {g₀ g₁ : ℝ}
  {δ : Bool → ℝ} {Oo Dd Tt : Bool → Set (Ambient (m+1))}
  {Φ : Bool → Ambient m × ℝ → Ambient (m+1)} {β ε η : ℝ} {R R' : Bool → ℝ}
  {W : Bool → Ambient m → ℝ}
  (col : ∀ j, EndColumn Ψ (q j) g₀ g₁ (δ j) (Oo j) (Dd j) (Tt j) (Φ j) β ε η (R j) (R' j) (W j))
  (apart : Disjoint (Oo false) (Oo true))
include col apart

/-- The two outer sets are disjoint, for either order. -/
theorem EndColumn.outer_disjoint (j : Bool) : Disjoint (Oo j) (Oo (!j)) := by
  cases j
  · exact apart
  · exact apart.symm

/-- The whole collar up to the radius `R'`, of height `20β`, is in the outer
set. -/
theorem EndColumn.box_outer (j : Bool) {v : Ambient m} (hv : ‖v‖ ≤ R' j) {t : ℝ}
    (ht : t ∈ Icc (-(20*β)) (20*β)) : Φ j (v,t) ∈ Oo j := by
  have hη := (col j).hη
  by_cases far : R j < ‖v‖
  · exact interior_subset ((col j).nested (interior_subset ((col j).annulus v far hv t ht).1))
  · exact (col j).outer v (not_lt.mp far) t ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- One step of the raising: the motion of end `j` raises the column of end
`j` and changes nothing else. -/
theorem EndColumn.raise_step (j : Bool) (D : SmoothDiskEmbedding (m+1)) {a₀ a₁ c₀ c₁ : ℝ}
    (sup : Ψ '' closedBall (0 : Ambient (m+1)) 1 ⊆ D.image)
    (rest : ∀ y ∈ D.image, y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
      ∃ k v, ‖v‖ ≤ R k ∧ ∃ t ∈ Icc (-(20*β)) (20*β), Φ k (v,t) = y)
    (own : ∀ v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η D.image v a₀ a₁)
    (ownAnn : ∀ v, R j < ‖v‖ → ‖v‖ ≤ R' j → ∀ t ∈ Icc (-(20*β)) (20*β), Φ j (v,t) ∉ D.image)
    (other : ∀ v, ‖v‖ ≤ R (!j) → ColumnBelow (Φ (!j)) η D.image v c₀ c₁)
    (otherAnn : ∀ v, R (!j) < ‖v‖ → ‖v‖ ≤ R' (!j) → ∀ t ∈ Icc (-(20*β)) (20*β),
      Φ (!j) (v,t) ∉ D.image)
    (ha₁ : a₁ ∈ Icc (-(8*β)) (8*β)) :
    ∃ D' : SmoothDiskEmbedding (m+1),
      Ψ '' closedBall (0 : Ambient (m+1)) 1 ⊆ D'.image ∧
      (∀ y ∈ D'.image, y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
        ∃ k v, ‖v‖ ≤ R k ∧ ∃ t ∈ Icc (-(20*β)) (20*β), Φ k (v,t) = y) ∧
      (∀ v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η D'.image v (a₀ + 5*β) (a₁ + 5*β)) ∧
      (∀ v, R j < ‖v‖ → ‖v‖ ≤ R' j → ∀ t ∈ Icc (-(20*β)) (20*β), Φ j (v,t) ∉ D'.image) ∧
      (∀ v, ‖v‖ ≤ R (!j) → ColumnBelow (Φ (!j)) η D'.image v c₀ c₁) ∧
      (∀ v, R (!j) < ‖v‖ → ‖v‖ ≤ R' (!j) → ∀ t ∈ Icc (-(20*β)) (20*β),
        Φ (!j) (v,t) ∉ D'.image) ∧
      (∀ v, ‖v‖ ≤ R j → ∀ τ ∈ Ioo (-η) η, (Φ j (v,τ) ∈ D'.image ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ Φ j (v,-t') ∈ D.image)) ∧
      (∀ v, ‖v‖ ≤ R (!j) → ∀ t ∈ Ioo (-η) η,
        (Φ (!j) (v,t) ∈ D'.image ↔ Φ (!j) (v,t) ∈ D.image)) := by
  have hη := (col j).hη
  have hβ := (col j).hβ
  obtain ⟨Θ,disk,off,column,char⟩ := exists_raise (col j).smooth (col j).injOn (col j).immersion
    (col j).hβ (col j).hη (col j).hR (col j).hR'
  obtain ⟨D',hD'⟩ := disk D
  have wide : ∀ {t : ℝ}, t ∈ Icc (-(20*β)) (20*β) → t ∈ Ioo (-η) η := fun h =>
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have same : ∀ y, y ∉ Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-(20*β)) (20*β)) →
      (y ∈ D'.image ↔ y ∈ D.image) := by
    intro y hy
    rw [hD']
    exact off D.image ownAnn y hy
  have boxIn : Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-(20*β)) (20*β)) ⊆ Oo j := by
    rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    exact (col j).outer v (mem_closedBall_zero_iff.mp hv) t (wide ht)
  have offOther : ∀ y ∈ Oo (!j), (y ∈ D'.image ↔ y ∈ D.image) := fun y hy =>
    same y fun hbox => disjoint_left.mp (EndColumn.outer_disjoint col apart j) (boxIn hbox) hy
  have otherOuter : ∀ v, ‖v‖ ≤ R (!j) → ∀ t ∈ Ioo (-η) η, Φ (!j) (v,t) ∈ Oo (!j) :=
    fun v hv t ht => (col (!j)).outer v hv t ht
  refine ⟨D',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    by_cases box : y ∈ Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-(20*β)) (20*β))
    · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := box
      rw [hD']
      exact (column D.image v a₀ a₁ (mem_closedBall_zero_iff.mp hv) ha₁
        (own v (mem_closedBall_zero_iff.mp hv))).2 t (wide ht) (sup hy)
    · exact (same y box).mpr (sup hy)
  · intro y hy out
    by_cases box : y ∈ Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-(20*β)) (20*β))
    · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := box
      exact ⟨j,v,mem_closedBall_zero_iff.mp hv,t,ht,rfl⟩
    · exact rest y ((same y box).mp hy) out
  · intro v hv
    rw [hD']
    exact (column D.image v a₀ a₁ hv ha₁ (own v hv)).1
  · intro v far near t ht mem
    have out : Φ j (v,t) ∉ Φ j '' (closedBall (0 : Ambient m) (R j) ×ˢ Icc (-(20*β)) (20*β)) := by
      rintro ⟨⟨v',t'⟩,⟨hv',ht'⟩,eq⟩
      have pair := (col j).injOn (show ((v',t') : Ambient m × ℝ) ∈
          (univ : Set (Ambient m)) ×ˢ Ioo (-η) η from ⟨trivial,wide ht'⟩)
        (show ((v,t) : Ambient m × ℝ) ∈ (univ : Set (Ambient m)) ×ˢ Ioo (-η) η from
          ⟨trivial,wide ht⟩) eq
      have ev : v' = v := congrArg Prod.fst pair
      rw [ev] at hv'
      linarith [mem_closedBall_zero_iff.mp hv']
    exact ownAnn v far near t ht ((same _ out).mp mem)
  · intro v hv
    obtain ⟨down,full⟩ := other v hv
    refine ⟨fun t ht mem => ?_,fun t ht le => ?_⟩
    · obtain ⟨top,below⟩ := down t ht ((offOther _ (otherOuter v hv t ht)).mp mem)
      exact ⟨top,fun t' ht' le' => (offOther _ (otherOuter v hv t' ht')).mpr (below t' ht' le')⟩
    · exact (offOther _ (otherOuter v hv t ht)).mpr (full t ht le)
  · intro v far near t ht mem
    have inO : Φ (!j) (v,t) ∈ Oo (!j) :=
      EndColumn.box_outer col apart (!j) near ht
    exact otherAnn v far near t ht ((offOther _ inO).mp mem)
  · intro v hv τ hτ
    rw [hD']
    exact char D.image v hv τ hτ
  · exact fun v hv t ht => offOther _ (otherOuter v hv t ht)

/-- **The raised middle.** A smooth disk which contains the middle, is below
a graph in both collars, contains every collar point of height at most `6β`
and no collar point of height above `10β`, misses the annular parts of both
collars, and whose other points are collar points of height in
`(-ε,10β]`. -/
theorem EndColumn.exists_raised_middle (Dm : SmoothDiskEmbedding (m+1))
    (hM : Dm.image = Ψ '' closedBall (0 : Ambient (m+1)) 1) :
    ∃ Dp : SmoothDiskEmbedding (m+1),
      Ψ '' closedBall (0 : Ambient (m+1)) 1 ⊆ Dp.image ∧
      (∀ y ∈ Dp.image, y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
        ∃ j v, ‖v‖ ≤ R j ∧ ∃ t ∈ Ioc (-ε) (10*β), Φ j (v,t) = y) ∧
      (∀ j v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η Dp.image v (10*β) (6*β)) ∧
      (∀ j v, R j < ‖v‖ → ‖v‖ ≤ R' j → ∀ t ∈ Icc (-(20*β)) (20*β),
        Φ j (v,t) ∉ Dp.image) ∧
      (∀ j v, ‖v‖ ≤ R j → ∀ τ ∈ Ioo (-η) η, (Φ j (v,τ) ∈ Dp.image ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ ∃ t'' ∈ Ioo (-η) η,
          t'' - recutDrop (8*β) (3*β) (5*β) t'' = t' ∧ smoothMax ε (-t'') (W j v) ≤ 0)) := by
  have hβ := (col false).hβ
  have hε := (col false).hε
  have hεβ := (col false).hεβ
  have hη := (col false).hη
  -- the middle itself
  have start : ∀ j v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η Dm.image v 0 (-(4*β)) := by
    intro j v hv
    rw [hM]
    refine ⟨fun t ht mem => ?_,fun t ht le => ?_⟩
    · have neg := ((col j).middle v hv t ht).mp mem
      refine ⟨(le_smoothMax_left hε t _).trans neg,fun t' ht' le' => ?_⟩
      exact ((col j).middle v hv t' ht').mpr ((smoothMax_mono_left hε le' _).trans neg)
    · exact ((col j).middle v hv t ht).mpr
        (CutReassembly.smoothMax_nonpos_of_deep hε (by linarith) ((col j).wall v hv)
          (Or.inl (by linarith)))
  have startAnn : ∀ j v, R j < ‖v‖ → ‖v‖ ≤ R' j → ∀ t ∈ Icc (-(20*β)) (20*β),
      Φ j (v,t) ∉ Dm.image := by
    intro j v far near t ht
    rw [hM]
    exact ((col j).annulus v far near t ht).2
  have startRest : ∀ y ∈ Dm.image, y ∉ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
      ∃ k v, ‖v‖ ≤ R k ∧ ∃ t ∈ Icc (-(20*β)) (20*β), Φ k (v,t) = y := by
    intro y hy out
    rw [hM] at hy
    exact (out hy).elim
  obtain ⟨D₁,sup₁,rest₁,own₁,ann₁,other₁,oann₁,char₁,same₁⟩ := EndColumn.raise_step col apart false Dm
    hM.ge startRest (start false) (startAnn false) (start true) (startAnn true)
    ⟨by linarith,by linarith⟩
  obtain ⟨D₂,sup₂,rest₂,own₂,ann₂,other₂,oann₂,char₂,same₂⟩ := EndColumn.raise_step col apart false D₁
    sup₁ rest₁ own₁ ann₁ other₁ oann₁ ⟨by linarith,by linarith⟩
  obtain ⟨D₃,sup₃,rest₃,own₃,ann₃,other₃,oann₃,char₃,same₃⟩ := EndColumn.raise_step col apart true D₂
    sup₂ rest₂ other₂ oann₂ own₂ ann₂ ⟨by linarith,by linarith⟩
  obtain ⟨D₄,sup₄,rest₄,own₄,ann₄,other₄,oann₄,char₄,same₄⟩ := EndColumn.raise_step col apart true D₃
    sup₃ rest₃ own₃ ann₃ other₃ oann₃ ⟨by linarith,by linarith⟩
  have e₀ : (0:ℝ) + 5*β + 5*β = 10*β := by ring
  have e₁ : -(4*β) + 5*β + 5*β = 6*β := by ring
  rw [e₀,e₁] at own₄ other₄
  have cols : ∀ j v, ‖v‖ ≤ R j → ColumnBelow (Φ j) η D₄.image v (10*β) (6*β) := by
    intro j
    cases j
    · exact other₄
    · exact own₄
  have negI : ∀ {t : ℝ}, t ∈ Ioo (-η) η → -t ∈ Ioo (-η) η := fun h =>
    ⟨by linarith [h.2],by linarith [h.1]⟩
  have two : ∀ (j : Bool) (v : Ambient m) (A B C : Set (Ambient (m+1))),
      (∀ τ ∈ Ioo (-η) η, (Φ j (v,τ) ∈ C ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ Φ j (v,-t') ∈ B)) →
      (∀ τ ∈ Ioo (-η) η, (Φ j (v,τ) ∈ B ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ Φ j (v,-t') ∈ A)) →
      (∀ t ∈ Ioo (-η) η, (Φ j (v,t) ∈ A ↔ smoothMax ε t (W j v) ≤ 0)) →
      ∀ τ ∈ Ioo (-η) η, (Φ j (v,τ) ∈ C ↔ ∃ t' ∈ Ioo (-η) η,
        t' - recutDrop (8*β) (3*β) (5*β) t' = -τ ∧ ∃ t'' ∈ Ioo (-η) η,
          t'' - recutDrop (8*β) (3*β) (5*β) t'' = t' ∧ smoothMax ε (-t'') (W j v) ≤ 0) := by
    intro j v A B C hC hB hA τ hτ
    rw [hC τ hτ]
    constructor
    · rintro ⟨t',ht',eq,mem⟩
      obtain ⟨t'',ht'',eq'',mem''⟩ := (hB (-t') (negI ht')).mp mem
      rw [neg_neg] at eq''
      exact ⟨t',ht',eq,t'',ht'',eq'',(hA (-t'') (negI ht'')).mp mem''⟩
    · rintro ⟨t',ht',eq,t'',ht'',eq'',le⟩
      refine ⟨t',ht',eq,(hB (-t') (negI ht')).mpr ⟨t'',ht'',?_,(hA (-t'') (negI ht'')).mpr le⟩⟩
      rw [neg_neg]
      exact eq''
  have startP : ∀ j v, ‖v‖ ≤ R j → ∀ t ∈ Ioo (-η) η,
      (Φ j (v,t) ∈ Dm.image ↔ smoothMax ε t (W j v) ≤ 0) := by
    intro j v hv t ht
    rw [hM]
    exact (col j).middle v hv t ht
  refine ⟨D₄,sup₄,?_,cols,?_,?_⟩
  · intro y hy out
    obtain ⟨j,v,hv,t,ht,rfl⟩ := rest₄ y hy out
    have tI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨j,v,hv,t,⟨?_,((cols j v hv).1 t tI hy).1⟩,rfl⟩
    by_contra low
    exact out (((col j).middle v hv t tI).mpr
      (CutReassembly.smoothMax_nonpos_of_deep hε (by linarith [not_lt.mp low])
        ((col j).wall v hv) (Or.inl (not_lt.mp low))))
  · intro j
    cases j
    · exact oann₄
    · exact ann₄
  · intro j
    cases j
    · intro v hv τ hτ
      exact (same₄ v hv τ hτ).trans ((same₃ v hv τ hτ).trans
        (two false v Dm.image D₁.image D₂.image (char₂ v hv) (char₁ v hv)
          (startP false v hv) τ hτ))
    · intro v hv τ hτ
      refine two true v D₂.image D₃.image D₄.image (char₄ v hv) (char₃ v hv) ?_ τ hτ
      intro t ht
      exact (same₂ v hv t ht).trans ((same₁ v hv t ht).trans (startP true v hv t ht))

end Raised

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.linkComp_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smoothMax_mono_left,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_raise,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.outer_disjoint,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.box_outer,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.raise_step,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndColumn.exists_raised_middle] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
