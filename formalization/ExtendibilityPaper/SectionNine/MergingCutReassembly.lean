import ExtendibilityPaper.SectionNine.MergingFullCutCollar
import ExtendibilityPaper.SectionNine.MergingEndRoundingComparison
import ExtendibilityPaper.SectionNine.MergingCutReassemblyPlanar

/-!
# Pushed faces and the product cylinder across a rounded cut

The rounded middle and a rounded end of the merging tube do not fill the
original material: a strip at the cutting rim is on neither. This module
passes back across that strip inside the whole-disk product collar of the
cut.

* `exists_uniform_cut_collars`: the cap-side slices of the tube near the cut
  do not depend on the smoothing parameter `c`, so one collar map and one
  width serve every `c`. The smoothing width `c·b` may therefore be chosen
  below the collar width after the collar is fixed
  (`exists_collars_wider_than_smoothing`). No collar wider than the smoothing
  width is assumed anywhere else.
* `MiddleDefect`, `EndDefect`: the only information used about a rounding.
  Its defect is over the cap, on the correct side of the cut, within a
  stated height of it. The `lost` fields of the two rounding comparisons
  have this form with height `2·c·b`.
* `CutCollar.middle_deep`, `CutCollar.end_deep`: every slice of the collar
  at depth at least that height is entirely in the rounded piece. These are
  the pushed faces; each is the full regular slice of the collar.
* `CutCollar.face`: a slice is a smooth injective immersion of the whole
  hyperplane, in the ordinary sense, restricted to the closed ball.
* `CutCollar.cylinder`: the collar between two slices is a compact subset of
  the original tube with its lateral boundary on the unrounded wall.
* `middle_defect_subset`, `CutCollar.end_defect_subset`: the two missing
  strips are inside the open cylinder.
* `CutCollar.mem_tube_iff`: over the cap the tube is exactly the closed ball
  in the collar chart at every height. The boundary of the tube is ordinary
  there; the corners are only those cut by the two slices.

The rounded pieces are used only through the defect statements. No formula
for a rounding inside the strip and no uniqueness of a rounding is used.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-! ### Uniformity in the smoothing width -/

/-- The cap-side slices of the rounded tube near the cut are the same for
all smoothing parameters. -/
theorem cut_slice_indep {b c c' : ℝ} (H : TubeData F i ν s b c) (H' : TubeData F i ν s b c')
    (j : Bool) {τ : ℝ} (hτ : |τ| ≤ b/32) :
    (F.outerBoundaryMap ν hs tube (7*b/16 + τ) '' cap i j) ∩ roundedTubeBody F i ν hs tube b c =
      (F.outerBoundaryMap ν hs tube (7*b/16 + τ) '' cap i j) ∩
        roundedTubeBody F i ν hs tube b c' := by
  ext x
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hT⟩
    exact ⟨⟨q,hq,rfl⟩,(cut_slice_point F i ν hs tube H' j hq hτ).mpr
      ((cut_slice_point F i ν hs tube H j hq hτ).mp hT)⟩
  · rintro ⟨⟨q,hq,rfl⟩,hT⟩
    exact ⟨⟨q,hq,rfl⟩,(cut_slice_point F i ν hs tube H j hq hτ).mpr
      ((cut_slice_point F i ν hs tube H' j hq hτ).mp hT)⟩

/-- A collar of width at most `b/32` for one smoothing parameter is a collar
for every smoothing parameter, with the same map. -/
theorem CutCollar.change_smoothing {b c c' η R : ℝ} {j : Bool}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c η R Φ) (H : TubeData F i ν s b c)
    (H' : TubeData F i ν s b c') (hη : η ≤ b/32) : CutCollar F i ν hs tube j b c' η R Φ := by
  have strip : ∀ t ∈ Ioo (-η) η, |t| ≤ b/32 := fun t ht => (abs_lt.mpr ht).le.trans hη
  have slice : ∀ t ∈ Ioo (-η) η, Φ '' (closedBall 0 R ×ˢ {t}) =
      (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩
        roundedTubeBody F i ν hs tube b c' :=
    fun t ht => (C.slice t ht).trans (cut_slice_indep F i ν hs tube H H' j (strip t ht))
  have old : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
      Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c := by
    intro v hv t ht
    have mem : Φ (v,t) ∈ Φ '' (closedBall 0 R ×ˢ {t}) := ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    rw [C.slice t ht] at mem
    exact mem.2
  have new : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
      Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c' := by
    intro v hv t ht
    have mem : Φ (v,t) ∈ Φ '' (closedBall 0 R ×ˢ {t}) := ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    rw [slice t ht] at mem
    exact mem.2
  exact ⟨C.smooth,C.injOn,C.immersion,C.height,slice,C.wall,
    fun v hv t ht => ⟨fun h => (C.middle v hv t ht).mp ⟨old v hv t ht,h.2⟩,
      fun h => ⟨new v hv t ht,((C.middle v hv t ht).mpr h).2⟩⟩,
    fun v hv t ht => ⟨fun h => (C.ends v hv t ht).mp ⟨old v hv t ht,h.2⟩,
      fun h => ⟨new v hv t ht,((C.ends v hv t ht).mpr h).2⟩⟩⟩

/-- **One collar for all smoothing widths.** The width, the radii and the
collar maps of both cuts are chosen before the smoothing parameter. -/
theorem exists_uniform_cut_collars {b c : ℝ} (H : TubeData F i ν s b c) :
    ∃ η > 0, η ≤ b/32 ∧ ∀ j : Bool, ∃ R > 0,
      ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
        ∀ c' : ℝ, TubeData F i ν s b c' → CutCollar F i ν hs tube j b c' η R Φ := by
  obtain ⟨η,hη,all⟩ := exists_full_cut_collars F i ν hs tube H
  have hb := H.hb
  refine ⟨min η (b/32),lt_min hη (by positivity),min_le_right _ _,fun j => ?_⟩
  obtain ⟨R,hR,Φ,C⟩ := all j
  exact ⟨R,hR,Φ,fun c' H' => CutCollar.change_smoothing F i ν hs tube
    (C.mono F i ν hs tube (min_le_left _ _)) H H' (min_le_right _ _)⟩

/-- **The smoothing can be made thinner than the collar.** There are a
collar width and a threshold such that every smoothing parameter below the
threshold has the standing data, the collars of both cuts, and a rounding
strip `2·c·b` of at most half the collar width. -/
theorem exists_collars_wider_than_smoothing {b c : ℝ} (H : TubeData F i ν s b c) :
    ∃ η > 0, η ≤ b/32 ∧ ∃ c₀ > 0, c₀ ≤ 1/128 ∧
      ∀ j : Bool, ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
        ∀ c' : ℝ, 0 < c' → c' ≤ c₀ → TubeData F i ν s b c' ∧ 2*(c'*b) ≤ η/2 ∧
          CutCollar F i ν hs tube j b c' η R Φ := by
  obtain ⟨η,hη,hη32,all⟩ := exists_uniform_cut_collars F i ν hs tube H
  have hb := H.hb
  refine ⟨η,hη,hη32,min (1/128) (η/(4*b)),lt_min (by norm_num) (by positivity),min_le_left _ _,
    fun j => ?_⟩
  obtain ⟨R,hR,Φ,C⟩ := all j
  refine ⟨R,hR,Φ,fun c' hc' small => ?_⟩
  have H' : TubeData F i ν s b c' :=
    ⟨H.dim,H.curv,hb,H.hbs,hc',by linarith [small.trans (min_le_left _ _)],H.sep,H.reach⟩
  refine ⟨H',?_,C c' H'⟩
  have le : c' ≤ η/(4*b) := small.trans (min_le_right _ _)
  have := (le_div_iff₀ (by positivity : 0 < 4*b)).mp le
  linarith

/-! ### Defects of the roundings -/

/-- The defect of an inward rounding of the middle is over the caps, below
the cuts and within height `ε` of them. -/
def MiddleDefect (b c ε : ℝ) (Dm : Set (Ambient d)) : Prop :=
  ∀ x ∈ (roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b) \ Dm,
    ∃ (q : Boundary d) (n : ℝ) (k : Bool), q ∈ cap i k ∧ ray (q,n) = x ∧
      7*b/16 - ε < n ∧ n ≤ 7*b/16

/-- The defect of a subset `Sh` of the piece `P` at end `j` is over the cap,
above the cut, within height `ε` of it and on the material side of the
unrounded wall. -/
def EndDefect (j : Bool) (b ε : ℝ) (P Sh : Set (Ambient d)) : Prop :=
  ∀ x ∈ P \ Sh, ∃ q ∈ cap i j, ∃ n : ℝ, ray (q,n) = x ∧ 7*b/16 ≤ n ∧ n < 7*b/16 + ε ∧
    seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ 0

/-- The support statement of a rounded middle disk is a defect of height
`2·c·b`. -/
theorem MiddleDefect.of_lost {b c : ℝ} {Dm : Set (Ambient d)}
    (lost : ∀ x ∈ (roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b) \ Dm,
      ∃ (q : Boundary d) (n : ℝ) (k : Bool), q ∈ cap i k ∧ ray (q,n) = x ∧
        7*b/16 - 2*(c*b) < n ∧ n ≤ 7*b/16 ∧
        -2*(c*b) < seamWall F outN outTube (F.boundaryMap '' rim i k) b x ∧
        seamWall F outN outTube (F.boundaryMap '' rim i k) b x ≤ 0) :
    MiddleDefect F i ν hs tube b c (2*(c*b)) Dm := by
  intro x hx
  obtain ⟨q,n,k,hq,eq,lo,hi,-,-⟩ := lost x hx
  exact ⟨q,n,k,hq,eq,lo,hi⟩

/-- The support statement of a rounded end is a defect of height `2·c·b`. -/
theorem EndRounding.endDefect {j : Bool} {b c : ℝ} {O I D : Set (Ambient d)}
    (E : EndRounding F i ν hs tube j b c O I D) :
    EndDefect F i ν hs tube j b (2*(c*b)) (physicalCutEnd F i ν hs tube j O I b c)
      (O \ interior D) := by
  intro x hx
  obtain ⟨q,hq,n,eq,lo,hi,-,wall⟩ := E.lost x hx.1 hx.2
  exact ⟨q,interior_subset hq,n,eq,lo,hi,wall⟩

/-- Over the cap near the cut, the material side of the unrounded wall is in
the tube. -/
theorem mem_tube_of_wall_nonpos {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
    {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ} (hn : |n - 7*b/16| ≤ b/32)
    (wall : seamWall F outN outTube (F.boundaryMap '' rim i j) b (ray (q,n)) ≤ 0) :
    ray (q,n) ∈ roundedTubeBody F i ν hs tube b c := by
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  have hns : |n| < s := by
    rw [abs_of_pos (by linarith)]
    linarith
  have e : 7*b/16 + (n - 7*b/16) = n := by ring
  have key := (cut_slice_point F i ν hs tube H j hq hn).mpr
  rw [e] at key
  rw [seamWall,trenchFunction,F.signedNormalHeight_normalTube outN outTube q n hns,
    div_le_iff₀ hb] at wall
  apply key
  change b^2/4 + b*(n - 7*b/16) ≤ infDist (ray (q,n)) (F.boundaryMap '' rim i j) ^ 2
  nlinarith

/-! ### One collar -/

section Collar
variable {b c η R : ℝ} {j : Bool} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ)
include C

/-- A point of the closed collar is a tube point over the cap at the height
of its collar parameter. -/
theorem CutCollar.over_cap {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R)
    {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    ∃ q ∈ cap i j, ray (q,7*b/16 + t) = Φ (v,t) ∧
      Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c := by
  have mem : Φ (v,t) ∈ Φ '' (closedBall 0 R ×ˢ {t}) := ⟨(v,t),⟨hv,rfl⟩,rfl⟩
  rw [C.slice t ht] at mem
  obtain ⟨⟨q,hq,eq⟩,hT⟩ := mem
  exact ⟨q,hq,eq,hT⟩

/-- The normal height of a collar point is its collar parameter. -/
theorem CutCollar.ray_height {v : normalHyperplane (capAxis i j)} {t : ℝ}
    (ht : t ∈ Ioo (-η) η) {q : Boundary d} {n : ℝ} (hn : |n| < s)
    (eq : ray (q,n) = Φ (v,t)) : n = 7*b/16 + t := by
  have h := C.height v t ht
  rw [← eq,seamTop,F.signedNormalHeight_normalTube outN outTube q n hn] at h
  linarith

/-- A tube point over the cap at a height within the collar is on the slice
of that height. -/
theorem CutCollar.mem_of_ray {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (hn : n - 7*b/16 ∈ Ioo (-η) η) (hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c) :
    ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, Φ (v,n - 7*b/16) = ray (q,n) := by
  have e : 7*b/16 + (n - 7*b/16) = n := by ring
  have mem : ray (q,n) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + (n - 7*b/16)) '' cap i j) ∩
      roundedTubeBody F i ν hs tube b c := by
    refine ⟨⟨q,hq,?_⟩,hT⟩
    rw [e]
    rfl
  rw [← C.slice _ hn] at mem
  obtain ⟨⟨v,t'⟩,⟨hv,ht'⟩,eq⟩ := mem
  obtain rfl : t' = n - 7*b/16 := ht'
  exact ⟨v,hv,eq⟩

/-- **The boundary of the tube is ordinary in the collar chart.** At every
height of the collar, a chart point over the cap is in the tube exactly when
it is in the closed ball. -/
theorem CutCollar.mem_tube_iff {v : normalHyperplane (capAxis i j)} {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (capPt : ∃ q ∈ cap i j, ray (q,7*b/16 + t) = Φ (v,t)) :
    Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c ↔ v ∈ closedBall 0 R := by
  constructor
  · intro hT
    obtain ⟨q,hq,eq⟩ := capPt
    have mem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩
        roundedTubeBody F i ν hs tube b c := ⟨⟨q,hq,eq⟩,hT⟩
    rw [← C.slice t ht] at mem
    obtain ⟨⟨w,t'⟩,⟨hw,ht'⟩,same⟩ := mem
    obtain rfl : t' = t := ht'
    have id := C.injOn (show (w,t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-η) η
      from ⟨trivial,ht⟩) (show (v,t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
        Ioo (-η) η from ⟨trivial,ht⟩) same
    have e : w = v := congrArg Prod.fst id
    exact e ▸ hw
  · intro hv
    exact (C.over_cap F i ν hs tube hv ht).choose_spec.2.2

/-- **A slice of the collar is a smooth embedded disk.** The slice map is
`C∞` on the whole hyperplane, injective and has injective differential; the
disk is its restriction to the closed ball. The smoothness is ordinary: no
corner occurs on a single slice. -/
theorem CutCollar.face {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    ContDiff ℝ ∞ (fun v : normalHyperplane (capAxis i j) => Φ (v,t)) ∧
      Injective (fun v : normalHyperplane (capAxis i j) => Φ (v,t)) ∧
      (∀ v, Injective (fderiv ℝ (fun v : normalHyperplane (capAxis i j) => Φ (v,t)) v)) ∧
      (fun v : normalHyperplane (capAxis i j) => Φ (v,t)) '' closedBall 0 R =
        (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩
          roundedTubeBody F i ν hs tube b c := by
  have pair : ContDiff ℝ ∞ (fun v : normalHyperplane (capAxis i j) => (v,t)) :=
    contDiff_id.prodMk contDiff_const
  refine ⟨C.smooth.comp_contDiff pair (fun v => ⟨trivial,ht⟩),fun v w h => ?_,fun v => ?_,?_⟩
  · exact congrArg Prod.fst (C.injOn (show (v,t) ∈ (univ : Set (normalHyperplane (capAxis i j)))
      ×ˢ Ioo (-η) η from ⟨trivial,ht⟩) (show (w,t) ∈ (univ : Set (normalHyperplane (capAxis i j)))
      ×ˢ Ioo (-η) η from ⟨trivial,ht⟩) h)
  · have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (v,t)) (v,t) :=
      ((C.smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,ht⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have comp := hΦ.comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v t)
    change Injective (fderiv ℝ (Φ ∘ fun e : normalHyperplane (capAxis i j) => (e,t)) v)
    rw [comp.fderiv]
    intro x y hxy
    have := C.immersion v t ht hxy
    exact congrArg Prod.fst this
  · rw [← C.slice t ht]
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    · rintro ⟨⟨v,t'⟩,⟨hv,ht'⟩,rfl⟩
      obtain rfl : t' = t := ht'
      exact ⟨v,hv,rfl⟩

/-- **The product cylinder.** Between any two heights of the collar the map
is an injective immersion of the closed product onto a compact subset of the
original tube. Its lateral boundary is on the unrounded wall. -/
theorem CutCollar.cylinder {δ : ℝ} (hδη : δ < η) :
    InjOn Φ (closedBall 0 R ×ˢ Icc (-δ) δ) ∧
      (∀ p ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Icc (-δ) δ,
        Injective (fderiv ℝ Φ p)) ∧
      ContinuousOn Φ (closedBall 0 R ×ˢ Icc (-δ) δ) ∧
      IsCompact (Φ '' (closedBall 0 R ×ˢ Icc (-δ) δ)) ∧
      Φ '' (closedBall 0 R ×ˢ Icc (-δ) δ) ⊆ roundedTubeBody F i ν hs tube b c ∧
      ∀ v ∈ sphere (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Icc (-δ) δ,
        seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) = 0 := by
  have sub : Icc (-δ) δ ⊆ Ioo (-η) η := Icc_subset_Ioo (by linarith) hδη
  have big : closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Icc (-δ) δ ⊆
      univ ×ˢ Ioo (-η) η := prod_mono (subset_univ _) sub
  have cont : ContinuousOn Φ (closedBall 0 R ×ˢ Icc (-δ) δ) := C.smooth.continuousOn.mono big
  refine ⟨C.injOn.mono big,?_,cont,
    ((isCompact_closedBall 0 R).prod isCompact_Icc).image_of_continuousOn cont,?_,
    fun v hv t ht => C.wall v hv t (sub ht)⟩
  · rintro ⟨v,t⟩ ⟨-,ht⟩
    exact C.immersion v t (sub ht)
  · rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    exact (C.over_cap F i ν hs tube hv (sub ht)).choose_spec.2.2

/-- **The pushed face of the middle.** Every slice of the collar at depth at
least `ε` below the cut is entirely in a rounded middle whose defect has
height `ε`. -/
theorem CutCollar.middle_deep (H : TubeData F i ν s b c) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ b/16) {Dm : Set (Ambient d)} (lost : MiddleDefect F i ν hs tube b c ε Dm)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (deep : t ≤ -ε) : Φ (v,t) ∈ Dm := by
  by_contra out
  have hb := H.hb
  have hbs := H.hbs
  have orig := (C.middle v hv t ht).mpr (by linarith)
  obtain ⟨q,n,k,-,eq,lo,hi⟩ := lost _ ⟨orig,out⟩
  have hn : |n| < s := abs_lt.mpr ⟨by linarith,by linarith⟩
  have := C.ray_height F i ν hs tube ht hn eq
  linarith

/-- **The pushed face of an end.** Every slice of the collar at height at
least `ε` above the cut is entirely in a rounded end whose defect has height
`ε`. -/
theorem CutCollar.end_deep (H : TubeData F i ν s b c) (hη : η ≤ b/32) {ε : ℝ} (hε0 : 0 ≤ ε)
    {P Sh : Set (Ambient d)}
    (hP : roundedTubeBody F i ν hs tube b c ∩ cutEndSlab F i ν hs tube j b ⊆ P)
    (lost : EndDefect F i ν hs tube j b ε P Sh)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (deep : ε ≤ t) : Φ (v,t) ∈ Sh := by
  by_contra out
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨q,hq,eq,hT⟩ := C.over_cap F i ν hs tube hv ht
  have inP : Φ (v,t) ∈ P :=
    hP ⟨hT,(q,7*b/16 + t),⟨hq,⟨by linarith,by linarith [ht.2]⟩⟩,eq⟩
  obtain ⟨q',-,n,eq',lo,hi,-⟩ := lost _ ⟨inP,out⟩
  have hn : |n| < s := abs_lt.mpr ⟨by linarith,by linarith [ht.2]⟩
  have := C.ray_height F i ν hs tube ht hn eq'
  linarith

/-- The defect of a rounded end is inside the half-open cylinder of its
height above the cut. -/
theorem CutCollar.end_defect_subset (H : TubeData F i ν s b c) (hη : η ≤ b/32) {ε : ℝ}
    (hε : ε ≤ η) {P Sh : Set (Ambient d)} (lost : EndDefect F i ν hs tube j b ε P Sh) :
    P \ Sh ⊆ Φ '' (closedBall 0 R ×ˢ Ico 0 ε) := by
  intro x hx
  have hb := H.hb
  obtain ⟨q,hq,n,eq,lo,hi,wall⟩ := lost x hx
  have hn : n - 7*b/16 ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
  have hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c :=
    mem_tube_of_wall_nonpos F i ν hs tube H j hq (abs_le.mpr ⟨by linarith,by linarith⟩)
      (eq ▸ wall)
  obtain ⟨v,hv,e⟩ := C.mem_of_ray F i ν hs tube hq hn hT
  exact ⟨(v,n - 7*b/16),⟨hv,⟨by linarith,by linarith⟩⟩,e.trans eq⟩

/-- **Both pushed faces and the cylinder between them.** For a rounded
middle and a rounded end with defects of height `ε` and any `δ` with
`ε ≤ δ < η`: the slice at `-δ` is in the rounded middle, the slice at `δ` is
in the rounded end, the closed cylinder between them is in the original tube,
and the defect of the end is in the open cylinder. -/
theorem CutCollar.pushed_faces (H : TubeData F i ν s b c) (hη : η ≤ b/32) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ : ε ≤ δ) (hδη : δ < η) {Dm P Sh : Set (Ambient d)}
    (mid : MiddleDefect F i ν hs tube b c ε Dm)
    (hP : roundedTubeBody F i ν hs tube b c ∩ cutEndSlab F i ν hs tube j b ⊆ P)
    (fin : EndDefect F i ν hs tube j b ε P Sh) :
    Φ '' (closedBall 0 R ×ˢ {-δ}) ⊆ Dm ∧ Φ '' (closedBall 0 R ×ˢ {δ}) ⊆ Sh ∧
      Φ '' (closedBall 0 R ×ˢ Icc (-δ) δ) ⊆ roundedTubeBody F i ν hs tube b c ∧
      P \ Sh ⊆ Φ '' (closedBall 0 R ×ˢ Ioo (-δ) δ) := by
  have hb := H.hb
  refine ⟨?_,?_,(C.cylinder F i ν hs tube hδη).2.2.2.2.1,?_⟩
  · rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t = -δ := ht
    exact C.middle_deep F i ν hs tube H hε0.le (by linarith) mid hv
      ⟨by linarith,by linarith⟩ (by linarith)
  · rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t = δ := ht
    exact C.end_deep F i ν hs tube H hη hε0.le hP fin hv ⟨by linarith,hδη⟩ hδ
  · exact (C.end_defect_subset F i ν hs tube H hη (by linarith) fin).trans
      (image_mono (prod_mono_right fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩))

end Collar

/-! ### Both cuts -/

/-- The defect of a rounded middle is inside the half-open cylinders of its
height below the two cuts. -/
theorem middle_defect_subset {b c η ε : ℝ} {R : Bool → ℝ}
    {Φ : ∀ k : Bool, normalHyperplane (capAxis i k) × ℝ → Ambient d}
    (C : ∀ k, CutCollar F i ν hs tube k b c η (R k) (Φ k)) (hε : ε ≤ η)
    {Dm : Set (Ambient d)} (lost : MiddleDefect F i ν hs tube b c ε Dm) :
    (roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b) \ Dm ⊆
      ⋃ k, Φ k '' (closedBall 0 (R k) ×ˢ Ioc (-ε) 0) := by
  intro x hx
  obtain ⟨q,n,k,hq,eq,lo,hi⟩ := lost x hx
  have hn : n - 7*b/16 ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
  obtain ⟨v,hv,e⟩ := (C k).mem_of_ray F i ν hs tube hq hn (eq ▸ hx.1.1)
  exact mem_iUnion.mpr ⟨k,(v,n - 7*b/16),⟨hv,⟨by linarith,by linarith⟩⟩,e.trans eq⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_slice_indep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.change_smoothing,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_uniform_cut_collars,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_collars_wider_than_smoothing,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.MiddleDefect.of_lost,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EndRounding.endDefect,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_tube_of_wall_nonpos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.over_cap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.ray_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.mem_of_ray,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.mem_tube_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.cylinder,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.middle_deep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.end_deep,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.end_defect_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.pushed_faces,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.middle_defect_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
