import ExtendibilityPaper.SectionNine.ReverseActualArmSource
import ExtendibilityPaper.SectionNine.MergingPhysicalTameCollar

/-! Quantitative sheets and tameness of the doubled source.

The doubled source of two holed balls is locally an open piece of one of
its two sheets. This file makes the size of these pieces uniform and
derives tameness of the immersion from data of the two ambient sheets
alone.

Dominance at radius `ρ` says that the ball of radius `ρ` about every core
point meets one of the two sheets only in the core. For `2*r ≤ ρ` the ball
of radius `r` about an arbitrary point then either misses the core or
meets one sheet only in the core. In the first case the part of the source
over the ball on either sheet is open, and in the second case the whole
source over the ball lies on the other sheet. Either way the physical map
is injective on the piece and its image is the ball cut by that sheet. So
every source point has a sheet of radius `r` whose model is one of the two
holed balls.

The intrinsic boundary of the constructed atlas is the set of points on
the frontier of their model. Where two candidate models pass through a
point they agree near it, since both equal the core there.

Given outward normals and an injective inward normal collar of depth `ε`
for each holed ball in the ambient space, `2*ε ≤ r`, the doubled source is
a sheeted material. Its inward collar is taken on material points: two
normal translations which are one source point have their feet on a common
sheet, where the collar of that one holed ball separates them. With a
bound on the derivative of the level normal of each holed ball the
immersion is tame. Neither a normal collar of the source nor reach of its
physical image is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall StandardMerging.MaterialCollar
  ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d]

theorem sheetSign_mul_self (i : Bool) (t : ℝ) : sheetSign i * (sheetSign i * t)=t := by
  cases i
  · rw [sheetSign_false]
    ring
  · rw [sheetSign_true]
    ring

theorem sheetSign_mul_not (i : Bool) (t : ℝ) : sheetSign i * (sheetSign (!i) * t)= -t := by
  rw [sheetSign_not]
  cases i
  · rw [sheetSign_false]
    ring
  · rw [sheetSign_true]
    ring

namespace SheetPair
variable (P : SheetPair d)

theorem isClosed_sheet (i : Bool) : IsClosed (P.sheet i) := (P.isCompact_sheet i).isClosed

/-- Dominance at radius `ρ`: the ball of radius `ρ` about every core point
meets one of the two sheets only in the core. -/
def Dominant (ρ : ℝ) : Prop := ∀ x ∈ P.core, ∃ k : Bool, ball x ρ ∩ P.sheet k ⊆ P.core

theorem Dominant.mono {P : SheetPair d} {ρ ρ' : ℝ} (h : P.Dominant ρ) (le : ρ' ≤ ρ) :
    P.Dominant ρ' := fun x hx =>
  (h x hx).imp fun _ sub _ hy => sub ⟨ball_subset_ball le hy.1,hy.2⟩

/-- The sheet `i` carries the source over the ball: the other sheet lies in
the core there, or the ball misses the core. -/
def Carries (i : Bool) (x : Ambient d) (r : ℝ) : Prop :=
  ball x r ∩ P.sheet (!i) ⊆ P.core ∨ Disjoint (ball x r) P.core

/-- The source point lies on the sheet `i`. -/
def OnSheet (i : Bool) (p : P.Source) : Prop :=
  p.val.1 ∈ P.sheet i ∧ p.val.2=sheetSign i * infDist p.val.1 P.core

theorem onSheet_of_core (i : Bool) {p : P.Source} (h : P.physical p ∈ P.core) : P.OnSheet i p := by
  have inCore : p.val.1 ∈ P.core := h
  have zero := (P.core_iff p.val.1).mp inCore
  obtain ⟨j,_,eq⟩ := p.property
  refine ⟨P.core_sheet i inCore,?_⟩
  rw [eq,zero,mul_zero,mul_zero]

/-- A point on both sheets is a core point. -/
theorem core_of_onSheet {i : Bool} {p : P.Source} (h₁ : P.OnSheet i p) (h₂ : P.OnSheet (!i) p) :
    P.physical p ∈ P.core := by
  have eq := h₁.2.symm.trans h₂.2
  rw [sheetSign_not] at eq
  have zero : infDist p.val.1 P.core=0 := by
    cases i
    · rw [sheetSign_false] at eq
      linarith
    · rw [sheetSign_true] at eq
      linarith
  exact (P.core_iff p.val.1).mpr zero

/-- **Quantitative dominance.** Under dominance at radius `ρ` and
`2*r ≤ ρ`, every source point lies on a sheet which carries the source over
the ball of radius `r` about it. -/
theorem exists_carrier {ρ r : ℝ} (dom : P.Dominant ρ) (hr : 2*r ≤ ρ) (p : P.Source) :
    ∃ i, P.OnSheet i p ∧ P.Carries i (P.physical p) r := by
  by_cases meet : Disjoint (ball (P.physical p) r) P.core
  · obtain ⟨i,hi,eq⟩ := p.property
    exact ⟨i,⟨hi,eq⟩,Or.inr meet⟩
  · obtain ⟨z,zb,zc⟩ := not_disjoint_iff.mp meet
    obtain ⟨k,sub⟩ := dom z zc
    rw [mem_ball] at zb
    have rpos : 0 < r := dist_nonneg.trans_lt zb
    have incl : ball (P.physical p) r ⊆ ball z ρ := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have tri := dist_triangle y (P.physical p) z
      rw [dist_comm (P.physical p) z] at tri
      linarith
    have inner : ball (P.physical p) r ∩ P.sheet k ⊆ P.core := fun y hy => sub ⟨incl hy.1,hy.2⟩
    refine ⟨!k,?_,Or.inl (by rw [Bool.not_not]; exact inner)⟩
    obtain ⟨j,hj,eq⟩ := p.property
    by_cases jk : j=k
    · subst jk
      exact P.onSheet_of_core (!j) (inner ⟨mem_ball_self rpos,hj⟩)
    · have jn : j=(!k) := by
        cases j <;> cases k
        · exact absurd rfl jk
        · rfl
        · rfl
        · exact absurd rfl jk
      subst jn
      exact ⟨hj,eq⟩

/-- The part of the source over a ball on the sheet `i`. -/
def piece (i : Bool) (x : Ambient d) (r : ℝ) : Set P.Source :=
  {p | P.physical p ∈ ball x r ∧ P.OnSheet i p}

theorem piece_eq_preimage {i : Bool} {x : Ambient d} {r : ℝ}
    (inner : ball x r ∩ P.sheet (!i) ⊆ P.core) : P.piece i x r=P.physical ⁻¹' ball x r := by
  ext p
  constructor
  · exact fun h => h.1
  · intro hb
    refine ⟨hb,?_⟩
    obtain ⟨j,hj,eq⟩ := p.property
    by_cases ji : j=i
    · subst ji
      exact ⟨hj,eq⟩
    · have jn : j=(!i) := by
        cases j <;> cases i
        · exact absurd rfl ji
        · rfl
        · rfl
        · exact absurd rfl ji
      subst jn
      exact P.onSheet_of_core i (inner ⟨hb,hj⟩)

theorem piece_eq_height {i : Bool} {x : Ambient d} {r : ℝ} (miss : Disjoint (ball x r) P.core) :
    P.piece i x r=P.physical ⁻¹' ball x r ∩ {p | 0 < sheetSign i * p.val.2} := by
  ext p
  have pos (hb : P.physical p ∈ ball x r) : 0 < infDist p.val.1 P.core := by
    have notCore : p.val.1 ∉ P.core := fun h => disjoint_left.mp miss hb h
    exact lt_of_le_of_ne infDist_nonneg (fun h => notCore ((P.core_iff p.val.1).mpr h.symm))
  constructor
  · rintro ⟨hb,_,eq⟩
    refine ⟨hb,?_⟩
    change 0 < sheetSign i * p.val.2
    rw [eq,sheetSign_mul_self]
    exact pos hb
  · rintro ⟨hb,high⟩
    refine ⟨hb,?_⟩
    obtain ⟨j,hj,eq⟩ := p.property
    by_cases ji : j=i
    · subst ji
      exact ⟨hj,eq⟩
    · have jn : j=(!i) := by
        cases j <;> cases i
        · exact absurd rfl ji
        · rfl
        · rfl
        · exact absurd rfl ji
      subst jn
      have high' : 0 < sheetSign i * p.val.2 := high
      rw [eq,sheetSign_mul_not] at high'
      linarith [pos hb]

/-- **Open sheet neighborhoods.** The piece over a ball carried by its
sheet is open in the source. -/
theorem isOpen_piece {i : Bool} {x : Ambient d} {r : ℝ} (car : P.Carries i x r) :
    IsOpen (P.piece i x r) := by
  rcases car with inner|miss
  · rw [P.piece_eq_preimage inner]
    exact isOpen_ball.preimage P.continuous_physical
  · rw [P.piece_eq_height miss]
    refine (isOpen_ball.preimage P.continuous_physical).inter ?_
    exact isOpen_lt continuous_const
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

theorem injOn_piece (i : Bool) (x : Ambient d) (r : ℝ) : InjOn P.physical (P.piece i x r) := by
  rintro p ⟨_,_,hp⟩ q ⟨_,_,hq⟩ eq
  have e1 : p.val.1=q.val.1 := eq
  apply Subtype.ext
  apply Prod.ext e1
  rw [hp,hq,e1]

theorem image_piece (i : Bool) (x : Ambient d) (r : ℝ) :
    P.physical '' P.piece i x r=ball x r ∩ P.sheet i := by
  apply Subset.antisymm
  · rintro _ ⟨p,⟨hb,hs,_⟩,rfl⟩
    exact ⟨hb,hs⟩
  · rintro y ⟨hb,hs⟩
    exact ⟨P.embed i ⟨y,hs⟩,⟨hb,hs,rfl⟩,rfl⟩

theorem isCompact_piece_core (i : Bool) (x : Ambient d) {r s : ℝ} (hs : s < r) :
    IsCompact (P.piece i x r ∩ P.physical ⁻¹' closedBall x s) := by
  have eq : P.piece i x r ∩ P.physical ⁻¹' closedBall x s=
      (P.physical ⁻¹' closedBall x s ∩ P.physical ⁻¹' P.sheet i) ∩
        {p | p.val.2=sheetSign i * infDist p.val.1 P.core} := by
    ext p
    constructor
    · rintro ⟨⟨_,hs',eq⟩,hc⟩
      exact ⟨⟨hc,hs'⟩,eq⟩
    · rintro ⟨⟨hc,hs'⟩,eq⟩
      exact ⟨⟨closedBall_subset_ball hs hc,hs',eq⟩,hc⟩
  rw [eq]
  have c₁ : IsClosed (P.physical ⁻¹' closedBall x s) := isClosed_closedBall.preimage P.continuous_physical
  have c₂ : IsClosed (P.physical ⁻¹' P.sheet i) := (P.isClosed_sheet i).preimage P.continuous_physical
  have c₃ : IsClosed {p : P.Source | p.val.2=sheetSign i * infDist p.val.1 P.core} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val)
      (continuous_const.mul ((continuous_infDist_pt P.core).comp P.continuous_physical))
  exact ((c₁.inter c₂).inter c₃).isCompact

/-- The sheet of radius `r` about a source point, on a carrying sheet of
the pair through it. Its model is the whole holed ball. -/
def sheetAt (i : Bool) {r : ℝ} (hr : 0 < r) (p : P.Source) (ons : P.OnSheet i p)
    (car : P.Carries i (P.physical p) r) : Sheet P.physical p r where
  dom := P.piece i (P.physical p) r
  model := P.sheet i
  isOpen_dom := P.isOpen_piece car
  mem_dom := ⟨mem_ball_self hr,ons⟩
  injOn := P.injOn_piece i (P.physical p) r
  image_eq := P.image_piece i (P.physical p) r
  isCompact_core := fun _ hs => P.isCompact_piece_core i (P.physical p) hs

/-- The carrying sheet chosen at a source point. -/
def carrier {ρ r : ℝ} (dom : P.Dominant ρ) (hr : 2*r ≤ ρ) (p : P.Source) : Bool :=
  (P.exists_carrier dom hr p).choose

theorem carrier_onSheet {ρ r : ℝ} (dom : P.Dominant ρ) (hr : 2*r ≤ ρ) (p : P.Source) :
    P.OnSheet (P.carrier dom hr p) p := (P.exists_carrier dom hr p).choose_spec.1

theorem carrier_carries {ρ r : ℝ} (dom : P.Dominant ρ) (hr : 2*r ≤ ρ) (p : P.Source) :
    P.Carries (P.carrier dom hr p) (P.physical p) r := (P.exists_carrier dom hr p).choose_spec.2

/-- Outward normals and an injective inward normal collar of depth `ε` for
each of the two holed balls, in the ambient space. -/
structure SheetCollars (ε : ℝ) : Prop where
  normal_exists : ∀ i, ∀ x ∈ frontier (P.sheet i), ∃ n, IsOutwardNormal (P.sheet i) x n
  collar_inj : ∀ i, CollarInj (P.sheet i) univ ε

/-- The doubled source as a sheeted material with sheets of radius `r`. The
model at a point is the holed ball of its carrying sheet. -/
def material {ρ r ε : ℝ} (dom : P.Dominant ρ) (hr : 0 < r) (hρ : 2*r ≤ ρ)
    (col : P.SheetCollars ε) : Material P.physical r ε where
  sheet := fun p => P.sheetAt (P.carrier dom hρ p) hr p (P.carrier_onSheet dom hρ p)
    (P.carrier_carries dom hρ p)
  normal_exists := fun p hp => col.normal_exists (P.carrier dom hρ p) _ hp
  collar_inj := fun p x y n n' t t' _ _ =>
    col.collar_inj (P.carrier dom hρ p) x y n n' t t' (mem_univ _) (mem_univ _)
  inward := fun p _ hn =>
    inward_mem_of_collarInj (col.collar_inj (P.carrier dom hρ p))
      (fun y hy _ => col.normal_exists (P.carrier dom hρ p) y hy) (mem_univ _)
      (P.carrier_onSheet dom hρ p).1 hn (fun _ _ => mem_univ _)

@[simp] theorem material_model {ρ r ε : ℝ} (dom : P.Dominant ρ) (hr : 0 < r) (hρ : 2*r ≤ ρ)
    (col : P.SheetCollars ε) (p : P.Source) :
    ((P.material dom hr hρ col).sheet p).model=P.sheet (P.carrier dom hρ p) := rfl

/-- The outward normal of a holed ball at a point of its hole boundary. -/
theorem isOutwardNormal_hole (i : Bool) {x : Ambient d} (h : P.hole i x=1) :
    IsOutwardNormal (P.sheet i) x (SmoothLevel.normal (fun z => 1-P.hole i z) x) := by
  have diff : DifferentiableAt ℝ (P.hole i) x := (P.smooth i).differentiable (by simp) x
  have der : fderiv ℝ (fun z => 1-P.hole i z) x= -fderiv ℝ (P.hole i) x := fderiv_const_sub 1
  apply isOutwardNormal_of_level (diff.const_sub 1)
  · rw [der,norm_neg]
    exact P.regular i ⟨x,h⟩
  · change 1-P.hole i x=0
    rw [h,sub_self]
  · have inBall : x ∈ ball P.center P.radius := P.inside i (show P.hole i x ≤ 1 from h.le)
    filter_upwards [isOpen_ball.mem_nhds inBall] with z hz
    constructor
    · rintro ⟨_,ge⟩
      have ge' : 1 ≤ P.hole i z := ge
      linarith
    · intro le
      exact ⟨ball_subset_closedBall hz,(by linarith : 1 ≤ P.hole i z)⟩

/-- The frontier of a holed ball, among its points: the hole boundary and
the outer sphere. -/
theorem mem_frontier_sheet_iff (i : Bool) {x : Ambient d} (hx : x ∈ P.sheet i) :
    x ∈ frontier (P.sheet i) ↔ P.hole i x=1 ∨ ‖x-P.center‖=P.radius := by
  obtain ⟨inBall,ge⟩ := (mem_literalRegion_iff x).mp hx
  constructor
  · intro fr
    by_contra neither
    obtain ⟨n₁,n₂⟩ := not_or.mp neither
    have big : 1 < P.hole i x := lt_of_le_of_ne ge (Ne.symm n₁)
    have small : ‖x-P.center‖ < P.radius := lt_of_le_of_ne inBall n₂
    have op : IsOpen (ball P.center P.radius ∩ {z | 1 < P.hole i z}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (P.smooth i).continuous)
    have sub : ball P.center P.radius ∩ {z | 1 < P.hole i z} ⊆ P.sheet i := fun z hz =>
      ⟨ball_subset_closedBall hz.1,(le_of_lt hz.2 : 1 ≤ P.hole i z)⟩
    exact fr.2 (interior_maximal sub op ⟨mem_ball_iff_norm.mpr small,big⟩)
  · rintro (h|h)
    · exact (P.isOutwardNormal_hole i h).mem_frontier
    · refine ⟨subset_closure hx,fun int => ?_⟩
      have inInt : x ∈ interior (closedBall P.center P.radius) :=
        interior_mono inter_subset_left int
      rw [interior_closedBall P.center P.radius_pos.ne',mem_ball_iff_norm] at inInt
      linarith

/-- Where the carrying sheet differs from the sheet of a chart piece, the
two holed balls agree near the point. -/
theorem sheets_agree {i j : Bool} {r : ℝ} (hr : 0 < r) {p : P.Source} (hp : p ∈ P.chartSource i)
    (ons : P.OnSheet j p) (car : P.Carries j (P.physical p) r) :
    ∀ᶠ z in 𝓝 (P.physical p), z ∈ P.sheet i ↔ z ∈ P.sheet j := by
  by_cases ij : i=j
  · subst ij
    exact Eventually.of_forall fun _ => Iff.rfl
  · have jn : j=(!i) := by
      cases i <;> cases j
      · exact absurd rfl ij
      · rfl
      · rfl
      · exact absurd rfl ij
    subst jn
    have inCore : P.physical p ∈ P.core := P.core_of_onSheet ⟨hp.1,hp.2.1⟩ ons
    obtain ⟨O,⟨op,sub⟩,pO⟩ := mem_sUnion.mp (hp.2.2 inCore)
    have inner : ball (P.physical p) r ∩ P.sheet i ⊆ P.core := by
      rcases car with inner|miss
      · rwa [Bool.not_not] at inner
      · exact absurd inCore (disjoint_left.mp miss (mem_ball_self hr))
    filter_upwards [op.mem_nhds pO,ball_mem_nhds (P.physical p) hr] with z zO zb
    exact ⟨fun h => P.core_sheet (!i) (inner ⟨zb,h⟩),fun h => P.core_sheet i (sub ⟨zO,h⟩)⟩

/-- The intrinsic boundary of the atlas of the doubled source consists of
the points on the frontier of their model. -/
theorem boundarySet_eq {ρ r ε : ℝ} (dom : P.Dominant ρ) (hr : 0 < r) (hρ : 2*r ≤ ρ)
    (col : P.SheetCollars ε) : P.atlas.boundarySet=(P.material dom hr hρ col).bd := by
  ext p
  obtain ⟨i,hp,iff⟩ := P.isBoundaryPoint_iff p
  have agree := P.sheets_agree hr hp (P.carrier_onSheet dom hρ p) (P.carrier_carries dom hρ p)
  have fr := P.mem_frontier_sheet_iff i (x:=P.physical p) hp.1
  change (letI := P.atlas.chartedSpace; (𝓡∂ d).IsBoundaryPoint p) ↔
    P.physical p ∈ frontier (P.sheet (P.carrier dom hρ p))
  constructor
  · intro h
    exact mem_frontier_congr agree (fr.mpr (iff.mp h))
  · intro h
    exact iff.mpr (fr.mp (mem_frontier_congr (agree.mono fun _ hz => hz.symm) h))

/-- **Tameness of the doubled source.** Assume dominance at radius `ρ`,
sheets of radius `r` with `2*r ≤ ρ`, ambient collars of depth `ε` of the
two holed balls with `2*ε ≤ r`, and at every frontier point of each holed
ball a regular defining function whose level normal has derivative at most
`1/κ`, `κ < ε`. Then the immersion of the doubled source is tame at radius
`κ`. Its inward normal collar is the material collar of the sheets. -/
theorem isTame_of_collars {ρ r ε κ : ℝ} (dom : P.Dominant ρ) (hr : 0 < r) (hρ : 2*r ≤ ρ)
    (col : P.SheetCollars ε) (step : 2*ε ≤ r) (hκ : 0 < κ) (fit : κ < ε)
    (level : ∀ i, ∀ x ∈ frontier (P.sheet i), ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y, fderiv ℝ g y≠0) ∧ g x=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal g) x‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 x, z ∈ P.sheet i ↔ g z ≤ 0) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    P.region.IsTame κ := by
  letI := P.atlas.chartedSpace
  letI := P.atlas.boundaryChartedSpace
  let M := P.material dom hr hρ col
  have edge : P.atlas.boundarySet=M.bd := P.boundarySet_eq dom hr hρ col
  have full (p) (hp : p ∈ M.bd) : ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y, fderiv ℝ g y≠0) ∧ g (P.physical p)=0 ∧
      κ*‖fderiv ℝ (SmoothLevel.normal g) (P.physical p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (P.physical p), z ∈ (M.sheet p).model ↔ g z ≤ 0 :=
    level (P.carrier dom hρ p) (P.physical p) hp
  have lev (p) (hp : p ∈ M.bd) : ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y, fderiv ℝ g y≠0) ∧ g (P.physical p)=0 ∧
      ∀ᶠ z in 𝓝 (P.physical p), z ∈ (M.sheet p).model ↔ g z ≤ 0 :=
    (full p hp).imp fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
  obtain ⟨n,hn⟩ := M.smooth_unit_normal P.atlas edge lev
  have curv := M.curvature_of_sheet_bounds P.atlas edge hκ.le
    (fun p hp => (full p hp).imp fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩) n hn
  exact M.tame_at P.atlas edge hκ fit le_rfl step lev n hn curv

end SheetPair
end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.exists_carrier,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isOpen_piece,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.sheetAt,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.material,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.mem_frontier_sheet_iff,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.boundarySet_eq,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isTame_of_collars] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isTame_of_collars
