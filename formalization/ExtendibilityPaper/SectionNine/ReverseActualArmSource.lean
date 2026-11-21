import ExtendibilityPaper.Geometry.SmoothHoledBallHalfSpaceCharts
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceRegion

/-! The doubled source of two holed balls sharing a core.

Two sheets are given: a round closed ball with one of two smooth holes
removed. A closed nonempty core lies in both sheets, and near each core
point at least one of the sheets coincides with the core. The source is the
union of the two sheets in which exactly the core points are identified.

It is realized as a subspace of the product of the ambient space with the
real line. The two sheets are the graphs of the distance to the core and of
its negative, which meet exactly over the core. The source is therefore
compact and Hausdorff with no quotient construction, and the physical map
is the first projection. It is not injective: both sheets cover their
common part off the core twice.

Near every point the source is an open part of one sheet. Around a core
point this is the sheet which is not locally contained in the core. The
halfspace charts of the literal holed balls are pulled back along these
open pieces. This gives a smooth manifold with boundary on which the
physical map is a smooth immersion, with no condition on how the two hole
boundaries meet the core. Each sheet is embedded continuously, the physical
map restricts to the inclusion on it, and two sheet points are identified
exactly when they are one core point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Classical
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall
variable {d : ℕ} [NeZero d]

/-- The sign of the height of a sheet. -/
def sheetSign : Bool → ℝ
  | false => 1
  | true => -1

theorem sheetSign_false : sheetSign false=1 := rfl
theorem sheetSign_true : sheetSign true= -1 := rfl

theorem sheetSign_not (i : Bool) : sheetSign (!i)= -sheetSign i := by
  cases i
  · change (-1:ℝ)= -1
    rfl
  · change (1:ℝ)= -(-1)
    norm_num

/-- Two holed balls with a common core. The hole of the sheet `i` is the
strict sublevel `hole i < 1`. Near every core point one of the sheets lies
in the core. -/
structure SheetPair (d : ℕ) [NeZero d] where
  center : Ambient d
  radius : ℝ
  radius_pos : 0 < radius
  hole : Bool → Ambient d → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (hole i)
  inside : ∀ i, {z | hole i z ≤ 1} ⊆ ball center radius
  regular : ∀ i (z : {z : Ambient d | hole i z = 1}), 0 < ‖fderiv ℝ (hole i) z.val‖
  core : Set (Ambient d)
  closed_core : IsClosed core
  nonempty_core : core.Nonempty
  core_sheet : ∀ i, core ⊆ literalRegion (hole i) 1 center radius
  dominant : ∀ x ∈ core, ∃ (i : Bool) (O : Set (Ambient d)), IsOpen O ∧ x ∈ O ∧
    O ∩ literalRegion (hole i) 1 center radius ⊆ core

namespace SheetPair
variable (P : SheetPair d)

/-- The sheet `i`: the closed ball with the open hole `i` removed. -/
def sheet (i : Bool) : Set (Ambient d) := literalRegion (P.hole i) 1 P.center P.radius

theorem isCompact_sheet (i : Bool) : IsCompact (P.sheet i) :=
  (isCompact_closedBall P.center P.radius).inter_right
    (isClosed_le continuous_const (P.smooth i).continuous)

instance (i : Bool) : CompactSpace (P.sheet i) := isCompact_iff_compactSpace.mp (P.isCompact_sheet i)

theorem core_iff (x : Ambient d) : x ∈ P.core ↔ infDist x P.core = 0 :=
  P.closed_core.mem_iff_infDist_zero P.nonempty_core

/-- The doubled source. -/
abbrev Source : Type :=
  ↥{p : Ambient d × ℝ | ∃ i, p.1 ∈ P.sheet i ∧ p.2 = sheetSign i * infDist p.1 P.core}

/-- The physical map: the ambient position. -/
def physical (p : P.Source) : Ambient d := p.val.1

theorem continuous_physical : Continuous P.physical := continuous_fst.comp continuous_subtype_val

/-- The embedding of the sheet `i`. -/
def embed (i : Bool) (x : P.sheet i) : P.Source :=
  ⟨(x.val,sheetSign i * infDist x.val P.core),i,x.property,rfl⟩

theorem continuous_embed (i : Bool) : Continuous (P.embed i) :=
  Continuous.subtype_mk (continuous_subtype_val.prodMk
    (continuous_const.mul ((continuous_infDist_pt P.core).comp continuous_subtype_val))) _

@[simp] theorem physical_embed (i : Bool) (x : P.sheet i) : P.physical (P.embed i x)=x.val := rfl

/-- Two sheet points are one source point exactly when they have the same
position and lie on the same sheet or in the core. -/
theorem embed_eq_iff {i j : Bool} (x : P.sheet i) (y : P.sheet j) :
    P.embed i x=P.embed j y ↔ x.val=y.val ∧ (i=j ∨ x.val ∈ P.core) := by
  constructor
  · intro h
    have h1 : x.val=y.val := congrArg (fun p : P.Source => p.val.1) h
    have h2 : sheetSign i * infDist x.val P.core=sheetSign j * infDist y.val P.core :=
      congrArg (fun p : P.Source => p.val.2) h
    refine ⟨h1,?_⟩
    by_cases ij : i=j
    · exact Or.inl ij
    · right
      rw [←h1] at h2
      rw [P.core_iff]
      cases i <;> cases j
      · exact absurd rfl ij
      · rw [sheetSign_false,sheetSign_true] at h2
        linarith
      · rw [sheetSign_false,sheetSign_true] at h2
        linarith
      · exact absurd rfl ij
  · rintro ⟨h1,same|inCore⟩
    · subst same
      exact congrArg (P.embed i) (Subtype.ext h1)
    · have zero := (P.core_iff x.val).mp inCore
      apply Subtype.ext
      apply Prod.ext h1
      change sheetSign i * infDist x.val P.core=sheetSign j * infDist y.val P.core
      rw [←h1,zero,mul_zero,mul_zero]

theorem embed_injective (i : Bool) : Injective (P.embed i) := fun x y h =>
  Subtype.ext ((P.embed_eq_iff x y).mp h).1

/-- Every source point lies on a sheet. -/
theorem exists_embed (p : P.Source) : ∃ (i : Bool) (x : P.sheet i), P.embed i x=p := by
  obtain ⟨i,hi,eq⟩ := p.property
  exact ⟨i,⟨p.val.1,hi⟩,Subtype.ext (Prod.ext rfl eq.symm)⟩

instance : CompactSpace P.Source := by
  have cont : Continuous (Sum.elim (P.embed false) (P.embed true)) :=
    (P.continuous_embed false).sumElim (P.continuous_embed true)
  have surj : Surjective (Sum.elim (P.embed false) (P.embed true)) := by
    intro p
    obtain ⟨i,x,rfl⟩ := P.exists_embed p
    cases i
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr x,rfl⟩
  exact surj.compactSpace cont

/-- The points near which the sheet `j` lies in the core. -/
def good (j : Bool) : Set (Ambient d) := ⋃₀ {O | IsOpen O ∧ O ∩ P.sheet j ⊆ P.core}

theorem isOpen_good (j : Bool) : IsOpen (P.good j) := isOpen_sUnion fun _ h => h.1

theorem good_inter (j : Bool) : P.good j ∩ P.sheet j ⊆ P.core := by
  rintro x ⟨⟨O,⟨_,sub⟩,xO⟩,xs⟩
  exact sub ⟨xO,xs⟩

/-- The part of the source which is an open piece of the sheet `i`: the
sheet with those core points removed near which the other sheet leaves the
core. -/
def chartSource (i : Bool) : Set P.Source :=
  {p | p.val.1 ∈ P.sheet i ∧ p.val.2=sheetSign i * infDist p.val.1 P.core ∧
    (p.val.1 ∈ P.core → p.val.1 ∈ P.good (!i))}

theorem chartSource_eq (i : Bool) :
    P.chartSource i=(P.embed (!i) '' {y | y.val ∉ P.good (!i)})ᶜ := by
  ext p
  constructor
  · rintro hp ⟨y,hy,eq⟩
    have e1 : y.val=p.val.1 := congrArg (fun q : P.Source => q.val.1) eq
    have e2 : sheetSign (!i) * infDist y.val P.core=p.val.2 :=
      congrArg (fun q : P.Source => q.val.2) eq
    rw [e1,hp.2.1,sheetSign_not] at e2
    have zero : infDist p.val.1 P.core=0 := by
      cases i
      · rw [sheetSign_false] at e2
        linarith
      · rw [sheetSign_true] at e2
        linarith
    have inCore := (P.core_iff p.val.1).mpr zero
    exact hy (e1 ▸ hp.2.2 inCore)
  · intro hp
    obtain ⟨j,x,rfl⟩ := P.exists_embed p
    by_cases ij : j=i
    · subst ij
      refine ⟨x.property,rfl,fun inCore => ?_⟩
      by_contra notGood
      exact hp ⟨⟨x.val,P.core_sheet (!j) inCore⟩,notGood,
        (P.embed_eq_iff (i:=!j) (j:=j) ⟨x.val,P.core_sheet (!j) inCore⟩ x).mpr ⟨rfl,Or.inr inCore⟩⟩
    · have jn : j=(!i) := by
        cases i <;> cases j
        · exact absurd rfl ij
        · rfl
        · rfl
        · exact absurd rfl ij
      subst jn
      have isGood : x.val ∈ P.good (!i) := by
        by_contra h
        exact hp ⟨x,h,rfl⟩
      have inCore : x.val ∈ P.core := P.good_inter (!i) ⟨isGood,x.property⟩
      have zero := (P.core_iff x.val).mp inCore
      refine ⟨P.core_sheet i inCore,?_,fun _ => isGood⟩
      change sheetSign (!i) * infDist x.val P.core=sheetSign i * infDist x.val P.core
      rw [zero,mul_zero,mul_zero]

theorem isOpen_chartSource (i : Bool) : IsOpen (P.chartSource i) := by
  rw [chartSource_eq]
  have closed : IsClosed {y : P.sheet (!i) | y.val ∉ P.good (!i)} :=
    (P.isOpen_good (!i)).isClosed_compl.preimage continuous_subtype_val
  exact (closed.isCompact.image (P.continuous_embed (!i))).isClosed.isOpen_compl

/-- The two open pieces cover the source. -/
theorem mem_chartSource (p : P.Source) : p ∈ P.chartSource false ∨ p ∈ P.chartSource true := by
  obtain ⟨j,x,rfl⟩ := P.exists_embed p
  by_cases inCore : x.val ∈ P.core
  · obtain ⟨k,O,op,xO,sub⟩ := P.dominant x.val inCore
    have isGood : x.val ∈ P.good k := mem_sUnion.mpr ⟨O,⟨op,sub⟩,xO⟩
    have zero := (P.core_iff x.val).mp inCore
    have mem : P.embed j x ∈ P.chartSource (!k) := by
      refine ⟨P.core_sheet (!k) inCore,?_,fun _ => ?_⟩
      · change sheetSign j * infDist x.val P.core=sheetSign (!k) * infDist x.val P.core
        rw [zero,mul_zero,mul_zero]
      · rw [Bool.not_not]
        exact isGood
    cases k
    · exact Or.inr mem
    · exact Or.inl mem
  · have mem : P.embed j x ∈ P.chartSource j := ⟨x.property,rfl,fun h => absurd h inCore⟩
    cases j
    · exact Or.inl mem
    · exact Or.inr mem

/-- A core point of the sheet `i`, used off the chart domain only. -/
def base (i : Bool) : P.sheet i := ⟨P.nonempty_core.some,P.core_sheet i P.nonempty_core.some_mem⟩

/-- The open piece of the source over the sheet `i`, as a chart with values
in the literal holed ball. -/
def toSheet (i : Bool) : OpenPartialHomeomorph P.Source (P.sheet i) where
  toFun p := if h : p.val.1 ∈ P.sheet i then ⟨p.val.1,h⟩ else P.base i
  invFun y := P.embed i y
  source := P.chartSource i
  target := {y | y.val ∈ P.core → y.val ∈ P.good (!i)}
  map_source' := fun p hp => by
    rw [dif_pos hp.1]
    exact hp.2.2
  map_target' := fun y hy => ⟨y.property,rfl,hy⟩
  left_inv' := fun p hp => by
    rw [dif_pos hp.1]
    exact Subtype.ext (Prod.ext rfl hp.2.1.symm)
  right_inv' := fun y _ => by
    have h : (P.embed i y).val.1 ∈ P.sheet i := y.property
    rw [dif_pos h]
    rfl
  open_source := P.isOpen_chartSource i
  open_target := by
    have eq : {y : P.sheet i | y.val ∈ P.core → y.val ∈ P.good (!i)}=
        Subtype.val ⁻¹' (P.coreᶜ ∪ P.good (!i)) := by
      ext y
      change (y.val ∈ P.core → y.val ∈ P.good (!i)) ↔ (y.val ∉ P.core ∨ y.val ∈ P.good (!i))
      exact imp_iff_not_or
    rw [eq]
    exact (P.closed_core.isOpen_compl.union (P.isOpen_good (!i))).preimage continuous_subtype_val
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply P.continuous_physical.continuousOn.congr
    intro p hp
    change (if h : p.val.1 ∈ P.sheet i then (⟨p.val.1,h⟩ : P.sheet i) else P.base i).val=p.val.1
    rw [dif_pos hp.1]
  continuousOn_invFun := (P.continuous_embed i).continuousOn

theorem toSheet_val (i : Bool) {p : P.Source} (hp : p ∈ P.chartSource i) :
    (P.toSheet i p).val=P.physical p := by
  change (if h : p.val.1 ∈ P.sheet i then (⟨p.val.1,h⟩ : P.sheet i) else P.base i).val=p.val.1
  rw [dif_pos hp.1]

/-- A halfspace chart of the source at a point of the open piece over the
sheet `i`, pulled back from the literal holed ball. Its zero depth is the
hole boundary of that sheet together with the outer sphere. -/
theorem exists_chartData (i : Bool) (p : P.Source) (hp : p ∈ P.chartSource i) :
    ∃ C : ImmersedHalfSpaceAtlas.ChartData P.physical, p ∈ C.chart.source ∧
      ((C.chart p).val 0=0 ↔
        P.hole i (P.physical p)=1 ∨ ‖P.physical p-P.center‖=P.radius) :=
  exists_pullback_chartData (P.smooth i) P.radius_pos (P.inside i) (P.regular i) (P.toSheet i)
    (fun z hz => (P.toSheet_val i hz).symm) p hp

/-- The halfspace atlas of the doubled source. -/
def atlas : ImmersedHalfSpaceAtlas.AtlasData P.physical where
  localChart p :=
    if h : p ∈ P.chartSource false then (P.exists_chartData false p h).choose
    else (P.exists_chartData true p ((P.mem_chartSource p).resolve_left h)).choose
  mem_source p := by
    by_cases h : p ∈ P.chartSource false
    · rw [dif_pos h]
      exact (P.exists_chartData false p h).choose_spec.1
    · rw [dif_neg h]
      exact (P.exists_chartData true p ((P.mem_chartSource p).resolve_left h)).choose_spec.1

/-- The doubled source is a smooth manifold with boundary. -/
theorem isManifold : letI := P.atlas.chartedSpace; IsManifold (𝓡∂ d) ∞ P.Source :=
  P.atlas.isManifold

/-- The physical map as a smooth immersion of the doubled source, with the
intrinsic boundary of the constructed atlas. -/
def region :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    ImmersedRegion d P.Source P.atlas.Boundary := P.atlas.immersedRegion

theorem region_map (p : P.Source) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    P.region.map p=P.physical p := rfl

/-- On each sheet the immersion is the inclusion. -/
theorem region_embed (i : Bool) (x : P.sheet i) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    P.region.map (P.embed i x)=x.val := rfl

/-- The boundary of the source at a point, read on one of the sheets
through it. -/
theorem isBoundaryPoint_iff (p : P.Source) :
    letI := P.atlas.chartedSpace
    ∃ i, p ∈ P.chartSource i ∧ ((𝓡∂ d).IsBoundaryPoint p ↔
      P.hole i (P.physical p)=1 ∨ ‖P.physical p-P.center‖=P.radius) := by
  letI := P.atlas.chartedSpace
  by_cases h : p ∈ P.chartSource false
  · refine ⟨false,h,(P.atlas.isBoundaryPoint_iff p).trans ?_⟩
    change (((if h : p ∈ P.chartSource false then (P.exists_chartData false p h).choose
      else (P.exists_chartData true p ((P.mem_chartSource p).resolve_left h)).choose).chart p).val 0=0) ↔ _
    rw [dif_pos h]
    exact (P.exists_chartData false p h).choose_spec.2
  · have h' := (P.mem_chartSource p).resolve_left h
    refine ⟨true,h',(P.atlas.isBoundaryPoint_iff p).trans ?_⟩
    change (((if h : p ∈ P.chartSource false then (P.exists_chartData false p h).choose
      else (P.exists_chartData true p ((P.mem_chartSource p).resolve_left h)).choose).chart p).val 0=0) ↔ _
    rw [dif_neg h]
    exact (P.exists_chartData true p h').choose_spec.2

/-- The two sheets cover the source. -/
theorem range_embed_union : range (P.embed false) ∪ range (P.embed true)=univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨i,x,rfl⟩ := P.exists_embed p
  cases i
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr ⟨x,rfl⟩

/-- The two sheets meet exactly in the core. -/
theorem range_embed_inter :
    range (P.embed false) ∩ range (P.embed true)=P.physical ⁻¹' P.core := by
  ext p
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,eq⟩⟩
    obtain ⟨_,same|inCore⟩ := (P.embed_eq_iff x y).mp eq.symm
    · exact absurd same (by decide)
    · exact inCore
  · intro hp
    have inCore : p.val.1 ∈ P.core := hp
    have zero := (P.core_iff p.val.1).mp inCore
    obtain ⟨i,x,rfl⟩ := P.exists_embed p
    have both (j : Bool) : P.embed i x ∈ range (P.embed j) :=
      ⟨⟨x.val,P.core_sheet j inCore⟩,(P.embed_eq_iff (i:=j) (j:=i) ⟨x.val,P.core_sheet j inCore⟩ x).mpr
        ⟨rfl,Or.inr inCore⟩⟩
    exact ⟨both false,both true⟩

/-- The physical image of a sheet is the sheet. -/
theorem physical_image_range (i : Bool) : P.physical '' range (P.embed i)=P.sheet i := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact x.property
  · intro hz
    exact ⟨P.embed i ⟨z,hz⟩,⟨⟨z,hz⟩,rfl⟩,rfl⟩

end SheetPair
end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.embed_eq_iff,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.toSheet,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.atlas,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isManifold,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.region,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isBoundaryPoint_iff,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.range_embed_inter] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.region
