import ExtendibilityPaper.SectionNine.ReverseArmSourceCutHole
import ExtendibilityPaper.SectionNine.ReverseActualArmSource
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping

/-! # The doubled source glued across the equatorial slab of its round core

The doubled source of two holed sheets joined on a round core
`Θ '' closedBall 0 1` is cut by the flat equatorial disk of the core, the
points of height zero along a pole `e`. The hole of the first sheet is the
exterior of the core near the cap about `e` and the hole of the second
sheet is the exterior near the cap about `-e`, both caps passing the
equator by the depth `ε`. So over the slab of heights of absolute value
less than `ε` both sheets are the core, and the cut is transverse to the
boundary of the source.

An inside-out chart of a sheet is a smooth chart of the ambient space on a
neighbourhood of the sheet which maps the sheet onto the core with an open
smooth disk removed and which is the identity on the part of the core of
height greater than `-c` towards the pole of that sheet. It maps the hole
boundary of the sheet onto the sphere of the core and the outer sphere
onto the boundary of the removed disk.

Given one inside-out chart for each sheet, with `0 < c ≤ ε`, the source is
mapped by the first chart on the half below the cut and by the second
chart on the half above it. On the slab of heights of absolute value less
than `c` both charts are the identity, so the two prescriptions agree on
an open set of the source and the glued map is smooth. It is an injective
immersion of the source onto the core with the two open disks removed.
This is an unmarked presentation of the doubled source as a disk with two
holes. No recognition of a disk enters: the body is the round core and the
two holes are the disks of the two charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology Classical
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.SectionNine.ReverseActualArmSource

variable {d : ℕ} [NeZero d]

/-- An inside-out chart of the sheet `k` of a sheet pair with the round
core `Θ '' closedBall 0 1`. The chart maps the sheet onto the core with
the interior of the smooth disk `H` removed, the disk lies in the open
core, and the chart is the identity on the core points of height greater
than `-c` towards the pole of the sheet. The pole of the first sheet is
`e` and the pole of the second sheet is `-e`. -/
structure InsideOut (P : SheetPair d) (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (e : Ambient d) (c : ℝ) (k : Bool) (β : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (H : SmoothDiskEmbedding d) : Prop where
  smooth : ContDiffOn ℝ ∞ β β.source
  smooth_symm : ContDiffOn ℝ ∞ β.symm β.target
  source : P.sheet k ⊆ β.source
  image : β '' P.sheet k = Θ '' closedBall 0 1 \ interior H.image
  inside : H.image ⊆ Θ '' ball 0 1
  fixed : ∀ b ∈ closedBall (0 : Ambient d) 1, -c < sheetSign k * ⟪e,b⟫_ℝ → β (Θ b) = Θ b

section Regular
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]

/-- A smooth chart of the ambient space after an immersion is an
immersion. -/
theorem regular_postchart (β : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (sβ : ContDiffOn ℝ ∞ β β.source) (sβ' : ContDiffOn ℝ ∞ β.symm β.target)
    {g : M → Ambient d} {x : M} (hx : g x ∈ β.source)
    (dg : MDifferentiableAt (𝓡∂ d) (𝓡 d) g x)
    (reg : Injective (mfderiv (𝓡∂ d) (𝓡 d) g x)) :
    Injective (mfderiv (𝓡∂ d) (𝓡 d) (β ∘ g) x) := by
  have de := (sβ.contDiffAt (β.open_source.mem_nhds hx)).differentiableAt (by simp)
  have di := (sβ'.contDiffAt (β.open_target.mem_nhds (β.map_source hx))).differentiableAt
    (by simp)
  have near : β.symm ∘ β =ᶠ[𝓝 (g x)] id :=
    mem_of_superset (β.open_source.mem_nhds hx) (fun _ h => β.left_inv h)
  have der := (di.hasFDerivAt.comp (g x) de.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq near)
  have inj : Injective (fderiv ℝ β (g x)) := by
    intro v w eq
    have undo (z : Ambient d) := congrArg (fun D : Ambient d →L[ℝ] Ambient d => D z) der
    exact (undo v).symm.trans ((congrArg (fderiv ℝ β.symm (β (g x))) eq).trans (undo w))
  rw [mfderiv_comp x de.mdifferentiableAt dg, mfderiv_eq_fderiv]
  exact inj.comp reg

end Regular

section Local
variable {G : SmoothDiskEmbedding d}
  {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {n : Ambient d} {ε : ℝ}

/-- Near the cap a set which misses the open hole lies in the core. -/
theorem CapExterior_local (X : CapExterior G Θ n ε) :
    ∃ U : Set (Ambient d), IsOpen U ∧
      (∀ x : Ambient d, ‖Θ.symm x‖ = 1 → -ε ≤ ⟪n,Θ.symm x⟫_ℝ → x ∈ U) ∧
      ∀ x ∈ U, x ∉ interior G.image → ‖Θ.symm x‖ ≤ 1 := by
  obtain ⟨U,openU,cap,ext⟩ := X.exterior
  refine ⟨U,openU,fun x hx hh => ?_,fun x hxU hxG => ?_⟩
  · have := cap (Θ.symm x) hx hh
    rwa [Θ.apply_symm_apply] at this
  · by_contra out
    apply hxG
    have closedCore : IsClosed (Θ '' closedBall (0 : Ambient d) 1) :=
      ((isCompact_closedBall (0 : Ambient d) 1).image Θ.continuous).isClosed
    have openSet : IsOpen (U \ Θ '' closedBall (0 : Ambient d) 1) :=
      openU.sdiff closedCore
    apply interior_maximal ext openSet
    refine ⟨hxU,?_⟩
    rintro ⟨b,hb,rfl⟩
    apply out
    rw [Θ.symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hb

end Local

section Glue
variable (P : SheetPair d) (G : Bool → SmoothDiskEmbedding d)
  (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d)

set_option maxHeartbeats 1600000 in
/-- The unmarked presentation of the doubled source from two inside-out
charts. The sheets are the outer ball with the open holes removed, the
core is round in the coordinates `Θ`, the hole of the first sheet is the
exterior of the core near the cap about `e` and the hole of the second
sheet is the exterior near the cap about `-e`, both of depth `ε`. For
inside-out charts of the two sheets which are the identity on the core
points of height greater than `-c` towards the respective pole, with
`0 < c ≤ ε`, there is an injective immersion of the source onto the core
with the interiors of the two disks of the charts removed. Below the cut
it is the first chart after the physical map, above the cut the second. -/
theorem exists_puncturedPresentation {ε c : ℝ} (hc : 0 < c) (hcε : c ≤ ε)
    (sheet : ∀ k, P.sheet k = closedBall P.center P.radius \ interior (G k).image)
    (core : Θ '' closedBall 0 1 = P.core)
    (upper : CapExterior (G false) Θ e ε) (lower : CapExterior (G true) Θ (-e) ε)
    (β : Bool → OpenPartialHomeomorph (Ambient d) (Ambient d)) (H : Bool → SmoothDiskEmbedding d)
    (I : ∀ k, InsideOut P Θ e c k (β k) (H k)) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    ∃ Q : PuncturedPresentation d P.Source P.atlas.Boundary,
      Q.body.image = P.core ∧ (∀ k, Q.hole k = H k) ∧
      (∀ x : P.sheet false, ¬ (x.val ∈ P.core ∧ 0 < ⟪e,Θ.symm x.val⟫_ℝ) →
        Q.j.map (P.embed false x) = β false x.val) ∧
      ∀ x : P.sheet true, ¬ (x.val ∈ P.core ∧ ⟪e,Θ.symm x.val⟫_ℝ ≤ 0) →
        Q.j.map (P.embed true x) = β true x.val := by
  let := P.atlas.chartedSpace
  let := P.atlas.boundaryChartedSpace
  -- height and radius in the round coordinates of the core
  let h : Ambient d → ℝ := fun x => ⟪e,Θ.symm x⟫_ℝ
  let ρ : Ambient d → ℝ := fun x => ‖Θ.symm x‖
  have ch : Continuous h := continuous_const.inner Θ.symm.continuous
  have cρ : Continuous ρ := continuous_norm.comp Θ.symm.continuous
  have coreIff (x : Ambient d) : x ∈ P.core ↔ ρ x ≤ 1 := by
    rw [← core]
    constructor
    · rintro ⟨b,hb,rfl⟩
      change ‖Θ.symm (Θ b)‖ ≤ 1
      rw [Θ.symm_apply_apply]
      exact mem_closedBall_zero_iff.mp hb
    · intro hx
      exact ⟨Θ.symm x,mem_closedBall_zero_iff.mpr hx,Θ.apply_symm_apply x⟩
  have ballIff (x : Ambient d) : x ∈ Θ '' ball (0 : Ambient d) 1 ↔ ρ x < 1 := by
    constructor
    · rintro ⟨b,hb,rfl⟩
      change ‖Θ.symm (Θ b)‖ < 1
      rw [Θ.symm_apply_apply]
      exact mem_ball_zero_iff.mp hb
    · intro hx
      exact ⟨Θ.symm x,mem_ball_zero_iff.mpr hx,Θ.apply_symm_apply x⟩
  have coreSheet (k : Bool) {x : Ambient d} (hx : ρ x ≤ 1) : x ∈ P.sheet k :=
    P.core_sheet k ((coreIff x).mpr hx)
  have notHole (k : Bool) {x : Ambient d} (hx : x ∈ P.sheet k) : x ∉ interior (G k).image := by
    rw [sheet k] at hx
    exact hx.2
  -- the two holes are the exterior of the core near their caps
  obtain ⟨Uf,openUf,capf,locf⟩ := CapExterior_local upper
  obtain ⟨Ut,openUt,capt,loct⟩ := CapExterior_local lower
  have capf' (x : Ambient d) (hx : ρ x = 1) (hh : -ε ≤ h x) : x ∈ Uf := capf x hx hh
  have capt' (x : Ambient d) (hx : ρ x = 1) (hh : h x ≤ ε) : x ∈ Ut := by
    apply capt x hx
    rw [inner_neg_left]
    change -ε ≤ -h x
    linarith
  -- the fixed parts of the two charts
  have fixf {x : Ambient d} (hx : ρ x ≤ 1) (hh : -c < h x) : β false x = x := by
    have := (I false).fixed (Θ.symm x) (mem_closedBall_zero_iff.mpr hx)
      (by rw [sheetSign_false, one_mul]; exact hh)
    rwa [Θ.apply_symm_apply] at this
  have fixt {x : Ambient d} (hx : ρ x ≤ 1) (hh : h x < c) : β true x = x := by
    have := (I true).fixed (Θ.symm x) (mem_closedBall_zero_iff.mpr hx)
      (by
        rw [sheetSign_true]
        change -c < -1 * h x
        linarith)
    rwa [Θ.apply_symm_apply] at this
  -- ambient open sets over which the sheets are parts of the core
  let Wp : Set (Ambient d) := {x | ρ x < 1 ∧ 0 < h x} ∪ (Uf ∩ {x | 0 < h x})
  let Wm : Set (Ambient d) := {x | ρ x < 1 ∧ h x < 0} ∪ (Ut ∩ {x | h x < 0})
  let W0 : Set (Ambient d) := {x | ρ x < 1 ∧ |h x| < c} ∪ ((Uf ∩ Ut) ∩ {x | |h x| < c})
  have openWp : IsOpen Wp :=
    ((isOpen_lt cρ continuous_const).inter (isOpen_lt continuous_const ch)).union
      (openUf.inter (isOpen_lt continuous_const ch))
  have openWm : IsOpen Wm :=
    ((isOpen_lt cρ continuous_const).inter (isOpen_lt ch continuous_const)).union
      (openUt.inter (isOpen_lt ch continuous_const))
  have openW0 : IsOpen W0 :=
    ((isOpen_lt cρ continuous_const).inter (isOpen_lt ch.abs continuous_const)).union
      ((openUf.inter openUt).inter (isOpen_lt ch.abs continuous_const))
  have Wp_core {x : Ambient d} (hx : ρ x ≤ 1) (hh : 0 < h x) : x ∈ Wp := by
    rcases hx.lt_or_eq with lt | eq
    · exact Or.inl ⟨lt,hh⟩
    · exact Or.inr ⟨capf' x eq (by linarith),hh⟩
  have Wp_pos {x : Ambient d} (hx : x ∈ Wp) : 0 < h x := by
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.2
  have Wp_sheet {x : Ambient d} (hx : x ∈ Wp) (hs : x ∈ P.sheet false) : ρ x ≤ 1 := by
    rcases hx with hx | hx
    · exact hx.1.le
    · exact locf x hx.1 (notHole false hs)
  have Wm_core {x : Ambient d} (hx : ρ x ≤ 1) (hh : h x < 0) : x ∈ Wm := by
    rcases hx.lt_or_eq with lt | eq
    · exact Or.inl ⟨lt,hh⟩
    · exact Or.inr ⟨capt' x eq (by linarith),hh⟩
  have Wm_neg {x : Ambient d} (hx : x ∈ Wm) : h x < 0 := by
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.2
  have Wm_sheet {x : Ambient d} (hx : x ∈ Wm) (hs : x ∈ P.sheet true) : ρ x ≤ 1 := by
    rcases hx with hx | hx
    · exact hx.1.le
    · exact loct x hx.1 (notHole true hs)
  have W0_core {x : Ambient d} (hx : ρ x ≤ 1) (hh : |h x| < c) : x ∈ W0 := by
    have b := abs_lt.mp hh
    rcases hx.lt_or_eq with lt | eq
    · exact Or.inl ⟨lt,hh⟩
    · exact Or.inr ⟨⟨capf' x eq (by linarith [b.1]),capt' x eq (by linarith [b.2])⟩,hh⟩
  have W0_abs {x : Ambient d} (hx : x ∈ W0) : |h x| < c := by
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.2
  have W0_sheet {x : Ambient d} (hx : x ∈ W0) (k : Bool) (hs : x ∈ P.sheet k) : ρ x ≤ 1 := by
    rcases hx with hx | hx
    · exact hx.1.le
    · cases k
      · exact locf x hx.1.1 (notHole false hs)
      · exact loct x hx.1.2 (notHole true hs)
  -- core points lie on both sheets of the source
  have inRange (k : Bool) {j : Bool} (x : P.sheet j) (hx : ρ x.val ≤ 1) :
      P.embed j x ∈ range (P.embed k) :=
    ⟨⟨x.val,coreSheet k hx⟩,(P.embed_eq_iff (i := k) (j := j) ⟨x.val,coreSheet k hx⟩ x).mpr
      ⟨rfl,Or.inr ((coreIff x.val).mpr hx)⟩⟩
  have ofRange {k j : Bool} (x : P.sheet j) (hx : P.embed j x ∈ range (P.embed k)) :
      j = k ∨ ρ x.val ≤ 1 := by
    obtain ⟨y,eq⟩ := hx
    obtain ⟨vals,same | inCore⟩ := (P.embed_eq_iff y x).mp eq
    · exact Or.inl same.symm
    · rw [vals] at inCore
      exact Or.inr ((coreIff x.val).mp inCore)
  -- the two open pieces of the source
  let Of : Set P.Source := ((range (P.embed true))ᶜ ∪ P.physical ⁻¹' Wm) ∪ P.physical ⁻¹' W0
  let Ot : Set P.Source := ((range (P.embed false))ᶜ ∪ P.physical ⁻¹' Wp) ∪ P.physical ⁻¹' W0
  have closedRange (k : Bool) : IsClosed (range (P.embed k)) :=
    (isCompact_range (P.continuous_embed k)).isClosed
  have openOf : IsOpen Of :=
    ((closedRange true).isOpen_compl.union (openWm.preimage P.continuous_physical)).union
      (openW0.preimage P.continuous_physical)
  have openOt : IsOpen Ot :=
    ((closedRange false).isOpen_compl.union (openWp.preimage P.continuous_physical)).union
      (openW0.preimage P.continuous_physical)
  have Of_sheet {p : P.Source} (hp : p ∈ Of) : P.physical p ∈ P.sheet false := by
    obtain ⟨j,x,rfl⟩ := P.exists_embed p
    change x.val ∈ P.sheet false
    cases j
    · exact x.property
    · rcases hp with (hp | hp) | hp
      · exact absurd ⟨x,rfl⟩ hp
      · exact coreSheet false (Wm_sheet hp x.property)
      · exact coreSheet false (W0_sheet hp true x.property)
  have Ot_sheet {p : P.Source} (hp : p ∈ Ot) : P.physical p ∈ P.sheet true := by
    obtain ⟨j,x,rfl⟩ := P.exists_embed p
    change x.val ∈ P.sheet true
    cases j
    · rcases hp with (hp | hp) | hp
      · exact absurd ⟨x,rfl⟩ hp
      · exact coreSheet true (Wp_sheet hp x.property)
      · exact coreSheet true (W0_sheet hp false x.property)
    · exact x.property
  -- on the overlap of the pieces both charts are the identity
  have both {p : P.Source} (hf : p ∈ Of) (ht : p ∈ Ot) :
      ρ (P.physical p) ≤ 1 ∧ |h (P.physical p)| < c := by
    obtain ⟨j,x,rfl⟩ := P.exists_embed p
    change ρ x.val ≤ 1 ∧ |h x.val| < c
    have strip (hx : x.val ∈ W0) : ρ x.val ≤ 1 ∧ |h x.val| < c :=
      ⟨W0_sheet hx j x.property,W0_abs hx⟩
    rcases hf with (hf | hf) | hf
    · rcases ht with (ht | ht) | ht
      · cases j
        · exact absurd ⟨x,rfl⟩ ht
        · exact absurd ⟨x,rfl⟩ hf
      · cases j
        · exact absurd (inRange true x (Wp_sheet ht x.property)) hf
        · exact absurd ⟨x,rfl⟩ hf
      · exact strip ht
    · rcases ht with (ht | ht) | ht
      · cases j
        · exact absurd ⟨x,rfl⟩ ht
        · exact absurd (inRange false x (Wm_sheet hf x.property)) ht
      · have h1 : h x.val < 0 := Wm_neg hf
        have h2 : 0 < h x.val := Wp_pos ht
        linarith
      · exact strip ht
    · exact strip hf
  -- the glued map
  let j : P.Source → Ambient d := fun p =>
    if p ∈ Of then β false (P.physical p) else β true (P.physical p)
  have jf {p : P.Source} (hp : p ∈ Of) : j p = β false (P.physical p) := by
    change (if p ∈ Of then β false (P.physical p) else β true (P.physical p)) = _
    simp only [hp, ite_true]
  have jt {p : P.Source} (hp : p ∈ Ot) : j p = β true (P.physical p) := by
    by_cases hf : p ∈ Of
    · obtain ⟨r1,habs⟩ := both hf hp
      have b := abs_lt.mp habs
      rw [jf hf, fixf r1 b.1, fixt r1 b.2]
    · change (if p ∈ Of then β false (P.physical p) else β true (P.physical p)) = _
      simp only [hf, ite_false]
  -- the closed half below the cut and its complement
  let Xf : Set P.Source :=
    {p | p ∈ range (P.embed false) ∧ ¬ (ρ (P.physical p) ≤ 1 ∧ 0 < h (P.physical p))}
  have Xf_Of {p : P.Source} (hp : p ∈ Xf) : p ∈ Of := by
    obtain ⟨⟨x,rfl⟩,hn⟩ := hp
    by_cases hr : P.embed false x ∈ range (P.embed true)
    · rcases ofRange x hr with same | inCore
      · exact absurd same (by decide)
      · have hle : h x.val ≤ 0 := not_lt.mp fun pos => hn ⟨inCore,pos⟩
        rcases hle.lt_or_eq with neg | zero
        · exact Or.inl (Or.inr (Wm_core inCore neg))
        · refine Or.inr (W0_core inCore ?_)
          change |h x.val| < c
          rw [zero, abs_zero]
          exact hc
    · exact Or.inl (Or.inl hr)
  have Xfc_Ot {p : P.Source} (hp : p ∉ Xf) : p ∈ Ot := by
    by_cases hr : p ∈ range (P.embed false)
    · have : ρ (P.physical p) ≤ 1 ∧ 0 < h (P.physical p) := by
        by_contra hn
        exact hp ⟨hr,hn⟩
      exact Or.inl (Or.inr (Wp_core this.1 this.2))
    · exact Or.inl (Or.inl hr)
  have Xf_val {p : P.Source} (hp : p ∈ Xf) : j p = β false (P.physical p) := jf (Xf_Of hp)
  have Xfc_val {p : P.Source} (hp : p ∉ Xf) : j p = β true (P.physical p) := jt (Xfc_Ot hp)
  have Xfc_range {p : P.Source} (hp : p ∉ Xf) : p ∈ range (P.embed true) := by
    obtain ⟨k,x,rfl⟩ := P.exists_embed p
    cases k
    · have : ρ x.val ≤ 1 ∧ 0 < h x.val := by
        by_contra hn
        exact hp ⟨⟨x,rfl⟩,hn⟩
      exact inRange true x this.1
    · exact ⟨x,rfl⟩
  have Xfc_not {p : P.Source} (hp : p ∉ Xf) :
      ¬ (ρ (P.physical p) ≤ 1 ∧ h (P.physical p) ≤ 0) := by
    rintro ⟨r1,hle⟩
    apply hp
    obtain ⟨k,x,rfl⟩ := P.exists_embed p
    exact ⟨inRange false x r1,fun hn => absurd hn.2 (not_lt.mpr hle)⟩
  -- the charts on the two halves
  have imgf {x : Ambient d} (hx : x ∈ P.sheet false) :
      ρ (β false x) ≤ 1 ∧ β false x ∉ interior (H false).image := by
    have mem : β false x ∈ β false '' P.sheet false := ⟨x,hx,rfl⟩
    rw [(I false).image, core] at mem
    exact ⟨(coreIff _).mp mem.1,mem.2⟩
  have imgt {x : Ambient d} (hx : x ∈ P.sheet true) :
      ρ (β true x) ≤ 1 ∧ β true x ∉ interior (H true).image := by
    have mem : β true x ∈ β true '' P.sheet true := ⟨x,hx,rfl⟩
    rw [(I true).image, core] at mem
    exact ⟨(coreIff _).mp mem.1,mem.2⟩
  have lowf {x : Ambient d} (hx : x ∈ P.sheet false) (hn : ¬ (ρ x ≤ 1 ∧ 0 < h x)) :
      h (β false x) ≤ 0 := by
    by_contra pos
    have pos' : 0 < h (β false x) := not_le.mp pos
    have r1 := (imgf hx).1
    have fix : β false (β false x) = β false x := fixf r1 (by linarith)
    have eq : β false x = x :=
      (β false).injOn ((I false).source (coreSheet false r1)) ((I false).source hx) fix
    rw [eq] at r1 pos'
    exact hn ⟨r1,pos'⟩
  have hight {x : Ambient d} (hx : x ∈ P.sheet true) (hn : ¬ (ρ x ≤ 1 ∧ h x ≤ 0)) :
      0 < h (β true x) := by
    by_contra npos
    have le : h (β true x) ≤ 0 := not_lt.mp npos
    have r1 := (imgt hx).1
    have fix : β true (β true x) = β true x := fixt r1 (by linarith)
    have eq : β true x = x :=
      (β true).injOn ((I true).source (coreSheet true r1)) ((I true).source hx) fix
    rw [eq] at r1 le
    exact hn ⟨r1,le⟩
  -- the fixed part of the core misses the open disk of a chart
  have awayf {x : Ambient d} (hx : ρ x ≤ 1) (hh : -c < h x) : x ∉ interior (H false).image := by
    have := (imgf (coreSheet false hx)).2
    rwa [fixf hx hh] at this
  have awayt {x : Ambient d} (hx : ρ x ≤ 1) (hh : h x < c) : x ∉ interior (H true).image := by
    have := (imgt (coreSheet true hx)).2
    rwa [fixt hx hh] at this
  -- smoothness and regularity of the glued map
  have sphys : ContMDiff (𝓡∂ d) (𝓡 d) ∞ P.physical := P.region.map.contMDiff
  have regphys (p : P.Source) : Injective (mfderiv (𝓡∂ d) (𝓡 d) P.physical p) :=
    P.region.differential_injective p
  have nearf {p : P.Source} (hp : p ∈ Of) : j =ᶠ[𝓝 p] β false ∘ P.physical :=
    mem_of_superset (openOf.mem_nhds hp) (fun _ hq => jf hq)
  have neart {p : P.Source} (hp : p ∈ Ot) : j =ᶠ[𝓝 p] β true ∘ P.physical :=
    mem_of_superset (openOt.mem_nhds hp) (fun _ hq => jt hq)
  have cover (p : P.Source) : p ∈ Of ∨ p ∈ Ot := by
    by_cases hp : p ∈ Xf
    · exact Or.inl (Xf_Of hp)
    · exact Or.inr (Xfc_Ot hp)
  have sj : ContMDiff (𝓡∂ d) (𝓡 d) ∞ j := by
    intro p
    rcases cover p with hp | hp
    · have src := (I false).source (Of_sheet hp)
      have sβ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (β false) (P.physical p) :=
        ((I false).smooth.contDiffAt ((β false).open_source.mem_nhds src)).contMDiffAt
      exact (sβ.comp p (sphys p)).congr_of_eventuallyEq (nearf hp)
    · have src := (I true).source (Ot_sheet hp)
      have sβ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (β true) (P.physical p) :=
        ((I true).smooth.contDiffAt ((β true).open_source.mem_nhds src)).contMDiffAt
      exact (sβ.comp p (sphys p)).congr_of_eventuallyEq (neart hp)
  have regj (p : P.Source) : Injective (mfderiv (𝓡∂ d) (𝓡 d) j p) := by
    rcases cover p with hp | hp
    · rw [(nearf hp).mfderiv_eq]
      exact regular_postchart (β false) (I false).smooth (I false).smooth_symm
        ((I false).source (Of_sheet hp)) ((sphys p).mdifferentiableAt (by simp)) (regphys p)
    · rw [(neart hp).mfderiv_eq]
      exact regular_postchart (β true) (I true).smooth (I true).smooth_symm
        ((I true).source (Ot_sheet hp)) ((sphys p).mdifferentiableAt (by simp)) (regphys p)
  let k : ImmersedRegion d P.Source P.atlas.Boundary :=
    { boundary := P.region.boundary
      map := ⟨j,sj⟩
      differential_injective := regj }
  -- injectivity
  have Xf_sheet {p : P.Source} (hp : p ∈ Xf) : P.physical p ∈ P.sheet false := Of_sheet (Xf_Of hp)
  have Xfc_sheet {p : P.Source} (hp : p ∉ Xf) : P.physical p ∈ P.sheet true :=
    Ot_sheet (Xfc_Ot hp)
  have sameSheet (i : Bool) {p q : P.Source} (hp : p ∈ range (P.embed i))
      (hq : q ∈ range (P.embed i)) (eq : P.physical p = P.physical q) : p = q := by
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact congrArg (P.embed i) (Subtype.ext eq)
  have injj : Injective j := by
    intro p q eq
    by_cases hp : p ∈ Xf
    · by_cases hq : q ∈ Xf
      · rw [Xf_val hp, Xf_val hq] at eq
        exact sameSheet false hp.1 hq.1
          ((β false).injOn ((I false).source (Xf_sheet hp)) ((I false).source (Xf_sheet hq)) eq)
      · exfalso
        have l1 := lowf (Xf_sheet hp) hp.2
        have l2 := hight (Xfc_sheet hq) (Xfc_not hq)
        rw [← Xf_val hp] at l1
        rw [← Xfc_val hq, ← eq] at l2
        linarith
    · by_cases hq : q ∈ Xf
      · exfalso
        have l1 := lowf (Xf_sheet hq) hq.2
        have l2 := hight (Xfc_sheet hp) (Xfc_not hp)
        rw [← Xf_val hq, ← eq] at l1
        rw [← Xfc_val hp] at l2
        linarith
      · rw [Xfc_val hp, Xfc_val hq] at eq
        exact sameSheet true (Xfc_range hp) (Xfc_range hq)
          ((β true).injOn ((I true).source (Xfc_sheet hp)) ((I true).source (Xfc_sheet hq)) eq)
  -- the range
  have rangej : range j =
      Θ '' closedBall 0 1 \ (interior (H false).image ∪ interior (H true).image) := by
    apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      by_cases hp : p ∈ Xf
      · rw [Xf_val hp]
        obtain ⟨r1,out⟩ := imgf (Xf_sheet hp)
        have low := lowf (Xf_sheet hp) hp.2
        refine ⟨by rw [core]; exact (coreIff _).mpr r1,?_⟩
        rintro (hin | hin)
        · exact out hin
        · exact awayt r1 (by linarith) hin
      · rw [Xfc_val hp]
        obtain ⟨r1,out⟩ := imgt (Xfc_sheet hp)
        have high := hight (Xfc_sheet hp) (Xfc_not hp)
        refine ⟨by rw [core]; exact (coreIff _).mpr r1,?_⟩
        rintro (hin | hin)
        · exact awayf r1 (by linarith) hin
        · exact out hin
    · rintro y ⟨hy,hout⟩
      have r1 : ρ y ≤ 1 := (coreIff y).mp (core ▸ hy)
      by_cases hle : h y ≤ 0
      · have mem : y ∈ β false '' P.sheet false := by
          rw [(I false).image]
          exact ⟨hy,fun hin => hout (Or.inl hin)⟩
        obtain ⟨x,hx,rfl⟩ := mem
        have hn : ¬ (ρ x ≤ 1 ∧ 0 < h x) := by
          rintro ⟨rx,pos⟩
          rw [fixf rx (by linarith)] at hle
          linarith
        have hp : P.embed false ⟨x,hx⟩ ∈ Xf := ⟨⟨⟨x,hx⟩,rfl⟩,hn⟩
        exact ⟨P.embed false ⟨x,hx⟩,Xf_val hp⟩
      · have pos : 0 < h y := not_le.mp hle
        have mem : y ∈ β true '' P.sheet true := by
          rw [(I true).image]
          exact ⟨hy,fun hin => hout (Or.inr hin)⟩
        obtain ⟨x,hx,rfl⟩ := mem
        have hn : ¬ (ρ x ≤ 1 ∧ h x ≤ 0) := by
          rintro ⟨rx,le⟩
          rw [fixt rx (by linarith)] at pos
          linarith
        have hp : P.embed true ⟨x,hx⟩ ∉ Xf := by
          rintro ⟨hr,hn'⟩
          rcases ofRange (⟨x,hx⟩ : P.sheet true) hr with same | inCore
          · exact absurd same (by decide)
          · exact hn ⟨inCore,not_lt.mp fun pos' => hn' ⟨inCore,pos'⟩⟩
        exact ⟨P.embed true ⟨x,hx⟩,Xfc_val hp⟩
  -- the two disks are apart
  have subf : (H false).image ⊆ {x | h x ≤ -c} := by
    rw [← (H false).closure_interior_image]
    apply closure_minimal _ (isClosed_le ch continuous_const)
    intro x hx
    have r1 : ρ x < 1 := (ballIff x).mp ((I false).inside (interior_subset hx))
    by_contra hgt
    exact awayf r1.le (not_le.mp hgt) hx
  have subt : (H true).image ⊆ {x | c ≤ h x} := by
    rw [← (H true).closure_interior_image]
    apply closure_minimal _ (isClosed_le continuous_const ch)
    intro x hx
    have r1 : ρ x < 1 := (ballIff x).mp ((I true).inside (interior_subset hx))
    by_contra hlt
    exact awayt r1.le (not_le.mp hlt) hx
  let body : SmoothDiskEmbedding d := (SmoothDiskEmbedding.round 0 1 one_pos).postcompose Θ
  have bodyImage : body.image = Θ '' closedBall 0 1 := by
    rw [SmoothDiskEmbedding.postcompose_image, SmoothDiskEmbedding.round_image]
  have bodyInterior : interior body.image = Θ '' ball 0 1 := by
    rw [bodyImage]
    have := Θ.toHomeomorph.image_interior (closedBall (0 : Ambient d) 1)
    rw [interior_closedBall _ one_ne_zero] at this
    exact this.symm
  let Q : PuncturedPresentation d P.Source P.atlas.Boundary :=
    { j := k
      injective := injj
      body := body
      hole := H
      inside := fun i => by
        rw [bodyInterior]
        exact (I i).inside
      apart := by
        apply disjoint_left.mpr
        intro x hf ht
        have l1 : h x ≤ -c := subf hf
        have l2 : c ≤ h x := subt ht
        linarith
      occupied := by
        rw [bodyImage]
        exact rangej }
  refine ⟨Q,bodyImage.trans core,fun _ => rfl,?_,?_⟩
  · intro x hn
    have hp : P.embed false x ∈ Xf :=
      ⟨⟨x,rfl⟩,fun hh => hn ⟨(coreIff x.val).mpr hh.1,hh.2⟩⟩
    exact Xf_val hp
  · intro x hn
    have hp : P.embed true x ∉ Xf := by
      rintro ⟨hr,hn'⟩
      rcases ofRange x hr with same | inCore
      · exact absurd same (by decide)
      · exact hn ⟨(coreIff x.val).mpr inCore,not_lt.mp fun pos => hn' ⟨inCore,pos⟩⟩
    exact Xfc_val hp

end Glue

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.regular_postchart,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.CapExterior_local,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_puncturedPresentation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_puncturedPresentation
