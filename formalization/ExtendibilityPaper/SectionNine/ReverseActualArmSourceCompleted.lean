import ExtendibilityPaper.SectionNine.ReverseActualArmSource
import ExtendibilityPaper.SectionNine.ReverseUniformCompletedArmRecipe
import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame

/-! The source of the reverse bridge on its two actual completed arms.

The outer filling is a round closed ball containing the closed support.
The two sheets are this ball with the open hole `Gu`, respectively `Gl`,
removed. By the completed arm identities the first sheet is the annulus
outside the support together with the closure of `B` and the core, and the
second is that annulus together with the closure of `D` and the core. The
core `C` is the common part.

The hypotheses of the doubling are derived from `CompletedArms`. The core
is closed and lies in both sheets. At a core point the support is an open
neighborhood which misses the annulus, and the point is off the closure of
`B` or off the closure of `D`, since these are separated. So near it one
sheet is the core. No condition on the contact of the two hole boundaries
with the core, and no transverse cylinder at the equator, is used.

The material pieces of Proposition 9.12 are then subsets of the doubled
source: the two copies of the annulus, the closures of `B` and of `D` on
their own sheets, and the core. The set identities between them are those
required of the bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall MicroRecipe ReverseCompletedArm
variable {d : ℕ} [NeZero d]

/-- A regular defining function of a smooth disk. -/
def diskFunction (G : SmoothDiskEmbedding d) : Ambient d → ℝ :=
  (FilledDiskExterior.exists_regular_defining_function G).choose

theorem diskFunction_spec (G : SmoothDiskEmbedding d) :
    ContDiff ℝ ∞ (diskFunction G) ∧ {z | diskFunction G z≤1}=G.image ∧
      {z | diskFunction G z<1}=interior G.image ∧
      ∀ z, diskFunction G z=1 → 0<‖fderiv ℝ (diskFunction G) z‖ :=
  (FilledDiskExterior.exists_regular_defining_function G).choose_spec

theorem literalRegion_diskFunction (G : SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) :
    literalRegion (diskFunction G) 1 c L=closedBall c L \ interior G.image := by
  rw [←(diskFunction_spec G).2.2.1]
  ext z
  constructor
  · rintro ⟨hb,hg⟩
    have ge : 1≤diskFunction G z := hg
    exact ⟨hb,fun lt : diskFunction G z<1 => absurd lt (not_lt.mpr ge)⟩
  · rintro ⟨hb,hg⟩
    have ge : ¬ diskFunction G z<1 := hg
    exact ⟨hb,(not_lt.mp ge : 1≤diskFunction G z)⟩

/-- The pair of sheets cut from a round ball by two smooth disks. -/
def ofDisks (c : Ambient d) (L : ℝ) (hL : 0<L) (G : Bool → SmoothDiskEmbedding d)
    (inside : ∀ i, (G i).image ⊆ ball c L) (K : Set (Ambient d)) (closed : IsClosed K)
    (ne : K.Nonempty) (sub : ∀ i, K ⊆ closedBall c L \ interior (G i).image)
    (dominant : ∀ x ∈ K, ∃ (i : Bool) (O : Set (Ambient d)), IsOpen O ∧ x ∈ O ∧
      O ∩ (closedBall c L \ interior (G i).image) ⊆ K) : SheetPair d where
  center := c
  radius := L
  radius_pos := hL
  hole := fun i => diskFunction (G i)
  smooth := fun i => (diskFunction_spec (G i)).1
  inside := fun i => by
    rw [(diskFunction_spec (G i)).2.1]
    exact inside i
  regular := fun i z => (diskFunction_spec (G i)).2.2.2 z.val z.property
  core := K
  closed_core := closed
  nonempty_core := ne
  core_sheet := fun i => by
    rw [literalRegion_diskFunction]
    exact sub i
  dominant := fun x hx => by
    obtain ⟨i,O,op,xO,h⟩ := dominant x hx
    refine ⟨i,O,op,xO,?_⟩
    rw [literalRegion_diskFunction]
    exact h

/-- A source point over the outer sphere is a boundary point of the source. -/
theorem SheetPair.isBoundaryPoint_of_outer (P : SheetPair d) (p : P.Source)
    (h : ‖P.physical p-P.center‖=P.radius) :
    letI := P.atlas.chartedSpace
    (𝓡∂ d).IsBoundaryPoint p := by
  obtain ⟨_,_,iff⟩ := P.isBoundaryPoint_iff p
  exact iff.mpr (Or.inr h)

section Arms
variable (F : SmoothDiskEmbedding d) (i : Fin d) {a δ : ℝ} {J Gu Gl : SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0<a) (hδ : 0<δ) (hJ : J.image=q.C) {c : Ambient d} {L : ℝ} (hL : 0<L)
  (big : closure q.support ⊆ ball c L)

include CA ha in
theorem isOpen_support : IsOpen q.support := by
  rw [CA.support,F.configuration_support_eq_thickening i ha]
  exact isOpen_thickening

omit [NeZero d] in
theorem core_subset_support (q : Configuration (Ambient d)) : q.C ⊆ q.support :=
  fun _ hx => Or.inl (Or.inl (Or.inr hx))

include CA hδ in
/-- The closures of the two attaching regions are disjoint. -/
theorem closure_separated {x : Ambient d} (hB : x ∈ closure q.B) (hD : x ∈ closure q.D) :
    False := by
  obtain ⟨b,hb,db⟩ := Metric.mem_closure_iff.mp hB (δ/2) (by linarith)
  obtain ⟨e,he,de⟩ := Metric.mem_closure_iff.mp hD (δ/2) (by linarith)
  have far := CA.separated b hb e he
  have tri := dist_triangle_left b e x
  linarith

include CA big in
theorem lower_sheet : closedBall c L \ interior Gu.image=
    (closedBall c L \ q.support) ∪ closure q.B ∪ q.C :=
  CA.lower_arm _ (big.trans ball_subset_closedBall)

include CA big in
theorem upper_sheet : closedBall c L \ interior Gl.image=
    (closedBall c L \ q.support) ∪ closure q.D ∪ q.C :=
  CA.upper_arm _ (big.trans ball_subset_closedBall)

/-- The two sheets of the reverse bridge on its actual completed arms. The
sheet `false` has the hole `Gu` and the sheet `true` has the hole `Gl`. -/
def armPair : SheetPair d :=
  ofDisks c L hL (fun k => cond k Gl Gu)
    (fun k => by
      cases k
      · exact CA.upper_hole.trans big
      · exact CA.lower_hole.trans big)
    q.C (hJ ▸ J.isClosed_image)
    (hJ ▸ J.interior_image_nonempty.mono interior_subset)
    (fun k => by
      cases k
      · change q.C ⊆ closedBall c L \ interior Gu.image
        rw [lower_sheet F i CA big]
        exact fun _ hx => Or.inr hx
      · change q.C ⊆ closedBall c L \ interior Gl.image
        rw [upper_sheet F i CA big]
        exact fun _ hx => Or.inr hx)
    (fun x hx => by
      have inSupp := core_subset_support q hx
      have openS := isOpen_support F i CA ha
      by_cases hD : x ∈ closure q.D
      · have hB : x ∉ closure q.B := fun hB => closure_separated F i CA hδ hB hD
        refine ⟨false,q.support ∩ (closure q.B)ᶜ,openS.inter isClosed_closure.isOpen_compl,
          ⟨inSupp,hB⟩,?_⟩
        rintro y ⟨⟨ys,yB⟩,ysheet⟩
        change y ∈ closedBall c L \ interior Gu.image at ysheet
        rw [lower_sheet F i CA big] at ysheet
        rcases ysheet with (out|inB)|inC
        · exact absurd ys out.2
        · exact absurd inB yB
        · exact inC
      · refine ⟨true,q.support ∩ (closure q.D)ᶜ,openS.inter isClosed_closure.isOpen_compl,
          ⟨inSupp,hD⟩,?_⟩
        rintro y ⟨⟨ys,yD⟩,ysheet⟩
        change y ∈ closedBall c L \ interior Gl.image at ysheet
        rw [upper_sheet F i CA big] at ysheet
        rcases ysheet with (out|inD)|inC
        · exact absurd ys out.2
        · exact absurd inD yD
        · exact inC)

local notation "P" => armPair F i CA ha hδ hJ hL big

theorem armPair_core : (P).core=q.C := rfl

/-- The first physical arm: the outer ball with the open hole `Gu` removed.
It is the annulus outside the support with the closure of `B` and the
core. -/
theorem armPair_sheet_false : (P).sheet false=closedBall c L \ interior Gu.image ∧
    (P).sheet false=(closedBall c L \ q.support) ∪ closure q.B ∪ q.C := by
  have eq : (P).sheet false=closedBall c L \ interior Gu.image :=
    literalRegion_diskFunction Gu c L
  exact ⟨eq,eq.trans (lower_sheet F i CA big)⟩

/-- The second physical arm: the outer ball with the open hole `Gl`
removed. It is the annulus outside the support with the closure of `D` and
the core. -/
theorem armPair_sheet_true : (P).sheet true=closedBall c L \ interior Gl.image ∧
    (P).sheet true=(closedBall c L \ q.support) ∪ closure q.D ∪ q.C := by
  have eq : (P).sheet true=closedBall c L \ interior Gl.image :=
    literalRegion_diskFunction Gl c L
  exact ⟨eq,eq.trans (upper_sheet F i CA big)⟩

/-- The copy of the outer annulus on the sheet `k`. -/
def annulusPiece (k : Bool) : Set (P).Source := (P).embed k '' {x | x.val ∉ q.support}

/-- The closure of `B` on the first sheet. -/
def lowerPiece : Set (P).Source := (P).embed false '' {x | x.val ∈ closure q.B}

/-- The closure of `D` on the second sheet. -/
def upperPiece : Set (P).Source := (P).embed true '' {x | x.val ∈ closure q.D}

/-- The core, common to both sheets. -/
def corePiece : Set (P).Source := (P).physical ⁻¹' q.C

theorem corePiece_subset_range (k : Bool) :
    corePiece F i CA ha hδ hJ hL big ⊆ range ((P).embed k) := by
  intro p hp
  have both : p ∈ range ((P).embed false) ∩ range ((P).embed true) := by
    rw [(P).range_embed_inter]
    exact hp
  cases k
  · exact both.1
  · exact both.2

/-- The first arm of the source is its annulus, the closure of `B` and the
core. -/
theorem range_embed_false : range ((P).embed false)=annulusPiece F i CA ha hδ hJ hL big false ∪
    (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have mem := (armPair_sheet_false F i CA ha hδ hJ hL big).2.subset x.property
    rcases mem with (out|inB)|inC
    · exact Or.inl ⟨x,out.2,rfl⟩
    · exact Or.inr (Or.inl ⟨x,inB,rfl⟩)
    · exact Or.inr (Or.inr inC)
  · rintro p (⟨x,_,rfl⟩|⟨x,_,rfl⟩|hp)
    · exact ⟨x,rfl⟩
    · exact ⟨x,rfl⟩
    · exact corePiece_subset_range F i CA ha hδ hJ hL big false hp

/-- The second arm of the source is its annulus, the core and the closure
of `D`. -/
theorem range_embed_true : range ((P).embed true)=annulusPiece F i CA ha hδ hJ hL big true ∪
    (corePiece F i CA ha hδ hJ hL big ∪ upperPiece F i CA ha hδ hJ hL big) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have mem := (armPair_sheet_true F i CA ha hδ hJ hL big).2.subset x.property
    rcases mem with (out|inD)|inC
    · exact Or.inl ⟨x,out.2,rfl⟩
    · exact Or.inr (Or.inr ⟨x,inD,rfl⟩)
    · exact Or.inr (Or.inl inC)
  · rintro p (⟨x,_,rfl⟩|hp|⟨x,_,rfl⟩)
    · exact ⟨x,rfl⟩
    · exact corePiece_subset_range F i CA ha hδ hJ hL big true hp
    · exact ⟨x,rfl⟩

/-- The two attaching pieces meet only in the core. -/
theorem lowerPiece_inter_upperPiece : lowerPiece F i CA ha hδ hJ hL big ∩
    upperPiece F i CA ha hδ hJ hL big ⊆ corePiece F i CA ha hδ hJ hL big := by
  rintro _ ⟨⟨x,_,rfl⟩,⟨y,_,eq⟩⟩
  obtain ⟨_,same|inCore⟩ := ((P).embed_eq_iff x y).mp eq.symm
  · exact absurd same (by decide)
  · exact inCore

/-- The two copies of the annulus are disjoint. -/
theorem annulusPiece_disjoint : Disjoint (annulusPiece F i CA ha hδ hJ hL big false)
    (annulusPiece F i CA ha hδ hJ hL big true) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,_,eq⟩
  obtain ⟨_,same|inCore⟩ := ((P).embed_eq_iff x y).mp eq.symm
  · exact absurd same (by decide)
  · exact hx (core_subset_support q inCore)

/-- The first annulus meets the tube only along the frontier of the support,
inside the closure of `B`. -/
theorem annulusPiece_false_inter : annulusPiece F i CA ha hδ hJ hL big false ∩
    (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big) ⊆
    (P).embed false '' {x | x.val ∈ frontier q.support} ∩ lowerPiece F i CA ha hδ hJ hL big := by
  rintro _ ⟨⟨x,hx,rfl⟩,(⟨y,hy,eq⟩|inC)|⟨y,_,eq⟩⟩
  · have same : y=x := (P).embed_injective false eq
    subst same
    have inB : y.val ∈ closure q.B := hy
    have inClosure : y.val ∈ closure q.support :=
      closure_mono (fun _ h => Or.inl (Or.inl (Or.inl h))) inB
    refine ⟨⟨y,⟨inClosure,fun h => hx (interior_subset h)⟩,rfl⟩,⟨y,hy,rfl⟩⟩
  · exact absurd (core_subset_support q inC) hx
  · obtain ⟨_,same|inCore⟩ := ((P).embed_eq_iff x y).mp eq.symm
    · exact absurd same (by decide)
    · exact absurd (core_subset_support q inCore) hx

/-- The second annulus meets the tube only along the frontier of the
support, inside the closure of `D`. -/
theorem annulusPiece_true_inter : annulusPiece F i CA ha hδ hJ hL big true ∩
    (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big) ⊆
    (P).embed true '' {x | x.val ∈ frontier q.support} ∩ upperPiece F i CA ha hδ hJ hL big := by
  rintro _ ⟨⟨x,hx,rfl⟩,(⟨y,_,eq⟩|inC)|⟨y,hy,eq⟩⟩
  · obtain ⟨vals,same|inCore⟩ := ((P).embed_eq_iff y x).mp eq
    · exact absurd same (by decide)
    · have inSupp : y.val ∈ q.support := core_subset_support q inCore
      rw [vals] at inSupp
      exact (hx inSupp).elim
  · exact absurd (core_subset_support q inC) hx
  · have same : y=x := (P).embed_injective true eq
    subst same
    have inD : y.val ∈ closure q.D := hy
    have inClosure : y.val ∈ closure q.support :=
      closure_mono (fun _ h => Or.inl (Or.inr h)) inD
    refine ⟨⟨y,⟨inClosure,fun h => hx (interior_subset h)⟩,rfl⟩,⟨y,hy,rfl⟩⟩

/-- The source is the two annuli together with the tube. -/
theorem source_cover (p : (P).Source) : p ∈ annulusPiece F i CA ha hδ hJ hL big false ∨
    p ∈ annulusPiece F i CA ha hδ hJ hL big true ∨
    p ∈ lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big := by
  have cover : p ∈ range ((P).embed false) ∪ range ((P).embed true) := by
    rw [(P).range_embed_union]
    exact mem_univ p
  rcases cover with h|h
  · rw [range_embed_false] at h
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  · rw [range_embed_true] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The tube is closed in the source. -/
theorem isClosed_tube : IsClosed (lowerPiece F i CA ha hδ hJ hL big ∪
    corePiece F i CA ha hδ hJ hL big ∪ upperPiece F i CA ha hδ hJ hL big) := by
  have lower : IsClosed (lowerPiece F i CA ha hδ hJ hL big) :=
    ((isClosed_closure.preimage continuous_subtype_val).isCompact.image
      ((P).continuous_embed false)).isClosed
  have upper : IsClosed (upperPiece F i CA ha hδ hJ hL big) :=
    ((isClosed_closure.preimage continuous_subtype_val).isCompact.image
      ((P).continuous_embed true)).isClosed
  have core : IsClosed (corePiece F i CA ha hδ hJ hL big) :=
    (P).closed_core.preimage (P).continuous_physical
  exact (lower.union core).union upper

/-- The tube lies physically in the closed support. -/
theorem physical_tube_subset : (P).physical '' (lowerPiece F i CA ha hδ hJ hL big ∪
    corePiece F i CA ha hδ hJ hL big ∪ upperPiece F i CA ha hδ hJ hL big) ⊆ closure q.support := by
  rintro _ ⟨p,(⟨x,hx,rfl⟩|inC)|⟨x,hx,rfl⟩,rfl⟩
  · exact closure_mono (fun _ h => Or.inl (Or.inl (Or.inl h))) hx
  · exact subset_closure (core_subset_support q inC)
  · exact closure_mono (fun _ h => Or.inl (Or.inr h)) hx

/-- Each copy of the annulus is mapped onto the annulus outside the
support. -/
theorem physical_annulusPiece (k : Bool) :
    (P).physical '' annulusPiece F i CA ha hδ hJ hL big k=closedBall c L \ q.support := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨?_,hx⟩
    cases k
    · exact ((armPair_sheet_false F i CA ha hδ hJ hL big).1.subset x.property).1
    · exact ((armPair_sheet_true F i CA ha hδ hJ hL big).1.subset x.property).1
  · intro z hz
    have mem : z ∈ (P).sheet k := by
      cases k
      · rw [(armPair_sheet_false F i CA ha hδ hJ hL big).2]
        exact Or.inl (Or.inl hz)
      · rw [(armPair_sheet_true F i CA ha hδ hJ hL big).2]
        exact Or.inl (Or.inl hz)
    exact ⟨(P).embed k ⟨z,mem⟩,⟨⟨z,mem⟩,hz.2,rfl⟩,rfl⟩

/-- The source is two-ended over the annulus: every point of the annulus
outside the support is the position of two different source points, one on
each sheet. In particular the immersion is not injective. -/
theorem annulus_doubled {z : Ambient d} (hz : z ∈ closedBall c L \ q.support) :
    ∃ p₁ p₂ : (P).Source, p₁ ∈ annulusPiece F i CA ha hδ hJ hL big false ∧
      p₂ ∈ annulusPiece F i CA ha hδ hJ hL big true ∧ p₁≠p₂ ∧
      (P).physical p₁=z ∧ (P).physical p₂=z := by
  have m₀ : z ∈ (P).sheet false := by
    rw [(armPair_sheet_false F i CA ha hδ hJ hL big).2]
    exact Or.inl (Or.inl hz)
  have m₁ : z ∈ (P).sheet true := by
    rw [(armPair_sheet_true F i CA ha hδ hJ hL big).2]
    exact Or.inl (Or.inl hz)
  refine ⟨(P).embed false ⟨z,m₀⟩,(P).embed true ⟨z,m₁⟩,⟨⟨z,m₀⟩,hz.2,rfl⟩,⟨⟨z,m₁⟩,hz.2,rfl⟩,?_,rfl,rfl⟩
  intro eq
  obtain ⟨_,same|inCore⟩ := ((P).embed_eq_iff (i:=false) (j:=true) ⟨z,m₀⟩ ⟨z,m₁⟩).mp eq
  · exact absurd same (by decide)
  · exact hz.2 (core_subset_support q inCore)

end Arms

/-- The source of the reverse bridge in the selected physical recipe of
Theorem 9.13. For the completed arms of the recipe and every round ball
containing the closed support there is a compact smooth manifold with
boundary and a smooth immersion of it with the following properties. Two
continuous injective sheet maps cover the source, the immersion is the
inclusion on each, their images are the ball with the open hole `Gu`,
respectively `Gl`, removed, and two sheet points are one source point
exactly when they are the same point of the core. -/
theorem exists_recipe_arm_source {n : ℕ} {m r b R : ℝ} (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))),
      Configuration.Stronger q p.configuration ∧ J.image=q.C ∧
      CompletedArms F (Fin.last n) (m*r) (m*r/20) J q Gu Gl ∧
      ∀ (c : Ambient (n+1)) (L : ℝ), 0<L → closure q.support ⊆ ball c L →
        ∃ P : SheetPair (n+1), P.core=q.C ∧
          P.sheet false=closedBall c L \ interior Gu.image ∧
          P.sheet false=(closedBall c L \ q.support) ∪ closure q.B ∪ q.C ∧
          P.sheet true=closedBall c L \ interior Gl.image ∧
          P.sheet true=(closedBall c L \ q.support) ∪ closure q.D ∪ q.C := by
  obtain ⟨F,J,Gu,Gl,q,_,_,strong,hJ,_,CA⟩ := exists_uniform_completed_arm_disks hm hr p hlarge
  have ha : 0 < m*r := mul_pos hm hr
  refine ⟨F,J,Gu,Gl,q,strong,hJ,CA,fun c L hL big => ?_⟩
  refine ⟨armPair F (Fin.last n) CA ha (by positivity) hJ hL big,rfl,
    (armPair_sheet_false F (Fin.last n) CA ha (by positivity) hJ hL big).1,
    (armPair_sheet_false F (Fin.last n) CA ha (by positivity) hJ hL big).2,
    (armPair_sheet_true F (Fin.last n) CA ha (by positivity) hJ hL big).1,
    (armPair_sheet_true F (Fin.last n) CA ha (by positivity) hJ hL big).2⟩

end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_sheet_false,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.armPair_sheet_true,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.range_embed_false,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.range_embed_true,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.annulusPiece_false_inter,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.annulusPiece_true_inter,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.annulusPiece_disjoint,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.source_cover,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.isClosed_tube,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.physical_annulusPiece,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.annulus_doubled,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isBoundaryPoint_of_outer,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.lowerPiece_inter_upperPiece,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.physical_tube_subset,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_recipe_arm_source] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_recipe_arm_source
