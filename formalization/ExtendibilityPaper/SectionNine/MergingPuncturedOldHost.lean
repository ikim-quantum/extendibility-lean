import ExtendibilityPaper.SectionNine.ReverseArmSourceTameShell

/-! # The old host of the standard merging construction

The old host is the round closed ball `closedBall c L` with the interiors of
the two embedded physical disks `O false` and `O true` removed. It is the
parent to which the bridge is attached along the two spheres `∂(O j)`. Its
third boundary component is the outer sphere, which is not glued.

The inputs are a *placement*: both disks have tame boundaries at radius `R`,
their images are farther apart than `δ`, and their `δ`-neighborhoods lie in
the ball. No collar, normal field, chart or frontier description of the host
is assumed. A placement exists for every sufficiently large radius.

Near each of its points the host agrees with one of the two shells between the
round ball and a single disk. This transports the outward normals, the
injective inward normal collar and the regular defining germs of the shells to
the host. The host is then a sheeted material on its own subtype, with the
inclusion as physical map, and the generic tameness statement for materials
gives a smooth atlas whose intrinsic boundary is the frontier and which is
tame at every radius `τ` with `2τ ≤ R`, `2τ ≤ L` and `2τ < δ`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ReverseActualArmSource

variable {d : ℕ} [NeZero d]

/-- The old host: the round ball with the two open physical disks removed. -/
def oldHost (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) : Set (Ambient d) :=
  closedBall c L \ ⋃ j, interior (O j).image

theorem isCompact_oldHost (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) :
    IsCompact (oldHost O c L) :=
  (isCompact_closedBall c L).diff (isOpen_iUnion fun _ => isOpen_interior)

theorem isClosed_oldHost (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) :
    IsClosed (oldHost O c L) := (isCompact_oldHost O c L).isClosed

instance compactSpace_oldHost (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) :
    CompactSpace ↥(oldHost O c L) := isCompact_iff_compactSpace.mp (isCompact_oldHost O c L)

/-- The placement of the two physical disks in the host ball. These are the
only geometric inputs: tameness of the two boundary spheres at radius `R`,
their separation, and the enclosure margin. -/
structure Placement (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L R δ : ℝ) : Prop where
  radius_pos : 0 < L
  tame : ∀ j, (O j).IsTameBoundary R
  gap_pos : 0 < δ
  apart : ∀ x ∈ (O false).image, ∀ y ∈ (O true).image, δ < dist x y
  enclosed : ∀ j, thickening δ (O j).image ⊆ closedBall c L

/-- Every sufficiently large ball about any centre is a placement. -/
theorem exists_placement (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) {R δ : ℝ}
    (tame : ∀ j, (O j).IsTameBoundary R) (hδ : 0 < δ)
    (apart : ∀ x ∈ (O false).image, ∀ y ∈ (O true).image, δ < dist x y) :
    ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → Placement O c L R δ := by
  have bdd : Bornology.IsBounded (⋃ j, (O j).image) :=
    (isCompact_iUnion fun j => (O j).isCompact_image).isBounded
  obtain ⟨ρ,hρ⟩ := bdd.subset_closedBall c
  refine ⟨max 1 (ρ+δ),fun L hL => ⟨by linarith [le_max_left 1 (ρ+δ)],tame,hδ,apart,?_⟩⟩
  intro j z hz
  obtain ⟨y,hy,hzy⟩ := mem_thickening_iff.mp hz
  have inBall : dist y c ≤ ρ := mem_closedBall.mp (hρ (mem_iUnion.mpr ⟨j,hy⟩))
  rw [mem_closedBall]
  linarith [dist_triangle z y c,le_max_right 1 (ρ+δ)]

/-- Away from the other disk the host is the shell between the round ball
and one disk. -/
theorem eventually_shell (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) {L : ℝ} (hL : 0 < L)
    (j : Bool) {x : Ambient d} (hx : x ∉ (O (!j)).image) :
    ∀ᶠ z in 𝓝 x, z ∈ oldHost O c L ↔ z ∈ shell (SmoothDiskEmbedding.round c L hL) (O j) := by
  filter_upwards [(O (!j)).isClosed_image.isOpen_compl.mem_nhds hx] with z hz
  rw [shell,SmoothDiskEmbedding.round_image]
  constructor
  · rintro ⟨hb,hn⟩
    exact ⟨hb,fun hi => hn (mem_iUnion.mpr ⟨j,hi⟩)⟩
  · rintro ⟨hb,hn⟩
    refine ⟨hb,fun hi => ?_⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    by_cases e : k=j
    · exact hn (e ▸ hk)
    · have other : k=(!j) := by
        cases k <;> cases j
        · exact absurd rfl e
        · rfl
        · rfl
        · exact absurd rfl e
      exact hz (other ▸ interior_subset hk)

namespace Placement
variable {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

theorem disjoint_images (P : Placement O c L R δ) {x : Ambient d} (hf : x ∈ (O false).image)
    (ht : x ∈ (O true).image) : False := by
  have h := P.apart x hf x ht
  rw [dist_self] at h
  exact lt_asymm P.gap_pos h

theorem notMem_other (P : Placement O c L R δ) (j : Bool) {x : Ambient d}
    (hx : x ∈ (O j).image) : x ∉ (O (!j)).image := by
  intro h
  cases j
  · exact P.disjoint_images hx h
  · exact P.disjoint_images h hx

theorem exists_side (P : Placement O c L R δ) (x : Ambient d) : ∃ j, x ∉ (O (!j)).image := by
  by_cases h : x ∈ (O true).image
  · exact ⟨true,P.notMem_other true h⟩
  · exact ⟨false,h⟩

theorem enclosed_round (P : Placement O c L R δ) (j : Bool) :
    thickening δ (O j).image ⊆ (SmoothDiskEmbedding.round c L P.radius_pos).image := by
  rw [SmoothDiskEmbedding.round_image]
  exact P.enclosed j

/-- The disks lie in the open ball. -/
theorem image_subset_ball (P : Placement O c L R δ) (j : Bool) : (O j).image ⊆ ball c L := by
  have h := interior_maximal (P.enclosed j) isOpen_thickening
  rw [interior_closedBall c P.radius_pos.ne'] at h
  exact (self_subset_thickening P.gap_pos _).trans h

/-- A point of the outer sphere lies on neither disk. -/
theorem sphere_notMem (P : Placement O c L R δ) (j : Bool) {x : Ambient d} (hx : x ∈ sphere c L) :
    x ∉ (O j).image := fun h => by
  have inBall := mem_ball.mp (P.image_subset_ball j h)
  rw [mem_sphere.mp hx] at inBall
  exact lt_irrefl _ inBall

theorem sphere_subset (P : Placement O c L R δ) : sphere c L ⊆ oldHost O c L := fun x hx =>
  ⟨sphere_subset_closedBall hx,fun hi => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact P.sphere_notMem j hx (interior_subset hj)⟩

theorem frontier_disk_subset (P : Placement O c L R δ) (j : Bool) :
    frontier (O j).image ⊆ oldHost O c L := fun x hx => by
  have inO := (O j).isClosed_image.frontier_subset hx
  refine ⟨ball_subset_closedBall (P.image_subset_ball j inO),fun hi => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hi
  by_cases e : k=j
  · exact hx.2 (e ▸ hk)
  · have other : k=(!j) := by
      cases k <;> cases j
      · exact absurd rfl e
      · rfl
      · rfl
      · exact absurd rfl e
    exact P.notMem_other j inO (other ▸ interior_subset hk)

/-- The frontier of the host is the disjoint union of the outer sphere and
the two boundary spheres of the disks. -/
theorem frontier_eq (P : Placement O c L R δ) :
    frontier (oldHost O c L)=sphere c L ∪ ⋃ j, frontier (O j).image := by
  have hL := P.radius_pos
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j,hj⟩ := P.exists_side x
    have ev := eventually_shell O c hL j hj
    rcases frontier_shell_subset P.gap_pos (P.enclosed_round j) (mem_frontier_congr ev hx) with h|h
    · rw [SmoothDiskEmbedding.round_image,frontier_closedBall c hL.ne'] at h
      exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  · rintro x (hx|hx)
    · have ev := eventually_shell O c hL false (P.sphere_notMem _ hx)
      have fr : x ∈ frontier (SmoothDiskEmbedding.round c L hL).image := by
        rw [SmoothDiskEmbedding.round_image,frontier_closedBall c hL.ne']
        exact hx
      exact mem_frontier_congr (ev.mono fun _ h => h.symm)
        (mem_frontier_congr (shell_eventually_outer P.gap_pos (P.enclosed_round false) fr) fr)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have inO := (O j).isClosed_image.frontier_subset hj
      have ev := eventually_shell O c hL j (P.notMem_other j inO)
      have fr : x ∈ frontier (interior (O j).image)ᶜ := by
        rw [frontier_compl]
        refine ⟨?_,?_⟩
        · rw [(O j).closure_interior_image]
          exact inO
        · rw [interior_interior]
          exact hj.2
      exact mem_frontier_congr (ev.mono fun _ h => h.symm)
        (mem_frontier_congr (shell_eventually_inner P.gap_pos (P.enclosed_round j) inO) fr)

/-- Every frontier point of the host has an outward unit normal. -/
theorem normal_exists (P : Placement O c L R δ) :
    ∀ x ∈ frontier (oldHost O c L), ∃ n, IsOutwardNormal (oldHost O c L) x n := by
  intro x hx
  obtain ⟨j,hj⟩ := P.exists_side x
  have ev := eventually_shell O c P.radius_pos j hj
  obtain ⟨n,hn⟩ := shell_normal_exists (round_isTameBoundary c P.radius_pos) (P.tame j) P.gap_pos
    (P.enclosed_round j) x (mem_frontier_congr ev hx)
  exact ⟨n,hn.congr_set (ev.mono fun _ h => h.symm)⟩

/-- The inward normal collar of the host is injective to every depth `ε`
below the tame radius of the disks and the radius of the ball, with
`2ε` at most the separation and enclosure margin. -/
theorem collarInj (P : Placement O c L R δ) {ε : ℝ} (hεR : ε ≤ R) (hεL : ε ≤ L)
    (hεδ : 2*ε ≤ δ) : CollarInj (oldHost O c L) univ ε := by
  intro x y n n' t t' _ _ hn hn' ht ht' heq
  have hdist : dist x y < δ := (dist_feet_lt hn.1 hn'.1 ht ht' heq).trans_le hεδ
  obtain ⟨j,hxj,hyj⟩ : ∃ j, x ∉ (O (!j)).image ∧ y ∉ (O (!j)).image := by
    by_cases hx : x ∈ (O true).image
    · refine ⟨true,P.notMem_other true hx,fun hy => ?_⟩
      have far := P.apart y hy x hx
      rw [dist_comm] at far
      exact lt_asymm hdist far
    · by_cases hy : y ∈ (O true).image
      · refine ⟨true,fun hx' => ?_,P.notMem_other true hy⟩
        exact lt_asymm hdist (P.apart x hx' y hy)
      · exact ⟨false,hx,hy⟩
  exact shell_collarInj (round_isTameBoundary c P.radius_pos) (P.tame j) P.gap_pos
    (P.enclosed_round j) hεL hεR hεδ x y n n' t t' (mem_univ _) (mem_univ _)
    (hn.congr_set (eventually_shell O c P.radius_pos j hxj))
    (hn'.congr_set (eventually_shell O c P.radius_pos j hyj)) ht ht' heq

/-- At every frontier point the host is the sublevel of a regular smooth
germ whose level normal has derivative at most `1/min (L/2) (R/2)`. -/
theorem regularGerm (P : Placement O c L R δ) {x : Ambient d} (hx : x ∈ frontier (oldHost O c L)) :
    RegularGerm (oldHost O c L) x (min (L/2) (R/2)) := by
  obtain ⟨j,hj⟩ := P.exists_side x
  have ev := eventually_shell O c P.radius_pos j hj
  exact (shell_regularGerm (round_isTameBoundary c P.radius_pos) (P.tame j) P.gap_pos
    (P.enclosed_round j) (mem_frontier_congr ev hx)).congr (ev.mono fun _ h => h.symm)

end Placement

/-- The sheet of radius `r` about a point of the host. The host is embedded,
so the sheet is the whole part of the host in the ball. -/
def sheetAt (O : Bool → SmoothDiskEmbedding d) (c : Ambient d) (L : ℝ) {r : ℝ} (hr : 0 < r)
    (p : ↥(oldHost O c L)) : Sheet (Subtype.val : ↥(oldHost O c L) → Ambient d) p r where
  dom := Subtype.val ⁻¹' ball p.val r
  model := oldHost O c L
  isOpen_dom := isOpen_ball.preimage continuous_subtype_val
  mem_dom := mem_ball_self hr
  injOn := Subtype.val_injective.injOn
  image_eq := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,q.property⟩
    · rintro ⟨hb,hz⟩
      exact ⟨⟨z,hz⟩,hb,rfl⟩
  isCompact_core := fun ρ hρ => by
    have eq : Subtype.val ⁻¹' ball p.val r ∩
        (Subtype.val : ↥(oldHost O c L) → Ambient d) ⁻¹' closedBall p.val ρ=
        Subtype.val ⁻¹' closedBall p.val ρ := by
      ext q
      exact ⟨fun h => h.2,fun h => ⟨closedBall_subset_ball hρ h,h⟩⟩
    rw [eq]
    exact (isClosed_closedBall.preimage continuous_subtype_val).isCompact

namespace Placement
variable {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

/-- The host as a sheeted material on its own subtype. -/
def material (P : Placement O c L R δ) {r ε : ℝ} (hr : 0 < r) (hεR : ε ≤ R) (hεL : ε ≤ L)
    (hεδ : 2*ε ≤ δ) : Material (Subtype.val : ↥(oldHost O c L) → Ambient d) r ε where
  sheet := sheetAt O c L hr
  normal_exists := fun p hp => P.normal_exists p.val hp
  collar_inj := fun _ x y n n' t t' _ _ =>
    P.collarInj hεR hεL hεδ x y n n' t t' (mem_univ _) (mem_univ _)
  inward := fun p _ hn =>
    inward_mem_of_collarInj (P.collarInj hεR hεL hεδ) (fun y hy _ => P.normal_exists y hy)
      (mem_univ _) p.property hn (fun _ _ => mem_univ _)

/-- A smooth half-space atlas on the host for which the inclusion is the
physical map. Its intrinsic boundary is the frontier of the host. -/
theorem exists_atlas (P : Placement O c L R δ) :
    ∃ A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d),
      A.boundarySet={p | p.val ∈ frontier (oldHost O c L)} := by
  have localCharts (p : ↥(oldHost O c L)) :
      ∃ C : ChartData (Subtype.val : ↥(oldHost O c L) → Ambient d), p ∈ C.chart.source ∧
        ((C.chart p).val 0=0 ↔ p.val ∈ frontier (oldHost O c L)) := by
    by_cases fr : p.val ∈ frontier (oldHost O c L)
    · obtain ⟨f,U,op,hx,sf,df,hz,_,germ⟩ := P.regularGerm fr
      obtain ⟨C,hit,depth⟩ := (sheetAt O c L one_pos p).chart_at_regular_germ one_pos
        continuous_subtype_val f U op hx sf df hz germ
      exact ⟨C,hit,iff_of_true depth fr⟩
    · have hi : p.val ∈ interior (oldHost O c L) := by
        by_contra h
        exact fr ⟨subset_closure p.property,h⟩
      obtain ⟨C,hit,depth⟩ := (sheetAt O c L one_pos p).chart_at_interior one_pos
        continuous_subtype_val hi
      exact ⟨C,hit,iff_of_false depth fr⟩
  choose chart hit boundary using localCharts
  let A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d) := ⟨chart,hit⟩
  exact ⟨A,Set.ext fun p => (A.mem_boundary_iff_localChart_zero p p (hit p)).trans (boundary p)⟩

/-- **Tameness of the old host.** For any atlas whose intrinsic boundary is
the frontier, the host is tame at every radius `τ` with `2τ ≤ R`, `2τ ≤ L`
and `2τ < δ`. The inward normal collar is the material collar of the host. -/
theorem isTame (P : Placement O c L R δ)
    (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) {τ : ℝ} (hτ : 0 < τ)
    (hτR : 2*τ ≤ R) (hτL : 2*τ ≤ L) (hτδ : 2*τ < δ) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.IsTame τ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  set ε := min (min R L) (δ/2) with hε
  have εR : ε ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have εL : ε ≤ L := (min_le_left _ _).trans (min_le_right _ _)
  have εδ : 2*ε ≤ δ := by linarith [min_le_right (min R L) (δ/2)]
  have fit : τ < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have εpos : 0 < ε := hτ.trans fit
  let M := P.material (r:=2*ε) (by positivity) εR εL εδ
  have bd : A.boundarySet=M.bd := edge
  have full (p : ↥(oldHost O c L)) (hp : p ∈ M.bd) : ∃ h : Ambient d → ℝ, ContDiff ℝ ∞ h ∧
      (∀ y, fderiv ℝ h y≠0) ∧ h p.val=0 ∧ τ*‖fderiv ℝ (SmoothLevel.normal h) p.val‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 p.val, z ∈ (M.sheet p).model ↔ h z ≤ 0 :=
    ((P.regularGerm hp).mono (le_min (by linarith) (by linarith))).exists_submersion
  have lev (p : ↥(oldHost O c L)) (hp : p ∈ M.bd) : ∃ h : Ambient d → ℝ, ContDiff ℝ ∞ h ∧
      (∀ y, fderiv ℝ h y≠0) ∧ h p.val=0 ∧ ∀ᶠ z in 𝓝 p.val, z ∈ (M.sheet p).model ↔ h z ≤ 0 :=
    (full p hp).imp fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
  obtain ⟨n,hn⟩ := M.smooth_unit_normal A bd lev
  have curv := M.curvature_of_sheet_bounds A bd hτ.le
    (fun p hp => (full p hp).imp fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩) n hn
  exact M.tame_at A bd hτ fit le_rfl le_rfl lev n hn curv

/-- The old host is a compact embedded smooth region with the exact image,
tame at the stated radius. -/
theorem exists_tame_atlas (P : Placement O c L R δ) {τ : ℝ} (hτ : 0 < τ) (hτR : 2*τ ≤ R)
    (hτL : 2*τ ≤ L) (hτδ : 2*τ < δ) :
    ∃ A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d),
      A.boundarySet={p | p.val ∈ frontier (oldHost O c L)} ∧
      letI := A.chartedSpace
      letI := A.boundaryChartedSpace
      A.immersedRegion.IsTame τ := by
  obtain ⟨A,edge⟩ := P.exists_atlas
  exact ⟨A,edge,P.isTame A edge hτ hτR hτL hτδ⟩

end Placement
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.exists_placement,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.frontier_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.collarInj,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.material,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.exists_atlas,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.isTame,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.Placement.exists_tame_atlas] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
