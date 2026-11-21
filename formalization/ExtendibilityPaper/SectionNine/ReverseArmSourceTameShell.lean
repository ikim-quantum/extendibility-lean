import ExtendibilityPaper.SectionNine.ReverseArmSourceTameSheets
import ExtendibilityPaper.SectionNine.MergingPhysicalSmoothAtlas

/-! Tameness of the doubled source from tame holes.

Each sheet of the doubled source is a round closed ball with the interior
of a smooth disk removed, a shell in the sense of the annular models. The
round ball is tame at its radius. If the hole is tame at radius `τ` and
has a metric buffer `g` inside the ball, then the shell has outward
normals, its inward normal collar is injective to any depth
`ε ≤ min τ L` with `2*ε ≤ g`, and at each frontier point it is the
sublevel of a global submersion whose level normal has derivative at most
`2/min L τ`. The defining functions are the signed normal heights of the
two boundary spheres.

With dominance at radius `ρ` these are the inputs of the generic tameness
statement. The tame radius of the doubled immersion is
`min (min τ L) (min (g/2) (ρ/4))/2`. The input on the holes is their
two-sided tameness as embedded hypersurfaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall StandardMerging StandardMerging.MaterialCollar
  ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d]

/-- A round ball is tame at its radius: the normal tube of the sphere is
injective on both sides up to the centre. -/
theorem round_isTameBoundary (c : Ambient d) {L : ℝ} (hL : 0 < L) :
    (SmoothDiskEmbedding.round c L hL).IsTameBoundary L := by
  refine ⟨hL,RoundBall.normal d c L hL,RoundBall.curvature d c L hL,?_⟩
  rintro ⟨n,t⟩ ⟨_,ht⟩ ⟨m,s⟩ ⟨_,hs⟩ eq
  have eq' : c+L • (n : Ambient d)+t • (n : Ambient d)=c+L • (m : Ambient d)+s • (m : Ambient d) := eq
  have nn : ‖(n : Ambient d)‖=1 := mem_sphere_zero_iff_norm.mp n.property
  have nm : ‖(m : Ambient d)‖=1 := mem_sphere_zero_iff_norm.mp m.property
  have scaled : (L+t) • (n : Ambient d)=(L+s) • (m : Ambient d) := by
    rw [add_smul,add_smul]
    have h := add_left_cancel (a:=c) (by simpa only [add_assoc] using eq')
    exact h
  have pt : 0 < L+t := by linarith [ht.1]
  have ps : 0 < L+s := by linarith [hs.1]
  have norms := congrArg norm scaled
  rw [norm_smul,norm_smul,nn,nm,mul_one,mul_one,Real.norm_of_nonneg pt.le,
    Real.norm_of_nonneg ps.le] at norms
  have ts : t=s := by linarith
  subst ts
  have same : (n : Ambient d)=(m : Ambient d) := smul_right_injective (Ambient d) pt.ne' scaled
  exact Prod.ext (Subtype.ext same) rfl

/-- A regular defining germ whose level normal has derivative at most
`1/κ` at the point. -/
def RegularGerm (S : Set (Ambient d)) (x : Ambient d) (κ : ℝ) : Prop :=
  ∃ (f : Ambient d → ℝ) (U : Set (Ambient d)), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    fderiv ℝ f x≠0 ∧ f x=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal f) x‖ ≤ 1 ∧
    ∀ᶠ z in 𝓝 x, z ∈ S ↔ f z ≤ 0

omit [NeZero d] in
theorem RegularGerm.congr {S D : Set (Ambient d)} {x : Ambient d} {κ : ℝ} (h : RegularGerm D x κ)
    (eq : ∀ᶠ z in 𝓝 x, z ∈ D ↔ z ∈ S) : RegularGerm S x κ := by
  obtain ⟨f,U,op,hx,sf,df,hz,bound,he⟩ := h
  exact ⟨f,U,op,hx,sf,df,hz,bound,eq.mp (he.mono fun _ hb ha => ha.symm.trans hb)⟩

omit [NeZero d] in
theorem RegularGerm.mono {S : Set (Ambient d)} {x : Ambient d} {κ κ' : ℝ} (h : RegularGerm S x κ')
    (le : κ ≤ κ') : RegularGerm S x κ := by
  obtain ⟨f,U,op,hx,sf,df,hz,bound,he⟩ := h
  exact ⟨f,U,op,hx,sf,df,hz,(mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans bound,he⟩

omit [NeZero d] in
/-- A regular germ is the germ of a global submersion with the same level
normal at the point. -/
theorem RegularGerm.exists_submersion {S : Set (Ambient d)} {x : Ambient d} {κ : ℝ}
    (h : RegularGerm S x κ) :
    ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, fderiv ℝ g y≠0) ∧ g x=0 ∧
      κ*‖fderiv ℝ (SmoothLevel.normal g) x‖ ≤ 1 ∧ ∀ᶠ z in 𝓝 x, z ∈ S ↔ g z ≤ 0 := by
  obtain ⟨f,U,op,hx,sf,df,hz,bound,germ⟩ := h
  obtain ⟨G,sG,hG⟩ := BridgeFrame.compact_extension_on_open op (isCompact_singleton (x:=x))
    (singleton_subset_iff.mpr hx) sf
  have eg : G=ᶠ[𝓝 x] f := by simpa using hG
  obtain ⟨g,sg,sub,eq⟩ := submersion_of_regular_germ G x sG (by
    rw [eg.fderiv_eq (𝕜:=ℝ)]
    exact df)
  have same := eq.trans eg
  refine ⟨g,sg,sub,same.self_of_nhds.trans hz,?_,?_⟩
  · rw [SmoothLevel.fderiv_normal_eq_of_eventuallyEq same]
    exact bound
  · filter_upwards [germ,same] with z hz' he
    rw [he]
    exact hz'

/-- The two regular germs at a boundary point of a tame disk: of the disk
and of the complement of its interior. The defining function is the
signed normal height. -/
theorem disk_regularGerms (D : SmoothDiskEmbedding d) {R : ℝ} (tame : D.IsTameBoundary R)
    {x : Ambient d} (hx : x ∈ frontier D.image) :
    RegularGerm D.image x (R/2) ∧ RegularGerm (interior D.image)ᶜ x (R/2) := by
  rw [←D.boundaryMap_range_eq_frontier] at hx
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨hr,ν,curv,tube⟩ := tame
  let f := D.outwardSignedDistance ν hr tube
  let U := thickening R (range D.boundaryMap)
  have inU := boundary_mem_tube D hr q
  have sf : ContDiffOn ℝ ∞ f U := fun y hy => (D.contDiffAt_signedNormalHeight _ _
    (D.outwardNormal_curvatureBound ν hr tube curv) hy).contDiffWithinAt
  have df := (hasFDerivAt_outwardSignedDistance_boundary D ν hr tube curv q).fderiv
  have pos : fderiv ℝ f (D.boundaryMap q)≠0 := by
    rw [show f=D.outwardSignedDistance ν hr tube from rfl,df]
    intro h
    have v := DFunLike.congr_fun h ((D.outwardNormal ν hr tube).map q)
    change inner ℝ ((D.outwardNormal ν hr tube).map q) ((D.outwardNormal ν hr tube).map q)=0 at v
    rw [real_inner_self_eq_norm_sq,(D.outwardNormal ν hr tube).norm_one] at v
    norm_num at v
  have zero := outwardSignedDistance_boundary D ν hr tube q
  have side := signed_normal_derivative D (D.outwardNormal ν hr tube) hr
    (D.outwardNormal_normalTube_injOn ν hr tube) (D.outwardNormal_curvatureBound ν hr tube curv) inU
    (by
      change |D.outwardSignedDistance ν hr tube _| ≤ R/2
      rw [zero,abs_zero]
      positivity) 0
  have bounds {v : ℝ} (h : v ≤ 2/R) : R/2*v ≤ 1 := by
    have := (le_div_iff₀ hr).mp h
    nlinarith
  constructor
  · refine ⟨f,U,isOpen_thickening,inU,sf,pos,zero,?_,?_⟩
    · apply bounds
      simpa only [f,SmoothDiskEmbedding.outwardSignedDistance,sub_zero] using side.1
    · filter_upwards [isOpen_thickening.mem_nhds inU] with z hz
      exact D.mem_image_iff_outwardSignedDistance_nonpos ν hr tube hz
  · refine ⟨fun z => -f z,U,isOpen_thickening,inU,sf.neg,?_,(neg_eq_zero.mpr zero),bounds side.2,?_⟩
    · change fderiv ℝ (-f) (D.boundaryMap q)≠0
      rw [(sf _ inU |>.contDiffAt (isOpen_thickening.mem_nhds inU) |>.differentiableAt
        (by simp) |>.hasFDerivAt.neg).fderiv]
      exact neg_ne_zero.mpr pos
    · filter_upwards [isOpen_thickening.mem_nhds inU] with z hz
      change (z ∉ interior D.image ↔ -D.outwardSignedDistance ν hr tube z ≤ 0)
      rw [D.mem_interior_iff_outwardSignedDistance_neg ν hr tube hz]
      simp

/-- The regular germ of a shell at a frontier point. -/
theorem shell_regularGerm {D I : SmoothDiskEmbedding d} {RD RI g : ℝ} (hD : D.IsTameBoundary RD)
    (hI : I.IsTameBoundary RI) (hg : 0 < g) (buf : thickening g I.image ⊆ D.image)
    {x : Ambient d} (hx : x ∈ frontier (shell D I)) :
    RegularGerm (shell D I) x (min (RD/2) (RI/2)) := by
  rcases frontier_shell_subset hg buf hx with ho|hi
  · exact ((disk_regularGerms D hD ho).1.mono (min_le_left _ _)).congr
      (shell_eventually_outer hg buf ho)
  · exact ((disk_regularGerms I hI hi).2.mono (min_le_right _ _)).congr
      (shell_eventually_inner hg buf (I.isClosed_image.frontier_subset hi))

namespace SheetPair
variable (P : SheetPair d)

/-- The ambient collars of the two sheets, when the holes are tame disks
with a buffer inside the outer ball. -/
theorem sheetCollars_of_tame_holes (G : Bool → SmoothDiskEmbedding d)
    (hs : ∀ i, P.sheet i=closedBall P.center P.radius \ interior (G i).image) {τ g ε : ℝ}
    (tame : ∀ i, (G i).IsTameBoundary τ) (hg : 0 < g)
    (buf : ∀ i, thickening g (G i).image ⊆ closedBall P.center P.radius)
    (hτ : ε ≤ τ) (hL : ε ≤ P.radius) (hεg : 2*ε ≤ g) : P.SheetCollars ε := by
  have shellEq (i : Bool) : P.sheet i=
      shell (SmoothDiskEmbedding.round P.center P.radius P.radius_pos) (G i) := by
    rw [hs i,shell,SmoothDiskEmbedding.round_image]
  have buf' (i : Bool) : thickening g (G i).image ⊆
      (SmoothDiskEmbedding.round P.center P.radius P.radius_pos).image := by
    rw [SmoothDiskEmbedding.round_image]
    exact buf i
  constructor
  · intro i
    rw [shellEq i]
    exact shell_normal_exists (round_isTameBoundary P.center P.radius_pos) (tame i) hg (buf' i)
  · intro i
    rw [shellEq i]
    exact shell_collarInj (round_isTameBoundary P.center P.radius_pos) (tame i) hg (buf' i) hL hτ hεg

/-- **Tameness from tame holes.** Let the two sheets be the outer ball of
radius `L` with the interiors of two smooth disks removed. If both disks
are tame at radius `τ`, their `g`-neighborhoods lie in the outer ball, and
the pair is dominant at radius `ρ`, then the immersion of the doubled
source is tame at radius `min (min τ L) (min (g/2) (ρ/4))/2`. -/
theorem isTame_of_tame_holes (G : Bool → SmoothDiskEmbedding d)
    (hs : ∀ i, P.sheet i=closedBall P.center P.radius \ interior (G i).image) {τ g ρ : ℝ}
    (tame : ∀ i, (G i).IsTameBoundary τ) (hg : 0 < g)
    (buf : ∀ i, thickening g (G i).image ⊆ closedBall P.center P.radius)
    (hρ : 0 < ρ) (dom : P.Dominant ρ) :
    letI := P.atlas.chartedSpace
    letI := P.atlas.boundaryChartedSpace
    P.region.IsTame (min (min τ P.radius) (min (g/2) (ρ/4))/2) := by
  have hτ : 0 < τ := (tame false).1
  have hL := P.radius_pos
  set ε := min (min τ P.radius) (min (g/2) (ρ/4)) with hε
  have ετ : ε ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have εL : ε ≤ P.radius := (min_le_left _ _).trans (min_le_right _ _)
  have εg : ε ≤ g/2 := (min_le_right _ _).trans (min_le_left _ _)
  have ερ : ε ≤ ρ/4 := (min_le_right _ _).trans (min_le_right _ _)
  have εpos : 0 < ε := lt_min (lt_min hτ hL) (lt_min (by positivity) (by positivity))
  have col := P.sheetCollars_of_tame_holes G hs tame hg buf ετ εL (by linarith)
  apply P.isTame_of_collars dom (r:=ρ/2) (by positivity) (by linarith) col (by linarith)
    (by positivity) (by linarith)
  intro i x hx
  have shellEq : P.sheet i=
      shell (SmoothDiskEmbedding.round P.center P.radius P.radius_pos) (G i) := by
    rw [hs i,shell,SmoothDiskEmbedding.round_image]
  have buf' : thickening g (G i).image ⊆
      (SmoothDiskEmbedding.round P.center P.radius P.radius_pos).image := by
    rw [SmoothDiskEmbedding.round_image]
    exact buf i
  rw [shellEq] at hx ⊢
  have germ := shell_regularGerm (round_isTameBoundary P.center P.radius_pos) (tame i) hg buf' hx
  exact (germ.mono (le_min (by linarith) (by linarith))).exists_submersion

end SheetPair
end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.round_isTameBoundary,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.disk_regularGerms,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.shell_regularGerm,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.sheetCollars_of_tame_holes,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isTame_of_tame_holes] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.SheetPair.isTame_of_tame_holes
