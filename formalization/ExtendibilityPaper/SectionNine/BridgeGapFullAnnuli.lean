import ExtendibilityPaper.SectionNine.BridgeGapHostFamily
import ExtendibilityPaper.SectionNine.BridgeAnnularFillingTube
import ExtendibilityPaper.SectionNine.BridgeExponentialRegularHomotopy
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! Standard annuli of a planar bridge after the exponential.

An end of an immersed bridge is a standard annulus when a marked material
annulus is embedded onto `F \ interior I`, where `F` is a smooth filled
disk bounded by the image of the labeled face and `I` is a smooth disk in
the interior of `F`. Tameness is read in the inward sense: `F`, `I` and
the annulus are each tame as regions, by a curvature bound and an inward
collar. This is a condition on a whole material annulus. It is stronger
than the condition on the labeled face alone.

A marked annulus can be read off from material data. If a compact
material piece is embedded by the bridge and its image contains an
embedded smooth annulus whose outer face bounds the filling, the inverse
of the bridge on that piece is the marking.

Start from a tame bridge with two marked embedded annuli. Each has an
inner disk, chosen once. After the placement `ψ` and the exponential at
the rates `b = (π - δ) / cos δ`, the bridge, both annuli, both outer disks
and both inner disks are compact smooth families of immersions that
include the rate `π`. One radius `Q`, fixed before `δ`, is a tame radius
of all seven. For `δ > 0` both ends are standard annuli at `Q` with the
original material marking, and the outer disk of the first is the lobe.

On the lobe end the two-sided radii degenerate. Every two-sided normal
radius of the outer disk is at most `2 δ`, and a two-sided normal tube of
radius `e` on the annulus forces `min e Q ≤ 2 δ`.

The new bridge is regularly homotopic to an immersion that embeds every
material piece embedded by the starting bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace

section Annulus
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N]

/-- A standard annulus at one end, tame at `Q` in the inward sense. The
marked annulus is embedded onto the outer disk minus the open inner disk.
The outer disk, the inner disk and the annulus are tame as regions. -/
structure StandardAnnulus (f : ImmersedRegion 2 M N) (Q : ℝ) where
  toEnd : MarkedAnnularEnd f
  inner : SmoothDiskEmbedding 2
  inner_face : range inner.boundaryMap = range (fun n => toEnd.annulus.map (n,0))
  nested : inner.image ⊆ interior toEnd.outer.image
  shell : range toEnd.annulus.map = toEnd.outer.image \ interior inner.image
  tame_outer : toEnd.outer.toImmersedRegion.IsTame Q
  tame_inner : inner.toImmersedRegion.IsTame Q
  tame_annulus : toEnd.annulus.IsTame Q

/-- The labeled face of a standard annulus is a standard end. -/
theorem StandardAnnulus.standardEnd {f : ImmersedRegion 2 M N} {Q : ℝ} (A : StandardAnnulus f Q)
    {U : Set M} (op : IsOpen U) (face : (fun n => A.toEnd.mark (n,1)) '' univ ⊆ U)
    (sub : U ⊆ A.toEnd.source) :
    StandardEnd f (range fun n => A.toEnd.mark (n,1)) A.toEnd.outer where
  face := by
    rw [← A.toEnd.outer.boundaryMap_range_eq_frontier, A.toEnd.outer_face, ← range_comp]
    exact congrArg range (funext fun n => A.toEnd.physical (n,1))
  germ := by
    refine ⟨U, op, fun x hx => face (by simpa using hx), ?_, ?_⟩
    · intro x hx y hy eq
      obtain ⟨z, rfl⟩ := sub hx
      obtain ⟨z', rfl⟩ := sub hy
      rw [A.toEnd.physical, A.toEnd.physical] at eq
      rw [A.toEnd.embedded eq]
    · intro x hx
      obtain ⟨z, rfl⟩ := sub hx
      rw [A.toEnd.physical]
      exact A.toEnd.contained (mem_range_self z)

/-- A compact material piece that the bridge embeds and whose image
contains an embedded smooth annulus is the source of a marked annulus.
The marking is the inverse of the bridge on that piece. -/
theorem exists_markedEnd_of_sheet (f : ImmersedRegion 2 M N) {K : Set M} (compact : IsCompact K)
    (inj : InjOn f.map K) (A : ImmersedRegion 2 (RoundAnnulus.Source 2) (RoundAnnulus.Boundary 2))
    (embedded : Injective A.map) (cover : range A.map ⊆ f.map '' K) (F : SmoothDiskEmbedding 2)
    (contained : range A.map ⊆ F.image)
    (face : range F.boundaryMap = range (fun n => A.map (n,1))) :
    ∃ a : MarkedAnnularEnd f, a.annulus = A ∧ a.outer = F ∧
      a.source = K ∩ f.map ⁻¹' range A.map := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g : K → Ambient 2 := fun x => f.map x.val
  have cg : Continuous g := f.map.contMDiff.continuous.comp continuous_subtype_val
  have ig : Injective g := fun x y eq => Subtype.ext (inj x.property y.property eq)
  have closed := cg.isClosedEmbedding ig
  choose h hh using fun z : RoundAnnulus.Source 2 => cover (mem_range_self z)
  let lift (z : RoundAnnulus.Source 2) : K := ⟨h z, (hh z).1⟩
  have value (z : RoundAnnulus.Source 2) : g (lift z) = A.map z := (hh z).2
  have cl : Continuous lift :=
    closed.isEmbedding.continuous_iff.mpr (A.map.contMDiff.continuous.congr fun z => (value z).symm)
  refine ⟨{ annulus := A
            embedded := embedded
            mark := ⟨fun z => (lift z).val, continuous_subtype_val.comp cl⟩
            physical := value
            outer := F
            contained := contained
            outer_face := face }, rfl, rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(lift z).property, z, (value z).symm⟩
  · rintro ⟨hx, z, hz⟩
    exact ⟨z, congrArg Subtype.val (ig (a₁ := lift z) (a₂ := ⟨x, hx⟩) ((value z).trans hz))⟩

/-- The exponential sends the interior of the placed disk onto the
interior of its image. -/
theorem interior_exp_image (G : SmoothDiskEmbedding 2) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ}
    (pos : 0 < b) (small : b < π) {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) :
    interior (expMap b '' (ψ '' G.image)) = expMap b '' (ψ '' interior G.image) := by
  have closed : IsClosed (expMap b '' (ψ '' G.image)) := by
    rw [← hostDisk_image G ψ pos small inside]
    exact (hostDisk G ψ pos small inside).isClosed_image
  have inj {x y : Ambient 2} (hx : x ∈ G.image) (hy : y ∈ G.image)
      (eq : expMap b (ψ x) = expMap b (ψ y)) : x = y :=
    ψ.injective (expMap_injOn_closedBall pos small c (inside ⟨x, hx, rfl⟩) (inside ⟨y, hy, rfl⟩) eq)
  rw [← self_sdiff_frontier (expMap b '' (ψ '' G.image)), frontier_exp_image G ψ pos small inside,
    ← self_sdiff_frontier G.image]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, out⟩
    exact ⟨_, ⟨x, ⟨hx, fun hf => out ⟨_, ⟨x, hf, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, ⟨hx, nf⟩, rfl⟩, rfl⟩
    refine ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨x', hx', rfl⟩, eq⟩
    have same := inj (G.isClosed_image.frontier_subset hx') hx eq
    exact nf (same ▸ hx')

/-- The inner disk of a transported annulus. The marked annulus, its
outer disk and the inner disk are all transported by the placement and
the exponential, and the shell identity is preserved. -/
theorem host_shell {f : ImmersedRegion 2 M N} (a : MarkedAnnularEnd f) (I : SmoothDiskEmbedding 2)
    (inner_face : range I.boundaryMap = range (fun n => a.annulus.map (n,0)))
    (nested : I.image ⊆ interior a.outer.image)
    (shell : range a.annulus.map = a.outer.image \ interior I.image)
    (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2}
    (inside : ψ '' a.outer.image ⊆ closedBall c 1) (G' : SmoothDiskEmbedding 2)
    (image : G'.image = expMap b '' (ψ '' a.outer.image)) :
    ∃ J : SmoothDiskEmbedding 2, J.image = expMap b '' (ψ '' I.image) ∧
      J.toImmersedRegion = expRegion (I.postcompose ψ).toImmersedRegion b pos.ne' ∧
      range J.boundaryMap =
        range (fun n => (hostMarkedEnd a ψ pos small inside G' image).annulus.map (n,0)) ∧
      J.image ⊆ interior G'.image ∧
      range (hostMarkedEnd a ψ pos small inside G' image).annulus.map =
        G'.image \ interior J.image := by
  have within : I.image ⊆ a.outer.image := nested.trans interior_subset
  have inside' : ψ '' I.image ⊆ closedBall c 1 := (image_mono within).trans inside
  have inj {x y : Ambient 2} (hx : x ∈ a.outer.image) (hy : y ∈ a.outer.image)
      (eq : expMap b (ψ x) = expMap b (ψ y)) : x = y :=
    ψ.injective (expMap_injOn_closedBall pos small c (inside ⟨x, hx, rfl⟩) (inside ⟨y, hy, rfl⟩) eq)
  refine ⟨hostDisk I ψ pos small inside', hostDisk_image I ψ pos small inside',
    hostDisk_toImmersedRegion I ψ pos small inside', ?_, ?_, ?_⟩
  · change range (fun n => expMap b (ψ (I.boundaryMap n))) =
      range (fun n => expMap b (ψ (a.annulus.map (n,0))))
    have left : (fun n => expMap b (ψ (I.boundaryMap n))) =
        (fun w => expMap b (ψ w)) ∘ I.boundaryMap := rfl
    have right : (fun n : RoundBall.Boundary 2 => expMap b (ψ (a.annulus.map (n,0)))) =
        (fun w => expMap b (ψ w)) ∘ (fun n => a.annulus.map (n,0)) := rfl
    rw [left, right, range_comp, range_comp, inner_face]
  · rw [hostDisk_image, image, interior_exp_image a.outer ψ pos small inside]
    exact image_mono (image_mono nested)
  · rw [hostDisk_image, image, interior_exp_image I ψ pos small inside']
    have total : range (hostMarkedEnd a ψ pos small inside G' image).annulus.map =
        expMap b '' (ψ '' range a.annulus.map) := by
      rw [image_image, ← range_comp]
      rfl
    rw [total, shell]
    ext y
    constructor
    · rintro ⟨_, ⟨x, ⟨hx, out⟩, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨_, ⟨x', hx', rfl⟩, eq⟩
      have same := inj (within (interior_subset hx')) hx eq
      exact out (same ▸ hx')
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, out⟩
      exact ⟨_, ⟨x, ⟨hx, fun hi => out ⟨_, ⟨x, hi, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩

/-- The exponential images of one immersed annulus on the round source
have one tame radius, including the image at rate `π`. -/
theorem exists_uniform_annulus_radius
    (A : ImmersedRegion 2 (RoundAnnulus.Source 2) (RoundAnnulus.Boundary 2))
    (round : A.boundary = RoundAnnulus.boundary 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
      (expRegion A (rate δ) (rate_pos h₀ h₁).ne').IsTame ε :=
  exists_uniform_host_radius
    (RoundAnnulus.isTame 2 0 2 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) A round.symm

/-- The seven regions of the placed bridge at the angle `δ`: the bridge,
the two annuli, the two outer disks and the two inner disks. The first
outer disk is the closed unit disk. All of them are defined at `δ = 0`. -/
def PiecesTame {b : SmoothBoundary 2 M N} {R : ℝ} (P : Point b R)
    (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) (a₁ a₂ : MarkedAnnularEnd P.f)
    (I₁ I₂ : SmoothDiskEmbedding 2) (Q δ : ℝ) (hb : rate δ ≠ 0) : Prop :=
  (hostRegion P.f ψ (rate δ) hb).IsTame Q ∧
  (hostRegion a₁.annulus ψ (rate δ) hb).IsTame Q ∧
  (hostRegion a₂.annulus ψ (rate δ) hb).IsTame Q ∧
  (expRegion unitRegion (rate δ) hb).IsTame Q ∧
  (expRegion (a₂.outer.postcompose ψ).toImmersedRegion (rate δ) hb).IsTame Q ∧
  (expRegion (I₁.postcompose ψ).toImmersedRegion (rate δ) hb).IsTame Q ∧
  (expRegion (I₂.postcompose ψ).toImmersedRegion (rate δ) hb).IsTame Q

end Annulus

section Host
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [T2Space M] [IsManifold (𝓡 (2-1)) ∞ N] {b : SmoothBoundary 2 M N} {R : ℝ}

/-- One radius is a tame radius of all seven regions for every angle,
including `δ = 0`. -/
theorem exists_uniform_pieces_radius (P : Point b R) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    (a₁ a₂ : MarkedAnnularEnd P.f) (round₁ : a₁.annulus.boundary = RoundAnnulus.boundary 2)
    (round₂ : a₂.annulus.boundary = RoundAnnulus.boundary 2) (I₁ I₂ : SmoothDiskEmbedding 2) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
      PiecesTame P ψ a₁ a₂ I₁ I₂ Q δ (rate_pos h₀ h₁).ne' := by
  obtain ⟨ε₀, p₀, bridge⟩ := exists_uniform_host_radius P.isTame (P.f.postcompose ψ) rfl
  obtain ⟨ε₁, p₁, first⟩ := exists_uniform_annulus_radius (a₁.annulus.postcompose ψ) round₁
  obtain ⟨ε₂, p₂, second⟩ := exists_uniform_annulus_radius (a₂.annulus.postcompose ψ) round₂
  obtain ⟨ε₃, p₃, lobes⟩ := exists_uniform_lobe_radius
  obtain ⟨ε₄, p₄, others⟩ := exists_uniform_disk_radius (a₂.outer.postcompose ψ)
  obtain ⟨ε₅, p₅, holes₁⟩ := exists_uniform_disk_radius (I₁.postcompose ψ)
  obtain ⟨ε₆, p₆, holes₂⟩ := exists_uniform_disk_radius (I₂.postcompose ψ)
  let Q := min ε₀ (min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆)))))
  have hQ : 0 < Q := lt_min p₀ (lt_min p₁ (lt_min p₂ (lt_min p₃ (lt_min p₄ (lt_min p₅ p₆)))))
  have l₀ : Q ≤ ε₀ := min_le_left _ _
  have r₀ : Q ≤ min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆)))) := min_le_right _ _
  have l₁ : Q ≤ ε₁ := r₀.trans (min_le_left _ _)
  have r₁ : Q ≤ min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆))) := r₀.trans (min_le_right _ _)
  have l₂ : Q ≤ ε₂ := r₁.trans (min_le_left _ _)
  have r₂ : Q ≤ min ε₃ (min ε₄ (min ε₅ ε₆)) := r₁.trans (min_le_right _ _)
  have l₃ : Q ≤ ε₃ := r₂.trans (min_le_left _ _)
  have r₃ : Q ≤ min ε₄ (min ε₅ ε₆) := r₂.trans (min_le_right _ _)
  have l₄ : Q ≤ ε₄ := r₃.trans (min_le_left _ _)
  have r₄ : Q ≤ min ε₅ ε₆ := r₃.trans (min_le_right _ _)
  have l₅ : Q ≤ ε₅ := r₄.trans (min_le_left _ _)
  have l₆ : Q ≤ ε₆ := r₄.trans (min_le_right _ _)
  exact ⟨Q, hQ, fun δ h₀ h₁ => ⟨isTame_mono (bridge δ h₀ h₁) hQ l₀,
    isTame_mono (first δ h₀ h₁) hQ l₁, isTame_mono (second δ h₀ h₁) hQ l₂,
    isTame_mono (lobes δ h₀ h₁) hQ l₃, isTame_mono (others δ h₀ h₁) hQ l₄,
    isTame_mono (holes₁ δ h₀ h₁) hQ l₅, isTame_mono (holes₂ δ h₀ h₁) hQ l₆⟩⟩

/-- Standard annuli of the placed bridge. The starting bridge has two
marked embedded annuli on the round annular source. Their inner disks and
the radius `Q` are chosen before the angle. At `Q` the seven regions are
tame for every `0 ≤ δ ≤ 1/4`. For `δ > 0` both ends of the new bridge are
standard annuli at `Q` with the original material marking. The outer disk
of the first is the lobe, and each inner disk is the image of the original
inner disk. -/
theorem exists_placed_gap_host_standard_annuli (P : Point b R) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    (a₁ a₂ : MarkedAnnularEnd P.f) (round₁ : a₁.annulus.boundary = RoundAnnulus.boundary 2)
    (round₂ : a₂.annulus.boundary = RoundAnnulus.boundary 2)
    (unit : ψ '' a₁.outer.image = closedBall 0 1) {c : Ambient 2}
    (inside : ψ '' a₂.outer.image ⊆ closedBall c 1) :
    ∃ (Q : ℝ) (I₁ I₂ : SmoothDiskEmbedding 2), 0 < Q ∧
      I₁.image ⊆ interior a₁.outer.image ∧ I₂.image ⊆ interior a₂.outer.image ∧
      range a₁.annulus.map = a₁.outer.image \ interior I₁.image ∧
      range a₂.annulus.map = a₂.outer.image \ interior I₂.image ∧
      (∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
        PiecesTame P ψ a₁ a₂ I₁ I₂ Q δ (rate_pos h₀ h₁).ne') ∧
      ∀ {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4),
        ∃ (p : Point b Q) (A₁ A₂ : StandardAnnulus p.f Q),
          p.f = hostRegion P.f ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
          A₁.toEnd.mark = a₁.mark ∧ A₂.toEnd.mark = a₂.mark ∧
          A₁.toEnd.annulus = hostRegion a₁.annulus ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
          A₂.toEnd.annulus = hostRegion a₂.annulus ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
          A₁.toEnd.outer = lobe h₀ h₁ ∧
          A₂.toEnd.outer.image = expMap (rate δ) '' (ψ '' a₂.outer.image) ∧
          A₁.inner.image = expMap (rate δ) '' (ψ '' I₁.image) ∧
          A₂.inner.image = expMap (rate δ) '' (ψ '' I₂.image) := by
  obtain ⟨I₁, face₁, nested₁, shell₁⟩ := RoundShellStraightening.exists_material_hole a₁.annulus
    a₁.embedded a₁.outer a₁.contained a₁.outer_face
  obtain ⟨I₂, face₂, nested₂, shell₂⟩ := RoundShellStraightening.exists_material_hole a₂.annulus
    a₂.embedded a₂.outer a₂.contained a₂.outer_face
  obtain ⟨Q, hQ, all⟩ := exists_uniform_pieces_radius P ψ a₁ a₂ round₁ round₂ I₁ I₂
  refine ⟨Q, I₁, I₂, hQ, nested₁, nested₂, shell₁, shell₂, all, fun {δ} h₀ h₁ => ?_⟩
  have pos := rate_pos h₀.le h₁
  have small := rate_lt_pi h₀ h₁
  obtain ⟨bridge, first, second, lobes, others, holes₁, holes₂⟩ := all δ h₀.le h₁
  have unit' : ψ '' a₁.outer.image ⊆ closedBall 0 1 := unit.le
  have image₁ : (lobe h₀ h₁).image = expMap (rate δ) '' (ψ '' a₁.outer.image) := by
    rw [lobe_image, unit]
  let other := hostDisk a₂.outer ψ pos small inside
  have image₂ : other.image = expMap (rate δ) '' (ψ '' a₂.outer.image) :=
    hostDisk_image a₂.outer ψ pos small inside
  obtain ⟨J₁, im₁, reg₁, f₁, n₁, s₁⟩ := host_shell a₁ I₁ face₁ nested₁ shell₁ ψ pos small unit'
    (lobe h₀ h₁) image₁
  obtain ⟨J₂, im₂, reg₂, f₂, n₂, s₂⟩ := host_shell a₂ I₂ face₂ nested₂ shell₂ ψ pos small inside
    other image₂
  refine ⟨Point.ofTame (hostRegion P.f ψ (rate δ) pos.ne') P.boundary_eq bridge,
    { toEnd := hostMarkedEnd a₁ ψ pos small unit' (lobe h₀ h₁) image₁
      inner := J₁
      inner_face := f₁
      nested := n₁
      shell := s₁
      tame_outer := lobes
      tame_inner := reg₁ ▸ holes₁
      tame_annulus := first },
    { toEnd := hostMarkedEnd a₂ ψ pos small inside other image₂
      inner := J₂
      inner_face := f₂
      nested := n₂
      shell := s₂
      tame_outer := others
      tame_inner := reg₂ ▸ holes₂
      tame_annulus := second },
    rfl, rfl, rfl, rfl, rfl, rfl, image₂, im₁, im₂⟩

omit [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [IsManifold (𝓡 (2-1)) ∞ N] in
/-- The new bridge is the end of a regular homotopy whose start embeds
every material piece embedded by the starting bridge. The angle `δ = 0`
is included. -/
theorem host_regular_homotopy (f : ImmersedRegion 2 M N) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {β : ℝ}
    (pos : 0 < β) :
    ∃ H : ℝ → M → Ambient 2,
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 2)) (𝓡 2) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ K : Set M, InjOn f.map K → InjOn (H 0) K) ∧ H 1 = (hostRegion f ψ β pos.ne').map ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) (H t) x) := by
  obtain ⟨H, smooth, start, final, regular⟩ :=
    exponential_regular_path_on_source (f.postcompose ψ) pos
  exact ⟨H, smooth, fun K inj => start K (ψ.injective.comp_injOn inj), final, regular⟩

end Host

section Degenerate
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N]
variable {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4)

/-- A standard annulus whose outer disk is the lobe has no two-sided
normal radius above `2 δ` on its outer disk. A two-sided normal tube of
radius `e` on the annulus itself forces `min e Q ≤ 2 δ`. The inward
radius `Q` is not constrained. -/
theorem StandardAnnulus.lobe_two_sided_le {f : ImmersedRegion 2 M N} {Q : ℝ}
    (A : StandardAnnulus f Q) (outer : A.toEnd.outer = lobe h₀ h₁) :
    (∀ e : ℝ, A.toEnd.outer.IsTameBoundary e → e ≤ 2 * δ) ∧
    ∀ (ν : A.toEnd.annulus.UnitNormal) (e : ℝ), 0 < e →
      InjOn (WorkingCollar.normalTube A.toEnd.annulus ν) (univ ×ˢ Ioo (-e) e) →
      min e Q ≤ 2 * δ := by
  have bound (e : ℝ) (tame : A.toEnd.outer.IsTameBoundary e) : e ≤ 2 * δ := by
    rw [outer] at tame
    exact (lobe_tame_radius_le h₀ h₁ tame).trans (gap_le h₀ h₁)
  refine ⟨bound, fun ν e he tube => ?_⟩
  have hQ : 0 < Q := A.tame_outer.1
  have small : 0 < min e Q := lt_min he hQ
  apply bound
  apply A.toEnd.filling_tube (isTame_mono A.tame_outer small (min_le_right _ _)) ν
  intro z hz z' hz' eq
  exact tube ⟨hz.1, lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hz.2.1,
    hz.2.2.trans_le (min_le_left _ _)⟩ ⟨hz'.1, lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hz'.2.1,
    hz'.2.2.trans_le (min_le_left _ _)⟩ eq

end Degenerate

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.StandardAnnulus.standardEnd,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_markedEnd_of_sheet,
      ``ExtendibilityPaper.SectionNine.GapHost.interior_exp_image,
      ``ExtendibilityPaper.SectionNine.GapHost.host_shell,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_uniform_annulus_radius,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_uniform_pieces_radius,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_placed_gap_host_standard_annuli,
      ``ExtendibilityPaper.SectionNine.GapHost.host_regular_homotopy,
      ``ExtendibilityPaper.SectionNine.GapHost.StandardAnnulus.lobe_two_sided_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
