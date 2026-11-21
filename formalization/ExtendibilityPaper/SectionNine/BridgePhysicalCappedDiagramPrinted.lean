import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramMaterial
import ExtendibilityPaper.SectionNine.BridgeCapAnnulusCoordinates
import ExtendibilityPaper.SectionNine.BridgeCapMaterialHandleSide
import ExtendibilityPaper.SectionNine.BridgeReferencePunctured

/-! The printed three-piece bridge is the punctured three-disk attachment.

A `ThreePieceBridge` is the literal description of the source `M` of a
bridge. The physical position `pos` is only continuous here. Each annular
piece `ann i` is compact, embedded by `pos`, and occupies the shell between
the smooth disks `inner i` and `outer i`. The handle is a continuous
injective map `tube` of the closed unit ball. It meets the annular piece `i`
exactly in the closed disk `face i` of its boundary sphere, and that disk is
mapped into the inner boundary sphere of the annulus. The physical position
of each face is a smooth immersion of the closed disk, rim included. The
three pieces cover `M` and the two annular pieces are disjoint. Nothing is
assumed about the physical position of the handle off its two faces, about
how the pieces fit together across a face, or about the source near a rim.
So the handle may be the closure of the complement of the annular pieces in
a rounded source, with any continuous parametrization which is smooth along
the faces. When the whole handle is a smoothly immersed closed ball the
condition on the faces holds by `port_of_immersed_handle`.

The fields are split in three. `AnnularPieces` has the two annular pieces.
`ThreePieceSource` adds the handle and its two marked faces, with no
smoothness of the physical position along the faces: for it
`ThreePieceSource.exists_presentation` constructs the end coordinates and
the piece presentation with attaching maps of the ends which are only
continuous. `ThreePieceBridge` adds the smooth immersion of each face. The
classification from the face sets alone is in
`BridgePhysicalUnparametrizedSource`.

Everything else needed by the topological step follows.

* `reversed_annulus_chart` gives smooth ambient coordinates `e i` around
  each shell which map it onto the unit ball without the open ball of
  radius one half, the inner sphere onto the unit sphere and the outer
  sphere onto the sphere of radius one half. So the capped annulus is the
  unit ball, its hole is the round ball of radius one half, and the
  coordinate of the annular piece is `e i ∘ pos`.
* The attaching map of end `i` is `h i = e i ∘ pos ∘ tube ∘ face i`. It is
  a smooth injective immersion of the closed disk into the unit sphere.
* These form a `PiecePresentation`, so `M` is homeomorphic to the punctured
  attachment of `face` and `h`.

Composed with the round reference, `M` is topologically embedded in the
ambient space onto the round unit ball without the interiors of the two
fixed disjoint smooth holes `refPhysicalHole m i`. The points of the
annular piece `i` on the outer sphere are mapped onto the frontier of hole
`i`, the annular piece onto the placed end without the open hole, and the
handle onto the middle piece. On the handle the embedding is one ambient
diffeomorphism of the unit ball followed by the middle placement, and on
each annular piece it is the annular coordinate followed by an ambient
diffeomorphism of the unit ball and the placement of the end.

This is a topological statement. The embedding is smooth on each piece away
from the rims of the faces, as a composition of smooth maps. It is not
claimed to be smooth across a face or at a rim; see
`BridgePhysicalCappedDiagramSmooth`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

/-- Two disjoint compact annular pieces of a source, each embedded by the
physical position onto the shell between two smooth disks. -/
structure AnnularPieces (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M] where
  pos : M → Ambient (m+1)
  continuous_pos : Continuous pos
  outer : Bool → SmoothDiskEmbedding (m+1)
  inner : Bool → SmoothDiskEmbedding (m+1)
  nested : ∀ i, (inner i).image ⊆ interior (outer i).image
  ann : Bool → Set M
  isCompact_ann : ∀ i, IsCompact (ann i)
  injOn_ann : ∀ i, InjOn pos (ann i)
  shell : ∀ i, pos '' ann i = (outer i).image \ interior (inner i).image
  disjoint : Disjoint (ann false) (ann true)

/-- The source of a three-piece bridge as sets: two annular pieces and a
handle given as a closed topological disk, meeting exactly along two closed
disks of the handle sphere which are mapped into the inner spheres. The
marked disks `face i` are smooth in the parameter sphere of the handle.
Nothing is assumed about the smoothness of the physical position of the
handle, not even along its faces. -/
structure ThreePieceSource (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    extends AnnularPieces m M where
  tube : RoundBall.Source (m+1) → M
  continuous_tube : Continuous tube
  injective_tube : Injective tube
  face : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)
  smooth_face : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (face i)
  injective_face : ∀ i, Injective (face i)
  regular_face : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (face i) x)
  cover : ∀ x, x ∈ range tube ∨ ∃ i, x ∈ ann i
  meet : ∀ i z, tube z ∈ ann i ↔ ∃ x, z = RoundBall.boundaryInclusion (m+1) (face i x)
  attached : ∀ i x,
    pos (tube (RoundBall.boundaryInclusion (m+1) (face i x))) ∈ frontier (inner i).image

/-- The literal description of the source of a three-piece bridge: two
embedded annular pieces and a handle given as a closed topological disk,
meeting exactly along two closed disks of the handle sphere on which the
physical position is smoothly immersed in the parameter of the handle. -/
structure ThreePieceBridge (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    extends ThreePieceSource m M where
  smooth_port : ∀ i, ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞
    (fun x => pos (tube (RoundBall.boundaryInclusion (m+1) (face i x))))
  immersive_port : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1))
    (fun x => pos (tube (RoundBall.boundaryInclusion (m+1) (face i x)))) x)

variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

omit [NeZero m] in
/-- A smooth chart of the ambient space has injective derivative on its
source. -/
theorem OpenPartialHomeomorph.fderiv_injective_of_contDiffOn
    (e : OpenPartialHomeomorph V V) (se : ContDiffOn ℝ ∞ e e.source)
    (si : ContDiffOn ℝ ∞ e.symm e.target) {z : V} (hz : z ∈ e.source) :
    Injective (fderiv ℝ e z) := by
  have de := (se.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have di := (si.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).differentiableAt
    (by simp)
  have near : e.symm ∘ e =ᶠ[𝓝 z] id :=
    mem_of_superset (e.open_source.mem_nhds hz) (fun _ h => e.left_inv h)
  have der := (di.hasFDerivAt.comp z de.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq near)
  intro v w eq
  have undo (y : V) := congrArg (fun D : V →L[ℝ] V => D y) der
  exact (undo v).symm.trans ((congrArg (fderiv ℝ e.symm (e z)) eq).trans (undo w))

/-- A smooth immersion of the closed disk into the ambient space, followed by
an ambient map which is smooth and regular along it and maps it into the unit
sphere, is a closed attaching disk: smooth up to the rim and immersive. -/
theorem closed_face_of_ambient_port {w : RoundBall.Source m → V} {k : RoundBall.Source m → S}
    {T : V → V} (sw : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ w)
    (rw : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) w x))
    (smooth : ∀ x, ContDiffAt ℝ ∞ T (w x)) (regular : ∀ x, Injective (fderiv ℝ T (w x)))
    (hk : ∀ x, (k x).val = T (w x)) :
    ContMDiff (𝓡∂ m) (𝓡 m) ∞ k ∧ ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) k x) := by
  have sK : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (T ∘ w) := fun x =>
    (smooth x).contMDiffAt.comp x (sw x)
  have kv : (fun n : S => (n : V)) ∘ k = T ∘ w := funext hk
  have sval : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (fun y => ((k y : S) : V)) := by
    change ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ ((fun n : S => (n : V)) ∘ k)
    rw [kv]
    exact sK
  have sk : ContMDiff (𝓡∂ m) (𝓡 m) ∞ k :=
    sval.codRestrict_sphere (n := (m+1)-1) (fun x => (k x).property)
  refine ⟨sk,fun x => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have dι : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (k x) :=
    (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
  have dk : MDifferentiableAt (𝓡∂ m) (𝓡 m) k x := (sk x).mdifferentiableAt (by simp)
  have left := mfderiv_comp x dι dk
  have dT : MDifferentiableAt (𝓡 (m+1)) (𝓡 (m+1)) T (w x) :=
    (smooth x).contMDiffAt.mdifferentiableAt (by simp)
  have dw : MDifferentiableAt (𝓡∂ m) (𝓡 (m+1)) w x := (sw x).mdifferentiableAt (by simp)
  have right := mfderiv_comp x dT dw
  have zero : mfderiv (𝓡∂ m) (𝓡 (m+1)) (T ∘ w) x v = 0 := by
    rw [←kv,left]
    change mfderiv (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (k x)
      (mfderiv (𝓡∂ m) (𝓡 m) k x v) = 0
    rw [hv,map_zero]
  rw [right] at zero
  change mfderiv (𝓡 (m+1)) (𝓡 (m+1)) T (w x) (mfderiv (𝓡∂ m) (𝓡 (m+1)) w x v) = 0 at zero
  rw [mfderiv_eq_fderiv] at zero
  have z₁ := (injective_iff_map_eq_zero _).mp (regular x) _ zero
  exact (injective_iff_map_eq_zero _).mp (rw x) _ z₁

set_option synthInstance.maxHeartbeats 400000 in
/-- The port condition of a three-piece bridge holds when the whole handle is
immersed: a closed attaching disk on the sphere of a smoothly immersed closed
ball is smoothly immersed in the ambient space, up to its rim. -/
theorem port_of_immersed_handle {Γ : RoundBall.Source (m+1) → V}
    (sh : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ Γ)
    (imm : ∀ s, Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) Γ s))
    {u : RoundBall.Source m → S} (su : ContMDiff (𝓡∂ m) (𝓡 m) ∞ u)
    (ru : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) u x)) :
    ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (fun x => Γ (RoundBall.boundaryInclusion (m+1) (u x))) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1))
        (fun x => Γ (RoundBall.boundaryInclusion (m+1) (u x))) x) := by
  obtain ⟨G₀,sG,agree,inv⟩ := TubeImmersion.immersion_extension sh imm
  have eq : (fun x => Γ (RoundBall.boundaryInclusion (m+1) (u x))) =
      G₀ ∘ (fun n : S => (n : V)) ∘ u :=
    funext fun x => (agree (RoundBall.boundaryInclusion (m+1) (u x))).symm
  have sι : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ ((fun n : S => (n : V)) ∘ u) :=
    (RoundBall.contMDiff_boundary_coe (m+1)).comp su
  rw [eq]
  refine ⟨fun x => sG.contDiffAt.contMDiffAt.comp x (sι x),fun x => ?_⟩
  have dG : MDifferentiableAt (𝓡 (m+1)) (𝓡 (m+1)) G₀ (u x).val :=
    sG.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have dι : MDifferentiableAt (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (u x) :=
    (RoundBall.contMDiff_boundary_coe (m+1)).contMDiffAt.mdifferentiableAt (by simp)
  have du : MDifferentiableAt (𝓡∂ m) (𝓡 m) u x := (su x).mdifferentiableAt (by simp)
  have dιu : MDifferentiableAt (𝓡∂ m) (𝓡 (m+1)) ((fun n : S => (n : V)) ∘ u) x :=
    dι.comp x du
  have outer := mfderiv_comp x dG dιu
  have inner := mfderiv_comp x dι du
  obtain ⟨A,hA⟩ := inv (u x).val (sphere_subset_closedBall (u x).property)
  have injG : Injective (fderiv ℝ G₀ (u x).val) := by
    rw [←hA]
    exact A.injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [outer,inner] at hv
  change mfderiv (𝓡 (m+1)) (𝓡 (m+1)) G₀ (u x).val
    (mfderiv (𝓡 m) (𝓡 (m+1)) (fun n : S => (n : V)) (u x)
      (mfderiv (𝓡∂ m) (𝓡 m) u x v)) = 0 at hv
  rw [mfderiv_eq_fderiv] at hv
  have z₁ := (injective_iff_map_eq_zero _).mp injG _ hv
  have z₂ := (injective_iff_map_eq_zero _).mp
    (RoundBall.boundary_coe_derivative_injective (d:=m+1) (u x)) _ z₁
  exact (injective_iff_map_eq_zero _).mp (ru x) _ z₂

omit [NeZero m] in
/-- The faces of the handle lie on the inner spheres as soon as they avoid the
outer spheres, when the source is an immersed region. This is
`handle_side_from_shell`, read for the fields of a three-piece bridge. -/
theorem attached_of_interior {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m+1)) M] [TopologicalSpace N]
    [ChartedSpace (Ambient ((m+1)-1)) N] (g : ImmersedRegion (m+1) M N)
    (outer inner : Bool → SmoothDiskEmbedding (m+1)) (ann : Bool → Set M)
    (compact : ∀ i, IsCompact (ann i)) (injOn : ∀ i, InjOn g.map (ann i))
    (shell : ∀ i, g.map '' ann i = (outer i).image \ interior (inner i).image)
    (tube : RoundBall.Source (m+1) → M) (ct : Continuous tube)
    (face : Bool → RoundBall.Source m → S)
    (meet : ∀ i z, tube z ∈ ann i ↔ ∃ x, z = RoundBall.boundaryInclusion (m+1) (face i x))
    (away : ∀ i x,
      g.map (tube (RoundBall.boundaryInclusion (m+1) (face i x))) ∈ interior (outer i).image)
    (i : Bool) (x : RoundBall.Source m) :
    g.map (tube (RoundBall.boundaryInclusion (m+1) (face i x))) ∈ frontier (inner i).image := by
  refine (TubeImmersion.handle_side_from_shell g (compact i) (injOn i) (inner i) (shell i) ct
    ?_ ((meet i _).mpr ⟨x,rfl⟩) (away i x)).1
  intro z hz mem
  obtain ⟨y,rfl⟩ := (meet i z).mp mem
  have one : ‖(face i y : V)‖ = 1 := mem_sphere_zero_iff_norm.mp (face i y).property
  change ‖(face i y : V)‖ < 1 at hz
  linarith

/-- The boundary of the round model hole is the sphere of radius one half. -/
theorem refModelHole_frontier : frontier (refModelHole m).image = sphere (0:V) (1/2) := by
  rw [refModelHole,SmoothDiskEmbedding.round_image,
    frontier_closedBall _ (by norm_num : (1/2:ℝ) ≠ 0)]

namespace ThreePieceSource
variable {M : Type*} [TopologicalSpace M]

/-- The pieces of a three-piece source form a piece presentation. The end
coordinates and the holes are constructed from the two shells alone. The
attaching map `h i` of an end is the physical position of the face of the
handle read in the end coordinate. It is constructed as a map into the unit
sphere and nothing is claimed about its smoothness: it is as regular as the
physical position of the handle along its face, which is only continuous
here. -/
theorem exists_presentation (B : ThreePieceSource m M) :
    ∃ (e : Bool → OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)))
      (h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
      (P : PiecePresentation B.face h (fun _ => refModelHole m) M),
      (∀ i, ContDiffOn ℝ ∞ (e i) (e i).source ∧ ContDiffOn ℝ ∞ (e i).symm (e i).target ∧
        (B.outer i).image \ interior (B.inner i).image ⊆ (e i).source ∧
        e i '' ((B.outer i).image \ interior (B.inner i).image) =
          closedBall (0:V) 1 \ ball (0:V) (1/2) ∧
        e i '' frontier (B.outer i).image = sphere (0:V) (1/2) ∧
        e i '' frontier (B.inner i).image = sphere (0:V) 1) ∧
      (∀ i x, (h i x).val =
        e i (B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))))) ∧
      P.mid = B.tube ∧ P.ann = B.ann ∧ (∀ i, P.coord i = e i ∘ B.pos) ∧
      ∀ i, P.ann i ∩ P.coord i ⁻¹' frontier (refModelHole m).image =
        B.ann i ∩ B.pos ⁻¹' frontier (B.outer i).image := by
  choose e se si src shellE outerE innerE _side using fun i =>
    CapHandle.reversed_annulus_chart (B.outer i) (B.inner i) (B.nested i)
  have inSrc (i : Bool) {x : M} (hx : x ∈ B.ann i) : B.pos x ∈ (e i).source :=
    src i ((B.shell i).subset (mem_image_of_mem _ hx))
  have faceSrc (i : Bool) (x : RoundBall.Source m) :
      B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) ∈ (e i).source :=
    inSrc i ((B.meet i _).mpr ⟨x,rfl⟩)
  have onSphere (i : Bool) (x : RoundBall.Source m) :
      e i (B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x)))) ∈
        sphere (0:V) 1 := by
    rw [←innerE i]
    exact mem_image_of_mem _ (B.attached i x)
  let h (i : Bool) (x : RoundBall.Source m) : S :=
    ⟨e i (B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x)))),onSphere i x⟩
  let P : PiecePresentation B.face h (fun _ => refModelHole m) M := {
    mid := B.tube
    ann := B.ann
    coord := fun i => e i ∘ B.pos
    continuous_mid := B.continuous_tube
    injective_mid := B.injective_tube
    isCompact_ann := B.isCompact_ann
    continuousOn_coord := fun i =>
      (e i).continuousOn.comp B.continuous_pos.continuousOn (fun x hx => inSrc i hx)
    injOn_coord := fun i x hx y hy eq =>
      B.injOn_ann i hx hy ((e i).injOn (inSrc i hx) (inSrc i hy) eq)
    image_coord := fun i => by
      rw [image_comp,B.shell i,shellE i,refModelHole,SmoothDiskEmbedding.round_image,
        interior_closedBall _ (by norm_num : (1/2:ℝ) ≠ 0)]
    disjoint := B.disjoint
    cover := B.cover
    meet := B.meet
    face := fun i x => rfl }
  refine ⟨e,h,P,fun i => ⟨se i,si i,src i,shellE i,outerE i,innerE i⟩,fun i x => rfl,
    rfl,rfl,fun i => rfl,fun i => ?_⟩
  change B.ann i ∩ (e i ∘ B.pos) ⁻¹' frontier (refModelHole m).image = _
  rw [refModelHole_frontier]
  ext x
  constructor
  · rintro ⟨hx,front⟩
    refine ⟨hx,?_⟩
    have mem : e i (B.pos x) ∈ e i '' frontier (B.outer i).image := by
      rw [outerE i]
      exact front
    obtain ⟨y,hy,eq⟩ := mem
    have ySrc : y ∈ (e i).source :=
      src i ⟨(B.outer i).isClosed_image.frontier_subset hy,
        fun hin => hy.2 (B.nested i (interior_subset hin))⟩
    change B.pos x ∈ frontier (B.outer i).image
    rw [←(e i).injOn ySrc (inSrc i hx) eq]
    exact hy
  · rintro ⟨hx,front⟩
    refine ⟨hx,?_⟩
    change e i (B.pos x) ∈ sphere (0:V) (1/2)
    rw [←outerE i]
    exact mem_image_of_mem _ front

end ThreePieceSource

namespace ThreePieceBridge
variable {M : Type*} [TopologicalSpace M]

/-- The pieces of a printed bridge form a piece presentation. The end
coordinates, the holes and the attaching maps of the ends are those of
`ThreePieceSource.exists_presentation`. With the physical position smoothly
immersed along the faces of the handle, the attaching maps of the ends are
smooth injective immersions of the closed disk. -/
theorem exists_presentation (B : ThreePieceBridge m M) :
    ∃ (e : Bool → OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)))
      (h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
      (P : PiecePresentation B.face h (fun _ => refModelHole m) M),
      (∀ i, ContDiffOn ℝ ∞ (e i) (e i).source ∧ ContDiffOn ℝ ∞ (e i).symm (e i).target ∧
        (B.outer i).image \ interior (B.inner i).image ⊆ (e i).source ∧
        e i '' ((B.outer i).image \ interior (B.inner i).image) =
          closedBall (0:V) 1 \ ball (0:V) (1/2) ∧
        e i '' frontier (B.outer i).image = sphere (0:V) (1/2) ∧
        e i '' frontier (B.inner i).image = sphere (0:V) 1) ∧
      (∀ i x, (h i x).val =
        e i (B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))))) ∧
      (∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (h i)) ∧ (∀ i, Injective (h i)) ∧
      (∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (h i) x)) ∧
      P.mid = B.tube ∧ P.ann = B.ann ∧ (∀ i, P.coord i = e i ∘ B.pos) ∧
      ∀ i, P.ann i ∩ P.coord i ⁻¹' frontier (refModelHole m).image =
        B.ann i ∩ B.pos ⁻¹' frontier (B.outer i).image := by
  obtain ⟨e,h,P,charts,hval,pm,pa,pc,label⟩ := B.toThreePieceSource.exists_presentation
  have faceSrc (i : Bool) (x : RoundBall.Source m) :
      B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) ∈ (e i).source :=
    (charts i).2.2.1 ((B.shell i).subset (mem_image_of_mem _ ((B.meet i _).mpr ⟨x,rfl⟩)))
  have data (i : Bool) : ContMDiff (𝓡∂ m) (𝓡 m) ∞ (h i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (h i) x) :=
    closed_face_of_ambient_port (T := e i) (B.smooth_port i) (B.immersive_port i)
      (fun x => (charts i).1.contDiffAt ((e i).open_source.mem_nhds (faceSrc i x)))
      (fun x => OpenPartialHomeomorph.fderiv_injective_of_contDiffOn (e i) (charts i).1
        (charts i).2.1 (faceSrc i x))
      (fun x => hval i x)
  exact ⟨e,h,P,charts,hval,fun i => (data i).1,P.injective_end B.injective_face,
    fun i => (data i).2,pm,pa,pc,label⟩

/-- The source of a printed bridge is topologically the round unit ball
without the interiors of two fixed disjoint smooth holes. The embedding maps
the outer sphere of each annular piece onto the frontier of the hole with the
same label, each annular piece onto its placed end without the open hole and
the handle onto the middle piece. On each piece it is the composition of the
coordinate of the piece with one ambient diffeomorphism of the unit ball and
the placement of the round reference. -/
theorem topological_presentation [T2Space M] (B : ThreePieceBridge m M) :
    ∃ (e : Bool → OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)))
      (h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
      (R : BallMatch B.face (refMiddle m) h (refEnd m)) (J : M → Ambient (m+1)),
      (∀ i x, (h i x).val =
        e i (B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))))) ∧
      (∀ i, e i '' ((B.outer i).image \ interior (B.inner i).image) =
        closedBall (0:V) 1 \ ball (0:V) (1/2)) ∧
      IsEmbedding J ∧
      range J = closedBall (0:V) 1 \
        (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image) ∧
      (∀ i, J '' (B.ann i ∩ B.pos ⁻¹' frontier (B.outer i).image) =
        frontier (refPhysicalHole m i).image) ∧
      (∀ i, J '' B.ann i =
        refEndPack m i '' closedBall (0:V) 1 \ interior (refPhysicalHole m i).image) ∧
      J '' range B.tube = mid (refPole m : V) ∧
      (∀ z : RoundBall.Source (m+1), J (B.tube z) = packMid (refPole m : V) (R.A z.val)) ∧
      ∀ i, ∀ x ∈ B.ann i, J x = refEndPack m i (R.C i (e i (B.pos x))) := by
  obtain ⟨e,h,P,charts,hval,sh,injh,regh,pm,pa,pc,label⟩ := B.exists_presentation
  have smooth : ∀ u ∈ [B.face,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i) := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact B.smooth_face i
    · exact sh i
  have inj : ∀ u ∈ [B.face,h], ∀ i, Injective (u i) := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact B.injective_face i
    · exact injh i
  have reg : ∀ u ∈ [B.face,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x) := by
    intro u hu i x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact B.regular_face i x
    · exact regh i x
  have apart := P.disjoint_faces
  obtain ⟨-,-,-,-,Φ,-⟩ := attachment_homeomorph_ball B.face h smooth inj reg apart
  have : T2Space (Attachment B.face h) := Φ.symm.t2Space
  have inside : ∀ _ : Bool, (refModelHole m).image ⊆ ball (0:V) 1 := fun _ => refModelHole_inside
  obtain ⟨R,-,-,-,rng,bdy,ann,midp,mid,tip⟩ := punctured_attachment_presentation B.face h
    smooth inj reg apart (fun _ => refModelHole m) inside
  have rngEq : range (R.puncturedPoint (fun _ => refModelHole m)) =
      R.ballPoint '' Attachment.punctured B.face h (fun _ => refModelHole m) := by
    ext w
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,q.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq⟩,rfl⟩
  have annMem (i : Bool) {x : M} (hx : x ∈ B.ann i) : x ∈ P.ann i := by
    rw [pa]
    exact hx
  refine ⟨e,h,R,R.ballPoint ∘ P.point,hval,fun i => (charts i).2.2.2.1,
    R.isEmbedding_ballPoint.comp (P.isClosedEmbedding_point B.injective_face).isEmbedding,
    ?_,fun i => ?_,fun i => ?_,?_,fun z => ?_,fun i x hx => ?_⟩
  · rw [range_comp,P.range_point inside,←rngEq,rng,SmoothDiskEmbedding.round_image]
  · rw [image_comp,←label i,P.image_label inside i]
    exact bdy i
  · rw [image_comp,←pa,P.image_ann i]
    exact ann i
  · rw [image_comp,←pm,P.image_mid]
    exact midp
  · change R.ballPoint (P.point (B.tube z)) = _
    rw [←pm,P.point_mid]
    exact mid z.val z.property
  · change R.ballPoint (P.point x) = _
    rw [P.point_ann (annMem i hx),tip i _ (P.coord_mem i (annMem i hx)),pc i]
    rfl

end ThreePieceBridge

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.closed_face_of_ambient_port,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.port_of_immersed_handle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attached_of_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceSource.exists_presentation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceBridge.exists_presentation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceBridge.topological_presentation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceBridge.exists_presentation
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceBridge.topological_presentation
