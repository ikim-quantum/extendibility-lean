import ExtendibilityPaper.SectionNine.BridgeInwardGeometricCollar
import ExtendibilityPaper.SectionNine.BridgeFilledBallScale

/-! The neighborhood clause of a standard outer boundary.

The manuscript requires that the immersion maps a neighborhood of each
outer sphere in the source into the ball bounded by its image. The slices
`StandardOuterSlice` and `FilledOuterSlice` record this along each inward
normal ray. When the range of each label is open in the boundary of the
source, the two forms are equivalent, at the radius `R` of the host and for
every separation `δ`, including `δ = 0`.

The neighborhood is the material half-collar of depth `R/2` over the
labeled sphere. It is open in the source, it contains the sphere, the
immersion is injective on it, and its image is the part of the filling at
distance less than `R/2` from the bounding sphere. Only the inward collar
of the filling at `R` is used, so the statement holds for fillings that are
tame regions and in particular for fillings with a two-sided tube.

The labels of an exposed marked annular end have open range. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame GeometricCollar

section Collar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R δ : ℝ} {n : Bool → RoundBall.Boundary d → N}

/-- A set of boundary points lies in its material half-collar. -/
theorem inclusion_image_subset_halfCollar (p : Point b R) (S : Set N) :
    b.inclusion '' S ⊆ halfCollar p S := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(x,0),⟨hx,?_⟩,?_⟩
  · change ImmersedRegion.collarParameter (x,(0 : EuclideanHalfSpace 1)) < R/2
    rw [ImmersedRegion.collarParameter_zero]
    exact half_pos p.positive
  · rw [p.collar.boundary_eq]
    exact DFunLike.congr_fun (congrArg SmoothBoundary.inclusion p.boundary_eq) x

/-- The half-collar of a labeled sphere whose filling is a tame region at
the radius of the host. It is an open neighborhood of the sphere in the
source, embedded onto the inner distance shell of the filling. -/
theorem halfCollar_neighborhood (p : Point b R) (F : SmoothDiskEmbedding d)
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j))
    (emb : Injective (p.f.boundaryMap ∘ j))
    (face : range (p.f.boundaryMap ∘ j) = frontier F.image)
    (inward : ∀ z, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j z) - s • p.normal.map (j z) ∈ F.image)
    (tame : F.toImmersedRegion.IsTame R) :
    IsOpen (halfCollar p (range j)) ∧ b.inclusion '' range j ⊆ halfCollar p (range j) ∧
      InjOn p.f.map (halfCollar p (range j)) ∧
      p.f.map '' halfCollar p (range j) = F.image ∩ {y | infDist y (frontier F.image) < R/2} := by
  obtain ⟨_,ν,_,⟨v⟩⟩ := tame
  exact ⟨isOpen_materialBand p jo (by linarith [p.positive]),
    inclusion_image_subset_halfCollar p _,
    embedded_halfCollar_of_inward p F j jo face inward v emb,
    physical_image_halfCollar_of_inward p F j jo face inward v⟩

/-- The inward normal ray of a boundary point eventually stays in every
set that contains the image of a neighborhood of that point in the source. -/
theorem inward_rays_of_neighborhood (p : Point b R) (x : N) {U : Set M} {K : Set (Ambient d)}
    (hU : IsOpen U) (mem : b.inclusion x ∈ U) (maps : MapsTo p.f.map U K) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap x - s • p.normal.map x ∈ K := by
  have src : (x,WorkingCollar.inwardHalf 0) ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    change max 0 (0:ℝ) < R
    rw [max_self]
    exact p.positive
  have base : p.collar.chart (x,WorkingCollar.inwardHalf 0) = b.inclusion x := by
    rw [WorkingCollar.inwardHalf_eq_zero le_rfl,p.collar.boundary_eq]
    exact DFunLike.congr_fun (congrArg SmoothBoundary.inclusion p.boundary_eq) x
  have curve : ContinuousAt (fun s : ℝ => (x,WorkingCollar.inwardHalf s)) 0 :=
    (continuous_const.prodMk WorkingCollar.continuous_inwardHalf).continuousAt
  have cont : ContinuousAt (fun s : ℝ => p.collar.chart (x,WorkingCollar.inwardHalf s)) 0 :=
    ContinuousAt.comp (f := fun s : ℝ => (x,WorkingCollar.inwardHalf s))
      (p.collar.chart.continuousAt src) curve
  have near : ∀ᶠ s in 𝓝 (0:ℝ), p.collar.chart (x,WorkingCollar.inwardHalf s) ∈ U :=
    cont.preimage_mem_nhds (hU.mem_nhds (base.symm ▸ mem))
  have small : ∀ᶠ s in 𝓝 (0:ℝ), s < R := Iio_mem_nhds p.positive
  filter_upwards [nhdsWithin_le_nhds near,nhdsWithin_le_nhds small,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with s hs hsR hpos
  have depth : ImmersedRegion.collarParameter (x,WorkingCollar.inwardHalf s) = s :=
    max_eq_right (le_of_lt hpos)
  have value := maps hs
  rw [p.collar.normal_formula _ (by rw [p.collar.source_eq]; exact depth.trans_lt hsR),depth]
    at value
  exact value

/-- Two-sided standard outer boundaries with the neighborhood clause of
the manuscript. -/
def StandardNeighborhoodSlice (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p : Point b R) :
    Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).IsTameBoundary R ∧ Injective (p.f.boundaryMap ∘ n i) ∧
      range (p.f.boundaryMap ∘ n i) = frontier (D i).image ∧
      ∃ U : Set M, IsOpen U ∧ b.inclusion '' range (n i) ⊆ U ∧ MapsTo p.f.map U (D i).image) ∧
    ∀ x ∈ (D false).image, ∀ y ∈ (D true).image, δ ≤ dist x y

/-- The same clause for fillings that are tame regions. -/
def FilledNeighborhoodSlice (n : Bool → RoundBall.Boundary d → N) (δ : ℝ) (p : Point b R) :
    Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).toImmersedRegion.IsTame R ∧ Injective (p.f.boundaryMap ∘ n i) ∧
      range (p.f.boundaryMap ∘ n i) = frontier (D i).image ∧
      ∃ U : Set M, IsOpen U ∧ b.inclusion '' range (n i) ⊆ U ∧ MapsTo p.f.map U (D i).image) ∧
    ∀ x ∈ (D false).image, ∀ y ∈ (D true).image, δ ≤ dist x y

def StandardNeighborhoodConnection (n : Bool → RoundBall.Boundary d → N) (δ : ℝ)
    (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, StandardNeighborhoodSlice n δ (H t)

def FilledNeighborhoodConnection (n : Bool → RoundBall.Boundary d → N) (δ : ℝ)
    (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, FilledNeighborhoodSlice n δ (H t)

variable {p q : Point b R}

/-- The neighborhood of each labeled sphere in a slice with fillings that
are tame regions. The same fillings are kept. -/
theorem FilledOuterSlice.neighborhood (h : FilledOuterSlice n δ p)
    (op : ∀ i, IsOpen (range (n i))) : FilledNeighborhoodSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  refine ⟨D,fun i => ⟨(faces i).1,(faces i).2.1,(faces i).2.2.1,?_⟩,gap⟩
  obtain ⟨opU,sub,_,image⟩ := halfCollar_neighborhood p (D i) (n i) (op i) (faces i).2.1
    (faces i).2.2.1 (faces i).2.2.2 (faces i).1
  exact ⟨_,opU,sub,fun x hx => (image.subset (mem_image_of_mem _ hx)).1⟩

theorem FilledNeighborhoodSlice.filled (h : FilledNeighborhoodSlice n δ p) :
    FilledOuterSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  refine ⟨D,fun i => ⟨(faces i).1,(faces i).2.1,(faces i).2.2.1,fun z => ?_⟩,gap⟩
  obtain ⟨U,opU,sub,maps⟩ := (faces i).2.2.2
  exact inward_rays_of_neighborhood p (n i z) opU (sub ⟨_,mem_range_self z,rfl⟩) maps

theorem filledNeighborhoodSlice_iff (op : ∀ i, IsOpen (range (n i))) :
    FilledNeighborhoodSlice n δ p ↔ FilledOuterSlice n δ p :=
  ⟨FilledNeighborhoodSlice.filled,fun h => h.neighborhood op⟩

/-- The neighborhood clause in a two-sided standard slice, at the same
radius and with the same fillings. -/
theorem StandardOuterSlice.neighborhood (h : StandardOuterSlice n δ p)
    (op : ∀ i, IsOpen (range (n i))) : StandardNeighborhoodSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  refine ⟨D,fun i => ⟨(faces i).1,(faces i).2.1,(faces i).2.2.1,?_⟩,gap⟩
  obtain ⟨pos,normal,curv,inj⟩ := (faces i).1
  obtain ⟨opU,sub,_,image⟩ := halfCollar_neighborhood p (D i) (n i) (op i) (faces i).2.1
    (faces i).2.2.1 (faces i).2.2.2 ((D i).isTame_of_normalTube normal pos curv inj)
  exact ⟨_,opU,sub,fun x hx => (image.subset (mem_image_of_mem _ hx)).1⟩

theorem StandardNeighborhoodSlice.standard (h : StandardNeighborhoodSlice n δ p) :
    StandardOuterSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  refine ⟨D,fun i => ⟨(faces i).1,(faces i).2.1,(faces i).2.2.1,fun z => ?_⟩,gap⟩
  obtain ⟨U,opU,sub,maps⟩ := (faces i).2.2.2
  exact inward_rays_of_neighborhood p (n i z) opU (sub ⟨_,mem_range_self z,rfl⟩) maps

theorem standardNeighborhoodSlice_iff (op : ∀ i, IsOpen (range (n i))) :
    StandardNeighborhoodSlice n δ p ↔ StandardOuterSlice n δ p :=
  ⟨StandardNeighborhoodSlice.standard,fun h => h.neighborhood op⟩

/-- The neighborhood of each labeled sphere is mapped into any prescribed
smooth disk bounded by its image. -/
theorem FilledOuterSlice.neighborhood_of_filling (h : FilledOuterSlice n δ p)
    (op : ∀ i, IsOpen (range (n i))) (F : Bool → SmoothDiskEmbedding d)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) (i : Bool) :
    ∃ U : Set M, IsOpen U ∧ b.inclusion '' range (n i) ⊆ U ∧ MapsTo p.f.map U (F i).image := by
  obtain ⟨D,faces,_⟩ := h.neighborhood op
  have eq : (D i).image = (F i).image := by
    apply FilledDiskExterior.compact_body_of_disk_frontier _ (D i).isCompact_image
      (D i).interior_image_nonempty
    rw [(F i).boundaryMap_range_eq_frontier,← face i,← (faces i).2.2.1]
  rw [← eq]
  exact (faces i).2.2.2

theorem StandardOuterSlice.neighborhood_of_filling (h : StandardOuterSlice n δ p)
    (op : ∀ i, IsOpen (range (n i))) (F : Bool → SmoothDiskEmbedding d)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) (i : Bool) :
    ∃ U : Set M, IsOpen U ∧ b.inclusion '' range (n i) ⊆ U ∧ MapsTo p.f.map U (F i).image :=
  h.filled.neighborhood_of_filling op F face i

/-- At every time of a deformation along which the outer boundaries remain
standard, the immersion maps a neighborhood of each labeled sphere into
its filling. -/
theorem StandardConnection.neighborhood (h : StandardConnection n δ p q)
    (op : ∀ i, IsOpen (range (n i))) : StandardNeighborhoodConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).neighborhood op⟩

theorem StandardNeighborhoodConnection.standard (h : StandardNeighborhoodConnection n δ p q) :
    StandardConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).standard⟩

theorem standardNeighborhoodConnection_iff (op : ∀ i, IsOpen (range (n i))) :
    StandardNeighborhoodConnection n δ p q ↔ StandardConnection n δ p q :=
  ⟨StandardNeighborhoodConnection.standard,fun h => h.neighborhood op⟩

theorem FilledOuterConnection.neighborhood (h : FilledOuterConnection n δ p q)
    (op : ∀ i, IsOpen (range (n i))) : FilledNeighborhoodConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).neighborhood op⟩

theorem FilledNeighborhoodConnection.filled (h : FilledNeighborhoodConnection n δ p q) :
    FilledOuterConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).filled⟩

theorem filledNeighborhoodConnection_iff (op : ∀ i, IsOpen (range (n i))) :
    FilledNeighborhoodConnection n δ p q ↔ FilledOuterConnection n δ p q :=
  ⟨FilledNeighborhoodConnection.filled,fun h => h.neighborhood op⟩

/-- The physical position of a boundary label is the image of the
corresponding point of the source. -/
theorem boundaryMap_eq_map_inclusion (p : Point b R) (x : N) :
    p.f.boundaryMap x = p.f.map (b.inclusion x) :=
  congrArg p.f.map (DFunLike.congr_fun (congrArg SmoothBoundary.inclusion p.boundary_eq) x)

/-- The outer boundaries are standard in the sense of the manuscript, with
no labels. `S i` is the outer sphere in the source. The immersion embeds it
onto the frontier of a smooth disk whose boundary is a tame embedded
hypersurface at the radius of the host, and maps an open neighborhood of
`S i` in the source into that disk. The two disks are `δ` apart. -/
def LiteralStandardSlice (S : Bool → Set M) (δ : ℝ) (p : Point b R) : Prop :=
  ∃ D : Bool → SmoothDiskEmbedding d,
    (∀ i, (D i).IsTameBoundary R ∧ InjOn p.f.map (S i) ∧
      p.f.map '' S i = frontier (D i).image ∧
      ∃ U : Set M, IsOpen U ∧ S i ⊆ U ∧ MapsTo p.f.map U (D i).image) ∧
    ∀ x ∈ (D false).image, ∀ y ∈ (D true).image, δ ≤ dist x y

def LiteralStandardConnection (S : Bool → Set M) (δ : ℝ) (p q : Point b R) : Prop :=
  ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = q ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
    ∀ t, LiteralStandardSlice S δ (H t)

theorem StandardNeighborhoodSlice.literal (h : StandardNeighborhoodSlice n δ p) {S : Bool → Set M}
    (image : ∀ i, b.inclusion '' range (n i) = S i) : LiteralStandardSlice S δ p := by
  obtain ⟨D,faces,gap⟩ := h
  refine ⟨D,fun i => ⟨(faces i).1,?_,?_,?_⟩,gap⟩
  · rw [← image i]
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩ _ ⟨_,⟨v,rfl⟩,rfl⟩ eq
    have same : (p.f.boundaryMap ∘ n i) u = (p.f.boundaryMap ∘ n i) v :=
      (boundaryMap_eq_map_inclusion p (n i u)).trans (eq.trans
        (boundaryMap_eq_map_inclusion p (n i v)).symm)
    rw [(faces i).2.1 same]
  · have read : p.f.map '' (b.inclusion '' range (n i)) = range (p.f.boundaryMap ∘ n i) := by
      rw [image_image,← range_comp]
      exact congrArg range (funext fun z => (boundaryMap_eq_map_inclusion p (n i z)).symm)
    rw [← image i,read,(faces i).2.2.1]
  · obtain ⟨U,opU,sub,maps⟩ := (faces i).2.2.2
    exact ⟨U,opU,image i ▸ sub,maps⟩

/-- A standard slice whose labels have open ranges is standard in the sense
of the manuscript at the spheres `S i` covered by the labels. -/
theorem StandardOuterSlice.literal (h : StandardOuterSlice n δ p)
    (op : ∀ i, IsOpen (range (n i))) {S : Bool → Set M}
    (image : ∀ i, b.inclusion '' range (n i) = S i) : LiteralStandardSlice S δ p :=
  (h.neighborhood op).literal image

/-- Along the same path, every slice of a standard connection is standard
in the sense of the manuscript. -/
theorem StandardConnection.literal_path (h : StandardConnection n δ p q)
    (op : ∀ i, IsOpen (range (n i))) {S : Bool → Set M}
    (image : ∀ i, b.inclusion '' range (n i) = S i) :
    ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = q ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      ∀ t, StandardOuterSlice n δ (H t) ∧ LiteralStandardSlice S δ (H t) := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => ⟨faces t,(faces t).literal op image⟩⟩

theorem StandardConnection.literal (h : StandardConnection n δ p q)
    (op : ∀ i, IsOpen (range (n i))) {S : Bool → Set M}
    (image : ∀ i, b.inclusion '' range (n i) = S i) : LiteralStandardConnection S δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h.literal_path op image
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).2⟩

end Collar

section Labels
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] in
/-- The outer sphere of an exposed marked end is an open set of boundary
points of the source. -/
theorem isOpen_preimage_outerSource (p : Point b R) (a : MarkedAnnularEnd p.f)
    (near : ∀ z, a.mark (z,1) ∈ interior a.source) :
    IsOpen (b.inclusion ⁻¹' a.outerSource) ∧ a.outerSource ⊆ range b.inclusion := by
  let : T2Space N := b.embedding.t2Space
  obtain ⟨j,emb,mark,_⟩ := a.exposed_boundary_label p near
  have h : b.inclusion '' range j = a.outerSource := by
    rw [← range_comp]; exact congrArg range (funext mark)
  constructor
  · rw [← h,preimage_image_eq _ b.embedding.injective]
    exact emb.isOpen_range
  · rw [← h]
    exact image_subset_range _ _

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] in
/-- Labels whose range is the outer sphere of an exposed marked end have
open range, and their image in the source is that sphere. -/
theorem marked_labels_open (p : Point b R) (a : MarkedAnnularEnd p.f)
    (near : ∀ z, a.mark (z,1) ∈ interior a.source) {L : RoundBall.Boundary d → N}
    (start : range L = b.inclusion ⁻¹' a.outerSource) :
    IsOpen (range L) ∧ b.inclusion '' range L = a.outerSource := by
  obtain ⟨op,sub⟩ := isOpen_preimage_outerSource p a near
  exact ⟨start ▸ op,by rw [start,image_preimage_eq_of_subset sub]⟩

end Labels

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.halfCollar_neighborhood,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_rays_of_neighborhood,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.filledNeighborhoodSlice_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.standardNeighborhoodSlice_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.FilledOuterSlice.neighborhood_of_filling,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardOuterSlice.neighborhood_of_filling,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.standardNeighborhoodConnection_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.filledNeighborhoodConnection_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardOuterSlice.literal,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.literal_path,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.literal,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.isOpen_preimage_outerSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.marked_labels_open] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.neighborhood
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FilledOuterConnection.neighborhood
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standardNeighborhoodConnection_iff
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.marked_labels_open
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.literal_path
