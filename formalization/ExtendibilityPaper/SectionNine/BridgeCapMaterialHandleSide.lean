import ExtendibilityPaper.SectionNine.BridgeCapTubeImmersionAttachment
import ExtendibilityPaper.Geometry.CompactEmbeddedNeighborhood
import ExtendibilityPaper.Geometry.ImmersionTopology

/-! # Which side of a standard material annulus contains the handle

The annulus occupies its full physical shell. Local injectivity of the physical
immersion extends injectivity on the compact annulus to a neighborhood of it.
A nearby handle point outside the material annulus cannot share its physical
position with any point of the shell. This determines the inner side even when
the two ends overlap in the ambient space. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
open ExtendibilityPaper.Geometry TubeFaces
variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]

omit [NeZero m] in
/-- At an annular point strictly inside its outer filling, nearby material
outside the annulus maps into the open inner filling. -/
theorem shell_side_germ (g : ImmersedRegion (m+1) M N) {A : Set M} (compactA : IsCompact A)
    (injA : InjOn g.map A) {F G : Set V} (shell : g.map '' A = F \ interior G)
    {x : M} (hx : x ∈ A) (insideF : g.map x ∈ interior F) :
    ∀ᶠ y in 𝓝 x, y ∉ A → g.map y ∈ interior G := by
  obtain ⟨U, openU, AU, injU⟩ := exists_open_injective_neighborhood
    g.map.contMDiff.continuous g.isLocallyInjective compactA injA
  filter_upwards [openU.mem_nhds (AU hx),
    g.map.contMDiff.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds insideF)]
    with y hy hF outside
  by_contra hG
  have hmem : g.map y ∈ g.map '' A := shell ▸ ⟨interior_subset hF,hG⟩
  obtain ⟨z,hz,same⟩ := hmem
  exact outside (injU (AU hz) hy same ▸ hz)

omit [NeZero m] in
private theorem often_open_ball (s : RoundBall.Source (m+1)) :
    ∃ᶠ z in 𝓝 s, ‖z.val‖ < 1 := by
  apply mem_closure_iff_frequently.mp
  change s ∈ closure {z : RoundBall.Source (m+1) | ‖z.val‖ < 1}
  rw [closure_subtype]
  apply closure_mono (t := ((↑) : RoundBall.Source (m+1) → V) '' _) (s := ball 0 1) ?_ ?_
  · intro y hy
    exact ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.mp hy, rfl⟩
  · rw [closure_ball (0 : V) one_ne_zero]
    exact s.property

omit [NeZero m] in
/-- The shared point lies on the inner frontier, and interior handle points
enter the open filling arbitrarily close to it. -/
theorem handle_side_from_shell (g : ImmersedRegion (m+1) M N) {A : Set M}
    (compactA : IsCompact A) (injA : InjOn g.map A) {F : Set V} (G : SmoothDiskEmbedding (m+1))
    (shell : g.map '' A = F \ interior G.image) {θ : RoundBall.Source (m+1) → M}
    (ct : Continuous θ) (apart : ∀ z : RoundBall.Source (m+1), ‖z.val‖ < 1 → θ z ∉ A)
    {s : RoundBall.Source (m+1)} (attach : θ s ∈ A) (insideF : g.map (θ s) ∈ interior F) :
    g.map (θ s) ∈ frontier G.image ∧ ∃ᶠ z in 𝓝 s, g.map (θ z) ∈ interior G.image := by
  have near := ct.continuousAt.eventually (shell_side_germ g compactA injA shell attach insideF)
  have freq := ((often_open_ball s).and_eventually near).mono fun z hz => hz.2 (apart z hz.1)
  refine ⟨⟨?_,?_⟩,freq⟩
  · apply closure_mono interior_subset
    exact mem_closure_iff_frequently.mpr ((g.map.contMDiff.continuous.comp ct).continuousAt.frequently freq)
  · have h : g.map (θ s) ∈ F \ interior G.image := shell ▸ mem_image_of_mem _ attach
    exact h.2

/-- Each smooth full-rank marked face contains a relatively open patch of the handle sphere. -/
theorem marked_face_interior_nonempty (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true))) (pole : Sph) (i : Bool) :
    (interior (range (f i))).Nonempty := by
  obtain ⟨_,φ,_,_,_,faces⟩ := straighten_face_pair_caps f sm inj regular apart
    (by norm_num : (0:ℝ)<1/2) (by norm_num) pole
  let q := facePole pole i
  have eq := faces i
  rw [stdCap_image _ (by norm_num) (by norm_num)] at eq
  let U : Set Sph := {n | 1/2 < ⟪q.val,n.val⟫_ℝ}
  have op : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have uq : q ∈ U := by
    change (1/2 : ℝ) < ⟪q.val,q.val⟫_ℝ
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.property]
    norm_num
  refine ⟨φ.symm q, interior_maximal (t := φ ⁻¹' U) ?_ (op.preimage φ.continuous) ?_⟩
  · intro y hy
    have hit : φ y ∈ φ '' range (f i) := by
      rw [eq]
      exact le_of_lt (show (1/2 : ℝ) < ⟪q.val,(φ y).val⟫_ℝ from hy)
    obtain ⟨z,hz,e⟩ := hit
    exact φ.injective e ▸ hz
  · change φ (φ.symm q) ∈ U
    simpa using uq

/-- The physical collar charts and round reference attachment for a handle abutting
two embedded, filled annular shells. The shared faces lie in their respective
annuli away from the outer boundary, and the open handle is disjoint from the
annuli in the material source. The frontier and side conditions follow. -/
theorem handle_standard_attachment_of_material_shells (g : ImmersedRegion (m+1) M N)
    (F G : Bool → SmoothDiskEmbedding (m+1))
    (nested : ∀ i, (G i).image ⊆ interior (F i).image)
    (Ann : Bool → Set M) (compactA : ∀ i, IsCompact (Ann i)) (injA : ∀ i, InjOn g.map (Ann i))
    (shell : ∀ i, g.map '' Ann i = (F i).image \ interior (G i).image)
    (θ : RoundBall.Source (m+1) → M) (ct : Continuous θ) (it : Injective θ)
    (sh : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (g.map ∘ θ))
    (imm : ∀ s, Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) (g.map ∘ θ) s))
    (f : Bool → RoundBall.Source m → Sph)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (disj : Disjoint (range (f false)) (range (f true)))
    (openHandle : ∀ i, ∀ z : RoundBall.Source (m+1), ‖z.val‖ < 1 → θ z ∉ Ann i)
    (face : ∀ i x, θ (RoundBall.boundaryInclusion (m+1) (f i x)) ∈ Ann i)
    (away : ∀ i x, g.map (θ (RoundBall.boundaryInclusion (m+1) (f i x))) ∈ interior (F i).image)
    {a : ℝ} (ha : 0<a) (ha₁ : a<1) (pole : Sph) :
    ∃ (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)) (c : Bool → OpenPartialHomeomorph P V),
      (∀ x, ‖A x‖=‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) ∧
      (∀ i, φ '' range (f i)=stdCap (facePole pole i) a '' closedBall 0 1) ∧
      (∀ i, ∀ p∈(c i).source, ∀ s : RoundBall.Source (m+1),
        A s.val=(1+p.1) • (stdCap (facePole pole i) a p.2).val → c i p=g.map (θ s)) ∧
      (∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i) (c i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target) ∧
      (∀ i x, x∈closedBall (0:E) 1 → c i (0,x)∈frontier (G i).image) ∧
      (∀ i x, x∈closedBall (0:E) 1 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image) ∧
      ∃ S : CapHandle.StandardAttachment F G c, S.Round := by
  have side (i : Bool) (x : RoundBall.Source m) :=
    handle_side_from_shell g (compactA i) (injA i) (G i) (shell i) ct (openHandle i)
      (face i x) (away i x)
  apply handle_standard_attachment F G nested (g.map ∘ θ) sh imm f sm inj regular disj ha ha₁ _ pole
      (fun i x => (side i x).1)
  · intro i
    obtain ⟨w,hw⟩ := marked_face_interior_nonempty f sm inj regular disj pole i
    obtain ⟨x,hx⟩ := interior_subset hw
    exact ⟨w,hw,hx ▸ (side i x).2⟩
  · intro i x y eq
    exact inj i ((RoundBall.boundaryInclusion_embedding (m+1)).injective
      (it (injA i (face i x) (face i y) eq)))

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion

#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion.handle_standard_attachment_of_material_shells
