import ExtendibilityPaper.SectionNine.BridgeSpineTwoSources
import ExtendibilityPaper.SectionNine.BridgeSpineCollarSplice
import ExtendibilityPaper.SectionNine.BridgeSpineCollarEmbedding

/-! Compare whole bridges on the round material model after identifying
the parametrized outer spheres. The two collar germs may be arbitrary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

private theorem thin_faces {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : X → ℝ) (hp : Continuous p) {r l : ℝ} (hl : r < l) {Z : Set X}
    (hZ : Z ∈ 𝓝ˢ {x | p x ≤ r}) :
    ∃ a ∈ Ioo r l, {x | p x < a} ⊆ Z := by
  obtain ⟨U,ho,inc,sub⟩ := mem_nhdsSet_iff_exists.mp hZ
  by_cases nonempty : Uᶜ.Nonempty
  · obtain ⟨x,hx,low⟩ := ho.isClosed_compl.isCompact.exists_isMinOn nonempty hp.continuousOn
    have h : r<p x := lt_of_not_ge (fun he => hx (inc he))
    obtain ⟨a,ra,am⟩ := exists_between (lt_min hl h)
    refine ⟨a,⟨ra,am.trans_le (min_le_left _ _)⟩,fun y hy => sub ?_⟩
    by_contra bad
    exact (not_lt_of_ge (low bad)) (hy.trans (am.trans_le (min_le_right _ _)))
  · obtain ⟨a,ra,al⟩ := exists_between hl
    exact ⟨a,⟨ra,al⟩,fun y _ => sub (by by_contra bad; exact nonempty ⟨y,bad⟩)⟩

/-- Pointwise agreement on the two labeled faces suffices for a whole-source
comparison if each face bounds the same inward filling at both endpoints.
The positive-clearance comparison uses round placed fillings. -/
theorem compare_standard_faces (hd : 2≤d) (j f g : ImmersedRegion d M N)
    (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (bd : f.boundary=g.boundary) {ν : f.UnitNormal} {μ : g.UnitNormal} {R S : ℝ}
    (cf : f.InnerNormalCollar ν R) (hR : 0<R) (cg : g.InnerNormalCollar μ S) (hS : 0<S)
    (n : Bool → RoundBall.Boundary d → N) (nc : ∀ i, Continuous (n i)) (no : ∀ i, IsOpen (range (n i)))
    (F : Bool → SmoothDiskEmbedding d)
    (marks : ∀ i, f.boundary.inclusion '' range (n i) = j.map ⁻¹' closedBall (if i then v else u) r)
    (same : ∀ i, EqOn f.boundaryMap g.boundaryMap (range (n i)))
    (face : ∀ i, range (f.boundaryMap ∘ n i)=frontier (F i).image)
    (emb : ∀ i, Injective (f.boundaryMap ∘ n i))
    (left : ∀ i x, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (n i x)-s • ν.map (n i x)∈(F i).image)
    (right : ∀ i x, ∀ᶠ s in 𝓝[>] (0:ℝ), g.boundaryMap (n i x)-s • μ.map (n i x)∈(F i).image)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (round : 0<δ → ∃ c c' : Ambient d, ∃ A B : ℝ, 0<A ∧ 0<B ∧
      (F false).image=closedBall c A ∧ (F true).image=closedBall c' B) :
    ∃ P : TrackedMaterialPath f (j.map ⁻¹' closedBall u r) (j.map ⁻¹' closedBall v r)
      (F false).image (F true).image δ, ∀ x, (P.region 1).map x=g.map x := by
  let m (x : M) := min (dist (j.map x) u) (dist (j.map x) v)
  have cm : Continuous m := (j.map.contMDiff.continuous.dist continuous_const).min
    (j.map.contMDiff.continuous.dist continuous_const)
  let K := {x : M | m x ≤ r}
  let q (x : M) := g.map x - f.map x
  have sq : ContMDiff (𝓡∂ d) (𝓡 d) ∞ q := g.map.contMDiff.sub f.map.contMDiff
  have label {x : M} (hx : x∈K) : ∃ i : Bool, x ∈ f.boundary.inclusion '' range (n i) := by
    change min (dist (j.map x) u) (dist (j.map x) v) ≤ r at hx
    obtain hh|hh := min_le_iff.mp hx
    · exact ⟨false,marks false ▸ hh⟩
    · exact ⟨true,marks true ▸ hh⟩
  have eq (x : M) (hx : x∈K) : q x=0 := by
    obtain ⟨i,y,hy,rfl⟩ := label hx
    have e := same i hy
    change f.map (f.boundary.inclusion y)=g.map (g.boundary.inclusion y) at e
    rw [← bd] at e
    exact sub_eq_zero.mpr e.symm
  have blend (a : ℝ) : (fun x => f.map x+a • q x) =
      (fun x => (1-a) • f.map x+a • g.map x) := by funext x; dsimp [q]; module
  obtain ⟨H,smooth,start,fixed,_,regular,finish⟩ := splice_face_germ f.map q f.map.contMDiff sq
    f.differential_injective (isClosed_le cm continuous_const).isCompact isOpen_univ (subset_univ K) eq
    (by
      intro a ha x hx
      obtain ⟨i,hi⟩ := label hx
      obtain ⟨U,_,hU,reg⟩ := embedded_interpolation_standard_face cf hR cg hS bd (n i) (nc i)
        (no i) (F i) (face i) (emb i) (same i) (left i) (right i)
      rw [blend]
      exact (reg a ha).2 x (hU hi))
  let clock := Real.smoothTransition
  have clockS : ContDiff ℝ ∞ clock := Real.smoothTransition.contDiff
  let region (t : ℝ) : ImmersedRegion d M N := {
    boundary := f.boundary
    map := ⟨H (clock t),smooth.comp (contMDiff_const.prodMk contMDiff_id)⟩
    differential_injective := regular _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ }
  let I := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  let P : TrackedMaterialPath f (j.map ⁻¹' closedBall u r) (j.map ⁻¹' closedBall v r)
      (F false).image (F true).image δ := {
    region := region, first := fun _ => I, last := fun _ => I, boundary := fun _ => rfl
    smooth := smooth.comp ((clockS.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    first_smooth := contDiff_snd, last_smooth := contDiff_snd
    start := by simpa [region,clock] using start
    first_start := fun _ => rfl, last_start := fun _ => rfl
    at_first := fun t x hx => fixed (clock t) ((min_le_left _ _).trans (show dist (j.map x) u ≤ r from hx) : m x≤r)
    at_last := fun t x hx => fixed (clock t) ((min_le_right _ _).trans (show dist (j.map x) v ≤ r from hx) : m x≤r)
    gap := fun _ _ => by simpa [I] using gap }
  have near : {x | (P.region 1).map x=g.map x} ∈ 𝓝ˢ K := by
    filter_upwards [finish] with x h
    change H (Real.smoothTransition 1) x=g.map x
    simpa [q,add_comm] using h
  obtain ⟨a,ha,ag⟩ := thin_faces m cm hl near
  obtain ⟨b,rb,_,pair,identity⟩ := matching_placed_ends hd j (P.region 1) g ij u v hu hv sep
    hr ha.1 ha.2 model (fun x hx => ag (show m x<a from min_lt_iff.mpr
      (show dist (j.map x) u<a ∨ dist (j.map x) v<a from hx))) _ _ hδ gap round
  obtain ⟨T,Tend⟩ := pair.connect
  let Q : TrackedMaterialPath (P.region 1) (j.map ⁻¹' closedBall u r) (j.map ⁻¹' closedBall v r)
      (F false).image (F true).image δ := { T with
    at_first := fun t x hx => T.at_first t x (closedBall_subset_closedBall rb.le hx)
    at_last := fun t x hx => T.at_last t x (closedBall_subset_closedBall rb.le hx) }
  have l : P.first 1 '' (F false).image=(F false).image := image_id _
  have h : P.last 1 '' (F true).image=(F true).image := image_id _
  refine ⟨P.append Q rfl (fun _ => rfl) l h,fun x => ?_⟩
  rw [TrackedMaterialPath.append_region_one]
  exact (Tend x).trans (congrArg g.map (identity x))
end ExtendibilityPaper.SectionNine.BridgeSpine
