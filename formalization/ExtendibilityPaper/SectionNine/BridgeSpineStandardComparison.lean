import ExtendibilityPaper.SectionNine.BridgeSpineFaceComparison
import ExtendibilityPaper.SectionNine.BridgeSpineStandardPath
import ExtendibilityPaper.SectionNine.BridgeSpineFillingTameness

/-! Lemma 9.4 on an identified round source with matched outer spheres.
The whole bridge and its two fillings retain the specified tame radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem regions_eq {f g : ImmersedRegion d M N} (bd : f.boundary=g.boundary)
    (map : ∀ x, f.map x=g.map x) : f=g := by
  cases f with | mk bf mf df =>
    cases g with | mk bg mg dg =>
      obtain rfl : bf=bg := bd
      obtain rfl : mf=mg := DFunLike.ext _ _ map
      rfl

theorem aligned_standard_bridge_deformation (hd : 2≤d) (j : ImmersedRegion d M N) (p q : Point b R)
    (ij : Injective j.map) (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (n : Bool → RoundBall.Boundary d → N) (nc : ∀ i, Continuous (n i)) (no : ∀ i, IsOpen (range (n i)))
    (F : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R)
    (marks : ∀ i, b.inclusion '' range (n i) = j.map ⁻¹' closedBall (if i then v else u) r)
    (same : ∀ i, EqOn p.f.boundaryMap q.f.boundaryMap (range (n i)))
    (face : ∀ i, range (p.f.boundaryMap ∘ n i)=frontier (F i).image)
    (emb : ∀ i, Injective (p.f.boundaryMap ∘ n i))
    (left : ∀ i x, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (n i x)-s • p.normal.map (n i x)∈(F i).image)
    (right : ∀ i x, ∀ᶠ s in 𝓝[>] (0:ℝ), q.f.boundaryMap (n i x)-s • q.normal.map (n i x)∈(F i).image)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (round : 0<δ → ∃ c c' : Ambient d, ∃ A B : ℝ, 0<A ∧ 0<B ∧
      (F false).image=closedBall c A ∧ (F true).image=closedBall c' B) :
    ∃ (H : ℝ → Point b R) (D : Bool → ℝ → SmoothDiskEmbedding d), H 0=p ∧ H 1=q ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      (∀ i t, (D i t).IsTameBoundary R ∧ Injective ((H t).f.boundaryMap ∘ n i) ∧
        range ((H t).f.boundaryMap ∘ n i)=frontier (D i t).image ∧
        ∀ x, ∀ᶠ s in 𝓝[>] (0:ℝ), (H t).f.boundaryMap (n i x)-s • (H t).normal.map (n i x)∈(D i t).image) ∧
      ∀ t, ∀ x∈(D false t).image, ∀ y∈(D true t).image, δ≤dist x y := by
  obtain ⟨P,endmap⟩ := compare_standard_faces hd j p.f q.f ij u v hu hv sep hr hl model
    (p.boundary_eq.trans q.boundary_eq.symm) p.collar p.positive q.collar q.positive
    n nc no F (by simpa only [p.boundary_eq] using marks) same face emb left right hδ gap round
  let A (i : Bool) := if i then P.last else P.first
  have sa (i : Bool) : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A i z.1 z.2) := by
    cases i; exact P.first_smooth; exact P.last_smooth
  have a₀ (i : Bool) : ∀ x, A i 0 x=x := by cases i; exact P.first_start; exact P.last_start
  have track (i : Bool) (t : ℝ) (x : RoundBall.Boundary d) :
      (P.region t).map (b.inclusion (n i x))=A i t (p.f.boundaryMap (n i x)) := by
    have hit := (marks i).subset (mem_image_of_mem b.inclusion (mem_range_self (f:=n i) x))
    change (P.region t).map _=A i t (p.f.map (p.f.boundary.inclusion _))
    rw [p.boundary_eq]
    cases i
    · exact P.at_first t _ hit
    · exact P.at_last t _ hit
  have startReg := regions_eq (P.boundary 0) P.start
  have endReg := regions_eq ((P.boundary 1).trans (p.boundary_eq.trans q.boundary_eq.symm)) endmap
  have fixed (i : Bool) (t : ℝ) (ht : t=0 ∨ t=1) : EqOn (A i t) id (frontier (F i).image) := by
    rw [←face]
    rintro _ ⟨x,rfl⟩
    rcases ht with rfl|rfl
    · apply a₀
    · change A i 1 (p.f.boundaryMap (n i x))=p.f.boundaryMap (n i x)
      rw [←track,endmap]
      have eq := (same i (mem_range_self x)).symm
      simpa only [ImmersedRegion.boundaryMap,ContMDiffMap.comp_apply,q.boundary_eq] using eq
  have edge (t : ℝ) (ht : t=0 ∨ t=1) : (P.region t).IsTame R ∧ ∀ i, ((F i).postcompose (A i t)).IsTameBoundary R := by
    refine ⟨?_,fun i => tame_boundary_of_same_range (F i) _ ?_ (ft i)⟩
    · rcases ht with rfl|rfl
      · simpa only [startReg] using p.isTame
      · simpa only [endReg] using q.isTame
    · have st : EqOn (A i t) id (range (F i).boundaryMap) := (F i).boundaryMap_range_eq_frontier.symm ▸ fixed i t ht
      apply congrArg range
      funext x
      exact st (mem_range_self x)
  obtain ⟨H,D,sh,ends,std,clear⟩ := standard_path_of_face_tracks p P.region
    (fun t => (P.boundary t).trans p.boundary_eq) P.smooth P.start A sa a₀ F n no face emb left track P.gap edge
  exact ⟨H,D,Point.eq_of_map_eq _ _ (fun x => (ends 0 (Or.inl rfl) x).trans (P.start x)),
    Point.eq_of_map_eq _ _ (fun x => (ends 1 (Or.inr rfl) x).trans (endmap x)),sh,std,clear⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
