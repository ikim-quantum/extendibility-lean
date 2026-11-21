import ExtendibilityPaper.SectionNine.BridgeSpineFaceSide
import ExtendibilityPaper.SectionNine.BridgeSpineFaceScale

/-! Quantitative standard-outer-boundary path from a raw face-tracked regular family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame ImmersedRegion TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ : ℝ}

/-- Restore the original quantitative scale on a path tracking just the
labeled boundary spheres. The ambient tracks may move overlapping fillings.
The resulting inward condition uses the actual normals of the new path. -/
theorem standard_path_of_face_tracks (p : Point b R) (G : ℝ → ImmersedRegion d M N)
    (bd : ∀ t, (G t).boundary=b)
    (sg : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (G z.1).map z.2))
    (G₀ : ∀ x, (G 0).map x=p.f.map x)
    (A : Bool → ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (sa : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A i z.1 z.2))
    (a₀ : ∀ i x, A i 0 x=x) (F : Bool → SmoothDiskEmbedding d)
    (j : Bool → RoundBall.Boundary d → N) (jo : ∀ i, IsOpen (range (j i)))
    (face : ∀ i, range (p.f.boundaryMap ∘ j i)=frontier (F i).image)
    (emb : ∀ i, Injective (p.f.boundaryMap ∘ j i))
    (inside : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j i n)-s • p.normal.map (j i n)∈(F i).image)
    (track : ∀ i t n, (G t).map (b.inclusion (j i n))=A i t (p.f.boundaryMap (j i n)))
    (gap : ∀ t∈Icc (0:ℝ) 1, ∀ x∈A false t '' (F false).image, ∀ y∈A true t '' (F true).image, δ≤dist x y)
    (edge : ∀ t, t=0 ∨ t=1 → (G t).IsTame R ∧ ∀ i, ((F i).postcompose (A i t)).IsTameBoundary R) :
    ∃ (P : ℝ → Point b R) (D : Bool → ℝ → SmoothDiskEmbedding d),
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (P z.1).f.map z.2) ∧
      (∀ t, t=0 ∨ t=1 → ∀ x, (P t).f.map x=(G t).map x) ∧
      (∀ i t, (D i t).IsTameBoundary R ∧ Injective ((P t).f.boundaryMap ∘ j i) ∧
        range ((P t).f.boundaryMap ∘ j i)=frontier (D i t).image ∧
        ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), (P t).f.boundaryMap (j i n)-h • (P t).normal.map (j i n)∈(D i t).image) ∧
      ∀ t, ∀ x∈(D false t).image, ∀ y∈(D true t).image, δ≤dist x y := by
  let B (i : Bool) (t : ℝ) := (F i).postcompose (A i t)
  have sB (i : Bool) : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × RoundBall.Source d => (B i z.1).map z.2) :=
    (sa i).contMDiff.comp (contMDiff_fst.prodMk_space ((F i).map.contMDiff.comp contMDiff_snd))
  obtain ⟨s,k,ss,sk,s0,s1,k0,k1,radii⟩ := smooth_restore_face_scale G B
    (fun t => (bd 0).trans (bd t).symm) sg sB edge
  let hk (t : ℝ) : 1≤k t := (radii t).2.choose
  let iso := LinearIsometryEquiv.refl ℝ (Ambient d)
  let τ (t : ℝ) := ambientSimilarity (0:Ambient d) (k t) (zero_lt_one.trans_le (hk t)) iso
  let P (t : ℝ) := Point.ofTame ((G (s t)).similarity 0 (k t) (zero_lt_one.trans_le (hk t)) iso)
    (bd (s t)) (radii t).2.choose_spec.1
  let D (i : Bool) (t : ℝ) := (B i (s t)).similarity 0 (k t) (zero_lt_one.trans_le (hk t)) iso
  have pm (t : ℝ) (x : M) : (P t).f.map x=k t • (G (s t)).map x := zero_add _
  have tm (t : ℝ) (x : Ambient d) : τ t x=k t • x := zero_add _
  have disks (i : Bool) (t : ℝ) : (D i t).image=τ t '' (A i (s t) '' (F i).image) := by
    rw [show (D i t).image=_ from SmoothDiskEmbedding.similarity_image ..]
    change τ t '' ((F i).postcompose (A i (s t))).image = _
    rw [SmoothDiskEmbedding.postcompose_image]
  have rim (i : Bool) (t : ℝ) : (P t).f.boundaryMap ∘ j i = τ t ∘ A i (s t) ∘ p.f.boundaryMap ∘ j i := by
    funext n
    change (P t).f.map ((P t).f.boundary.inclusion (j i n))=τ t (A i (s t) (p.f.boundaryMap (j i n)))
    rw [(P t).boundary_eq, pm, tm, track]
  refine ⟨P,D,?_,?_,?_,?_⟩
  · have sm := (sk.contMDiff.comp contMDiff_fst).smul (sg.comp
      ((ss.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    exact sm.congr (fun z => pm z.1 z.2)
  · intro t ht x
    rcases ht with rfl|rfl <;> simp only [pm,s0,s1,k0,k1,one_smul]
  · intro i t
    refine ⟨(radii t).2.choose_spec.2 i,?_,?_,?_⟩
    · rw [rim]
      exact (τ t).injective.comp ((A i (s t)).injective.comp (emb i))
    · rw [rim,range_comp,range_comp,face,disks]
      change (τ t).toHomeomorph '' ((A i (s t)).toHomeomorph '' frontier (F i).image) =
        frontier ((τ t).toHomeomorph '' ((A i (s t)).toHomeomorph '' (F i).image))
      rw [(A i (s t)).toHomeomorph.image_frontier,(τ t).toHomeomorph.image_frontier]
    · intro n
      apply inward_ray_of_material_side (P t).collar (P t).positive
      rw [(P t).boundary_eq]
      have occ := tracked_face_preserves_inward_side p G sg (A i) (sa i) (a₀ i) G₀
        (j i) (jo i) (F i) (face i) (inside i) (track i) ⟨s t,(radii t).1⟩ n
      filter_upwards [occ] with x hx
      rw [disks,pm,←tm]
      exact mem_image_of_mem _ hx
  · intro t x hx y hy
    rw [disks] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    rw [tm,tm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hk t))]
    have raw := gap _ (radii t).1 _ hx _ hy
    rw [dist_eq_norm] at raw
    exact raw.trans (le_mul_of_one_le_left (norm_nonneg _) (hk t))
end ExtendibilityPaper.SectionNine.BridgeSpine
