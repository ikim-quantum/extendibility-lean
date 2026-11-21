import ExtendibilityPaper.SectionNine.BridgeThreeFaceRecognition

/-! Nestedness and the choice of the exterior are consequences of the
three unmarked boundary fillings of an auxiliary material embedding. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace CapHandle.ConnectedPunctures
variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d

private theorem compact_inside {K D : Set V} (ck : IsCompact K) (cd : IsCompact D)
    (conn : IsPreconnected Dᶜ) (face : frontier K⊆D) : K⊆D := by
  have cover : Dᶜ ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hk : x∈K
    · left
      by_contra out
      exact hx (face ⟨subset_closure hk,out⟩)
    · exact Or.inr hk
  rcases conn.subset_or_subset isOpen_interior ck.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover with all|out
  · have full : D ∪ K = univ := eq_univ_of_forall (fun x => by
      by_cases inside : x∈D
      · exact Or.inl inside
      · exact Or.inr (interior_subset (all inside)))
    have bounded : IsCompact (univ : Set V) := full ▸ cd.union ck
    exact ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace V)) (isCompact_univ_iff.mp bounded)).elim
  · intro x hx
    by_contra h
    exact out h hx

private theorem disk_inside_disk (hd : 2≤d) (A B : SmoothDiskEmbedding d)
    (sub : frontier A.image⊆interior B.image) : A.image⊆interior B.image := by
  have co := open_complement_disk_preconnected hd B isOpen_univ isPreconnected_univ (subset_univ _)
  have bound := compact_inside A.isCompact_image B.isCompact_image (by simpa only [Set.sdiff_eq,univ_inter] using co) (sub.trans interior_subset)
  intro x hx
  by_cases ins : x∈interior A.image
  · exact interior_mono bound ins
  · exact sub ⟨subset_closure hx,ins⟩

private theorem disks_apart (A B : SmoothDiskEmbedding d) (ab : Disjoint (frontier A.image) B.image)
    (ba : Disjoint (frontier B.image) A.image) : Disjoint A.image B.image := by
  let : PreconnectedSpace (RoundBall.Source d) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0:V) 1).isPreconnected
  have conn : IsPreconnected A.image := isPreconnected_range A.map.contMDiff.continuous
  have cover : A.image⊆interior B.image ∪ B.imageᶜ := by
    intro x hx
    by_cases bin : x∈B.image
    · left
      by_contra out
      exact disjoint_left.mp ba ⟨subset_closure bin,out⟩ hx
    · exact Or.inr bin
  rcases conn.subset_or_subset isOpen_interior B.isClosed_image.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover with h|h
  · have pt : A.boundaryMap (RoundBall.boundaryBasepoint d)∈frontier A.image :=
      A.boundaryMap_range_eq_frontier ▸ mem_range_self _
    exact (disjoint_left.mp ab pt (interior_subset (h (A.isClosed_image.frontier_subset pt)))).elim
  · exact disjoint_left.mpr (fun _ hx => h hx)

private theorem outside_three (hd : 2≤d) (D : Fin 3 → SmoothDiskEmbedding d)
    (sep : Pairwise (fun i k => Disjoint (D i).image (D k).image)) :
    IsPreconnected ((⋃ i, (D i).image)ᶜ) := by
  have one : IsPreconnected ((D 0).imageᶜ) := by
    simpa only [Set.sdiff_eq,univ_inter] using open_complement_disk_preconnected hd (D 0) isOpen_univ isPreconnected_univ (subset_univ _)
  have two := open_complement_disk_preconnected hd (D 1) (D 0).isClosed_image.isOpen_compl one
    (fun x hx hx₀ => disjoint_left.mp (sep (by decide : (0:Fin 3)≠1)) hx₀ hx)
  have three := open_complement_disk_preconnected hd (D 2) ((D 0).isClosed_image.isOpen_compl.sdiff
    (D 1).isClosed_image) two (fun x hx => ⟨fun h => disjoint_left.mp (sep (by decide : (0:Fin 3)≠2)) h hx,
      fun h => disjoint_left.mp (sep (by decide : (1:Fin 3)≠2)) h hx⟩)
  convert three using 1
  symm
  ext x
  simp only [mem_compl_iff,mem_iUnion,mem_sdiff,not_exists]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {b : SmoothBoundary d M N} {R : ℝ}

/-- From any three smooth disk fillings of the disjoint boundary spheres
of an embedded material source, Lean selects the enclosing disk and the
two holes and identifies its entire image. -/
theorem unmarked_presentation_of_boundary_disks (hd : 2≤d) (p : Point b R)
    (j : ImmersedRegion d M N) (inj : Injective j.map) (D : Fin 3 → SmoothDiskEmbedding d)
    (apart : Pairwise (fun i k => Disjoint (frontier (D i).image) (frontier (D k).image)))
    (faces : range (j.map ∘ b.inclusion)=⋃ i, frontier (D i).image) :
    Nonempty (PuncturedPresentation d M N) := by
  classical
  let S := range j.map
  have compact : IsCompact S := isCompact_range j.map.contMDiff.continuous
  have front : frontier S=⋃ i, frontier (D i).image := (material_boundary_frontier p j inj).symm.trans faces
  have fc (i : Fin 3) : frontier (D i).image ⊆ frontier S := front ▸ subset_iUnion (fun k => frontier (D k).image) i
  have inS (i : Fin 3) : frontier (D i).image ⊆ S := (fc i).trans compact.isClosed.frontier_subset
  have facepoint (i : Fin 3) := (D i).boundaryMap_range_eq_frontier ▸
    (mem_range_self (f:=(D i).boundaryMap) (RoundBall.boundaryBasepoint d))
  obtain ⟨x,hx⟩ := inS 0 (facepoint 0)
  have marked : j.map '' (𝓡∂ d).boundary M=frontier S := by
    rw [←b.range_eq,←range_comp]; exact material_boundary_frontier p j inj
  have side (i : Fin 3) : S ⊆ (D i).image ∨ S ⊆ (interior (D i).image)ᶜ := by
    have h := component_one_side (I:=𝓡∂ d) (n:=∞) (by simp) j.map.contMDiff.continuous inj
      (marked.symm ▸ fc i) x
    simpa only [PreconnectedSpace.connectedComponent_eq_univ,image_univ,(D i).isClosed_image.closure_eq] using h
  have disj (i k : Fin 3) (ne : i≠k) (out : S⊆(interior (D k).image)ᶜ) :
      Disjoint (frontier (D i).image) (D k).image := by
    apply disjoint_left.mpr
    intro z hi hk
    exact disjoint_left.mp (apart ne) hi ⟨subset_closure hk,out (inS i hi)⟩
  have enclosing : ∃ i, S⊆(D i).image := by
    by_contra noBody
    have out i := (side i).resolve_left (fun h => noBody ⟨i,h⟩)
    have sep : Pairwise (fun i k => Disjoint (D i).image (D k).image) :=
      fun i k ne => disks_apart _ _ (disj i k ne (out k)) (disj k i ne.symm (out i))
    let A := ⋃ i, (D i).image
    have whole : S ⊆ A := compact_inside compact (isCompact_iUnion fun i => (D i).isCompact_image)
      (outside_three hd D sep) (by
        rw [front]; exact iUnion_mono fun i => (D i).isClosed_image.frontier_subset)
    have neM : Nonempty M := ⟨x⟩
    obtain ⟨z,hz⟩ := (dense_interior (I:=𝓡∂ d) (M:=M) (n:=∞) (by simp)).nonempty
    obtain ⟨i,inside⟩ := mem_iUnion.mp (whole (mem_range_self z))
    have onFace :=  fc i ⟨subset_closure inside,out i (mem_range_self z)⟩
    obtain ⟨y,hy,eq⟩ := marked.symm ▸ onFace
    exact disjoint_left.mp ((𝓡∂ d).disjoint_interior_boundary (M:=M)) hz (inj eq ▸ hy)
  obtain ⟨i,body⟩ := enclosing
  let e := Equiv.swap (0:Fin 3) i
  have body' : S⊆(D (e 0)).image := by simpa [e] using body
  let B := D (e 0)
  let index (k : Bool) : Fin 3 := e (if k then 2 else 1)
  let H (k : Bool) := D (index k)
  have ne (k : Bool) : index k≠e 0 := by apply e.injective.ne; cases k <;> decide
  have nested (k : Bool) : (H k).image⊆interior B.image := by
    apply disk_inside_disk hd
    intro z h
    have small := body' (inS _ h)
    by_contra out
    exact disjoint_left.mp (apart (ne k)) h ⟨subset_closure small,out⟩
  have exclude (k : Bool) : S⊆(interior (H k).image)ᶜ := by
    apply (side (index k)).resolve_left
    intro contains
    exact (facepoint (e 0)).2 (nested k (contains (inS _ (facepoint (e 0)))))
  have diff : index false≠index true := e.injective.ne (by decide : (1:Fin 3)≠2)
  have away := disks_apart (H false) (H true) (disj _ _ diff (exclude true)) (disj _ _ diff.symm (exclude false))
  have boundary : range (j.map ∘ b.inclusion) = ⋃ k, filledFace B H k := by
    rw [faces]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hit⟩
      obtain ⟨l,rfl⟩ := e.surjective k
      fin_cases l
      · exact ⟨none,hit⟩
      · exact ⟨some false,hit⟩
      · exact ⟨some true,hit⟩
    · rintro ⟨(_|k),hit⟩
      · exact ⟨e 0,hit⟩
      · exact ⟨index k,hit⟩
  exact ⟨⟨j,inj,B,H,nested,away,punctured_image_of_three_faces hd p j inj B H nested away boundary⟩⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_presentation_of_boundary_disks
