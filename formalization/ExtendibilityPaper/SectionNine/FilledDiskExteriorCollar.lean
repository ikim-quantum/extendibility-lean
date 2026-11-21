import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame
import ExtendibilityPaper.SectionNine.RoundShellStraighteningTransfer

/-! Identify the occupied side of an outward smooth product collar.
The outgoing sphere encloses the union of the original disk and the entire
closed material slab. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem compact_body_of_round_frontier {K : Set (Ambient d)} {c : Ambient d}
    {r : ℝ} (hr : 0<r) (hK : IsCompact K) (hI : (interior K).Nonempty)
    (hfront : frontier K ⊆ sphere c r) : K=closedBall c r := by
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn (hI.mono interior_subset)
    (continuous_id.dist continuous_const).continuousOn
  have hmax' : K⊆closedBall c (dist y c) := fun _ hx => hmax hx
  have hKr : K ⊆ closedBall c r := by
    by_cases h : dist y c≤r
    · exact hmax'.trans (closedBall_subset_closedBall h)
    have hyf : y∈frontier K := by
      refine ⟨subset_closure hy,?_⟩
      intro hyi
      have him := interior_mono hmax' hyi
      rw [interior_closedBall _ (hr.trans (lt_of_not_ge h)).ne'] at him
      exact (lt_irrefl _ (show dist y c<dist y c from him))
    exact (h (show dist y c = r from hfront hyf).le).elim
  have hIr : interior K ⊆ ball c r := by
    simpa only [interior_closedBall _ hr.ne'] using interior_mono hKr
  have hu : ball c r ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hk : x∈K
    · left; by_contra hn
      exact (ne_of_lt (show dist x c<r from hx)) (hfront ⟨subset_closure hk,hn⟩)
    · exact Or.inr hk
  obtain hi | hc := isPreconnected_ball.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr interior_subset) hu
  · apply Subset.antisymm hKr
    rw [←closure_ball c hr.ne']
    exact (closure_mono (hi.trans interior_subset)).trans_eq hK.isClosed.closure_eq
  · obtain ⟨x,hx⟩ := hI
    exact (hc (hIr hx) (interior_subset hx)).elim

/-- Compactness and the occupied side determine the whole smooth filling
of a sphere that bounds a smooth disk. -/
theorem compact_body_of_disk_frontier (G : SmoothDiskEmbedding d) {K : Set (Ambient d)}
    (hK : IsCompact K) (hI : (interior K).Nonempty)
    (hfront : frontier K ⊆ range G.boundaryMap) : K=G.image := by
  obtain ⟨_,_,_,H,_,_,_,_,hclosed,_⟩ := (roundifiable G).exists_prescribed_radius zero_lt_one
  let e := (H 1).toHomeomorph
  have he : e '' G.image=closedBall (G.ambientMap 0) 1 := hclosed
  apply e.injective.image_injective
  rw [he]
  apply compact_body_of_round_frontier zero_lt_one (hK.image e.continuous)
  · rw [← e.image_interior]; exact hI.image _
  · rw [← e.image_frontier]
    have h := image_mono (f:=e) hfront
    rw [G.boundaryMap_range_eq_frontier,e.image_frontier G.image,he,frontier_closedBall _ one_ne_zero] at h
    exact h

/-- The local side condition specifies which side of the incoming sphere
belongs to the original disk. No agreement of disk and collar markings is
needed. -/
theorem exists_occupied_filling
    (e : OpenPartialHomeomorph (RoundBall.Boundary d × ℝ) (Ambient d))
    (he : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ e.symm e.target)
    (hI : univ ×ˢ Icc (0:ℝ) 1 ⊆ e.source) (F : SmoothDiskEmbedding d)
    (hinner : range F.boundaryMap=range (fun n => e (n,0)))
    (hside : ∀ p∈e.source, p.2<0 → e p∈F.image) :
    ∃ G : SmoothDiskEmbedding d, range G.boundaryMap=range (fun n => e (n,1)) ∧
      G.image=F.image ∪ e '' (univ ×ˢ Icc (0:ℝ) 1) := by
  obtain ⟨G,hG⟩ := RoundShellStraightening.exists_filling_across_product_collar e he hei hI F hinner
  let K := F.image ∪ e '' (univ ×ˢ Icc (0:ℝ) 1)
  have hc : IsCompact K := F.isCompact_image.union
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (e.continuousOn.mono hI))
  have hFK : F.image⊆K := subset_union_left
  refine ⟨G,hG,(compact_body_of_disk_frontier G hc (F.interior_image_nonempty.mono (interior_mono hFK)) ?_).symm⟩
  let V := e.source ∩ {p | p.2<1}
  have hV : IsOpen V := e.open_source.inter (isOpen_lt continuous_snd continuous_const)
  have hV' : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV inter_subset_left
  have hVK : e '' V ⊆ K := by
    rintro _ ⟨p,⟨hp,ht⟩,rfl⟩
    by_cases hneg : p.2<0
    · exact Or.inl (hside p hp hneg)
    · exact Or.inr ⟨p,⟨mem_univ _,⟨le_of_not_gt hneg,ht.le⟩⟩,rfl⟩
  have hiV := interior_maximal hVK hV'
  intro x hx
  have hxK : x∈K := hc.isClosed.closure_eq ▸ hx.1
  obtain hF | ⟨p,hp,rfl⟩ := hxK
  · have hxb : x∈frontier F.image :=
      ⟨subset_closure hF,fun hi => hx.2 (interior_mono hFK hi)⟩
    rw [←F.boundaryMap_range_eq_frontier,hinner] at hxb
    obtain ⟨n,rfl⟩ := hxb
    exact (hx.2 (hiV ⟨(n,0),⟨hI ⟨mem_univ _,by simp⟩,show (0:ℝ)<1 by norm_num⟩,rfl⟩)).elim
  · rcases lt_or_eq_of_le hp.2.2 with hlt | heq
    · exact (hx.2 (hiV ⟨p,⟨hI hp,hlt⟩,rfl⟩)).elim
    · rw [hG]
      exact ⟨p.1,congrArg e (Prod.ext rfl heq.symm)⟩

/-- In an arbitrarily large round enclosure of the original disk and
its adjoining product collar, the physical exterior is an embedded annulus
whose inner boundary is exactly the outgoing face of the collar. -/
theorem exists_exterior_of_adjoining_collar
    (e : OpenPartialHomeomorph (RoundBall.Boundary d × ℝ) (Ambient d))
    (he : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ e.symm e.target)
    (hI : univ ×ˢ Icc (0:ℝ) 1 ⊆ e.source) (F : SmoothDiskEmbedding d)
    (hinner : range F.boundaryMap=range (fun n => e (n,0)))
    (hside : ∀ p∈e.source, p.2<0 → e p∈F.image)
    (c : Ambient d) {depth : ℝ} (hd : 0≤depth) :
    let K := F.image ∪ e '' (univ ×ˢ Icc (0:ℝ) 1)
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L, L₀<L →
      ∃ A : ExteriorAnnulus K (interior K) c L depth,
        range (A.map ∘ RoundAnnulus.innerInclusion d)=range (fun n => e (n,1)) := by
  obtain ⟨G,hG,hK⟩ := exists_occupied_filling e he hei hI F hinner hside
  obtain ⟨B,hB,_,hall⟩ := exists_round_enclosure G c zero_lt_one hd
  dsimp only
  rw [←hK]
  refine ⟨max B 1 + depth,by linarith [le_max_left B 1],fun L hL => ?_⟩
  obtain ⟨A,hin⟩ := hall L hL
  exact ⟨A,hin.trans hG⟩

end ExtendibilityPaper.SectionNine.FilledDiskExterior

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.compact_body_of_disk_frontier,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_occupied_filling,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_exterior_of_adjoining_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
