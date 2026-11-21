import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame

/-! A smooth disk is strictly inside another smooth disk as soon as its
entire boundary is strictly inside. -/
noncomputable section
open Set Metric Topology
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A compact filling whose boundary is inside an open ball lies in that ball. -/
theorem compact_inside_ball {K : Set (Ambient d)} {c : Ambient d} {r : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hr : 0<r) (hf : frontier K ⊆ ball c r) :
    K ⊆ ball c r := by
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  have hsub : K ⊆ closedBall c (dist y c) := fun x hx => hmax hx
  have hlow : dist y c < r := by
    by_contra! hh
    have hfb : y∈frontier K := by
      refine ⟨subset_closure hy,fun hi => ?_⟩
      have h := interior_mono hsub hi
      rw [interior_closedBall _ (hr.trans_le hh).ne'] at h
      exact (lt_irrefl _ (show dist y c < dist y c from h))
    exact (not_lt_of_ge hh) (hf hfb)
  exact fun x hx => (hmax hx).trans_lt hlow

/-- Containment of the marked sphere in the interior forces containment
of the whole smooth filling, in every positive dimension. -/
theorem disk_inside_of_boundary_inside (F G : SmoothDiskEmbedding d)
    (h : range G.boundaryMap ⊆ interior F.image) : G.image ⊆ interior F.image := by
  obtain ⟨_,_,_,H,_,_,_,_,hF,_⟩ := (FilledDiskExterior.roundifiable F).exists_prescribed_radius zero_lt_one
  let D := (H 1).toHomeomorph
  have hD : D '' F.image = closedBall (F.ambientMap 0) 1 := hF
  have hi : D '' interior F.image = ball (F.ambientMap 0) 1 := by
    rw [D.image_interior,hD,interior_closedBall _ one_ne_zero]
  have hf : frontier (D '' G.image) ⊆ ball (F.ambientMap 0) 1 := by
    rw [←D.image_frontier,←G.boundaryMap_range_eq_frontier,←hi]
    exact image_mono h
  have hn := (G.interior_image_nonempty.mono interior_subset).image D
  have hk := compact_inside_ball (G.isCompact_image.image D.continuous) hn zero_lt_one hf
  rw [←hi] at hk
  exact (Set.image_subset_image_iff D.injective).mp hk

end ExtendibilityPaper.SectionNine.RoundShellStraightening
