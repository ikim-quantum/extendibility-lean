import ExtendibilityPaper.SectionNine.MergingConfiguration
import ExtendibilityPaper.Geometry.SmoothDiskPatchSmoothing

/-! Quantitative smoothing, with site-free boundaries, of the two physical
cap neighborhoods in a standard merging configuration. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall Set Metric Topology
open scoped ContDiff
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

def rim (u : Bool) : Set (Boundary d) :=
  {n | n.val i = if u then (1:ℝ)/2 else -1/2}

private theorem compact_cap (u : Bool) : IsCompact (capImage F i u) := by
  apply IsCompact.image _ F.boundaryMap.contMDiff.continuous
  cases u
  · exact (isClosed_le (continuous_boundary_coordinate i) (continuous_const (y:= -(1:ℝ)/2))).isCompact
  · exact (isClosed_le (continuous_const (y:=(1:ℝ)/2)) (continuous_boundary_coordinate i)).isCompact

private theorem cap_nonempty (u : Bool) : (capImage F i u).Nonempty := by
  cases u
  · let n : Boundary d := ⟨-EuclideanSpace.single i 1,by simp⟩
    exact ⟨_,n,by norm_num [cap,n],rfl⟩
  · let n : Boundary d := ⟨EuclideanSpace.single i 1,by simp⟩
    exact ⟨_,n,by norm_num [cap,n],rfl⟩

omit [NeZero d] in
private theorem rim_sub (u : Bool) : rim i u ⊆ cap i u := by
  cases u <;> intro n hn
  · exact (show n.val i = -1/2 from hn).le
  · exact (show n.val i = 1/2 from hn).ge

omit [NeZero d] in
private theorem cap_edge (u : Bool) : cap i u \ interior (cap i u) ⊆ rim i u := by
  intro n hn
  cases u
  · by_contra h
    have hlt : n.val i < -1/2 := lt_of_le_of_ne hn.1 h
    exact hn.2 ((interior_maximal (show {v : Boundary d | v.val i < -1/2} ⊆ cap i false from
      fun v hv => (show v.val i < -(1:ℝ)/2 from hv).le) (isOpen_lt (continuous_boundary_coordinate i) continuous_const)) hlt)
  · by_contra h
    have hlt : 1/2 < n.val i := lt_of_le_of_ne hn.1 (Ne.symm h)
    exact hn.2 ((interior_maximal (show {v : Boundary d | 1/2 < v.val i} ⊆ cap i true from
      fun v hv => (show (1:ℝ)/2 < v.val i from hv).le) (isOpen_lt continuous_const (continuous_boundary_coordinate i))) hlt)

/-- The reach of the physical rim and tame sphere gives the reach of
each entire closed cap. -/
theorem cap_reach {s : ℝ} (hF : F.IsTameBoundary s) (u : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) : HasReach (capImage F i u) s := by
  obtain ⟨hs,ν,_,hemb⟩ := hF
  intro x hx
  exact F.toImmersedRegion.existsUnique_nearest_subset_of_mem_thickening ν hs hemb
    (cap i u) (rim i u) (compact_cap F i u) (rim_sub i u) (cap_edge i u) hΓ hx

/-- A smooth regular cap sublevel has both a quantitatively embedded
boundary neighborhood and a disjoint spin-free cutting surface. Its
entire outer a/4 buffer stays in the intended component of BE. -/
theorem smooth_cap_buffers {s a : ℝ} (ha : 0<a) (has : a ≤ s/4)
    (hF : F.IsTameBoundary s) (hΓ : ∀u, HasReach (F.boundaryMap '' rim i u) s)
    (sites : Set (Ambient d)) (hcount : sites.Countable) :
    ∃ w ∈ Ioo (a/4) (a/3), ∀ u : Bool,
      let capSet := capImage F i u
      let f := QuarterNeighborhood.definingFunction capSet a ha
      let K := {x | f x ≤ w}
      ContDiff ℝ ∞ f ∧ frontier K = {x | f x = w} ∧
      Disjoint (frontier K) sites ∧ HasReach (frontier K) (a/512) ∧
      (∀ x ∈ frontier K, 1/2 ≤ ‖fderiv ℝ f x‖) ∧
      cthickening (a/5) capSet ⊆ K ∧ thickening (a/4) K ⊆ thickening a capSet := by
  let f (u : Bool) := QuarterNeighborhood.definingFunction (capImage F i u) a ha
  have hc := (hcount.image (f false)).union (hcount.image (f true))
  obtain ⟨w,hw,hout⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo (a/4) (a/3)) isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith))
  refine ⟨w,hw,fun u => ?_⟩
  let S := capImage F i u
  let η := QuarterNeighborhood.radius a
  have hη := QuarterNeighborhood.radius_pos ha
  have hw₀ : 0<w := by linarith [hw.1]
  have hwR : w≤s/8 := by linarith [hw.2]
  have hηw : η≤w/64 := by dsimp [η,QuarterNeighborhood.radius]; linarith [hw.1]
  have hS := compact_cap F i u
  have hn := cap_nonempty F i u
  have hreach := cap_reach F i hF u (hΓ u)
  have hb := frontier_smoothDistanceSublevel hS s hreach hw₀ hwR η hη hηw
  have hlevel {x : Ambient d} (hx : x ∈ frontier (smoothDistanceSublevel S w η hη)) :
      smoothDistance S η hη x = w := (congrArg (fun T : Set (Ambient d) => x ∈ T) hb).mp hx
  have hsmooth := QuarterNeighborhood.contDiff_definingFunction S a ha
  refine ⟨hsmooth,hb,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hsite
    have hx' : f u x=w := hlevel hx
    apply hout
    cases u
    · exact Or.inl ⟨x,hsite,hx'⟩
    · exact Or.inr ⟨x,hsite,hx'⟩
  · change HasReach (frontier (smoothDistanceSublevel S w η hη)) _
    rw [hb]
    intro x hx
    apply smoothDistance_level_reach hS hn s hreach hw₀ hwR η hη hηw x
    exact thickening_mono (by linarith [hw.1] : a/512 ≤ w/128) _ hx
  · intro x hx
    exact (smoothDistance_level_regular hS s hreach hw₀ hwR η hη hηw (hlevel hx)).1
  · apply (cthickening_mono (by dsimp [η,QuarterNeighborhood.radius]; linarith [hw.1] : a/5 ≤ w-η) S).trans
    exact cthickening_subset_smoothDistanceSublevel hS w η hη (by linarith)
  · have hsub := smoothDistanceSublevel_subset_cthickening hS hn w η hη
    apply (thickening_subset_of_subset (a/4) hsub).trans
    apply (thickening_cthickening_subset (a/4) (by linarith : 0 ≤ w+η) S).trans
    exact thickening_mono (by dsimp [η,QuarterNeighborhood.radius]; linarith [hw.2]) S

end ExtendibilityPaper.SectionNine.StandardMerging
