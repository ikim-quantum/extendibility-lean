import ExtendibilityPaper.SectionNine.MergingReadoutSeedOffsetBand

/-! Reach of the offset band at the scale of the offset. For the tame
sphere with rims of reach `s` and separated caps, the part of the sphere
at distance at least `ξ ≤ s/40` from the caps has reach `ξ/3`. The
midpoint of two of its points is within `D²/(4s)` of the sphere and at
distance at least `ξ-D²/(4ξ)` from the caps, and the sphere point is moved
back to distance `ξ` along the sphere. The bound `D²/(4ξ)` is the general
one for the complement of a neighborhood and limits this argument to the
scale `ξ`; `offset_readout_disk_of_band_reach` needs reach `8m = 40ξ`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- **Reach of the offset band at its own scale.** -/
theorem offsetBand_hasReach_small {s a ξ : ℝ} (P : Physical F i s a) (hξ : 0 < ξ)
    (hξs : 40*ξ ≤ s) : HasReach (offsetBand F i ξ) (ξ/3) := by
  obtain ⟨hs,ν,curv,tube⟩ := id P.tame
  have reachA := capPair_hasReach_half F i P.tame P.rims P.sep
  have hS : IsCompact (range F.boundaryMap) :=
    isCompact_range F.boundaryMap.contMDiff.continuous
  have reachS : HasReach (range F.boundaryMap) s := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach P.tame
  apply hasReach_of_midpoint (isCompact_offsetBand F i ξ).isClosed (C:=3/(10*ξ)) (by positivity)
    (by
      rw [show 8*(3/(10*ξ))*(ξ/3)=4/5 by field_simp <;> ring]
      norm_num)
  intro y₁ h₁ y₂ h₂ close
  obtain ⟨r₁,f₁⟩ := (mem_offsetBand_iff F i).mp h₁
  obtain ⟨r₂,f₂⟩ := (mem_offsetBand_iff F i).mp h₂
  set D := dist y₁ y₂
  have D0 : 0 ≤ D := dist_nonneg
  set M := (1/2:ℝ) • (y₁+y₂)
  have midS := infDist_midpoint_le_sq_of_reach hS hs reachS r₁ r₂ (by linarith)
  have lowA := infDist_midpoint_ge hξ f₁ f₂
  obtain ⟨q,hq,eq⟩ := hS.exists_infDist_eq_dist ⟨y₁,r₁⟩ M
  rw [eq] at midS
  have target : 3/(10*ξ)*D^2=6/5*(D^2/(4*ξ)) := by
    field_simp <;> ring
  set X := D^2/(4*ξ)
  set Y := D^2/(4*s)
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  have YX : Y ≤ X/40 := by
    have step : D^2/(4*s) ≤ D^2/(4*(40*ξ)) :=
      div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
    have same : D^2/(4*(40*ξ))=D^2/(4*ξ)/40 := by
      field_simp <;> ring
    linarith
  have Xlt : X < ξ/9 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [target]
  have transfer := infDist_le_infDist_add_dist (s:=capPair F i) (x:=M) (y:=q)
  by_cases far : ξ ≤ infDist q (capPair F i)
  · exact ⟨q,(mem_offsetBand_iff F i).mpr ⟨hq,far⟩,by linarith⟩
  rw [not_le] at far
  have notCap : q∉capPair F i := by
    intro mem
    rw [infDist_zero_of_mem mem] at transfer
    linarith
  obtain ⟨b,hb,level,near⟩ := exists_far_point F ν hs tube (isCompact_capPair F i)
    (capPair_nonempty F i) (capPair_subset_range F i) reachA (by linarith) hξs hq notCap far
  refine ⟨b,(mem_offsetBand_iff F i).mpr ⟨hb,level⟩,?_⟩
  linarith [dist_triangle M q b]

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offsetBand_hasReach_small
