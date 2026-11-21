import ExtendibilityPaper.SectionNine.HairpinJoinedComparison
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformAttachment

/-! Two narrower, smooth material annuli in the fixed proximal parent.
Their metric collars remain on the correct, stationary material sheets. -/
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder MovingAnnuli Set Metric Topology
variable {d : ℕ}

def innerRing (d : ℕ) :=
  (RoundAnnulus.immersion (d+2) (shellCenter d) 8 1 (by norm_num) (by norm_num)).postcompose (templateChart d)

/-- The fixed template gives a positive metric width before dilation and
before the length of either arm is chosen. -/
theorem innerRing_buffer (d : ℕ) : ∃ η>0, ∀ x : RoundAnnulus.Source (d+2),
    closedBall ((innerRing d).map x) η ⊆ range (markedRing d).map := by
  let e := templateChart d
  let h := fun z : Hairpin.Ambient d => dist (e.symm z) (shellCenter d)
  have hh : Continuous h := e.symm.continuous.dist continuous_const
  let U := h ⁻¹' Ioo (13/2) 9
  have hU : IsOpen U := isOpen_Ioo.preimage hh
  have hin : range (innerRing d).map ⊆ U := by
    rintro _ ⟨x,rfl⟩
    change dist (e.symm (e (RoundAnnulus.physicalMap (d+2) (shellCenter d) 8 1 x))) (shellCenter d)∈Ioo (13/2:ℝ) 9
    rw [e.symm_apply_apply]
    have hx := RoundAnnulus.dist_physicalMap (d+2) (shellCenter d) 8 1 (by norm_num) (by norm_num) x
    change dist (RoundAnnulus.physicalMap (d+2) (shellCenter d) 8 1 x) _∈Ioo _ _
    rw [hx]
    have hrad := RoundAnnulus.radius_bounds (d+2) 8 1 (by norm_num) x
    exact ⟨by linarith [hrad.1],by linarith [hrad.2]⟩
  have hout : U⊆range (markedRing d).map := by
    intro z hz
    obtain ⟨lo,hi⟩ := hz
    have hmem : e.symm z∈range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 9 (5/2)) := by
      rw [RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
      exact ⟨by change 9-5/2≤h z; linarith,hi.le⟩
    obtain ⟨y,hy⟩ := hmem
    exact ⟨y,(congrArg e hy).trans (e.apply_symm_apply z)⟩
  obtain ⟨η,hη,hthick⟩ := (isCompact_range (innerRing d).map.contMDiff.continuous).exists_cthickening_subset_open hU hin
  exact ⟨η,hη,fun x z hz => hout (hthick (mem_cthickening_of_dist_le z _ _ _ (mem_range_self x) hz))⟩

theorem placed_innerRing_buffer (d : ℕ) : ∃ η>0, ∀ {R ε s K r ell : ℝ} {he : 0≤ell}
    (F : UniformFinger d R ε ell he) (hs : 0<s) (i : Bool) (x : RoundAnnulus.Source (d+2)),
    ∀ z∈closedBall (placedMap d s K r i ((innerRing d).map x)) (s*η),
      ∃ y : RoundAnnulus.Source (d+2),
        ∀ t, (F.pairHost hs K r t).f.map (MaterialSum.tag i (ringOccurrence d y))=z := by
  obtain ⟨η,hη,hh⟩ := innerRing_buffer d
  refine ⟨η,hη,?_⟩
  intro R ε s K r ell he F hs i x z hz
  let u := s⁻¹ • (z-plane d (-s*(K+1)) (ordinate r i))
  have eq : placedMap d s K r i u=z := by simp [placedMap,u,smul_smul,hs.ne']
  have hdist : s*dist u ((innerRing d).map x) ≤ s*η := by
    rw [←eq] at hz
    simpa [placedMap,dist_eq_norm,←smul_sub,norm_smul,abs_of_pos hs] using (mem_closedBall.mp hz)
  obtain ⟨y,hy⟩ := hh x ((mul_le_mul_iff_right₀ hs).mp hdist)
  refine ⟨y,fun t => ?_⟩
  rw [UniformFinger.pairHost,pairPoint_map,F.host_ring,F.ring_phys,hy,eq]

end ExtendibilityPaper.SectionNine.HairpinJoin
