import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue

/-! Localize a material rounding using an open set in physical space.
The two inverse annular maps may be different at the two ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m] {F G : Bool → SmoothDiskEmbedding (m+1)}
  {patch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G patch}

theorem RimRounding.exists_in_physical_window (round : S.Round) (U : Set (Ambient (m+1)))
    (op : IsOpen U) (safe : ∀ i x, x∈sphere (0:Ambient m) 1 → patch i (0,x)∈U) :
    ∃ R : RimRounding S, ∀ i y, y∈R.zone → y∈S.capPiece i → (S.annulus i).symm y∈U := by
  let W (i : Bool) := S.capOpen i ∩ ((S.annulus i).target ∩ (S.annulus i).symm ⁻¹' U)
  have ow (i) : IsOpen (W i) := (S.open_cap i).inter ((S.annulus i).isOpen_inter_preimage_symm op)
  have cover : attachingRims m ⊆ ⋃ i, W i := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have norm := mem_sphere_zero_iff_norm.mp hx
    have one (i : Bool) (sign : t=3*portSign i) : (t,x)∈W i := by
      have cx : x∈closedBall 0 1 := sphere_subset_closedBall hx
      have mtl := S.material_end i (0,x) (S.closed_face i ⟨rfl,cx⟩) cx
      have pos : physicalHandle (portSign i*(1+(0:ℝ)),x)=(t,x) := by
        change (portSign i*(1+0)*(4-2/(1+‖x‖^2)), (2/(1+‖x‖^2)+(1-(portSign i*(1+0))^2)) • x)=(t,x)
        rw [sign,norm]
        cases i <;> norm_num [portSign]
      have eq := mtl.2.trans pos
      refine ⟨S.filled_cap_inside i ((round.mem_ball_iff i (t,x)).mpr ?_),
        eq ▸ (S.annulus i).map_source mtl.1,?_⟩
      · change (t-3*portSign i)^2+‖x‖^2≤1; rw [sign,norm]; norm_num
      · change (S.annulus i).symm (t,x)∈U
        rw [←eq,(S.annulus i).left_inv mtl.1]
        exact safe i x hx
    rcases ht with h|h
    · exact mem_iUnion.mpr ⟨false,one false (by change t= -3 at h; rw [h]; norm_num [portSign])⟩
    · exact mem_iUnion.mpr ⟨true,one true (by change t=3 at h; rw [h]; norm_num [portSign])⟩
  obtain ⟨R,zone⟩ := RimRounding.exists_in round _ (isOpen_iUnion ow) cover
  refine ⟨R,?_⟩
  intro i y hR hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (zone hR)
  have ij : i=j := by
    have yi : y∈S.capOpen i := hy.1
    have yj : y∈S.capOpen j := hj.1
    cases i <;> cases j <;> first | rfl | exact (Set.disjoint_left.mp S.cap_disjoint yi yj).elim | exact (Set.disjoint_left.mp S.cap_disjoint yj yi).elim
  exact ij.symm ▸ hj.2.2
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimRounding.exists_in_physical_window
