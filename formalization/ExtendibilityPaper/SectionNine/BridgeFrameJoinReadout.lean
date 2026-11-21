import ExtendibilityPaper.SectionNine.BridgeFrameEndOccurrence
import ExtendibilityPaper.SectionNine.BridgeFrameCollarReadoutFamily

/-! Join an arbitrary original endpoint annulus to a sufficiently short
middle normal readout, matching the full material and physical maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

omit [IsManifold (𝓡∂ d) ∞ M] [T2Space M] in
private theorem normal_readout_range (j : RoundBall.Boundary d → N) (v : f.UnitNormal) {r : ℝ} (hr : 0<r)
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (phys : ∀ z, A.map z=f.boundaryMap (j z.1)+readoutDepth r z.2 • v.map (j z.1)) :
    range A.map=(fun p : RoundBall.Boundary d × Icc (0:ℝ) r => f.boundaryMap (j p.1)-p.2.val • v.map (j p.1)) '' univ := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(z.1,⟨r*(1-z.2.val),mul_nonneg hr.le (sub_nonneg.mpr z.2.property.2),by nlinarith [mul_nonneg hr.le z.2.property.1]⟩),mem_univ _,?_⟩
    rw [phys]; change _-(r*(1-z.2.val)) • _=_+(r*(z.2.val-1)) • _
    rw [show r*(z.2.val-1)= -(r*(1-z.2.val)) by ring,neg_smul,sub_eq_add_neg]
  · rintro ⟨⟨n,s⟩,_,rfl⟩
    have le : s.val/r≤1 := (div_le_iff₀ hr).mpr (by simpa using s.property.2)
    let u : unitInterval := ⟨1-s.val/r,sub_nonneg.mpr le,sub_le_self _ (div_nonneg s.property.1 hr.le)⟩
    refine ⟨(n,u),?_⟩
    rw [phys]
    change _+(r*((1-s.val/r)-1)) • _=_-s.val • _
    rw [show r*((1-s.val/r)-1)= -s.val by field_simp; ring,neg_smul,sub_eq_add_neg]

theorem join_endpoint_readout (a b : MarkedAnnularEnd f) {T : Set M} (closed : IsClosed T)
    (apart : Disjoint a.source b.source) (cover : ∀ x, x∈a.source ∨ x∈b.source ∨ x∈T)
    (seam : ∀ x∈a.source∩T, ∃ n, x=a.mark (n,0))
    (j : RoundBall.Boundary d → N) (jo : IsOpen (range j))
    (edge : range (f.boundary.inclusion ∘ j)=range (fun n => a.mark (n,1)))
    (v : f.UnitNormal) {R : ℝ} (hR : 0<R) (collar : f.InnerNormalCollar v R) :
    ∃ w : ℝ, 0<w ∧ ∀ r, 0<r → r<w →
    ∀ (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)) (m : C(RoundAnnulus.Source d,M)),
      Injective A.map → (∀ z, f.map (m z)=A.map z) → (∀ n, m (n,1)=f.boundary.inclusion (j n)) →
      (∀ z, A.map z=f.boundaryMap (j z.1)+readoutDepth r z.2 • v.map (j z.1)) →
      ∃ (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞)
        (P : ℝ → ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
        (J : C(ℝ × RoundAnnulus.Source d,M)),
        (∀ t, (P t).boundary=RoundAnnulus.boundary d) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × RoundAnnulus.Source d => (P z.1).map z.2) ∧
        (∀ t, Injective (P t).map) ∧ (∀ t z, f.map (J (t,z))=(P t).map z) ∧
        (∀ t z, J (t,z)∈a.source) ∧
        (∀ z, J (0,z)=a.mark (E z)) ∧ (∀ z, (P 0).map z=a.annulus.map (E z)) ∧
        (∀ z, J (1,z)=m z) ∧ (∀ z, (P 1).map z=A.map z) := by
  obtain ⟨E₀,w₀,hw₀,shorten⟩ := shorten_to_inward_distance_shell a
  have face : range (f.boundaryMap ∘ j)=frontier a.outer.image := by
    calc
      _ = f.map '' range (f.boundary.inclusion ∘ j) := range_comp ..
      _ = f.map '' range (fun n => a.mark (n,1)) := by rw [edge]
      _ = range (fun n => a.annulus.map (n,1)) := by rw [←range_comp]; exact congrArg range (funext (fun n => a.physical (n,1)))
      _ = _ := a.outer_face.symm.trans a.outer.boundaryMap_range_eq_frontier
  have near (n : RoundBall.Boundary d) : f.boundary.inclusion (j n)∈interior a.source := by
    obtain ⟨n',h⟩ := edge ▸ (mem_range_self (f:=f.boundary.inclusion ∘ j) n)
    change a.mark (n',1)=f.boundary.inclusion (j n) at h
    exact h ▸ outer_face_in_source_interior a b closed apart cover seam n'
  obtain ⟨w₁,hw₁,hit⟩ := normal_readout_covers_distance_shell a.outer j jo face v
    (inward_germ_of_source_neighborhood a j near v hR collar)
  refine ⟨min w₀ w₁,lt_min hw₀ hw₁,fun r hr small A m iA read anch ray => ?_⟩
  obtain ⟨cut,B,hcut,fill,start,_,sub,ct,sB,src,occ⟩ := shorten r hr (lt_min_iff.mp small).1
  have same : range A.map=range (B 1).annulus.map :=
    (normal_readout_range j v hr A ray).trans ((hit r hr (lt_min_iff.mp small).2).trans occ.symm)
  have atEdge (n : RoundBall.Boundary d) : m (n,1)∈(B 1).source := by
    rw [src,anch]
    refine ⟨interior_subset (near n),?_⟩
    have fy : f.boundaryMap (j n)∈frontier a.outer.image := face ▸ mem_range_self (f:=f.boundaryMap ∘ j) n
    change infDist (f.boundaryMap (j n)) (frontier a.outer.image)≤r
    rw [infDist_zero_of_mem fy]; exact hr.le
  obtain ⟨D,phys,marks,_⟩ := match_anchored_material_readout (B 1) A iA m read same atEdge
  let P (t : ℝ) : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨RoundAnnulus.boundary d,(B t).annulus.map.comp ⟨D,D.contMDiff⟩,fun x => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) ((B t).annulus.map ∘ D) x)
      rw [mfderiv_comp x ((B t).annulus.map.contMDiff.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))]
      exact ((B t).annulus.differential_injective _).comp ((D.mfderivToContinuousLinearEquiv (by simp) x).injective)⟩
  let J : C(ℝ × RoundAnnulus.Source d,M) := ⟨fun z => (B z.1).mark (D z.2),ct.comp (continuous_fst.prodMk (D.continuous.comp continuous_snd))⟩
  refine ⟨D.trans E₀,P,J,fun _ => rfl,sB.comp (contMDiff_fst.prodMk (D.contMDiff.comp contMDiff_snd)),
    fun t => (B t).embedded.comp D.injective,fun t z => (B t).physical (D z),fun t z => sub t (mem_range_self _),
    fun z => start (D z),fun z => ?_,fun z => (marks z).symm,fun z => (phys z).symm⟩
  exact ((B 0).physical (D z)).symm.trans ((congrArg f.map (start (D z))).trans (a.physical _))
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.join_endpoint_readout
