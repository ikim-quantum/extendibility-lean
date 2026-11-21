import ExtendibilityPaper.SectionNine.BridgeShellOuterRim
import ExtendibilityPaper.SectionNine.MergingMaterialCollarAnnulus
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.WorkingCollarLocalDerivative

/-! # Tangency at the rim of an actual annular sheet

At a material boundary point meeting the inner filling, the unit normal of
the whole bridge is the negative of the outward normal of the filling.
This is deduced from the shell and the tame immersion, with no regularity
assumed of the tube as a separate piece at the join. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace StandardMerging.MaterialCollar

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] in
/-- At depth zero the normal graph has the actual linear normal frame as
its derivative. -/
theorem hasFDerivAt_rim_frame {n : N} {r : ℝ} (hr : 0 < r)
    (g : p.f.LocalBoundaryGraph p.normal n r) :
    HasFDerivAt g.offsetMap (normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap
      (p.f.projectedBoundary p.normal n n,0) := by
  let v := p.f.projectedBoundary p.normal n n
  let S := ball v r
  have hv : v∈S := mem_ball_self hr
  let A := p.f.ambientGraphDerivative p.normal n g.map S v
  have ha : ∀ w, A w=(w : Ambient d) := by
    intro w
    have proj := p.f.ambientGraphDerivative_projection_eq_id p.normal n
      isOpen_ball.uniqueDiffOn g.smooth g.projection hv
    have eq : projectionToHyperplane (p.normal.map n) (p.normal.norm_one n) (A w)=w :=
      DFunLike.congr_fun proj w
    have orth := p.f.ambientGraphDerivative_orthogonal p.normal n g.map S v w
    change ⟪p.normal.map (g.map v),A w⟫_ℝ = 0 at orth
    rw [show g.map v=n from g.basepoint] at orth
    have h := congrArg Subtype.val eq
    simpa only [coe_projectionToHyperplane,horizontalProjection_apply,orth,zero_smul,sub_zero] using h
  have hA := (p.f.ambientGraph_hasFDerivWithinAt p.normal n g.smooth hv).hasFDerivAt
    (isOpen_ball.mem_nhds hv)
  have hB := (p.f.normalGraph_hasFDerivWithinAt p.normal n g.smooth hv).hasFDerivAt
    (isOpen_ball.mem_nhds hv)
  have deriv := hasFDerivAt_normalOffset (p:=(v,0)) hA hB
  have eq : jointNormalDerivative A (p.f.normalGraphDerivative p.normal n g.map S v)
      (p.normal.map (g.map v)) 0=(normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [jointNormalDerivative_apply,zero_smul,add_zero,ContinuousLinearEquiv.coe_coe,
      normalFrame_apply,show g.map v=n from g.basepoint,ha]
  rw [←eq]
  exact deriv

/-- Any regular outward normal of the inner filling is opposite to the
outward normal of the bridge at a contact point on its material boundary. -/
theorem outer_normal_at_shell_contact {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F G : Set (Ambient d)}
    (shell : p.f.map '' A = F \ interior G) {n : N}
    (onA : b.inclusion n∈A) (inF : p.f.map (b.inclusion n)∈interior F)
    {u : Ambient d} (reg : IsOutwardNormal G (p.f.map (b.inclusion n)) u) :
    p.normal.map n = -u := by
  obtain ⟨U,op,inc,ε,hε,-,collar⟩ := exists_outer_collar_inside_filling p hA inj shell
    (isCompact_singleton (x:=n)) (by simpa using onA) (by simpa using inF)
  obtain ⟨hu,φ,m,hm,hφ,zero,level⟩ := reg
  let k := p.normal.map n
  have hk : ‖k‖=1 := p.normal.norm_one n
  by_contra hne
  have ang := (inner_lt_one_iff_real_of_norm_eq_one hk (by simpa using hu : ‖-u‖=1)).mpr hne
  rw [inner_neg_right] at ang
  let w := k+u
  have hkPos : 0 < ⟪k,w⟫_ℝ := by simp only [w,inner_add_right,real_inner_self_eq_norm_sq,hk]; linarith
  have huPos : 0 < ⟪u,w⟫_ℝ := by
    rw [show w=k+u from rfl,inner_add_right,real_inner_comm k u,real_inner_self_eq_norm_sq,hu]
    linarith
  let frame := normalFrame k hk
  let j := frame.symm w
  have jp : 0 < j.2 := hkPos
  letI : CompactSpace N := b.compactSpace
  letI : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  let v := p.f.projectedBoundary p.normal n n
  let z : normalHyperplane k × ℝ := (v,0)
  let path (t : ℝ) := z + t • j
  have atZero : path 0=z := by simp [path]
  have base : g.offsetMap z=p.f.map (b.inclusion n) := by
    rw [show g.offsetMap z=p.f.boundaryMap n from g.offsetMap_center]
    simp [ImmersedRegion.boundaryMap,p.boundary_eq]
  have line : HasDerivAt path j 0 := by simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const j).const_add z
  have deriv : HasDerivAt (g.offsetMap ∘ path) w 0 := by
    have hd := hasFDerivAt_rim_frame p (by linarith [p.positive]) g
    change HasFDerivAt g.offsetMap frame.toContinuousLinearMap z at hd
    rw [←atZero] at hd
    exact (show frame j=w from frame.apply_symm_apply w) ▸ hd.comp_hasDerivAt 0 line
  have start : (g.offsetMap ∘ path) 0 = p.f.map (b.inclusion n) := by
    rw [Function.comp_apply,atZero,base]
  have hφ' := (start.symm ▸ hφ).comp_hasDerivAt 0 deriv
  have pos : 0 < (m • innerSL ℝ u) w := by simpa using mul_pos hm huPos
  have slopes := (hasDerivAt_iff_tendsto_slope.mp hφ').eventually (Ioi_mem_nhds pos)
  have hlevel := deriv.continuousAt.tendsto.eventually (start.symm ▸ level)
  have hg : ContinuousAt g.map v :=
    (g.smooth.continuousOn v (mem_ball_self (by linarith [p.positive]))).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self (by linarith [p.positive])))
  have foot : Tendsto (fun t : ℝ => g.map (path t).1) (𝓝 0) (𝓝 n) := by
    have h := hg.tendsto.comp (show Tendsto (fun t : ℝ => (path t).1) (𝓝 0) (𝓝 v) by
      simpa only [Function.comp_def,atZero,z] using (continuous_fst.continuousAt.comp line.continuousAt).tendsto)
    simpa only [Function.comp_def,show g.map v=n from g.basepoint] using h
  have hU := foot.eventually (op.mem_nhds (inc (mem_singleton n)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t*j.2<ε := by
    have h : Tendsto (fun t : ℝ => t*j.2) (𝓝 0) (𝓝 0) := by
      have c : Continuous (fun t : ℝ => t*j.2) := by fun_prop
      simpa only [zero_mul] using c.tendsto 0
    exact h.eventually (Iio_mem_nhds hε)
  have above : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,slope,lev,footU,small⟩ := (above.and
    ((slopes.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)).and
    ((hlevel.filter_mono nhdsWithin_le_nhds).and ((hU.filter_mono nhdsWithin_le_nhds).and
      (hsmall.filter_mono nhdsWithin_le_nhds))))).exists
  have tpos : 0<t := ht
  have ins := collar (g.map (path t).1) footU (t*j.2) ⟨mul_pos tpos jp,small⟩
  have physical : (g.offsetMap ∘ path) t ∈ G := by
    have depth : (path t).2=t*j.2 := by change 0+t*j.2=t*j.2; rw [zero_add]
    change p.f.map (p.f.boundary.inclusion (g.map (path t).1)) +
      (path t).2 • p.normal.map (g.map (path t).1) ∈ G
    rw [p.boundary_eq,depth]
    exact interior_subset ins
  have nonpos := lev.mp physical
  rw [slope_def_field] at slope
  simp only [Function.comp_apply,sub_zero] at slope
  have z0 : φ ((g.offsetMap ∘ path) 0)=0 := start ▸ zero
  change 0 < (φ ((g.offsetMap ∘ path) t) - φ ((g.offsetMap ∘ path) 0))/t at slope
  rw [z0,sub_zero] at slope
  exact (not_lt_of_ge nonpos) ((div_pos_iff_of_pos_right tpos).mp slope)

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.outer_normal_at_shell_contact
