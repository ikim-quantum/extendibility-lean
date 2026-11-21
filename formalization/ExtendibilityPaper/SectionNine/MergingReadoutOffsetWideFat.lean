import ExtendibilityPaper.SectionNine.MergingReadoutSeedOffsetReach
import ExtendibilityPaper.SectionNine.MergingCapLatitude
import ExtendibilityPaper.Geometry.SmoothDiskPatchNearestCone
import ExtendibilityPaper.Geometry.SmoothDiskPatchNormalCone
import ExtendibilityPaper.Geometry.NearestPointRegularNormal
import ExtendibilityPaper.Geometry.NormalTubeHemisphere

/-! The cap is fat behind its rim. Let `q` be a point of the tame sphere
off a cap and `k` its nearest point in the cap, at distance below the tube
radius. In the stereographic chart of the cap axis the cap is the closed
disk of radius `1/√3`, so the residual `q-k` is a hypersurface normal plus
a nonnegative multiple of the radial conormal. On the complement of the
open cap the radius constraint has the opposite sign, so `k-q` is a
first-order normal of the complement at `k`. The complement has reach `s`
because its edge is the same rim, so the first-order normal is a proximal
normal of radius `s`: every point `g` of the complement satisfies
`⟪k-q,g-k⟫ ≤ dist q k * ‖g-k‖²/(2s)`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The part of the sphere outside an open cap. -/
def capComplement (j : Bool) : Set (Ambient d) :=
  F.boundaryMap '' {x : Boundary d | ⟪capAxis i j,x.val⟫_ℝ ≤ 1/2}

omit [NeZero d] in
theorem axis_inner (j : Bool) (x : Boundary d) :
    ⟪capAxis i j,x.val⟫_ℝ=if j then x.val i else -(x.val i) := by
  cases j <;> simp [capAxis,EuclideanSpace.inner_single_left]

omit [NeZero d] in
theorem continuous_axis (j : Bool) : Continuous fun x : Boundary d => ⟪capAxis i j,x.val⟫_ℝ :=
  continuous_const.inner continuous_subtype_val

theorem isCompact_capComplement (j : Bool) : IsCompact (capComplement F i j) :=
  (isClosed_le (continuous_axis i j) continuous_const).isCompact.image
    F.boundaryMap.contMDiff.continuous

/-- The complement of an open cap has the reach of its rim. -/
theorem capComplement_hasReach {s : ℝ} (ht : F.IsTameBoundary s) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) : HasReach (capComplement F i j) s := by
  obtain ⟨hs,ν,_,hemb⟩ := ht
  intro x hx
  refine F.toImmersedRegion.existsUnique_nearest_subset_of_mem_thickening ν hs hemb
    {x : Boundary d | ⟪capAxis i j,x.val⟫_ℝ ≤ 1/2} (rim i j) (isCompact_capComplement F i j)
    ?_ ?_ hΓ hx
  · intro n hn
    change ⟪capAxis i j,n.val⟫_ℝ ≤ 1/2
    have value : n.val i=if j then (1:ℝ)/2 else -1/2 := hn
    rw [axis_inner]
    cases j <;> simp only [Bool.false_eq_true,reduceIte] at value ⊢ <;> linarith
  · rintro n ⟨hn,notInt⟩
    have le : ⟪capAxis i j,n.val⟫_ℝ ≤ 1/2 := hn
    have eq : ⟪capAxis i j,n.val⟫_ℝ=1/2 := by
      by_contra ne
      exact notInt (interior_maximal
        (show {y : Boundary d | ⟪capAxis i j,y.val⟫_ℝ < 1/2} ⊆
          {x : Boundary d | ⟪capAxis i j,x.val⟫_ℝ ≤ 1/2} from fun y hy => (show ⟪capAxis i j,y.val⟫_ℝ < 1/2 from hy).le)
        (isOpen_lt (continuous_axis i j) continuous_const) (lt_of_le_of_ne le ne))
    rw [axis_inner] at eq
    change n.val i=if j then (1:ℝ)/2 else -1/2
    cases j <;> simp only [Bool.false_eq_true,reduceIte] at eq ⊢ <;> linarith

/-- **The cap is fat behind its rim.** -/
theorem cap_fat {s : ℝ} (ht : F.IsTameBoundary s) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {q k : Ambient d}
    (hq : q∈range F.boundaryMap) (hqc : q∉capImage F i j) (hk : k∈capImage F i j)
    (near : dist q k=infDist q (capImage F i j)) (close : dist q k < s) :
    k∈capComplement F i j ∧
      ∀ g∈capComplement F i j, ⟪k-q,g-k⟫_ℝ ≤ dist q k*‖g-k‖^2/(2*s) := by
  have reachPc := capComplement_hasReach F i ht j hΓ
  obtain ⟨hs,ν,curv,tube⟩ := id ht
  let n := capAxis i j
  have hn : ‖n‖=1 := capAxis_norm i j
  have minimal : ∀ y∈capImage F i j, dist q k ≤ dist q y := fun y hy => by
    rw [near]
    exact infDist_le_dist_of_mem hy
  have dpos : 0 < dist q k := dist_pos.mpr fun eq => hqc (eq ▸ hk)
  rw [←cap_stereographic F i j] at hk minimal
  obtain ⟨v₀,hv₀,rfl⟩ := hk
  have hv₀' : ‖v₀‖ ≤ capRadius := mem_closedBall_zero_iff.mp hv₀
  set ψ := F.stereographicBoundaryParam n hn with hψdef
  have ρpos := capRadius_pos
  -- the cone condition on the unit ball
  let w₀ : normalHyperplane n := capRadius⁻¹ • v₀
  have scale : capRadius • w₀=v₀ := by
    simp only [w₀]
    rw [smul_smul,mul_inv_cancel₀ ρpos.ne',one_smul]
  have hw₀ : w₀∈closedBall (0 : normalHyperplane n) 1 := by
    rw [mem_closedBall_zero_iff]
    simp only [w₀]
    rw [norm_smul,norm_inv,Real.norm_of_nonneg ρpos.le,inv_mul_le_iff₀ ρpos,mul_one]
    exact hv₀'
  have diff : HasFDerivAt ψ (fderiv ℝ ψ v₀) (capRadius • w₀) := by
    rw [scale]
    exact ((F.contDiff_stereographicBoundaryParam n hn).differentiable (by simp) v₀).hasFDerivAt
  have lin : HasFDerivAt (fun u : normalHyperplane n => capRadius • u)
      (capRadius • ContinuousLinearMap.id ℝ (normalHyperplane n)) w₀ :=
    (hasFDerivAt_id w₀).const_smul capRadius
  have comp := diff.comp w₀ lin
  obtain ⟨c,hc0,hcA,slack⟩ := nearest_closedBall_adjoint_cone (z:=q) hw₀ comp.hasFDerivWithinAt
    (by
      intro y hy
      change dist q (ψ (capRadius • w₀)) ≤ dist q (ψ (capRadius • y))
      rw [scale]
      refine minimal _ ⟨capRadius • y,?_,rfl⟩
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ρpos.le]
      have := mem_closedBall_zero_iff.mp hy
      nlinarith)
  simp only [Function.comp_apply,scale] at hcA
  have adj : (fderiv ℝ ψ v₀).adjoint (q-ψ v₀)=(c*capRadius⁻¹^2) • v₀ := by
    apply ext_inner_right ℝ
    intro u
    have step := congrArg (fun z : normalHyperplane n => ⟪z,capRadius⁻¹ • u⟫_ℝ) hcA
    simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_smul,
      mul_inv_cancel₀ ρpos.ne',one_smul] at step
    rw [ContinuousLinearMap.adjoint_inner_left,step]
    simp only [w₀,real_inner_smul_left,real_inner_smul_right]
    ring
  obtain ⟨t,decomp⟩ := F.eq_normal_add_rawConormal_of_adjoint ν n hn curv hs v₀ adj
  set N₀ := F.stereographicNormal ν n hn v₀ with hN₀
  set raw := F.patchConormalRaw ν n hn v₀
  set c' := c*capRadius⁻¹^2
  have c'0 : 0 ≤ c' := by positivity
  -- the nearest point is on the rim
  have edge : ‖v₀‖=capRadius := by
    by_contra ne
    have lt : ‖v₀‖ < capRadius := lt_of_le_of_ne hv₀' ne
    have wlt : ‖w₀‖ < 1 := by
      simp only [w₀]
      rw [norm_smul,norm_inv,Real.norm_of_nonneg ρpos.le,inv_mul_lt_iff₀ ρpos,mul_one]
      exact lt
    have c0 : c=0 := by
      rcases mul_eq_zero.mp slack with h|h
      · exact h
      · linarith
    have c'z : c'=0 := by simp only [c',c0,zero_mul]
    rw [c'z,zero_smul,add_zero] at decomp
    obtain ⟨xq,rfl⟩ := hq
    have unitN : ‖N₀‖=1 := ν.norm_one _
    have tlt : |t| < s := by
      have : dist (F.boundaryMap xq) (ψ v₀)=|t| := by
        rw [dist_eq_norm,decomp,norm_smul,unitN,mul_one,Real.norm_eq_abs]
      linarith
    have same : WorkingCollar.normalTube F.toImmersedRegion ν (inverseStereoSphere n hn v₀,t)=
        WorkingCollar.normalTube F.toImmersedRegion ν (xq,0) := by
      change F.boundaryMap (inverseStereoSphere n hn v₀)+t • ν.map (inverseStereoSphere n hn v₀)=
        F.boundaryMap xq+(0:ℝ) • ν.map xq
      rw [zero_smul,add_zero]
      change ψ v₀+t • N₀=_
      rw [←decomp]
      abel
    have inj := tube ⟨mem_univ _,abs_lt.mp tlt⟩ ⟨mem_univ _,by simpa using hs⟩ same
    have px : inverseStereoSphere n hn v₀=xq := (Prod.ext_iff.mp inj).1
    apply hqc
    rw [←cap_stereographic F i j]
    exact ⟨v₀,hv₀,congrArg F.boundaryMap px⟩
  have axis₀ : ⟪n,(inverseStereoSphere n hn v₀).val⟫_ℝ=1/2 := by
    change ⟪n,inverseStereo n v₀⟫_ℝ=1/2
    rw [inverseStereo_inner n hn,edge,capRadius_sq]
    norm_num
  have hkPc : ψ v₀∈capComplement F i j := ⟨inverseStereoSphere n hn v₀,axis₀.le,rfl⟩
  refine ⟨hkPc,?_⟩
  -- the constraint function
  have height (v : normalHyperplane n) : F.signedNormalHeight ν tube (ψ v)=0 := by
    have h0 := F.signedNormalHeight_normalTube ν tube (inverseStereoSphere n hn v) 0
      (by simpa using hs)
    simp only [WorkingCollar.normalTube,zero_smul,add_zero] at h0
    exact h0
  have hτ : HasFDerivAt (F.signedNormalHeight ν tube) (innerSL ℝ N₀) (ψ v₀) := by
    have h0 := F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv
      (inverseStereoSphere n hn v₀) 0 (by simpa using hs)
    simp only [WorkingCollar.normalTube,zero_smul,add_zero] at h0
    exact h0
  have hQ := F.hasFDerivAt_patchRadiusConstraint ν n hn curv hs tube v₀
  let G := fun z : Ambient d => (-t)*F.signedNormalHeight ν tube z+
    (-c')*F.patchRadiusConstraint ν n hn curv tube z
  have flip : ψ v₀-q=-(t • N₀+c' • raw) := by
    rw [←decomp]
    abel
  have hD : HasFDerivAt G (innerSL ℝ (ψ v₀-q)) (ψ v₀) := by
    convert (hτ.const_smul (-t)).add (hQ.const_smul (-c')) using 1
    ext u
    simp only [innerSL_apply_apply,flip,inner_neg_left,inner_add_left,real_inner_smul_left,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,raw,
      F.inner_patchConormalRaw ν n hn]
    ring
  have regular := regular_normal_of_differentiable_constraint
    (S:=ψ '' {v : normalHyperplane n | capRadius ≤ ‖v‖}) hD (by
      rintro y ⟨v,hv,rfl⟩
      have hv' : capRadius ≤ ‖v‖ := hv
      simp only [G]
      rw [height v,height v₀,F.patchRadiusConstraint_boundaryParam ν n hn curv hs tube,
        F.patchRadiusConstraint_boundaryParam ν n hn curv hs tube,edge]
      have sq := pow_le_pow_left₀ ρpos.le hv' 2
      nlinarith)
  -- points of the complement near `k` are chart points outside the disk
  let T : Set (Ambient d) := F.boundaryMap '' {x : Boundary d | ⟪n,x.val⟫_ℝ ≤ 0}
  have hT : IsCompact T := (isClosed_le (continuous_axis i j) continuous_const).isCompact.image
    F.boundaryMap.contMDiff.continuous
  have kT : ψ v₀∉T := by
    rintro ⟨x,hx,ex⟩
    have : x=inverseStereoSphere n hn v₀ := F.boundaryMap_injective ex
    have le : ⟪n,x.val⟫_ℝ ≤ 0 := hx
    rw [this,axis₀] at le
    norm_num at le
  obtain ⟨δ₁,hδ₁,far⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ y∈T, δ₁ ≤ dist y (ψ v₀) := by
    rcases T.eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    · exact ⟨infDist (ψ v₀) T,(hT.isClosed.notMem_iff_infDist_pos ne).mp kT,fun y hy => by
        rw [dist_comm]
        exact infDist_le_dist_of_mem hy⟩
  have chart {y : Ambient d} (hy : y∈capComplement F i j) (near : dist y (ψ v₀) < δ₁) :
      y∈ψ '' {v : normalHyperplane n | capRadius ≤ ‖v‖} := by
    obtain ⟨x,hx,rfl⟩ := hy
    have le : ⟪n,x.val⟫_ℝ ≤ 1/2 := hx
    have pos : 0 ≤ ⟪n,x.val⟫_ℝ := by
      by_contra neg
      rw [not_le] at neg
      linarith [far _ ⟨x,neg.le,rfl⟩]
    let v := hemisphereStereo n hn x.val
    have he : inverseStereo n v=x.val := inverseStereo_hemisphereStereo n hn
      (mem_sphere_zero_iff_norm.mp x.property) pos
    refine ⟨v,?_,congrArg F.boundaryMap (Subtype.ext he)⟩
    change capRadius ≤ ‖v‖
    rw [←he,inverseStereo_inner n hn,div_le_iff₀ (by positivity)] at le
    apply (sq_le_sq₀ ρpos.le (norm_nonneg _)).mp
    rw [capRadius_sq]
    linarith
  -- the unit first-order normal and the quadratic inequality
  let u : Ambient d := (dist q (ψ v₀))⁻¹ • (ψ v₀-q)
  have unit : ‖u‖=1 := by
    simp only [u]
    rw [norm_smul,norm_inv,Real.norm_of_nonneg dpos.le,←dist_eq_norm,dist_comm (ψ v₀) q,
      inv_mul_cancel₀ dpos.ne']
  have hregular : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y∈capComplement F i j, dist y (ψ v₀) < δ → ⟪u,y-ψ v₀⟫_ℝ ≤ ε*‖y-ψ v₀‖ := by
    intro ε hε
    obtain ⟨δ,hδ,all⟩ := regular (ε*dist q (ψ v₀)) (by positivity)
    refine ⟨min δ δ₁,lt_min hδ hδ₁,fun y hy hyd => ?_⟩
    have := all y (chart hy (hyd.trans_le (min_le_right _ _))) (hyd.trans_le (min_le_left _ _))
    simp only [u]
    rw [real_inner_smul_left,inv_mul_le_iff₀ dpos]
    linarith
  have quad := NearestPoint.quadratic_normal_of_regular_normal (isCompact_capComplement F i j) s
    hs reachPc hkPc unit hregular
  intro g hg
  have := quad g hg
  simp only [u] at this
  rw [real_inner_smul_left,inv_mul_le_iff₀ dpos] at this
  calc _ ≤ dist q (ψ v₀)*(‖g-ψ v₀‖^2/(2*s)) := this
    _ = _ := by ring

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.capComplement_hasReach
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.cap_fat
