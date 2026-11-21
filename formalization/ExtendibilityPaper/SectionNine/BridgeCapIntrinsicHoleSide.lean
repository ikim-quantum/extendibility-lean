import ExtendibilityPaper.Geometry.HalfSpaceLocalInverse
import ExtendibilityPaper.SectionNine.BridgeCapConnectedPuncturesInterior
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A compact manifold with boundary, embedded with injective differential
in a space of its own dimension, occupies a full one-sided neighborhood of
each of its boundary points. If part of its boundary is the frontier of a
closed set `K` and the manifold leaves `K` at that face, then the other
side lies in `K`, so the manifold together with `K` contains a
neighborhood of the face. No coordinates of the target are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole
open ExtendibilityPaper.Geometry

section Sides
variable {P : Type*} [TopologicalSpace P]

/-- A preconnected set which misses the frontier of `K` and has a point
off the interior of `K` misses the interior of `K`. -/
theorem disjoint_interior_of_witness {K W : Set P} (conn : IsPreconnected W)
    (off : Disjoint W (frontier K)) {w : P} (hw : w∈W) (out : w∉interior K) :
    Disjoint W (interior K) := by
  rw [disjoint_left]
  intro v hv int
  have cover : W ⊆ interior K ∪ (closure K)ᶜ := fun y hy => by
    by_cases c : y∈closure K
    · exact Or.inl (by_contra fun ni => disjoint_left.mp off hy ⟨c,ni⟩)
    · exact Or.inr c
  have disj : Disjoint (interior K) (closure K)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  exact out (conn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl disj
    cover ⟨v,hv,int⟩ hw)

/-- Two sides of a face of `K` and the face fill a neighborhood of `z`. If
the first side lies in `R` and misses the interior of `K`, then the second
side lies in `K`, and `R ∪ K` is a neighborhood of `z`. -/
theorem union_mem_nhds_of_sides {K R Wp Γ Wm : Set P} {z : P} (closedK : IsClosed K)
    (acc : z∈closure (interior K)) (cm : IsPreconnected Wm) (hp : Wp ⊆ R)
    (pOut : Disjoint Wp (interior K)) (hΓ : Γ ⊆ frontier K) (mOff : Disjoint Wm (frontier K))
    (nb : Wp ∪ Γ ∪ Wm∈𝓝 z) : R ∪ K∈𝓝 z := by
  obtain ⟨w,hw,int⟩ := mem_closure_iff_nhds.mp acc _ nb
  have wm : w∈Wm := by
    rcases hw with (wp|wg)|wm
    · exact (disjoint_left.mp pOut wp int).elim
    · exact ((hΓ wg).2 int).elim
    · exact wm
  have cover : Wm ⊆ interior K ∪ (closure K)ᶜ := fun y hy => by
    by_cases c : y∈closure K
    · exact Or.inl (by_contra fun ni => disjoint_left.mp mOff hy ⟨c,ni⟩)
    · exact Or.inr c
  have disj : Disjoint (interior K) (closure K)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  have inside := cm.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl disj
    cover ⟨w,wm,int⟩
  apply mem_of_superset nb
  rintro y ((yp|yg)|ym)
  · exact Or.inl (hp yp)
  · exact Or.inr (closedK.frontier_subset (hΓ yg))
  · exact Or.inr (interior_subset (inside ym))

end Sides

section Chart
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- In the chart at any point, also a boundary point, a map with injective
differential into a space of the same dimension agrees on a relative
neighborhood in the half-space with a homeomorphism of the whole model. -/
theorem chart_homeomorph [FiniteDimensional ℝ P] (dim : Module.finrank ℝ P=d)
    {h : M → P} {x : M} (sm : ContMDiffAt (𝓡∂ d) 𝓘(ℝ,P) 1 h x)
    (reg : Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,P) h x)) :
    ∃ Φ : Ambient d ≃ₜ P, ∃ U∈𝓝[range (𝓡∂ d)] (extChartAt (𝓡∂ d) x x),
      EqOn (h ∘ (extChartAt (𝓡∂ d) x).symm) Φ U := by
  let e := extChartAt (𝓡∂ d) x
  let z := e x
  let g : Ambient d → P := h ∘ e.symm
  have wr : writtenInExtChartAt (𝓡∂ d) 𝓘(ℝ,P) x h=g := by
    funext y
    simp [writtenInExtChartAt,g,e]
  have hz : z∈range (𝓡∂ d) := ⟨chartAt (EuclideanHalfSpace d) x x,rfl⟩
  have hg : ContDiffWithinAt ℝ 1 g (range (𝓡∂ d)) z := by
    have := (contMDiffAt_iff.mp sm).2
    rwa [show (extChartAt 𝓘(ℝ,P) (h x)) ∘ h ∘ (extChartAt (𝓡∂ d) x).symm=g from wr] at this
  have hd := sm.mdifferentiableAt one_ne_zero
  let A₀ := fderivWithin ℝ g (range (𝓡∂ d)) z
  have hA : Injective A₀ := by
    intro v w same
    apply (tangentSpaceCastModel (𝓡∂ d) x).symm.injective
    apply reg
    rw [hd.mfderiv,wr]
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (tangentSpaceCastModel 𝓘(ℝ,P) (h x)).symm same
  let A : Ambient d ≃L[ℝ] P :=
    (LinearEquiv.ofInjectiveOfFinrankEq A₀.toLinearMap hA (by simp [dim])).toContinuousLinearEquiv
  have hA' : HasFDerivWithinAt g (A : Ambient d →L[ℝ] P) (range (𝓡∂ d)) z := by
    have he : fderivWithin ℝ g (range (𝓡∂ d)) z=(A : Ambient d →L[ℝ] P) :=
      ContinuousLinearMap.ext fun _ => rfl
    exact he ▸ (hg.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  let f : Ambient d → Ambient d := fun y => A.symm (g y)
  have hf : ContDiffWithinAt ℝ 1 f (range (𝓡∂ d)) z :=
    A.symm.contDiff.contDiffAt.comp_contDiffWithinAt z hg
  have hdf : HasFDerivWithinAt f (ContinuousLinearMap.id ℝ (Ambient d)) (range (𝓡∂ d)) z := by
    have hh := A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z hA'
    have undo : (A.symm : P →L[ℝ] Ambient d) ∘L (A : Ambient d →L[ℝ] P)=
        ContinuousLinearMap.id ℝ (Ambient d) :=
      ContinuousLinearMap.ext fun v => A.symm_apply_apply v
    rw [undo] at hh
    exact hh
  obtain ⟨U,hU,H,agree,-⟩ := HalfSpaceLocalInverse.exists_local_homeomorph_extension hf
    (𝓡∂ d).convex_range (𝓡∂ d).uniqueDiffOn hz (hdf.fderivWithin ((𝓡∂ d).uniqueDiffOn z hz))
    (1/2) (by norm_num) (by norm_num)
  refine ⟨H.trans A.toHomeomorph,U,hU,fun y hy => ?_⟩
  change g y=A (H y)
  rw [←agree hy]
  exact (A.apply_symm_apply (g y)).symm

/-- A compact manifold embedded in a space of its own dimension occupies a
full one-sided neighborhood of each point. The neighborhood is cut by the
face `Γ` into the occupied side `Wp` and the free side `Wm`. Near an
interior point the face and the free side are empty. -/
theorem one_sided [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] {h : M → P} (ch : Continuous h)
    (ih : Injective h) {x : M} (Φ : Ambient d ≃ₜ P) {U : Set (Ambient d)}
    (hU : U∈𝓝[range (𝓡∂ d)] (extChartAt (𝓡∂ d) x x))
    (eq : EqOn (h ∘ (extChartAt (𝓡∂ d) x).symm) Φ U) {O : Set M} (hO : O∈𝓝 x) :
    ∃ Wp Γ Wm : Set P, IsPreconnected Wp ∧ IsPreconnected Wm ∧
      Wp ⊆ h '' (O ∩ (𝓡∂ d).interior M) ∧ Γ ⊆ h '' (O ∩ (𝓡∂ d).boundary M) ∧
      Disjoint Wm (range h) ∧ Wp ∪ Γ ∪ Wm∈𝓝 (h x) := by
  let e := extChartAt (𝓡∂ d) x
  let z := e x
  have hz : z∈e.target := mem_extChartAt_target x
  have hzr : z∈range (𝓡∂ d) := extChartAt_target_subset_range x hz
  have back : e.symm ⁻¹' O∈𝓝[range (𝓡∂ d)] z := by
    rw [←nhdsWithin_extChartAt_target_eq]
    apply (continuousOn_extChartAt_symm x z hz).preimage_mem_nhdsWithin
    rw [e.left_inv (mem_extChartAt_source x)]
    exact hO
  have T : U ∩ e.target ∩ e.symm ⁻¹' O∈𝓝[range (𝓡∂ d)] z :=
    inter_mem (inter_mem hU (extChartAt_target_mem_nhdsWithin x)) back
  obtain ⟨r₁,hr₁,sub₁⟩ := Metric.mem_nhdsWithin_iff.mp T
  have Qn : e.source ∩ e ⁻¹' ball z r₁∈𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr₁))
  obtain ⟨Nb,NQ,openN,xN⟩ := mem_nhds_iff.mp Qn
  have closedC : IsClosed (h '' Nbᶜ) := (openN.isClosed_compl.isCompact.image ch).isClosed
  have zx : Φ z=h x := by
    have := eq (sub₁ ⟨mem_ball_self hr₁,hzr⟩).1.1
    rw [←this]
    exact congrArg h (e.left_inv (mem_extChartAt_source x))
  have away : Φ ⁻¹' (h '' Nbᶜ)ᶜ∈𝓝 z := by
    apply Φ.continuous.continuousAt.preimage_mem_nhds
    apply closedC.isOpen_compl.mem_nhds
    rw [zx]
    rintro ⟨y,hy,same⟩
    exact hy (ih same ▸ xN)
  obtain ⟨r₂,hr₂,sub₂⟩ := Metric.mem_nhds_iff.mp away
  let r := min r₁ r₂
  have hr : 0<r := lt_min hr₁ hr₂
  let ℓ : Ambient d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
  have range_iff (y : Ambient d) : y∈range (𝓡∂ d) ↔ 0≤ℓ y := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have interior_iff (y : Ambient d) : y∈interior (range (𝓡∂ d)) ↔ 0<ℓ y := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have control {y : Ambient d} (hy : y∈ball z r) (side : 0≤ℓ y) :
      y∈e.target ∧ e.symm y∈O ∧ Φ y=h (e.symm y) := by
    have hT := sub₁ ⟨ball_subset_ball (min_le_left _ _) hy,(range_iff y).mpr side⟩
    exact ⟨hT.1.2,hT.2,(eq hT.1.1).symm⟩
  have source {y : Ambient d} (hy : y∈e.target) :
      e.symm y∈(chartAt (EuclideanHalfSpace d) x).source := by
    have := e.map_target hy
    rwa [extChartAt_source] at this
  have interiorPoint {y : Ambient d} (hy : y∈e.target) :
      (𝓡∂ d).IsInteriorPoint (e.symm y) ↔ y∈interior e.target := by
    have := (𝓡∂ d).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace d) x) (source hy)
    change _ ↔ e (e.symm y)∈interior e.target at this
    rwa [e.right_inv hy] at this
  refine ⟨Φ '' (ball z r ∩ ℓ ⁻¹' Ioi 0),Φ '' (ball z r ∩ ℓ ⁻¹' {0}),Φ '' (ball z r ∩ ℓ ⁻¹' Iio 0),
    ?_,?_,?_,?_,?_,?_⟩
  · exact (((convex_ball z r).inter ((convex_Ioi (0:ℝ)).linear_preimage ℓ.toLinearMap)).isPreconnected).image
      _ Φ.continuous.continuousOn
  · exact (((convex_ball z r).inter ((convex_Iio (0:ℝ)).linear_preimage ℓ.toLinearMap)).isPreconnected).image
      _ Φ.continuous.continuousOn
  · rintro _ ⟨y,⟨hy,pos⟩,rfl⟩
    have pos' : 0<ℓ y := pos
    obtain ⟨tar,inO,val⟩ := control hy pos'.le
    refine ⟨e.symm y,⟨inO,(interiorPoint tar).mpr ?_⟩,val.symm⟩
    have op : IsOpen (ball z r ∩ interior (range (𝓡∂ d))) := isOpen_ball.inter isOpen_interior
    apply interior_maximal _ op ⟨hy,(interior_iff y).mpr pos'⟩
    rintro w ⟨hw,wi⟩
    exact (control hw ((interior_iff w).mp wi).le).1
  · rintro _ ⟨y,⟨hy,zero⟩,rfl⟩
    have zero' : ℓ y=0 := zero
    obtain ⟨tar,inO,val⟩ := control hy zero'.ge
    refine ⟨e.symm y,⟨inO,?_⟩,val.symm⟩
    rw [←(𝓡∂ d).compl_interior]
    intro int
    have := (interior_iff y).mp (interior_mono (extChartAt_target_subset_range x)
      ((interiorPoint tar).mp int))
    exact this.ne' zero'
  · rw [disjoint_left]
    rintro _ ⟨y,⟨hy,neg⟩,rfl⟩ ⟨q,hq⟩
    have neg' : ℓ y<0 := neg
    have qN : q∈Nb := by_contra fun out =>
      sub₂ (ball_subset_ball (min_le_right _ _) hy) ⟨q,out,hq⟩
    obtain ⟨qs,qb⟩ := NQ qN
    have qr : e q∈range (𝓡∂ d) := extChartAt_target_subset_range x (e.map_source qs)
    have val := eq (sub₁ ⟨qb,qr⟩).1.1
    change h (e.symm (e q))=Φ (e q) at val
    rw [e.left_inv qs] at val
    have same : e q=y := Φ.injective (val.symm.trans hq)
    exact neg'.not_ge ((range_iff y).mp (same ▸ qr))
  · apply mem_of_superset ((Φ.isOpenMap _ isOpen_ball).mem_nhds ⟨z,mem_ball_self hr,zx⟩)
    rintro _ ⟨y,hy,rfl⟩
    rcases lt_trichotomy (ℓ y) 0 with neg|zero|pos
    · exact Or.inr ⟨y,⟨hy,neg⟩,rfl⟩
    · exact Or.inl (Or.inr ⟨y,⟨hy,zero⟩,rfl⟩)
    · exact Or.inl (Or.inl ⟨y,⟨hy,pos⟩,rfl⟩)

end Chart

section Filled
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If the embedded manifold never enters the interior of `K`, then its
interior points near any point leave `K`. -/
theorem side_of_disjoint [IsManifold (𝓡∂ d) ∞ M] {h : M → P} {K : Set P}
    (avoid : Disjoint (range h) (interior K)) (x : M) :
    ∃ᶠ y in 𝓝 x, y∈(𝓡∂ d).interior M ∧ h y∉interior K := by
  have dense := ConnectedPunctures.dense_interior (I := 𝓡∂ d) (M := M) (n := ∞) (by simp) x
  exact (mem_closure_iff_frequently.mp dense).mono fun y hy =>
    ⟨hy,fun hit => disjoint_left.mp avoid (mem_range_self y) hit⟩

/-- At a point of a face `A` of the boundary which is carried onto the
frontier of a closed set `K`, the embedded manifold and `K` together
contain a neighborhood, if the manifold leaves `K` there. -/
theorem filled_mem_nhds [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [FiniteDimensional ℝ P]
    (dim : Module.finrank ℝ P=d) {h : M → P} (sm : ContMDiff (𝓡∂ d) 𝓘(ℝ,P) 1 h)
    (ih : Injective h) {x : M} (reg : Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,P) h x))
    {K : Set P} (closedK : IsClosed K) (acc : h x∈closure (interior K))
    {A : Set M} (bd : A ⊆ (𝓡∂ d).boundary M)
    (near : ∀ᶠ y in 𝓝 x, y∈(𝓡∂ d).boundary M → y∈A) (face : h '' A=frontier K)
    (side : ∃ᶠ y in 𝓝 x, y∈(𝓡∂ d).interior M ∧ h y∉interior K) :
    range h ∪ K∈𝓝 (h x) := by
  obtain ⟨Φ,U,hU,eq⟩ := chart_homeomorph dim (sm x) reg
  obtain ⟨Wp,Γ,Wm,cp,cm,hp,hΓ,free,nb⟩ := one_sided sm.continuous ih Φ hU eq near
  have apart {y w : M} (hy : y∈(𝓡∂ d).interior M) (hw : w∈(𝓡∂ d).boundary M) : h y≠h w :=
    fun same => disjoint_left.mp ((𝓡∂ d).disjoint_interior_boundary (M := M)) hy (ih same ▸ hw)
  have onFace : Γ ⊆ frontier K := by
    intro w wg
    obtain ⟨y,⟨good,yb⟩,rfl⟩ := hΓ wg
    rw [←face]
    exact ⟨y,good yb,rfl⟩
  have pOff : Disjoint Wp (frontier K) := by
    rw [disjoint_left,←face]
    rintro _ wp ⟨w,hw,rfl⟩
    obtain ⟨y,⟨-,yi⟩,same⟩ := hp wp
    exact apart yi (bd hw) same
  have mOff : Disjoint Wm (frontier K) := by
    rw [←face]
    exact free.mono_right (image_subset_range h A)
  obtain ⟨y,⟨yi,out⟩,inV⟩ := (side.and_eventually (sm.continuous.continuousAt.eventually nb)).exists
  have yp : h y∈Wp := by
    rcases inV with (yp|yg)|ym
    · exact yp
    · obtain ⟨w,⟨-,wb⟩,same⟩ := hΓ yg
      exact (apart yi wb same.symm).elim
    · exact (disjoint_left.mp free ym (mem_range_self y)).elim
  exact union_mem_nhds_of_sides closedK acc cm (hp.trans (image_subset_range h _))
    (disjoint_interior_of_witness cp pOff yp out) onFace mOff nb

/-- A closed set `K` which is the closure of its interior and whose
frontier is a relatively open face of the boundary of the embedded
manifold lies in the interior of the union of `K` and the manifold, if
the manifold leaves `K` along the face. -/
theorem subset_interior_filled [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [FiniteDimensional ℝ P]
    (dim : Module.finrank ℝ P=d) {h : M → P} (sm : ContMDiff (𝓡∂ d) 𝓘(ℝ,P) 1 h)
    (ih : Injective h) {K : Set P} (closedK : IsClosed K) (thick : K ⊆ closure (interior K))
    {A : Set M} (reg : ∀ x∈A, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,P) h x))
    (bd : A ⊆ (𝓡∂ d).boundary M)
    (near : ∀ x∈A, ∀ᶠ y in 𝓝 x, y∈(𝓡∂ d).boundary M → y∈A) (face : h '' A=frontier K)
    (side : ∀ x∈A, ∃ᶠ y in 𝓝 x, y∈(𝓡∂ d).interior M ∧ h y∉interior K) :
    K ⊆ interior (range h ∪ K) := by
  intro z hz
  rw [mem_interior_iff_mem_nhds]
  by_cases int : z∈interior K
  · exact mem_of_superset (isOpen_interior.mem_nhds int) (interior_subset.trans subset_union_right)
  · have fr : z∈frontier K := ⟨subset_closure hz,int⟩
    rw [←face] at fr
    obtain ⟨x,hx,rfl⟩ := fr
    exact filled_mem_nhds dim sm ih (reg x hx) closedK (thick hz) bd (near x hx) face (side x hx)

/-- The same containment for a manifold which never enters the interior of
`K`. No side condition at the face is needed. -/
theorem subset_interior_filled_of_disjoint [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    [FiniteDimensional ℝ P] (dim : Module.finrank ℝ P=d) {h : M → P}
    (sm : ContMDiff (𝓡∂ d) 𝓘(ℝ,P) 1 h) (ih : Injective h) {K : Set P} (closedK : IsClosed K)
    (thick : K ⊆ closure (interior K)) {A : Set M}
    (reg : ∀ x∈A, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,P) h x)) (bd : A ⊆ (𝓡∂ d).boundary M)
    (near : ∀ x∈A, ∀ᶠ y in 𝓝 x, y∈(𝓡∂ d).boundary M → y∈A) (face : h '' A=frontier K)
    (avoid : Disjoint (range h) (interior K)) : K ⊆ interior (range h ∪ K) :=
  subset_interior_filled dim sm ih closedK thick reg bd near face
    fun x _ => side_of_disjoint avoid x

end Filled
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole
