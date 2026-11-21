import ExtendibilityPaper.SectionNine.BridgeShellMaterialImmersion
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval

/-! # Straightening an annular contact on the original bridge

The path consists of immersions of the original compact material source.
There is one positive tame radius for the closed time interval. At the end
the material boundary lies on the inner sphere over a neighborhood of the
entire contact set. The adjacent inward material lies outside the filling. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R a : ℝ} (p : Point b R)

namespace InwardCollarMotion
variable (T : InwardCollarMotion (d:=d) N a)

theorem push_eq_of_fixed_chart (t : ℝ) {q : N×EuclideanHalfSpace 1}
    (hq : q∈p.collar.chart.source) (h : T.map t (signed q)=signed q) :
    T.push p t (p.collar.chart q)=p.collar.chart q := by
  rw [T.push_at_chart p t hq]
  exact congrArg _ (signed_injective ((T.signed_param t q).trans h))

theorem push_eq_of_fixed_time (t : ℝ) (fixed : ∀ z, T.map t z=z) (x : M) :
    T.push p t x=x := by
  by_cases hx : x∈p.collar.chart.target
  · simpa only [p.collar.chart.right_inv hx] using
      T.push_eq_of_fixed_chart p t (p.collar.chart.map_target hx) (fixed _)
  · exact T.push_off p t hx

theorem uniform_path (haR : a<R) :
    ∃ ε : ℝ, 0<ε ∧ ∃ path : unitInterval → Point p.f.boundary ε,
    Continuous path ∧ ∀ t, (path t).f = T.region p haR t.val :=
  p.collar.exists_uniform_tame_unitInterval p.positive (T.region p haR) (fun _ => rfl)
    (p.f.map.contMDiff.comp (T.smooth_push p haR))

theorem region_at_collar (haR : a<R) (t : ℝ) {q : N×EuclideanHalfSpace 1}
    (hq : q∈p.collar.chart.source) :
    (T.region p haR t).map (p.collar.chart q) =
      rimOffset p (T.map t (signed q)).1 (T.map t (signed q)).2 := by
  change p.f.map (T.push p t (p.collar.chart q))=_
  rw [T.push_at_chart p t hq,p.collar.normal_formula _ (T.param_mem_source p haR t hq)]
  rw [T.param_depth]
  simp only [param,rimOffset,neg_smul,sub_neg_eq_add]

end InwardCollarMotion

/-- Material deformation straightening a standard annular shell. Its support
may avoid any specified protected outer boundary collars. -/
theorem standard_shell_material_deformation {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d) (nested : G.image⊆interior F)
    (shell : p.f.map '' A = F \ interior G.image) {s : ℝ} (tame : G.IsTameBoundary s)
    {O : Set N} (openO : IsOpen O) (allow : shellContacts p A G⊆O) {η : ℝ} (hη : 0<η) :
    ∃ (ε : ℝ) (_ : 0<ε) (path : unitInterval → Point p.f.boundary ε) (V : Set N) (ρ : ℝ),
      Continuous path ∧ IsOpen V ∧ shellContacts p A G⊆V ∧ V⊆O ∧ 0<ρ ∧ ρ<R ∧ ρ<η ∧
      (∀ x, (path 0).f.map x=p.f.map x) ∧
      (∀ t x, x∉p.collar.chart.target → (path t).f.map x=p.f.map x) ∧
      (∀ t q, q∈p.collar.chart.source → q.1∉O ∨ η≤ImmersedRegion.collarParameter q →
        (path t).f.map (p.collar.chart q)=p.f.map (p.collar.chart q)) ∧
      ∀ n∈V, ∀ u : ℝ, 0≤u → u<ρ →
        let y := (path 1).f.map (p.collar.chart (n,inwardHalf u))
        (y∈G.image ↔ u=0) ∧ y∉interior G.image ∧ (y∈frontier G.image ↔ u=0) := by
  let a := min η (R/2)
  have ha : 0<a := lt_min hη (half_pos p.positive)
  have haR : a<R := (min_le_right _ _).trans_lt (half_lt_self p.positive)
  have haη : a≤η := min_le_left _ _
  obtain ⟨e,V,ρ,op,DV,VO,pos,small,band,se,_,start,preserve,fixed,finish⟩ :=
    standard_shell_rim_isotopy p hA inj G nested shell tame openO allow ha
  let T : InwardCollarMotion (d:=d) N a :=
    ⟨e,se,fun t z => (preserve t z).2,fun t z h => fixed t z (Or.inr h)⟩
  obtain ⟨ε,hε,path,cont,atTime⟩ := T.uniform_path p haR
  refine ⟨ε,hε,path,V,ρ,cont,op,DV,VO,pos,small,band.trans_le haη,?_,?_,?_,?_⟩
  · intro x
    rw [atTime]
    change p.f.map (T.push p 0 x)=_
    rw [T.push_eq_of_fixed_time p 0 (start 0 le_rfl)]
  · intro t x hx
    rw [atTime]
    exact congrArg p.f.map (T.push_off p t.val hx)
  · intro t q hq h
    rw [atTime]
    apply congrArg p.f.map
    apply T.push_eq_of_fixed_chart p t.val hq
    apply fixed
    rcases h with outside | deep
    · exact Or.inl outside
    · right
      simpa only [InwardCollarMotion.signed,abs_neg,abs_of_nonneg
        (ImmersedRegion.collarParameter_nonneg q)] using haη.trans deep
  · intro n hn u hu hur
    have src : (n,inwardHalf u) ∈ p.collar.chart.source := by
      rw [p.collar.source_eq]
      change max 0 u<R
      rw [max_eq_right hu]
      exact hur.trans small
    have sg : InwardCollarMotion.signed (n,inwardHalf u)=(n,-u) :=
      Prod.ext rfl (by change -(max 0 u) = -u; rw [max_eq_right hu])
    dsimp only
    rw [atTime,T.region_at_collar p haR _ src,sg]
    let y := rimOffset p (e 1 (n,-u)).1 (e 1 (n,-u)).2
    change (y∈G.image ↔ u=0) ∧ y∉interior G.image ∧ (y∈frontier G.image ↔ u=0)
    dsimp only [y]
    rw [(preserve 1 (n,-u)).1]
    obtain ⟨closed,inter,front⟩ := finish n hn (-u) (by rwa [abs_neg,abs_of_nonneg hu])
    refine ⟨closed.trans (by constructor <;> intro h <;> linarith),fun hi => ?_,front.trans neg_eq_zero⟩
    linarith [inter.mp hi]

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_shell_material_deformation
