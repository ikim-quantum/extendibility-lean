import ExtendibilityPaper.SectionNine.BridgeShellRimDeformation

/-! # Both attachment rims in one deformation of the bridge

The supports are separated in the material boundary. The two physical
fillings can overlap arbitrarily. The path fixes the collar over every
protected boundary component disjoint from the two contact sets. -/
noncomputable section
set_option quotPrecheck false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)
local notation "Cyl" => (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)

private theorem choose_contact_neighborhoods (D : Bool → Set N) (closed : ∀ i, IsClosed (D i))
    (apart : Disjoint (D false) (D true)) {O : Set N} (openO : IsOpen O) (allowed : ∀ i, D i⊆O)
    [CompactSpace N] [T2Space N] :
    ∃ U : Bool → Set N, (∀ i, IsOpen (U i) ∧ D i⊆U i ∧ U i⊆O) ∧ Disjoint (U false) (U true) := by
  obtain ⟨L,H,opL,opH,DL,DH,sep⟩ := normal_separation (closed false) (closed true) apart
  refine ⟨fun i => (if i then H else L)∩O,?_,sep.mono inter_subset_left inter_subset_left⟩
  intro i
  cases i
  · exact ⟨opL.inter openO,subset_inter DL (allowed false),inter_subset_right⟩
  · exact ⟨opH.inter openO,subset_inter DH (allowed true),inter_subset_right⟩

/-- Simultaneous straightening of two compact annular shells on one compact
source. For any allowed neighborhood and support depth, the complementary
collar is stationary for the entire path. A common positive terminal
depth and a single positive tame radius work for both attachments. -/
theorem standard_bridge_two_shell_deformation
    (A : Bool → Set M) (compactA : ∀ i, IsCompact (A i)) (inj : ∀ i, InjOn p.f.map (A i))
    (apart : Disjoint (A false) (A true)) (F : Bool → Set (Ambient d)) (G : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (G i).image⊆interior (F i)) (shell : ∀ i, p.f.map '' A i = F i \ interior (G i).image)
    {s : Bool → ℝ} (tame : ∀ i, (G i).IsTameBoundary (s i))
    {O : Set N} (openO : IsOpen O) (allow : ∀ i, shellContacts p (A i) (G i)⊆O) {η : ℝ} (hη : 0<η) :
    ∃ (ε : ℝ) (_ : 0<ε) (path : unitInterval → Point p.f.boundary ε) (V : Bool → Set N) (ρ : ℝ),
      Continuous path ∧ (∀ i, IsOpen (V i) ∧ shellContacts p (A i) (G i)⊆V i ∧ V i⊆O) ∧
      Disjoint (V false) (V true) ∧ 0<ρ ∧ ρ<R ∧ ρ<η ∧
      (∀ x, (path 0).f.map x=p.f.map x) ∧
      (∀ t x, x∉p.collar.chart.target → (path t).f.map x=p.f.map x) ∧
      (∀ t q, q∈p.collar.chart.source → q.1∉O ∨ η≤ImmersedRegion.collarParameter q →
        (path t).f.map (p.collar.chart q)=p.f.map (p.collar.chart q)) ∧
      ∀ i n, n∈V i → ∀ u : ℝ, 0≤u → u<ρ →
        let y := (path 1).f.map (p.collar.chart (n,inwardHalf u))
        (y∈(G i).image ↔ u=0) ∧ y∉interior (G i).image ∧ (y∈frontier (G i).image ↔ u=0) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let D i := shellContacts p (A i) (G i)
  have closed (i) : IsClosed (D i) := ((compactA i).isClosed.preimage b.inclusion.contMDiff.continuous).inter
    (isClosed_frontier.preimage (p.f.map.contMDiff.continuous.comp b.inclusion.contMDiff.continuous))
  have disj : Disjoint (D false) (D true) := Set.disjoint_left.mpr
    (fun _ hx hy => Set.disjoint_left.mp apart hx.1 hy.1)
  obtain ⟨U,neigh,sep⟩ := choose_contact_neighborhoods D closed disj openO allow
  let a := min η (R/2)
  have ha : 0<a := lt_min hη (half_pos p.positive)
  have haR : a<R := (min_le_right _ _).trans_lt (half_lt_self p.positive)
  have haη : a≤η := min_le_left _ _
  choose e V w op DV VU pos belowR belowA smooth _inverse start preserve fixed finish using
    fun i => standard_shell_rim_isotopy p (compactA i) (inj i) (G i) (nested i) (shell i)
      (tame i) (neigh i).1 (neigh i).2.1 ha
  let join (t : ℝ) := (e false t).trans (e true t)
  have action : ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => join z.1 z.2) :=
    (smooth true).comp (contMDiff_fst.prodMk (smooth false))
  let T : InwardCollarMotion (d:=d) N a := {
    map := join
    smooth := action
    inward := fun t z => (preserve true t _).2.trans (preserve false t z).2
    fixed := by
      intro t z h
      change e true t (e false t z)=z
      rw [fixed false t z (Or.inr h),fixed true t z (Or.inr h)] }
  have on_one (i : Bool) (t : ℝ) (z : N×ℝ) (hz : z.1∈U i) : T.map t z=e i t z := by
    change e true t (e false t z)=_
    cases i
    · apply fixed true t _ (Or.inl ?_)
      rw [(preserve false t z).1]
      exact fun h => Set.disjoint_left.mp sep hz h
    · rw [fixed false t z (Or.inl (fun h => Set.disjoint_left.mp sep h hz))]
  obtain ⟨ε,hε,path,cont,atTime⟩ := T.uniform_path p haR
  let ρ := min (w false) (w true)
  have bound (i : Bool) : ρ≤w i := by cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
  have small : ρ<R := (bound false).trans_lt (belowR false)
  refine ⟨ε,hε,path,V,ρ,cont,fun i => ⟨op i,DV i,(VU i).trans (neigh i).2.2⟩,
    sep.mono (VU false) (VU true),lt_min (pos false) (pos true),small,
    ((bound false).trans_lt (belowA false)).trans_le haη,?_,?_,?_,?_⟩
  · intro x
    rw [atTime]
    apply congrArg p.f.map
    apply T.push_eq_of_fixed_time p 0
    intro z
    change e true 0 (e false 0 z)=z
    rw [start false 0 le_rfl,start true 0 le_rfl]
  · intro t x hx
    rw [atTime]
    exact congrArg p.f.map (T.push_off p t.val hx)
  · intro t q hq h
    rw [atTime]
    apply congrArg p.f.map
    apply T.push_eq_of_fixed_chart p t.val hq
    let z := InwardCollarMotion.signed q
    have stationary (i) : e i t.val z=z := by
      apply fixed
      rcases h with outside | deep
      · exact Or.inl (fun hU => outside ((neigh i).2.2 hU))
      · right
        simpa only [z, InwardCollarMotion.signed, abs_neg, abs_of_nonneg (ImmersedRegion.collarParameter_nonneg q)] using haη.trans deep
    change e true t.val (e false t.val z)=z
    rw [stationary false,stationary true]
  · intro i n hn u hu hur
    have src : (n,inwardHalf u) ∈ p.collar.chart.source := by
      rw [p.collar.source_eq]
      change max 0 u<R
      rw [max_eq_right hu]
      exact hur.trans small
    have sg : InwardCollarMotion.signed (n,inwardHalf u)=(n,-u) :=
      Prod.ext rfl (by change -(max 0 u) = -u; rw [max_eq_right hu])
    dsimp only
    rw [atTime,T.region_at_collar p haR _ src,sg,on_one i _ _ (VU i hn)]
    let y := rimOffset p (e i 1 (n,-u)).1 (e i 1 (n,-u)).2
    change (y∈(G i).image ↔ u=0) ∧ y∉interior (G i).image ∧ (y∈frontier (G i).image ↔ u=0)
    dsimp only [y]
    rw [(preserve i 1 (n,-u)).1]
    have hw : |-u|<w i := by rw [abs_neg,abs_of_nonneg hu]; exact hur.trans_le (bound i)
    obtain ⟨cl,inter,fr⟩ := finish i n hn (-u) hw
    exact ⟨cl.trans (by constructor <;> intro h <;> linarith),fun h => (not_lt_of_ge hu) (neg_pos.mp (inter.mp h)),fr.trans neg_eq_zero⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_bridge_two_shell_deformation
