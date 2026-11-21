import ExtendibilityPaper.SectionNine.BridgeCapMaterialSheets
import ExtendibilityPaper.Geometry.ImmersionTopology

/-! Open sheets around closed material pieces of an immersed manifold with
boundary.

A compact piece on which the immersion is injective is thickened to an
open sheet on which the immersion is still injective. The immersion is
only locally injective, and it may identify points of different sheets.
Two sheets are therefore compared in their own coordinates, and all
unwanted coordinate identifications are removed by shrinking both sheets
around the closed pieces. No statement here refers to a round source
chart or to the shape of a rounding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry

section Topology
variable {X Y : Type*} [TopologicalSpace X]

/-- Coordinates `g` near a compact piece and `h` on a possibly noncompact
piece `T` with compact closure. If every pair of points of the closed
pieces has neighborhoods without extra coordinate identifications, then
one open sheet around the compact piece has none against all of `T`. -/
theorem exclude_cross_identifications {g h : X → Y} {K T : Set X} (compactK : IsCompact K)
    (compactT : IsCompact (closure T))
    (near : ∀ x ∈ K, ∀ y ∈ closure T, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ a ∈ U, ∀ b ∈ V ∩ T, g a = h b → a = b) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ a ∈ U, ∀ b ∈ T, g a = h b → a = b := by
  let Q := {z : X × X | z.2 ∈ T → g z.1 = h z.2 → z.1 = z.2}
  have sub : K ×ˢ closure T ⊆ interior Q := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨U,hU,V,hV,ok⟩ := near x hx y hy
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (prod_mem_nhds hU hV)
      fun z hz inT eq => ok z.1 hz.1 z.2 ⟨hz.2,inT⟩ eq)
  obtain ⟨U,V,oU,_,kU,tV,inQ⟩ := generalized_tube_lemma compactK compactT isOpen_interior sub
  exact ⟨U,oU,kU,fun a ha b hb eq =>
    interior_subset (inQ (show (a,b) ∈ U ×ˢ V from ⟨ha,tV (subset_closure hb)⟩)) hb eq⟩

/-- Two compact pieces with coordinates `g` and `h`. The closed pieces have
no extra identification, and along their common part the two coordinates
have no extra identification locally. Then the same holds on open sheets
around both pieces. The underlying physical maps are not compared. -/
theorem two_sheet_separation [TopologicalSpace Y] [T2Space Y] {g h : X → Y} {K L : Set X}
    (compactK : IsCompact K) (compactL : IsCompact L)
    (cg : ∀ x ∈ K, ContinuousAt g x) (ch : ∀ y ∈ L, ContinuousAt h y)
    (closed : ∀ x ∈ K, ∀ y ∈ L, g x = h y → x = y)
    (face : ∀ x ∈ K ∩ L, ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W, g a = h b → a = b) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ V, g a = h b → a = b := by
  let Q := {z : X × X | g z.1 = h z.2 → z.1 = z.2}
  have sub : K ×ˢ L ⊆ interior Q := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases same : x = y
    · subst same
      obtain ⟨W,hW,ok⟩ := face x ⟨hx,hy⟩
      exact mem_of_superset (prod_mem_nhds hW hW) fun z hz => ok z.1 hz.1 z.2 hz.2
    · have ne : g x ≠ h y := fun eq => same (closed x hx y hy eq)
      obtain ⟨O₁,O₂,o₁,o₂,m₁,m₂,dis⟩ := t2_separation ne
      exact mem_of_superset (prod_mem_nhds ((cg x hx).preimage_mem_nhds (o₁.mem_nhds m₁))
        ((ch y hy).preimage_mem_nhds (o₂.mem_nhds m₂)))
        fun z hz eq => (disjoint_left.mp dis hz.1 (eq ▸ hz.2)).elim
  obtain ⟨U,V,oU,oV,kU,lV,inQ⟩ := generalized_tube_lemma compactK compactL isOpen_interior sub
  exact ⟨U,V,oU,oV,kU,lV,fun a ha b hb eq =>
    interior_subset (inQ (show (a,b) ∈ U ×ˢ V from ⟨ha,hb⟩)) eq⟩

/-- The points near which two coordinates agree on an open piece form an
open set. It contains every point away from the closure of that piece. -/
theorem isOpen_agreement (g h : X → Y) (T : Set X) :
    IsOpen {x | ∀ᶠ y in 𝓝 x, y ∈ T → g y = h y} := isOpen_setOfPred_eventually_nhds

theorem agreement_of_notMem_closure (g h : X → Y) {T : Set X} {x : X} (hx : x ∉ closure T) :
    ∀ᶠ y in 𝓝 x, y ∈ T → g y = h y :=
  mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx)
    fun _ out inT => (out (subset_closure inT)).elim

end Topology

section Regular
variable {m : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

/-- A regular map stays regular after a map of normed spaces whose
derivative is injective at the image point. -/
theorem regular_after_map {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {e : E₁ → E₂} {g : M → E₁} {x : M}
    (de : DifferentiableAt ℝ e (g x)) (inj : Injective (fderiv ℝ e (g x)))
    (dg : MDifferentiableAt (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)
    (reg : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)) :
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₂) (e ∘ g) x) := by
  rw [mfderiv_comp x de.mdifferentiableAt dg,mfderiv_eq_fderiv]
  exact inj.comp reg

/-- A regular map stays regular in a smooth invertible chart. -/
theorem regular_after_chart {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : OpenPartialHomeomorph E₁ E₂)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {g : M → E₁} {x : M} (hx : g x∈e.source) (dg : MDifferentiableAt (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)
    (reg : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)) :
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₂) (e ∘ g) x) :=
  regular_postchart e se si hx dg reg

end Regular

section Immersed
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- A compact embedded piece of an immersed manifold with boundary lies in
an open sheet on which the immersion is injective. Boundary points of the
source are allowed in the piece. -/
theorem open_sheet_of_compact (f : ImmersedRegion d M N) {K : Set M} (compact : IsCompact K)
    (embedded : InjOn f.map K) : ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f.map U :=
  embedded.exists_isOpen_superset compact (fun _ _ => f.map.contMDiff.continuous.continuousAt)
    (fun x _ => isLocallyInjective_iff_nhds.mp f.isLocallyInjective x)

/-- The open sheet may be taken inside the domain of a chart of the
physical space, with coordinate image in a prescribed open set. The
coordinate map is then injective on the sheet. -/
theorem chart_sheet_of_compact {Y : Type*} [TopologicalSpace Y] (f : ImmersedRegion d M N)
    (e : OpenPartialHomeomorph (Ambient d) Y) {K : Set M} {C : Set Y} (compact : IsCompact K)
    (embedded : InjOn f.map K) (source : MapsTo f.map K e.source) (openC : IsOpen C)
    (domain : MapsTo (e ∘ f.map) K C) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn f.map U ∧ MapsTo f.map U e.source ∧
      MapsTo (e ∘ f.map) U C ∧ InjOn (e ∘ f.map) U := by
  obtain ⟨U,oU,kU,inj⟩ := open_sheet_of_compact f compact embedded
  refine ⟨U ∩ f.map ⁻¹' (e.source ∩ e ⁻¹' C),
    oU.inter ((e.isOpen_inter_preimage openC).preimage f.map.contMDiff.continuous),
    fun x hx => ⟨kU hx,source hx,domain hx⟩,inj.mono inter_subset_left,fun _ h => h.2.1,
    fun _ h => h.2.2,?_⟩
  intro x hx y hy eq
  exact inj hx.1 hy.1 (e.injOn hx.2.1 hy.2.1 eq)

end Immersed
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exclude_cross_identifications,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.two_sheet_separation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.regular_after_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.open_sheet_of_compact,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.chart_sheet_of_compact] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
