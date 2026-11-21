import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherence

/-!
# Uniform compact-lift coherence for two nearby parameters

Compact uniqueness already applies to a product parameter space. These
wrappers expose an actual open rectangle, or one common open neighborhood,
on which the equality holds simultaneously for every pair of parameters
and every point of the compact source. Only local physical injectivity is used.
-/

noncomputable section
open Set Filter Topology

namespace ExtendibilityPaper.Geometry

/-- Two jointly continuous lifts agree uniformly on an open parameter
rectangle if their physical maps agree and their base lifts coincide. -/
theorem exists_open_rectangle_eq_of_compact_lifts
    {P Q A X Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (g h : P → Q → A → X)
    (hg : Continuous (fun qx : (P × Q) × A => g qx.1.1 qx.1.2 qx.2))
    (hh : Continuous (fun qx : (P × Q) × A => h qx.1.1 qx.1.2 qx.2))
    (p : P) (q : Q) (hbase : ∀ x, g p q x = h p q x)
    (hphysical : ∀ p' q' x, F (g p' q' x) = F (h p' q' x)) :
    ∃ U : Set P, ∃ V : Set Q, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, ∀ x, g p' q' x = h p' q' x := by
  have he := eventually_eq_of_compact_lifts F hF
    (fun z : P × Q => g z.1 z.2) (fun z : P × Q => h z.1 z.2)
    hg hh (p,q) hbase (fun z x => hphysical z.1 z.2 x)
  rw [nhds_prod_eq] at he
  obtain ⟨U₀,hU₀,V₀,hV₀,hrect⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨U,hUU₀,hU,hp⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨V,hVV₀,hV,hq⟩ := mem_nhds_iff.mp hV₀
  refine ⟨U,V,hU,hp,hV,hq,?_⟩
  intro p' hp' q' hq'
  have hz : (p',q') ∈ U₀ ×ˢ V₀ := ⟨hUU₀ hp',hVV₀ hq'⟩
  exact hrect hz

/-- One common open neighborhood works for both parameters simultaneously;
this is stronger than choosing a second neighborhood separately for each
first parameter. -/
theorem exists_open_square_eq_of_compact_lifts
    {P A X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (g h : P → P → A → X)
    (hg : Continuous (fun qx : (P × P) × A => g qx.1.1 qx.1.2 qx.2))
    (hh : Continuous (fun qx : (P × P) × A => h qx.1.1 qx.1.2 qx.2))
    (p : P) (hbase : ∀ x, g p p x = h p p x)
    (hphysical : ∀ q s x, F (g q s x) = F (h q s x)) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ s ∈ U, ∀ x, g q s x = h q s x := by
  obtain ⟨U,V,hU,hpU,hV,hpV,heq⟩ :=
    exists_open_rectangle_eq_of_compact_lifts F hF g h hg hh p p hbase hphysical
  exact ⟨U∩V,hU.inter hV,⟨hpU,hpV⟩,fun q hq s hs => heq q hq.1 s hs.2⟩

/-- Direct and two-step lifts agree on the whole compact source, uniformly
for every pair of nearby parameters in one common open neighborhood. -/
theorem exists_open_square_comp_eq_of_compact_lifts
    {P A Z X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Z] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (first : P → P → A → Z) (second : P → P → Z → X) (direct : P → P → A → X)
    (hf : Continuous (fun qx : (P × P) × A => first qx.1.1 qx.1.2 qx.2))
    (hs : Continuous (fun qz : (P × P) × Z => second qz.1.1 qz.1.2 qz.2))
    (hd : Continuous (fun qx : (P × P) × A => direct qx.1.1 qx.1.2 qx.2))
    (p : P) (hbase : ∀ x, second p p (first p p x) = direct p p x)
    (hphysical : ∀ q s x, F (second q s (first q s x)) = F (direct q s x)) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ s ∈ U, ∀ x, second q s (first q s x) = direct q s x :=
  exists_open_square_eq_of_compact_lifts F hF
    (fun q s x => second q s (first q s x)) direct
    (hs.comp (continuous_fst.prodMk hf)) hd p hbase hphysical

/-- Three nearby parameters can also be restricted to one common open
neighborhood, as needed for all three vertices of a coherence triangle. -/
theorem exists_open_cube_eq_of_compact_lifts
    {P A X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (g h : P → P → P → A → X)
    (hg : Continuous (fun qx : (P × (P × P)) × A =>
      g qx.1.1 qx.1.2.1 qx.1.2.2 qx.2))
    (hh : Continuous (fun qx : (P × (P × P)) × A =>
      h qx.1.1 qx.1.2.1 qx.1.2.2 qx.2))
    (p : P) (hbase : ∀ x, g p p p x = h p p p x)
    (hphysical : ∀ q s t x, F (g q s t x) = F (h q s t x)) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ s ∈ U, ∀ t ∈ U, ∀ x, g q s t x = h q s t x := by
  obtain ⟨U,V,hU,hpU,hV,hpV,heq⟩ :=
    exists_open_rectangle_eq_of_compact_lifts F hF
      (fun q st => g q st.1 st.2) (fun q st => h q st.1 st.2)
      hg hh p (p,p) hbase (fun q st x => hphysical q st.1 st.2 x)
  have hVnhds := hV.mem_nhds hpV
  rw [nhds_prod_eq] at hVnhds
  obtain ⟨V₀,hV₀,W₀,hW₀,hrect⟩ := Filter.mem_prod_iff.mp hVnhds
  obtain ⟨V₁,hV₁V₀,hV₁,hpV₁⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨W₁,hW₁W₀,hW₁,hpW₁⟩ := mem_nhds_iff.mp hW₀
  refine ⟨U ∩ V₁ ∩ W₁,(hU.inter hV₁).inter hW₁,⟨⟨hpU,hpV₁⟩,hpW₁⟩,?_⟩
  intro q hq s hs t ht x
  have hst : (s,t) ∈ V₀ ×ˢ W₀ := ⟨hV₁V₀ hs.1.2,hW₁W₀ ht.2⟩
  exact heq q hq.1.1 (s,t) (hrect hst) x

/-- Uniform triangle coherence for a two-step lift with three nearby
parameters. Its physical equality and the single base equality suffice. -/
theorem exists_open_cube_comp_eq_of_compact_lifts
    {P A Z X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Z] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (first : P → P → P → A → Z) (second : P → P → P → Z → X)
    (direct : P → P → P → A → X)
    (hf : Continuous (fun qx : (P × (P × P)) × A =>
      first qx.1.1 qx.1.2.1 qx.1.2.2 qx.2))
    (hs : Continuous (fun qz : (P × (P × P)) × Z =>
      second qz.1.1 qz.1.2.1 qz.1.2.2 qz.2))
    (hd : Continuous (fun qx : (P × (P × P)) × A =>
      direct qx.1.1 qx.1.2.1 qx.1.2.2 qx.2))
    (p : P) (hbase : ∀ x, second p p p (first p p p x) = direct p p p x)
    (hphysical : ∀ q s t x,
      F (second q s t (first q s t x)) = F (direct q s t x)) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ s ∈ U, ∀ t ∈ U, ∀ x,
        second q s t (first q s t x) = direct q s t x :=
  exists_open_cube_eq_of_compact_lifts F hF
    (fun q s t x => second q s t (first q s t x)) direct
    (hs.comp (continuous_fst.prodMk hf)) hd p hbase hphysical

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.exists_open_rectangle_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.exists_open_square_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.exists_open_square_comp_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.exists_open_cube_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.exists_open_cube_comp_eq_of_compact_lifts] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
