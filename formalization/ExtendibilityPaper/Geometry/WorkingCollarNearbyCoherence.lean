import ExtendibilityPaper.Geometry.WorkingCollarNearby

/-! Uniform uniqueness of nearby lifts on a compact source. Local physical
injectivity suffices; different sheets are never identified globally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace ExtendibilityPaper.Geometry

/-- Two jointly continuous lifts agreeing at the base parameter agree uniformly
on the compact source for all sufficiently nearby parameters. -/
theorem eventually_eq_of_compact_lifts
    {P A X Y : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (g h : P → A → X)
    (hg : Continuous (fun qx : P × A => g qx.1 qx.2))
    (hh : Continuous (fun qx : P × A => h qx.1 qx.2))
    (p : P) (hbase : ∀ x, g p x = h p x)
    (hphysical : ∀ q x, F (g q x) = F (h q x)) :
    ∀ᶠ q in 𝓝 p, ∀ x, g q x = h q x := by
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set A), g q x = h q x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨V,hVo,hxV,hVi⟩ := hF (g p x)
    have hgV : ∀ᶠ qx : P × A in 𝓝 (p,x), g qx.1 qx.2 ∈ V :=
      hg.continuousAt (hVo.mem_nhds hxV)
    have hhV : ∀ᶠ qx : P × A in 𝓝 (p,x), h qx.1 qx.2 ∈ V :=
      hh.continuousAt (hVo.mem_nhds (by rwa [← hbase x]))
    filter_upwards [hgV,hhV] with qx hgx hhx
    exact hVi hgx hhx (hphysical qx.1 qx.2)
  filter_upwards [he] with q hq x
  exact hq x (mem_univ _)

/-- Direct and composite source lifts have the same germ when their actual
physical maps and base source maps coincide. -/
theorem eventually_comp_eq_of_compact_lifts
    {P A Z X Y : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace Z] [TopologicalSpace X]
    (F : X → Y) (hF : IsLocallyInjective F)
    (first : P → A → Z) (second : P → Z → X) (direct : P → A → X)
    (hf : Continuous (fun qx : P × A => first qx.1 qx.2))
    (hs : Continuous (fun qz : P × Z => second qz.1 qz.2))
    (hd : Continuous (fun qx : P × A => direct qx.1 qx.2))
    (p : P) (hbase : ∀ x, second p (first p x) = direct p x)
    (hphysical : ∀ q x, F (second q (first q x)) = F (direct q x)) :
    ∀ᶠ q in 𝓝 p, ∀ x, second q (first q x) = direct q x :=
  eventually_eq_of_compact_lifts F hF _ direct
    (hs.comp (continuous_fst.prodMk hf)) hd p hbase hphysical

namespace NearbyMapLift
variable {A X Y : Type*} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace X] [TopologicalSpace Y]
variable {F : X → Y} {initial : C(A,X)} {base : C(A,Y)} {margin margin' : Set X}

/-- Choices of nearby lift, including their collar margins, give the same
actual source map on a common open neighborhood of the base physical map. -/
theorem exists_open_eq (L : NearbyMapLift F initial base margin)
    (K : NearbyMapLift F initial base margin') (hF : IsLocallyInjective F) :
    ∃ O : Set C(A,Y), IsOpen O ∧ base ∈ O ∧ O ⊆ L.maps ∩ K.maps ∧
      ∀ q (_hq : q ∈ O) (hL : q ∈ L.maps) (hK : q ∈ K.maps),
        L.map ⟨q,hL⟩ = K.map ⟨q,hK⟩ := by
  let S := L.maps ∩ K.maps
  let p : S := ⟨base,L.base_mem,K.base_mem⟩
  let l : S → L.maps := fun q => ⟨q.val,q.property.1⟩
  let k : S → K.maps := fun q => ⟨q.val,q.property.2⟩
  have hl : Continuous l := continuous_subtype_val.subtype_mk _
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have he := eventually_eq_of_compact_lifts F hF
    (fun q x => L.lift (l q,x)) (fun q x => K.lift (k q,x))
    (L.continuous_lift.comp ((hl.comp continuous_fst).prodMk continuous_snd))
    (K.continuous_lift.comp ((hk.comp continuous_fst).prodMk continuous_snd)) p
    (fun x => (L.base_lift x).trans (K.base_lift x).symm)
    (fun q x => (L.physical (l q,x)).trans (K.physical (k q,x)).symm)
  change {q : S | ∀ x, L.lift (l q,x) = K.lift (k q,x)} ∈ 𝓝 p at he
  dsimp only [p] at he
  rw [nhds_subtype_eq_comap] at he
  obtain ⟨V,hV,hVe⟩ := Filter.mem_comap.mp he
  have hS : S ∈ 𝓝 base :=
    (L.open_maps.inter K.open_maps).mem_nhds ⟨L.base_mem,K.base_mem⟩
  obtain ⟨O,hOV,hOo,hbase⟩ := mem_nhds_iff.mp (inter_mem hV hS)
  refine ⟨O,hOo,hbase,fun q hq => (hOV hq).2,?_⟩
  intro q hq hL hK
  ext x
  exact hVe (show (⟨q,hL,hK⟩ : S) ∈ Subtype.val ⁻¹' V from (hOV hq).1) x

end NearbyMapLift
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.eventually_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.eventually_comp_eq_of_compact_lifts,
      ``ExtendibilityPaper.Geometry.NearbyMapLift.exists_open_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
