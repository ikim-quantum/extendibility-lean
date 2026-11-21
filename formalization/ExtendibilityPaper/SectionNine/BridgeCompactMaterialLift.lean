import ExtendibilityPaper.Geometry.CompactEmbeddedNeighborhood

/-! # Extending a compact material placement over a rounding neighborhood

Work in the space of pairs with the same physical position. Its two
projections are locally injective. On the graph of the original placement
they are both injective, so compactness gives one neighborhood where both
are injective. The local extensions through the graph then agree there,
and no new material identifications occur. -/
noncomputable section
open Set Filter Function Topology
namespace ExtendibilityPaper.SectionNine.GlobalSeed
open Geometry
variable {X Q V : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Q] [T2Space Q] [TopologicalSpace V]

/-- Local lifts need only be supplied one at a time through the selected
sheet. Compactness provides a single injective extension of the placement
to an open neighborhood of the original material. -/
theorem extend_compact_material_placement (φ : X → V) (π : Q → V)
    (localφ : IsLocallyInjective φ) (localπ : IsLocallyInjective π)
    {K : Set X} (hK : IsCompact K) (f : K → Q) (cf : Continuous f) (fi : Injective f)
    (position : ∀ x, π (f x)=φ x.val)
    (germs : ∀ x : K, ∃ (O : Set X) (hx : x.val∈O), IsOpen O ∧
      ∃ s : O → Q, Continuous s ∧ (∀ y, π (s y)=φ y.val) ∧ s ⟨_,hx⟩=f x) :
    ∃ (W : Set X) (inc : K⊆W) (place : W → Q), IsOpen W ∧ Continuous place ∧ Injective place ∧
      (∀ x, π (place x)=φ x.val) ∧ ∀ x : K, place ⟨x.val,inc x.property⟩=f x := by
  let Z := {z : X×Q | π z.2=φ z.1}
  let left (z : Z) := z.val.1
  let right (z : Z) := z.val.2
  have cL : Continuous left := continuous_fst.comp continuous_subtype_val
  have cR : Continuous right := continuous_snd.comp continuous_subtype_val
  have lL : IsLocallyInjective left := by
    intro z
    obtain ⟨U,op,atZ,inj⟩ := localπ (right z)
    refine ⟨right ⁻¹' U,op.preimage cR,atZ,?_⟩
    intro x hx y hy eq
    exact Subtype.ext (Prod.ext eq (inj hx hy (x.property.trans ((congrArg φ eq).trans y.property.symm))))
  have lR : IsLocallyInjective right := by
    intro z
    obtain ⟨U,op,atZ,inj⟩ := localφ (left z)
    refine ⟨left ⁻¹' U,op.preimage cL,atZ,?_⟩
    intro x hx y hy eq
    exact Subtype.ext (Prod.ext (inj hx hy (x.property.symm.trans ((congrArg π eq).trans y.property))) eq)
  let graph (x : K) : Z := ⟨(x.val,f x),position x⟩
  have cg : Continuous graph := (continuous_subtype_val.prodMk cf).subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have injectL : InjOn left (range graph) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    exact congrArg graph (Subtype.ext eq)
  have injectR : InjOn right (range graph) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    exact congrArg graph (fi eq)
  obtain ⟨U,opU,incU,one⟩ := exists_open_injective_neighborhood cL lL (isCompact_range cg) injectL
  obtain ⟨H,opH,incH,two⟩ := exists_open_injective_neighborhood cR lR (isCompact_range cg) injectR
  let B := U∩H
  have inB (x : K) : graph x∈B := ⟨incU (mem_range_self x),incH (mem_range_self x)⟩
  have shrink (x : K) : ∃ (D : Set X) (mem : x.val∈D), IsOpen D ∧
      ∃ s : D → Z, Continuous s ∧ (∀ y, left (s y)=y.val ∧ s y∈B) ∧ s ⟨_,mem⟩=graph x := by
    obtain ⟨O,hx,op,s,cs,ps,base⟩ := germs x
    let g (y : O) : Z := ⟨(y.val,s y),ps y⟩
    have cont : Continuous g := (continuous_subtype_val.prodMk cs).subtype_mk _
    have atX : g ⟨_,hx⟩=graph x := Subtype.ext (Prod.ext rfl base)
    let D := Subtype.val '' (g ⁻¹' B)
    have opD : IsOpen D := op.isOpenMap_subtype_val _ ((opU.inter opH).preimage cont)
    have mem : x.val∈D := ⟨⟨_,hx⟩,show g ⟨_,hx⟩∈B from atX.symm ▸ inB x,rfl⟩
    have sub : D⊆O := by rintro _ ⟨y,_,rfl⟩; exact y.property
    let embed (y : D) : O := ⟨y.val,sub y.property⟩
    refine ⟨D,mem,opD,g ∘ embed,cont.comp (continuous_subtype_val.subtype_mk _),?_,atX⟩
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  choose D hit op s cont lift base using shrink
  let W := ⋃ x : K, D x
  have inc : K⊆W := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit _⟩
  have cover (y : W) : ∃ x : K, y.val∈D x := mem_iUnion.mp y.property
  choose select selected using cover
  let sectionMap (y : W) := s (select y) ⟨_,selected y⟩
  have props (y : W) : left (sectionMap y)=y.val ∧ sectionMap y∈B := lift _ _
  have agrees (y : W) (x : K) (hx : y.val∈D x) : sectionMap y=s x ⟨_,hx⟩ :=
    one (props y).2.1 (lift _ _).2.1 ((props y).1.trans (lift x ⟨_,hx⟩).1.symm)
  have csec : Continuous sectionMap := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let i := select y
    let E : Set W := Subtype.val ⁻¹' D i
    have hy : y∈E := selected y
    have openE : IsOpen E := (op i).preimage continuous_subtype_val
    apply ContinuousWithinAt.continuousAt _ (openE.mem_nhds hy)
    apply ContinuousOn.continuousWithinAt (s:=E) _ hy
    apply continuousOn_iff_continuous_restrict.mpr
    let index (z : E) : D i := ⟨z.val.val,z.property⟩
    have ci : Continuous index := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact ((cont i).comp ci).congr (fun z => (agrees z.val i z.property).symm)
  refine ⟨W,inc,right ∘ sectionMap,isOpen_iUnion op,cR.comp csec,?_,?_,?_⟩
  · intro x y eq
    have same := two (props x).2.2 (props y).2.2 eq
    exact Subtype.ext ((props x).1.symm.trans ((congrArg left same).trans (props y).1))
  · intro x
    exact (sectionMap x).property.trans (congrArg φ (props x).1)
  · intro x
    exact congrArg right ((agrees ⟨x.val,inc x.property⟩ x (hit x)).trans (base x))

end ExtendibilityPaper.SectionNine.GlobalSeed
#print axioms ExtendibilityPaper.SectionNine.GlobalSeed.extend_compact_material_placement
