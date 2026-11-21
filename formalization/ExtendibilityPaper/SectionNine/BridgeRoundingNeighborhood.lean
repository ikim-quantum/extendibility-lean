import ExtendibilityPaper.SectionNine.BridgeCompactMaterialLift
import Mathlib.Topology.MetricSpace.Thickening

/-! # Thickening the part of a placed compact body where rounding takes place

The physical map on the unrounded body may have distant self-intersections.
At the compact rim it extends to actual locally injective ambient charts.
A positive neighborhood of the rim can then be added to the original
body while the entire resulting material placement stays injective. -/
noncomputable section
open Set Metric Filter Function Topology
namespace ExtendibilityPaper.SectionNine.GlobalSeed
variable {P Q V : Type*} [MetricSpace P] [TopologicalSpace Q] [T2Space Q] [MetricSpace V]

private theorem local_physical_on_union {K B : Set P} (clB : IsClosed B) (φ : P → V)
    (cK : Continuous (fun x : K => φ x.val)) (iK : IsLocallyInjective (fun x : K => φ x.val))
    (localB : ∀ x∈B, ∃ O : Set P, IsOpen O ∧ x∈O ∧ ContinuousOn φ O ∧ InjOn φ O) :
    Continuous (fun x : ↥(K∪B) => φ x.val) ∧ IsLocallyInjective (fun x : ↥(K∪B) => φ x.val) := by
  let X := ↥(K∪B)
  have charts (x : X) : ∃ U : Set X, IsOpen U ∧ x∈U ∧
      ContinuousOn (fun y : X => φ y.val) U ∧ InjOn (fun y : X => φ y.val) U := by
    by_cases hb : x.val∈B
    · obtain ⟨O,op,hit,cont,inj⟩ := localB x.val hb
      exact ⟨Subtype.val ⁻¹' O,op.preimage continuous_subtype_val,hit,
        cont.comp continuous_subtype_val.continuousOn (fun _ h => h),
        fun _ hx _ hy eq => Subtype.ext (inj hx hy eq)⟩
    · have hk : x.val∈K := x.property.resolve_right hb
      obtain ⟨T,opT,atX,one⟩ := iK ⟨x.val,hk⟩
      obtain ⟨O,op,rfl⟩ := isOpen_induced_iff.mp opT
      let U : Set X := Subtype.val ⁻¹' (O∩Bᶜ)
      have toK (y : X) (hy : y∈U) : y.val∈K := y.property.resolve_right hy.2
      let restrict (y : U) : K := ⟨y.val.val,toK y.val y.property⟩
      have cr : Continuous restrict := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      refine ⟨U,(op.inter clB.isOpen_compl).preimage continuous_subtype_val,⟨atX,hb⟩,
        continuousOn_iff_continuous_restrict.mpr (cK.comp cr),?_⟩
      intro y hy z hz eq
      have same := one (x₁:=⟨y.val,toK y hy⟩) (x₂:=⟨z.val,toK z hz⟩) hy.1 hz.1 eq
      exact Subtype.ext (congrArg (fun u : K => u.val) same)
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,op,h,c,_⟩ := charts x
    exact (c x h).continuousAt (op.mem_nhds h)
  · intro x
    obtain ⟨U,op,h,_,inj⟩ := charts x
    exact ⟨U,op,h,inj⟩

theorem thicken_compact_material_rim {K D : Set P} (compactK : IsCompact K) (compactD : IsCompact D)
    (inBody : D⊆K) (φ : P → V) (π : Q → V) (cπ : Continuous π) (lπ : IsLocallyInjective π)
    (f : K → Q) (cf : Continuous f) (fi : Injective f) (pos : ∀ x, π (f x)=φ x.val)
    (charts : ∀ x∈D, ∃ O : Set P, IsOpen O ∧ x∈O ∧ ContinuousOn φ O ∧ InjOn φ O)
    (buffer : ∀ x : K, ∃ η : ℝ, ∃ hη : 0<η, ∃ s : C(closedBall (φ x.val) η,Q),
      (∀ v, π (s v)=v.val) ∧ s ⟨φ x.val,mem_closedBall_self hη.le⟩=f x) :
    ∃ (O : Set P) (g : ↥(K∪O) → Q), IsOpen O ∧ D⊆O ∧ Continuous g ∧ Injective g ∧
      (∀ z, π (g z)=φ z.val) ∧ ∀ x : K, g ⟨x.val,Or.inl x.property⟩=f x := by
  let D' := {x : P | ∃ U : Set P, IsOpen U ∧ x∈U ∧ ContinuousOn φ U ∧ InjOn φ U}
  have opD : IsOpen D' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U,op,h,c,inj⟩
    exact mem_of_superset (op.mem_nhds h) (fun y hy => ⟨U,op,hy,c,inj⟩)
  obtain ⟨η,hη,allowed⟩ := compactD.exists_cthickening_subset_open opD charts
  let B := cthickening η D
  let X := ↥(K∪B)
  let phys (x : X) := φ x.val
  have onK : (fun x : K => φ x.val)=π ∘ f := funext (fun x => (pos x).symm)
  obtain ⟨cφ,lφ⟩ := local_physical_on_union (K:=K) (B:=B) isClosed_cthickening φ
    (onK ▸ cπ.comp cf) (onK ▸ lπ.comp_right cf fi) allowed
  let core : Set X := Subtype.val ⁻¹' K
  let insert (x : K) : X := ⟨x.val,Or.inl x.property⟩
  have ci : Continuous insert := continuous_subtype_val.subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp compactK
  have image : range insert=core := by
    ext z
    exact ⟨fun ⟨x,h⟩ => h ▸ x.property,fun h => ⟨⟨z.val,h⟩,Subtype.ext rfl⟩⟩
  have compact : IsCompact core := image ▸ isCompact_range ci
  let project (x : core) : K := ⟨x.val.val,x.property⟩
  have cp : Continuous project := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ip : Injective project := fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun u : K => u.val) eq))
  have germs (x : core) : ∃ (U : Set X) (hx : x.val∈U), IsOpen U ∧
      ∃ s : U → Q, Continuous s ∧ (∀ y, π (s y)=phys y.val) ∧ s ⟨_,hx⟩=f (project x) := by
    obtain ⟨r,hr,s,sec,mid⟩ := buffer (project x)
    let U : Set X := phys ⁻¹' ball (phys x.val) r
    let arg (y : U) : closedBall (phys x.val) r := ⟨phys y.val,ball_subset_closedBall y.property⟩
    exact ⟨U,mem_ball_self hr,isOpen_ball.preimage cφ,s ∘ arg,
      s.continuous.comp ((cφ.comp continuous_subtype_val).subtype_mk _),fun y => sec _,mid⟩
  obtain ⟨W,inc,place,openW,cont,one,physical,initial⟩ := extend_compact_material_placement
    phys π lφ lπ compact (f ∘ project) (cf.comp cp) (fi.comp ip) (fun x => pos (project x)) germs
  obtain ⟨T,op,eq⟩ := isOpen_induced_iff.mp openW
  let O := T∩thickening η D
  have incD : D⊆O := by
    intro x hx
    have hit := inc (show insert ⟨x,inBody hx⟩∈core from inBody hx)
    rw [←eq] at hit
    exact ⟨hit,self_subset_thickening hη D hx⟩
  have into (x : ↥(K∪O)) : x.val∈K∪B := x.property.imp_right (fun h => thickening_subset_cthickening _ _ h.2)
  let embed (x : ↥(K∪O)) : X := ⟨x.val,into x⟩
  have inW (x : ↥(K∪O)) : embed x∈W := by
    rcases x.property with h|h
    · exact inc h
    · rw [←eq]; exact h.1
  let coord (x : ↥(K∪O)) : W := ⟨embed x,inW x⟩
  have cc : Continuous coord := (continuous_subtype_val.subtype_mk (p:=fun x => x∈K∪B) into).subtype_mk _
  exact ⟨O,place ∘ coord,op.inter isOpen_thickening,incD,cont.comp cc,
    one.comp (fun _ _ he => Subtype.ext (congrArg (fun z : W => z.val.val) he)),
    fun z => physical _,fun x => initial ⟨insert x,x.property⟩⟩

end ExtendibilityPaper.SectionNine.GlobalSeed
#print axioms ExtendibilityPaper.SectionNine.GlobalSeed.thicken_compact_material_rim
