import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! # One injective strip for a compact family of tubes

Compactness promotes actual local injectivity along the zero section to one
positive strip width. Only the zero section needs continuity and local
injectivity. The parameter set may be a compact subset of a larger space.
The slice corollary applies to the actual parameter-retaining total map;
it does not assume a family of injective strips in advance.
-/
open Set Filter Metric Topology

namespace ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity

variable {P N Y : Type*} [TopologicalSpace P] [TopologicalSpace N]
  [CompactSpace N] [TopologicalSpace Y] [T2Space Y]

/-- One positive strip follows from injectivity of the compact zero section
and local injectivity of the actual total map at that section. -/
theorem exists_uniform_strip {K : Set P} (hK : IsCompact K)
    {F : (P×N)×ℝ → Y}
    (hF : ∀p∈K, ∀n, ContinuousAt F ((p,n),0))
    (hzero : InjOn F ((K ×ˢ univ) ×ˢ ({0}:Set ℝ)))
    (hlocal : ∀p∈K, ∀n, ∃V∈𝓝 ((p,n),0), InjOn F V) :
    ∃r : ℝ, 0<r ∧ InjOn F ((K ×ˢ univ) ×ˢ Ioo (-r) r) := by
  have hbase : IsCompact (K ×ˢ (univ:Set N)) := hK.prod isCompact_univ
  obtain ⟨U,hU,hzeroU,hUinj⟩ := hzero.exists_isOpen_superset
    (hbase.prod isCompact_singleton)
    (by
      rintro ⟨⟨p,n⟩,t⟩ ⟨⟨hp,_⟩,ht⟩
      have ht0 : t=0 := ht
      subst t
      exact hF p hp n)
    (by
      rintro ⟨⟨p,n⟩,t⟩ ⟨⟨hp,_⟩,ht⟩
      have ht0 : t=0 := ht
      subst t
      exact hlocal p hp n)
  obtain ⟨V,T,hV,hT,hbaseV,hzeroT,hVT⟩ :=
    generalized_tube_lemma hbase isCompact_singleton hU hzeroU
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hzeroT (mem_singleton (0:ℝ))))
  refine ⟨r,hr,hUinj.mono ?_⟩
  rintro ⟨pn,t⟩ ⟨hpn,ht⟩
  exact hVT ⟨hbaseV hpn,hrT (by
    simpa only [mem_ball,Real.dist_eq,sub_zero] using abs_lt.mpr ht)⟩

/-- A prescribed positive upper bound may be retained while choosing the
common width. -/
theorem exists_uniform_strip_le {K : Set P} (hK : IsCompact K)
    {F : (P×N)×ℝ → Y}
    (hF : ∀p∈K, ∀n, ContinuousAt F ((p,n),0))
    (hzero : InjOn F ((K ×ˢ univ) ×ˢ ({0}:Set ℝ)))
    (hlocal : ∀p∈K, ∀n, ∃V∈𝓝 ((p,n),0), InjOn F V)
    {ε : ℝ} (hε : 0<ε) :
    ∃r : ℝ, 0<r ∧ r≤ε ∧ InjOn F ((K ×ˢ univ) ×ˢ Ioo (-r) r) := by
  obtain ⟨r,hr,hi⟩ := exists_uniform_strip hK hF hzero hlocal
  refine ⟨min r ε,lt_min hr hε,min_le_right _ _,hi.mono ?_⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left r ε)) hx.2.1,
    lt_of_lt_of_le hx.2.2 (min_le_left r ε)⟩

/-- Retaining the parameter prevents points in different family members
from being silently identified. -/
def totalMap (tube : P→N×ℝ→Y) (z : (P×N)×ℝ) : P×Y :=
  (z.1.1,tube z.1.1 (z.1.2,z.2))

variable [T2Space P]

omit [TopologicalSpace P] [TopologicalSpace N] [CompactSpace N]
  [TopologicalSpace Y] [T2Space Y] [T2Space P] in
/-- Per-slice zero-section injectivity supplies injectivity of the actual
parameter-retaining zero section. -/
theorem totalMap_injOn_zero {K : Set P} {tube : P→N×ℝ→Y}
    (hzero : ∀p∈K, Function.Injective (fun n => tube p (n,0))) :
    InjOn (totalMap tube) ((K ×ˢ univ) ×ˢ ({0}:Set ℝ)) := by
  rintro ⟨⟨p,n⟩,t⟩ ⟨⟨hp,_⟩,ht⟩ ⟨⟨q,m⟩,u⟩ ⟨_,hu⟩ he
  have ht0 : t=0 := ht
  have hu0 : u=0 := hu
  subst t
  subst u
  have hpq : p=q := congrArg Prod.fst he
  subst q
  have hnm : n=m := hzero p hp (congrArg Prod.snd he)
  subst m
  rfl

/-- A single positive width works for the total map and every actual tube
slice over the compact parameter set. -/
theorem exists_uniform_slice_strip {K : Set P} (hK : IsCompact K)
    (tube : P→N×ℝ→Y)
    (hF : ∀p∈K, ∀n, ContinuousAt (totalMap tube) ((p,n),0))
    (hzero : ∀p∈K, Function.Injective (fun n => tube p (n,0)))
    (hlocal : ∀p∈K, ∀n, ∃V∈𝓝 ((p,n),0), InjOn (totalMap tube) V) :
    ∃r : ℝ, 0<r ∧ InjOn (totalMap tube) ((K ×ˢ univ) ×ˢ Ioo (-r) r) ∧
      ∀p∈K, InjOn (tube p) (univ ×ˢ Ioo (-r) r) := by
  obtain ⟨r,hr,hi⟩ := exists_uniform_strip hK hF (totalMap_injOn_zero hzero) hlocal
  refine ⟨r,hr,hi,?_⟩
  intro p hp x hx y hy hxy
  have he : ((p,x.1),x.2)=((p,y.1),y.2) :=
    hi ⟨⟨hp,mem_univ _⟩,hx.2⟩ ⟨⟨hp,mem_univ _⟩,hy.2⟩ (Prod.ext rfl hxy)
  exact Prod.ext (congrArg (fun z : (P×N)×ℝ => z.1.2) he)
    (congrArg (fun z : (P×N)×ℝ => z.2) he)

end ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_strip,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_strip_le,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.totalMap_injOn_zero,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_slice_strip] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
