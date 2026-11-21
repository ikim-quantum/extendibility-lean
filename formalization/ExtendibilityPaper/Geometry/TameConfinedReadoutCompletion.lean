import ExtendibilityPaper.Geometry.TameRelativeConfinedDilation
import ExtendibilityPaper.Geometry.TameParameterCollar

/-!
# Completed readouts under componentwise confined dilation

Divide only the added collar depths on the expanding components. This
constructs a closed embedding of the entire completion into its original
width, fixes every original source occurrence, and exactly conjugates the
completed physical map through the actual confined ambient diffeomorphism.
The outward-strip hypotheses are literal metric bounds, distinct from the
inward-strip bounds which construct the tame path.
-/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry
namespace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (b : SmoothBoundary d M N) (K : Set N) {s : ℝ} (hs : 1≤s) (a : ℝ)

/-- Contract the signed closed outer interval without changing its endpoint. -/
def contractDepth (t : Icc (-a) 0) : Icc (-a) 0 :=
  ⟨t.val/s,by
    have hp : 0<s := zero_lt_one.trans_le hs
    constructor
    · apply (le_div_iff₀ hp).mpr
      have ha : 0≤a := by linarith [t.property.1,t.property.2]
      nlinarith [t.property.1,mul_le_mul_of_nonneg_left hs ha]
    · exact div_nonpos_of_nonpos_of_nonneg t.property.2 hp.le⟩

/-- Only the added depths change. Original source labels are untouched. -/
def contractOuter : Completion b a→Completion b a := fun z=>
  ⟨(z.val.1,if z.val.1∈b.inclusion '' K then z.val.2/s else z.val.2),by
    rcases z.property with hz | ⟨hn,ht⟩
    · exact Or.inl (by simp [hz])
    · refine Or.inr ⟨hn,?_⟩
      split_ifs
      · exact (contractDepth hs a ⟨z.val.2,ht⟩).property
      · exact ht⟩

@[simp] theorem contractOuter_original (x:M) :
    contractOuter b K hs a (original b a x)=original b a x := by
  apply Subtype.ext
  simp [contractOuter,original]

@[simp] theorem contractOuter_outer (z:N×Icc (-a) 0) :
    contractOuter b K hs a (outer b a z)=
      outer b a (z.1,if z.1∈K then contractDepth hs a z.2 else z.2) := by
  have hi : b.inclusion z.1∈b.inclusion '' K ↔ z.1∈K := b.embedding.injective.mem_set_image
  apply Subtype.ext
  simp only [contractOuter,outer,hi]
  split_ifs <;> rfl

/-- The contraction retains distinct immersed source occurrences. -/
theorem contractOuter_injective : Function.Injective (contractOuter b K hs a) := by
  intro x y h
  have hfst : x.val.1=y.val.1 := congrArg (fun z=>z.val.1) h
  have hsnd := congrArg (fun z=>z.val.2) h
  change (if x.val.1∈b.inclusion '' K then x.val.2/s else x.val.2)=
    (if y.val.1∈b.inclusion '' K then y.val.2/s else y.val.2) at hsnd
  rw [hfst] at hsnd
  apply Subtype.ext
  refine Prod.ext hfst ?_
  split_ifs at hsnd with hn
  · exact (div_left_inj' (zero_lt_one.trans_le hs).ne').mp hsnd
  · exact hsnd

/-- The host part used by native readouts consists of original points and
outer strips from the components kept fixed. The contraction fixes it. -/
theorem contractOuter_eq_self (z:Completion b a)
    (hz : z.val.2=0 ∨ z.val.1∈b.inclusion '' Kᶜ) :
    contractOuter b K hs a z=z := by
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  change (if z.val.1∈b.inclusion '' K then z.val.2/s else z.val.2)=z.val.2
  rcases hz with hz | ⟨n,hn,he⟩
  · simp [hz]
  · have hn' : z.val.1∉b.inclusion '' K := by
      rw [←he,b.embedding.injective.mem_set_image]
      exact hn
    rw [ite_eq_right hn']

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- The seam continuity is proved using the actual completion's attachment
 topology, rather than an extension of the component indicator to M. -/
theorem continuous_contractOuter (hK:IsClopen K) : Continuous (contractOuter b K hs a) := by
  apply (continuous_iff_on_pieces b a _).mpr
  constructor
  · simpa only [Function.comp_def,contractOuter_original] using continuous_original b a
  · have ht : Continuous (fun z:N×Icc (-a) 0=>
        if z.1∈K then contractDepth hs a z.2 else z.2) := by
      apply Continuous.if
      · intro z hz
        have hU := (hK.preimage (continuous_fst : Continuous (Prod.fst : N×Icc (-a) 0→N))).frontier_eq
        change z∈frontier (Prod.fst ⁻¹' K : Set (N×Icc (-a) 0)) at hz
        rw [hU] at hz
        exact False.elim hz
      · exact ((continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : N×Icc (-a) 0→Icc (-a) 0))).div_const s).subtype_mk _
      · exact continuous_snd
    simpa only [Function.comp_def,contractOuter_outer] using
      (continuous_outer b a).comp (continuous_fst.prodMk ht)

theorem contractOuter_isClosedEmbedding (hK:IsClopen K) :
    IsClosedEmbedding (contractOuter b K hs a) :=
  (continuous_contractOuter b K hs a hK).isClosedEmbedding (contractOuter_injective b K hs a)

end WorkingCollar
namespace TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) (K : Set N) (c : Ambient d) (A s a : ℝ)

/-- Literal placement of the entire added outer strip, including its closed
outer endpoint, in the affine core or the fixed exterior respectively. -/
def ConfinedOuterPlacement : Prop :=
  ∀n t, t∈Icc (-a) 0 →
    (n∈K → dist (p.f.map (b.inclusion n)-t • p.normal.map n) c≤A) ∧
    (n∉K → 2*(s*A)≤dist (p.f.map (b.inclusion n)-t • p.normal.map n) c)

/-- Boundary clearance by the completion width gives the entire outward
strip placement by the triangle inequality and the actual unit normal. -/
theorem confinedOuterPlacement_of_boundary_clearance
    (hinner : ∀n∈K,dist (p.f.map (b.inclusion n)) c+a≤A)
    (houter : ∀n∉K,2*(s*A)+a≤dist (p.f.map (b.inclusion n)) c) :
    p.ConfinedOuterPlacement K c A s a := by
  intro n t ht
  have htAbs : |t|≤a := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
  have hd : dist (p.f.map (b.inclusion n)-t • p.normal.map n)
      (p.f.map (b.inclusion n))≤a := by
    rw [dist_eq_norm]
    have he : p.f.map (b.inclusion n)-t • p.normal.map n-p.f.map (b.inclusion n)=
        -(t • p.normal.map n) := by abel
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,p.normal.norm_one,mul_one]
    exact htAbs
  constructor
  · intro hn
    exact (dist_triangle _ _ _).trans (by linarith [hinner n hn])
  · intro hn
    have hh := dist_triangle (p.f.map (b.inclusion n))
      (p.f.map (b.inclusion n)-t • p.normal.map n) c
    rw [dist_comm (p.f.map (b.inclusion n))
      (p.f.map (b.inclusion n)-t • p.normal.map n)] at hh
    linarith [houter n hn]

variable {A s a} (hA:0<A) (hs:1≤s)
  (hplace:p.ConfinedCollarPlacement K c A s) (hK:IsClopen K)
  (hout:p.ConfinedOuterPlacement K c A s a)

include hout in
/-- Exact affine identity on the contracted outer parameter, derived from
metric placement and the literal formula for confined dilation. -/
theorem confined_outerFormula (u:ℝ) (n:N) (t:Icc (-a) 0) :
    ConfinedDilation.isotopy c hA hs u
      (p.f.map (b.inclusion n)-
        (if n∈K then t.val/ConfinedDilation.expansion s u else t.val) • p.normal.map n)=
      ConfinedDilation.isotopy c hA hs u (p.f.map (b.inclusion n))-
        t.val • p.normal.map n := by
  have hexp := ConfinedDilation.one_le_expansion hs u
  have hexppos : 0<ConfinedDilation.expansion s u := zero_lt_one.trans_le hexp
  have hzero : (0:ℝ)∈Icc (-a) 0 := ⟨by linarith [t.property.1,t.property.2],le_rfl⟩
  have hz := hout n 0 hzero
  simp only [zero_smul,sub_zero] at hz
  by_cases hn:n∈K
  · have ht := (contractDepth hexp a t).property
    have hh := (hout n (t.val/ConfinedDilation.expansion s u) ht).1 hn
    rw [ite_eq_left hn,ConfinedDilation.isotopy_core c hA hs u hh,
      ConfinedDilation.isotopy_core c hA hs u (hz.1 hn)]
    have hmul : ConfinedDilation.expansion s u*(t.val/ConfinedDilation.expansion s u)=t.val := by
      field_simp [hexppos.ne']
    simp only [smul_sub,smul_smul,hmul]
    abel
  · rw [ite_eq_right hn,ConfinedDilation.isotopy_exterior c hA hs u ((hout n t t.property).2 hn),
      ConfinedDilation.isotopy_exterior c hA hs u (hz.2 hn)]

include hout in
/-- The canonical completed physical map is conjugated by depth contraction
on the expanding components. This includes the original seam exactly. -/
theorem confinedDilationAt_completedMap (u:ℝ) (z:Completion b a) :
    (p.confinedDilationAt K c hA hs hplace hK u).completedMap a z=
      ConfinedDilation.isotopy c hA hs u
        (p.completedMap a (contractOuter b K (ConfinedDilation.one_le_expansion hs u) a z)) := by
  obtain ⟨z,rfl⟩ := cover_surjective b a z
  cases z with
  | inl x =>
    simp only [cover,Sum.elim_inl,contractOuter_original,completedMap_original,confinedDilationAt_map]
  | inr z =>
    simp only [cover,Sum.elim_inr,contractOuter_outer,completedMap_outer,confinedDilationAt_map,
      confinedDilationAt_normal]
    have hh := p.confined_outerFormula K c hA hs hout u z.1 z.2
    split_ifs with hn
    · simpa only [ite_eq_left hn,contractDepth] using hh.symm
    · simpa only [ite_eq_right hn] using hh.symm

end TameParameterSpace.Point

namespace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {a s:ℝ}

/-- The whole completed readout is placed through its already constructed
native inclusion after contracting only its expanding exterior strip. -/
def confinedReadoutIntoCompletion (e:Completion b' a→Completion b a)
    (K:Set N') (hs:1≤s) : Completion b' a→Completion b a :=
  e ∘ contractOuter b' K hs a

@[simp] theorem confinedReadoutIntoCompletion_original
    (e:Completion b' a→Completion b a) (K:Set N') (hs:1≤s) (x:M') :
    confinedReadoutIntoCompletion e K hs (original b' a x)=e (original b' a x) := by
  simp only [confinedReadoutIntoCompletion,Function.comp_apply,contractOuter_original]

/-- Every original native occurrence, including a full fixed source collar,
is retained exactly when the original inclusion has that occurrence formula. -/
theorem confinedReadoutIntoCompletion_original_occurrence
    (e:Completion b' a→Completion b a) (K:Set N') (hs:1≤s)
    (i:M'→M) (hi:∀x,e (original b' a x)=original b a (i x)) (x:M') :
    confinedReadoutIntoCompletion e K hs (original b' a x)=original b a (i x) := by
  rw [confinedReadoutIntoCompletion_original,hi]

variable [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M'] [T2Space M']

theorem confinedReadoutIntoCompletion_isClosedEmbedding
    (e:Completion b' a→Completion b a) (he:IsClosedEmbedding e)
    (K:Set N') (hK:IsClopen K) (hs:1≤s) :
    IsClosedEmbedding (confinedReadoutIntoCompletion e K hs) :=
  he.comp (contractOuter_isClosedEmbedding b' K hs a hK)

end WorkingCollar

namespace TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R R' A s a:ℝ}
variable (p:Point b R) (q:Point b' R') (K:Set N) (K':Set N') (c:Ambient d)
  (hA:0<A) (hs:1≤s)
  (hp:p.ConfinedCollarPlacement K c A s) (hK:IsClopen K)
  (hq:q.ConfinedCollarPlacement K' c A s) (hK':IsClopen K')
  (hpout:p.ConfinedOuterPlacement K c A s a)
  (hqout:q.ConfinedOuterPlacement K' c A s a)

include hpout hqout in
/-- Transfer of the actual full completed readout. The host inclusion uses
only original host points and its fixed outer components, as for the native
readouts. No injectivity of the host's physical map is needed. -/
theorem confinedReadoutIntoCompletion_physical
    (e:Completion b' a→Completion b a)
    (he:∀z,p.completedMap a (e z)=q.completedMap a z)
    (hfixed:∀z,(e z).val.2=0 ∨ (e z).val.1∈b.inclusion '' Kᶜ)
    (u:ℝ) (z:Completion b' a) :
    (p.confinedDilationAt K c hA hs hp hK u).completedMap a
      (confinedReadoutIntoCompletion e K' (ConfinedDilation.one_le_expansion hs u) z)=
        (q.confinedDilationAt K' c hA hs hq hK' u).completedMap a z := by
  rw [confinedReadoutIntoCompletion,Function.comp_apply,
    p.confinedDilationAt_completedMap K c hA hs hp hK hpout]
  rw [contractOuter_eq_self b K (ConfinedDilation.one_le_expansion hs u) a _ (hfixed _),he]
  exact (q.confinedDilationAt_completedMap K' c hA hs hq hK' hqout u z).symm

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractDepth,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter_eq_self,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_contractOuter,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contractOuter_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedOuterPlacement_of_boundary_clearance,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confined_outerFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_completedMap,
      ``ExtendibilityPaper.Geometry.WorkingCollar.confinedReadoutIntoCompletion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.confinedReadoutIntoCompletion_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.confinedReadoutIntoCompletion_original_occurrence,
      ``ExtendibilityPaper.Geometry.WorkingCollar.confinedReadoutIntoCompletion_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedReadoutIntoCompletion_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
