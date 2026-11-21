import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportDepth
import ExtendibilityPaper.SectionNine.FiberCollarLift
import ExtendibilityPaper.Geometry.SelectedWitness
import Mathlib.Topology.Order.ProjIcc

/-! Equal-width completed inclusions for genuine moving occurrences and
preservation of every strict exterior witness width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}

/-- The actual host collar depth of every lifted material occurrence is at
most its original exterior normal depth. -/
theorem lift_height (p : Point b R) (q : Point bH R) {a w : ℝ}
    (ha : 0≤a) (haR : a<R) (hw : 0≤w)
    (J : Completion b w → Completion bH a) (hJ : Continuous J)
    (hf : ∀ z, q.completedMap a (J z)=p.completedMap w z)
    (h₀ : ∀ x, (J (original b w x)).val.2=0) (z : Completion b w) :
    z.val.2 ≤ (J z).val.2 := by
  obtain ⟨s,rfl⟩ := cover_surjective b w z
  cases s with
  | inl x => exact (h₀ x).ge
  | inr e =>
    let τ (s : ℝ) := projIcc (-w) 0 (neg_nonpos.mpr hw) (-s)
    let c (s : ℝ) := J (outer b w (e.1,τ s))
    have hc : Continuous c := hJ.comp ((continuous_outer b w).comp
      (continuous_const.prodMk (continuous_projIcc.comp continuous_id.neg)))
    have h0 : τ 0 = ⟨0,neg_nonpos.mpr hw,le_rfl⟩ := Subtype.ext (by
      simp only [τ,neg_zero]
      rw [projIcc_of_mem _ (show (0:ℝ)∈Icc (-w) 0 from ⟨neg_nonpos.mpr hw,le_rfl⟩)])
    have hc₀ : (c 0).val.2=0 := by
      dsimp only [c]
      rw [h0,outer_zero b w hw]; exact h₀ _
    have hp (s : ℝ) (hs : s ∈ Icc 0 (-e.2.val)) : (τ s).val = -s := by
      have hsw : s≤w := hs.2.trans (neg_le.mp e.2.property.1)
      exact congrArg Subtype.val (projIcc_of_mem _ ⟨neg_le_neg hsw,neg_nonpos.mpr hs.1⟩)
    have hL := completed_line_height q ha haR (neg_nonneg.mpr e.2.property.2) c hc hc₀
      (p.f.map (b.inclusion e.1)) (p.normal.map e.1) (p.normal.norm_one e.1).le (by
        intro t ht
        rw [show c t = J (outer b w (e.1,τ t)) from rfl,hf,p.completedMap_outer,hp t ht,neg_smul,sub_neg_eq_add])
    have hEnd : τ (-e.2.val)=e.2 := Subtype.ext (by
      rw [hp _ ⟨neg_nonneg.mpr e.2.property.2,le_rfl⟩,neg_neg])
    change -((J (outer b w (e.1,τ (-e.2.val)))).val.2) ≤ -e.2.val at hL
    rw [hEnd] at hL
    exact neg_le_neg_iff.mp hL

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- A compact moving material inclusion into an immersed host extends to
closed inclusions at equal working widths uniformly over time. The host
witness at every smaller positive strict depth contains the source witness. -/
theorem exists_equal_width_occurrence (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hphys : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    (hi : ∀ t, Function.Injective (p t).f.map) (hR : 0<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ w, 0≤w → w≤ε →
      ∃ J : C(P × Completion b w,Completion bH w),
        (∀ t, IsClosedEmbedding (fun z => J (t,z))) ∧
        (∀ t z, (q t).completedMap w (J (t,z))=(p t).completedMap w z) ∧
        (∀ t x, J (t,original b w x)=original bH w (j (t,x))) ∧
        ∀ t k, (fun z => J (t,z)) '' witnessRegion b w k ⊆ witnessRegion bH w k := by
  let a := R/2
  have ha : 0<a := half_pos hR
  have haR : a<R := half_lt_self hR
  obtain ⟨ε,hε,hεa,hall⟩ := exists_family_completed_occurrence p q hp hq j hphys hi ha haR
  refine ⟨ε,hε,hεa.trans haR,?_⟩
  intro w hw hwε
  obtain ⟨J,hJ,hJi,hJp,hJo⟩ := hall w hw hwε
  have hht (t : P) (z : Completion b w) : z.val.2 ≤ (J (t,z)).val.2 :=
    lift_height (p t) (q t) ha.le haR hw _ (hJ.comp (continuous_const.prodMk continuous_id))
      (hJp t) (fun x => congrArg (fun y : Completion bH a => y.val.2) (hJo t x)) z
  let J' (v : P × Completion b w) : Completion bH w := ⟨(J v).val,
    (J v).property.imp_right (fun hh => ⟨hh.1,(height_lower_bound hw v.2).trans (hht v.1 v.2),hh.2.2⟩)⟩
  have hJ' : Continuous J' := (continuous_subtype_val.comp hJ).subtype_mk _
  have hwa := hwε.trans hεa.le
  have he (t : P) (z : Completion b w) : WorkingCollar.inclusion hwa (J' (t,z))=J (t,z) := rfl
  refine ⟨⟨J',hJ'⟩,fun t => (hJ'.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    (fun x y h => (hJi t).injective (congrArg (WorkingCollar.inclusion hwa) h)),?_,?_,?_⟩
  · intro t z
    exact ((q t).completedMap_inclusion hwa (J' (t,z))).symm.trans (hJp t z)
  · intro t x
    apply WorkingCollar.inclusion_injective hwa
    exact hJo t x
  · rintro t k _ ⟨z,hz,rfl⟩
    exact hz.trans_le (hht t z)

end ExtendibilityPaper.SectionNine.MovingAnnuli

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.MovingAnnuli.completed_line_height,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.exists_equal_width_occurrence] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
