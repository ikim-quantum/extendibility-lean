import ExtendibilityPaper.SectionNine.BridgeFrameReadoutPhases

/-! Continuous tame host/readout configurations. Both material occurrences,
both embedded two-sided annular tubes, and joint clearance are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N}

abbrev ReadoutTuple (b : SmoothBoundary d M N) (R : ℝ) :=
  TameParameterSpace.Point b R × (Bool → TameParameterSpace.Point (RoundAnnulus.boundary d) R) ×
    (Bool → C(RoundAnnulus.Source d,M))

def ReadoutTuple.Valid {R : ℝ} (δ : ℝ) (p : ReadoutTuple b R) : Prop :=
  (∀ i, Injective (p.2.1 i).f.map) ∧
  (∀ i, InjOn (WorkingCollar.normalTube (p.2.1 i).f (p.2.1 i).normal) (univ ×ˢ Ioo (-R) R)) ∧
  (∀ i x, p.1.f.map (p.2.2 i x)=(p.2.1 i).f.map x) ∧
  Disjoint (range (p.2.2 false)) (range (p.2.2 true)) ∧
  ∀ x y, δ≤dist ((p.2.1 false).f.map x) ((p.2.1 true).f.map y)

abbrev TameReadout (b : SmoothBoundary d M N) (R δ : ℝ) := {p : ReadoutTuple b R // p.Valid δ}

theorem TameReadout.ext {R δ : ℝ} (p q : TameReadout b R δ)
    (host : ∀ x, p.val.1.f.map x=q.val.1.f.map x) (marks : ∀ i x, p.val.2.2 i x=q.val.2.2 i x) : p=q := by
  apply Subtype.ext
  apply Prod.ext (TameParameterSpace.Point.eq_of_map_eq _ _ host)
  refine Prod.ext (funext (fun i => TameParameterSpace.Point.eq_of_map_eq _ _ (fun x => ?_))) (funext (fun i => ContinuousMap.ext (marks i)))
  rw [←p.property.2.2.1,←q.property.2.2.1,host,marks]

variable [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]

theorem ReadoutPhase.tame {f : ImmersedRegion d M N} {v : f.UnitNormal} {R δ : ℝ}
    (c : f.InnerNormalCollar v R) (hR : 0<R) {g : unitInterval → ImmersedRegion d M N}
    (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2))
    (A : ReadoutPhase g δ) :
    ∃ s : ℝ, 0<s ∧ ∀ ρ, 0<ρ → ρ ≤ s →
      ∃ p : C(unitInterval,TameReadout f.boundary ρ δ),
        (∀ t, (p t).val.1.f=g t) ∧ ∀ t i x, (p t).val.2.2 i x=A.mark i (t,x) := by
  obtain ⟨e,he,q,cq,eq⟩ := c.exists_uniform_tame_family hR g hb hs
  let C := RoundAnnulus.collar d 0 2 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  choose a ha P cP eP tubes using fun i => embedded_tame_readout_family C (by norm_num) (A.region i)
    (fun t => (A.boundary i t).symm) (A.smooth i) (A.embedded i)
  let s := min e (min (a false) (a true))
  refine ⟨s,lt_min he (lt_min (ha false) (ha true)),fun ρ hρ hρs => ?_⟩
  have hrq := hρs.trans (min_le_left e _)
  have hra (i : Bool) : ρ≤a i := hρs.trans ((min_le_right e _).trans (by cases i; exact min_le_left ..; exact min_le_right ..))
  let Q (t : unitInterval) := (q t).restrictScale hρ hrq
  let B (t : unitInterval) (i : Bool) := (P i t).restrictScale hρ (hra i)
  let J (t : unitInterval) (i : Bool) := (A.mark i).curry t
  let K (t : unitInterval) : ReadoutTuple f.boundary ρ := (Q t,B t,J t)
  have cont : Continuous K := ((TameParameterSpace.Point.continuous_restrictScale hρ hrq).comp cq).prodMk
    ((continuous_pi (fun i => (TameParameterSpace.Point.continuous_restrictScale hρ (hra i)).comp (cP i))).prodMk
      (continuous_pi (fun i => (A.mark i).curry.continuous)))
  have valid (t : unitInterval) : (K t).Valid δ := by
    have eB (i : Bool) : (B t i).f=A.region i t := eP i t
    refine ⟨fun i => (eB i).symm ▸ A.embedded i t,fun i => (tubes i t).mono ?_,fun i x => ?_,A.disjoint t,fun x y => ?_⟩
    · exact fun z hz => ⟨hz.1,(neg_le_neg (hra i)).trans_lt hz.2.1,hz.2.2.trans_le (hra i)⟩
    · change (Q t).f.map (A.mark i (t,x))=(B t i).f.map x
      rw [show (Q t).f=g t from eq t,eB]; exact A.physical i t x
    · change δ≤dist ((B t false).f.map x) ((B t true).f.map y)
      rw [eB,eB]; exact A.clearance t x y
  exact ⟨⟨fun t => ⟨K t,valid t⟩,cont.subtype_mk _⟩,eq,fun _ _ _ => rfl⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.ReadoutPhase.tame
