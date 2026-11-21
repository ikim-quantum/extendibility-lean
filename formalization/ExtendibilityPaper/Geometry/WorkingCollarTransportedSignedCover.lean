import ExtendibilityPaper.Geometry.WorkingCollarTransportedSigned
import ExtendibilityPaper.Geometry.WorkingCollarNormalSurjectivity
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverCompact

/-! A nearby transported normal tube covers every fixed strictly smaller
signed tube. Both the transported continuity and physical local coverage
are proved for the actual normal collars. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem exists_open_signed_strip_cover (p : Point b R)
    (a c s T s₀ T₀ : ℝ) (hs₀ : 0 ≤ s₀) (hT₀ : 0 ≤ T₀)
    (hss : s₀ < s) (hTT : T₀ < T) (hsc : s ≤ c) (hsa : s < a)
    (hca : c ≤ a) (haR : a < R) (hTR : T < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, range (p.signedStrip a s₀ T₀ (hss.le.trans hsa.le)) ⊆
        range (fun z : N × Icc (-s) T =>
          E (⟨q.val,hVW q.property⟩,q.val.signedStrip c s T hsc z)) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  have hs : 0 ≤ s := hs₀.trans hss.le
  have hT : 0 ≤ T := hT₀.trans hTT.le
  have ha : 0 < a := hs.trans_lt hsa
  obtain ⟨V,hVo,hpV,hVW,hK⟩ := p.exists_open_continuous_transported_signed
    a c s T hs hsc hsa haR hca hT hTR W hW hpW E hE hphysical hbase
  let pV : V := ⟨p,hpV⟩
  let K : V → (N × Icc (-s) T) → Completion b a := fun q z =>
    E (⟨q.val,hVW q.property⟩,q.val.signedStrip c s T hsc z)
  let i := p.signedStrip a s₀ T₀ (hss.le.trans hsa.le)
  have hKphysical (q : V) (z : N × Icc (-s) T) :
      p.completedMap a (K q z) = q.val.normalPhysicalStrip s T z := by
    dsimp only [K]
    rw [hphysical,q.val.completedMap_signedStrip hsc hT hTR]
    rfl
  have hlocal (z : N × Icc (-s₀) T₀) :
      ∃ O ∈ 𝓝 (i z), ∀ᶠ q in 𝓝 pV, O ⊆ range (K q) := by
    let x : N × Icc (-s) T :=
      (z.1,⟨z.2.val,(neg_le_neg hss.le).trans z.2.property.1,z.2.property.2.trans hTT.le⟩)
    have hx : x.2.val ∈ Ioo (-s) T :=
      ⟨(neg_lt_neg hss).trans_le z.2.property.1,z.2.property.2.trans_lt hTT⟩
    have hxR : |x.2.val| < R := by
      rw [abs_lt]
      exact ⟨(neg_lt_neg (hsa.trans haR)).trans hx.1,hx.2.trans hTR⟩
    have hsurj : ∀ U ∈ 𝓝 x, ∃ O ∈ 𝓝 (pV.val.normalPhysicalStrip s T x),
        ∀ᶠ q in 𝓝 pV, SurjOn (q.val.normalPhysicalStrip s T) U O := by
      intro U hU
      obtain ⟨O,hO,hcover⟩ := p.normalPhysicalStrip_uniform_surjOn s T x hx hxR U hU
      exact ⟨O,hO,continuous_subtype_val.continuousAt (x := pV) hcover⟩
    have h := exists_eventual_local_range_cover (p.completedMap a)
      (p.continuous_completedMap a) (p.completedMap_isLocallyInjective a ha.le haR)
      (fun q : V => q.val.normalPhysicalStrip s T) K hK hKphysical pV x hsurj
    have hbase' : K pV x = i z := by
      change E (⟨p,hpW⟩,p.signedStrip c s T hsc x) = i z
      rw [hbase,p.inclusion_signedStrip]
      exact p.signedStrip_eq_of_coordinates (hsc.trans hca) (hss.le.trans hsa.le) x z rfl rfl
    rwa [hbase'] at h
  have hevent := eventually_range_cover_of_compact K i
    (p.continuous_signedStrip (hss.le.trans hsa.le) hT₀ (hTT.trans hTR)) pV hlocal
  obtain ⟨O,hOsub,hOo,hpO⟩ := mem_nhds_iff.mp hevent
  let U : Set (Point b R) := Subtype.val '' O
  have hUV : U ⊆ V := by rintro q ⟨qV,_,rfl⟩; exact qV.property
  refine ⟨U,hVo.isOpenEmbedding_subtypeVal.isOpenMap _ hOo,⟨pV,hpO,rfl⟩,
    hUV.trans hVW,?_⟩
  intro q
  obtain ⟨qV,hqV,heq⟩ := q.property
  have hqeq : qV = (⟨q.val,hUV q.property⟩ : V) := Subtype.ext heq
  subst qV
  exact hOsub hqV

/-- The signed tube needed for reverse comparison of the five- and
three-radius deep cores. -/
theorem exists_open_signed_cover (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hR : 8*r < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b (4*r) → Completion b (8*r)) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap (8*r) (E (q,x)) = q.val.completedMap (4*r) x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V, range (p.signedStrip (8*r) r (3*r) (by linarith)) ⊆
        range (fun z : N × Icc (-(2*r)) (4*r) =>
          E (⟨q.val,hVW q.property⟩,q.val.signedStrip (4*r) (2*r) (4*r) (by linarith) z)) := by
  exact p.exists_open_signed_strip_cover (8*r) (4*r) (2*r) (4*r) r (3*r)
    hr.le (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hR (by linarith) W hW hpW E hE hphysical hbase

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_signed_strip_cover,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_signed_cover] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
