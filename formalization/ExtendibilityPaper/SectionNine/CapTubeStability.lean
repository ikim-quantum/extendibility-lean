import ExtendibilityPaper.SectionNine.CapTubeStabilityLocal
import ExtendibilityPaper.Geometry.RoundBallTame
import ExtendibilityPaper.Geometry.SmoothDiskEmbedding

/-! Persistence of a collar scale chosen from a single raw filled disk,
before a smooth perturbing family is specified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.CapTubeStability
open ExtendibilityPaper.Geometry

private theorem eventually_injOn_compact
    {P X Y : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (p : P) (T : P → X → Y)
    (hT : Continuous (Function.uncurry T)) {K : Set X} (hK : IsCompact K)
    (hi : InjOn (T p) K)
    (hl : ∀ x∈K, ∃ V, IsOpen V ∧ x∈V ∧ ∀ᶠ q in 𝓝 p, InjOn (T q) V) :
    ∀ᶠ q in 𝓝 p, InjOn (T q) K := by
  let J (z : P × X) := (z.1,T z.1 z.2)
  have hJ : Continuous J := continuous_fst.prodMk hT
  have h₀ : InjOn J (({p} : Set P) ×ˢ K) := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩ ⟨v,y⟩ ⟨hv,hy⟩ he
    have h1 : u=p := hu
    have h2 : v=p := hv
    subst u
    subst v
    exact Prod.ext rfl (hi hx hy (congrArg Prod.snd he))
  obtain ⟨W,hW,hKW,hWi⟩ := h₀.exists_isOpen_superset (isCompact_singleton.prod hK)
    (fun _ _ => hJ.continuousAt) (by
      rintro ⟨u,x⟩ ⟨hu,hx⟩
      obtain rfl : u=p := hu
      obtain ⟨V,hV,hxV,hiV⟩ := hl x hx
      obtain ⟨U,hU',hU,hu⟩ := mem_nhds_iff.mp hiV
      refine ⟨U ×ˢ V,(hU.prod hV).mem_nhds ⟨hu,hxV⟩,?_⟩
      rintro ⟨t,a⟩ ⟨ht,ha⟩ ⟨s,b⟩ ⟨_,hb⟩ he
      obtain rfl : s=t := (congrArg Prod.fst he).symm
      exact Prod.ext rfl (hU' ht ha hb (congrArg Prod.snd he)))
  obtain ⟨U,V,hU,_,hp,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hW hKW
  filter_upwards [hU.mem_nhds (hp (mem_singleton p))] with q hq
  intro x hx y hy he
  exact congrArg Prod.snd (hWi (hUV (a:=(q,x)) ⟨hq,hV hx⟩)
    (hUV (a:=(q,y)) ⟨hq,hV hy⟩) (Prod.ext rfl he))

private theorem continuous_tube {P N E : Type*} [TopologicalSpace P] [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b n : P × N → E)
    (hb : Continuous b) (hn : Continuous n) :
    Continuous (fun z : P × (N × ℝ) => b (z.1,z.2.1) + z.2.2 • n (z.1,z.2.1)) := by
  have hl : Continuous (fun z : P × (N × ℝ) => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hb.comp hl).add ((continuous_snd.comp continuous_snd).smul (hn.comp hl))

variable {d : ℕ} [NeZero d]

/-- The outward unit normal induced by the standard source-ball collar. -/
def diskNormal (F : SmoothDiskEmbedding d) : F.toImmersedRegion.UnitNormal :=
  (RoundBall.collar d 0 1 zero_lt_one).inducedNormal zero_lt_one F.toImmersedRegion rfl

private theorem central_injective_strip (F : SmoothDiskEmbedding d) {κ : ℝ}
    (hκ : 0<κ) (hc : F.toImmersedRegion.CurvatureBound (diskNormal F) κ) :
    ∃ a : ℝ, 0<a ∧ InjOn (WorkingCollar.normalTube F.toImmersedRegion (diskNormal F))
      (univ ×ˢ Ioo (-a) a) := by
  let T := WorkingCollar.normalTube F.toImmersedRegion (diskNormal F)
  have hT : Continuous T := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((diskNormal F).map.contMDiff.continuous.comp continuous_fst))
  have hi : InjOn T (univ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ h
    obtain rfl : s=0 := hs
    obtain rfl : t=0 := ht
    refine Prod.ext (F.boundaryMap_injective ?_) rfl
    change F.boundaryMap x + (0:ℝ) • _ = F.boundaryMap y + (0:ℝ) • _ at h
    simpa only [zero_smul,add_zero] using h
  obtain ⟨W,hW,hKW,hiW⟩ := hi.exists_isOpen_superset (isCompact_univ.prod isCompact_singleton)
    (fun _ _ => hT.continuousAt) (by
      rintro ⟨x,s⟩ ⟨_,hs⟩
      obtain rfl : s=0 := hs
      obtain ⟨U,hU,hx,hiU⟩ := WorkingCollar.normalTube_injOn_open hc hκ x 0 (by simpa using hκ)
      exact ⟨U,hU.mem_nhds hx,hiU⟩)
  obtain ⟨U,V,_,hV,hU,hV₀,hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hW hKW
  obtain ⟨a,ha,hab⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton (0:ℝ))))
  refine ⟨a,ha,hiW.mono ?_⟩
  intro x hx
  exact hUV ⟨hU (mem_univ x.1),hab (by simpa [mem_ball,Real.dist_eq] using abs_lt.mpr hx.2)⟩

/-- A single positive radius works for every smooth family through the
given disk, on a time neighborhood that may depend on the family. The
normal tube is injective on the entire closed two-sided strip. -/
theorem exists_stable_radius (F : SmoothDiskEmbedding d) :
    ∃ R : ℝ, 0<R ∧ ∀ G : ℝ → SmoothDiskEmbedding d, G 0=F →
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun p : ℝ × RoundBall.Source d => (G p.1).map p.2) →
      ∀ᶠ t in 𝓝 (0:ℝ), (G t).toImmersedRegion.CurvatureBound (diskNormal (G t)) R ∧
        InjOn (WorkingCollar.normalTube (G t).toImmersedRegion (diskNormal (G t)))
          (univ ×ˢ Icc (-R) R) := by
  let u := RoundBall.collar d 0 1 zero_lt_one
  let shape (D : SmoothDiskEmbedding d) (x : RoundBall.Boundary d) :=
    u.ambientShape zero_lt_one D.toImmersedRegion (diskNormal D) x
  have hs (G : ℝ → SmoothDiskEmbedding d)
      (hG : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun p : ℝ × RoundBall.Source d => (G p.1).map p.2)) :
      Continuous (fun p : ℝ × RoundBall.Boundary d => shape (G p.1) p.2) :=
    u.continuous_ambientShape zero_lt_one (fun t => (G t).toImmersedRegion)
      (fun t => diskNormal (G t)) hG
      (u.contMDiff_inducedNormal_joint zero_lt_one (fun t => (G t).toImmersedRegion) (fun _ => rfl) hG)
  have hsF : Continuous (shape F) :=
    (hs (fun _ => F) (F.map.contMDiff.comp contMDiff_snd)).comp
      ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hsF.continuousOn
  let B := max 1 b + 1
  have hB : 0<B := by dsimp [B]; linarith [le_max_left (1:ℝ) b]
  have hlt (x : RoundBall.Boundary d) : ‖shape F x‖ < B := by
    dsimp [B]; linarith [hb x (mem_univ x),le_max_right (1:ℝ) b]
  have cb (D : SmoothDiskEmbedding d) (hh : ∀ x, ‖shape D x‖ < B) :
      D.toImmersedRegion.CurvatureBound (diskNormal D) B⁻¹ := by
    intro x v
    have he := (shape D x).le_opNorm (D.toImmersedRegion.boundaryDerivative x v)
    change ‖u.ambientShape _ _ _ _ _‖ ≤ _ at he
    rw [u.ambientShape_boundaryDerivative zero_lt_one D.toImmersedRegion (diskNormal D) rfl] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right (hh x).le (norm_nonneg _))
    calc
      B⁻¹ * _ ≤ B⁻¹ * (B * ‖D.toImmersedRegion.boundaryDerivative x v‖) :=
        mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr hB.le)
      _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]
  obtain ⟨a,ha,hi⟩ := central_injective_strip F (inv_pos.mpr hB) (cb F hlt)
  let R := min a B⁻¹/2
  have hm : 0<min a B⁻¹ := lt_min ha (inv_pos.mpr hB)
  have Ra : R<a := (half_lt_self hm).trans_le (min_le_left _ _)
  have RB : R<B⁻¹ := (half_lt_self hm).trans_le (min_le_right _ _)
  refine ⟨R,half_pos hm,?_⟩
  intro G h₀ hG
  let K := (univ : Set (RoundBall.Boundary d)) ×ˢ Icc (-R) R
  let T (t : ℝ) := WorkingCollar.normalTube (G t).toImmersedRegion (diskNormal (G t))
  have hN : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun p : ℝ × RoundBall.Boundary d => (diskNormal (G p.1)).map p.2) :=
    u.contMDiff_inducedNormal_joint zero_lt_one (fun t => (G t).toImmersedRegion)
    (fun _ => rfl) hG
  have hBC : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞
      (fun p : ℝ × RoundBall.Boundary d => (G p.1).boundaryMap p.2) := hG.comp (contMDiff_fst.prodMk ((RoundBall.boundary d).inclusion.contMDiff.comp contMDiff_snd))
  have hT : Continuous (Function.uncurry T) :=
    continuous_tube (fun p : ℝ × RoundBall.Boundary d => (G p.1).boundaryMap p.2)
      (fun p : ℝ × RoundBall.Boundary d => (diskNormal (G p.1)).map p.2)
      hBC.continuous hN.continuous
  have h₀i : InjOn (T 0) K := by
    dsimp only [T]; rw [h₀]
    apply hi.mono
    rintro ⟨n,s⟩ ⟨hn,hs₁,hs₂⟩
    exact ⟨hn,(neg_lt_neg Ra).trans_le hs₁,hs₂.trans_lt Ra⟩
  have h₀c : (G 0).toImmersedRegion.CurvatureBound (diskNormal (G 0)) B⁻¹ := by
    rw [h₀]; exact cb F hlt
  have hti := eventually_injOn_compact 0 T hT (isCompact_univ.prod isCompact_Icc) h₀i (by
    rintro ⟨n,s⟩ ⟨_,hs⟩
    exact normalTube_eventually_injOn_at_depth (fun t => (G t).toImmersedRegion)
      (fun t => diskNormal (G t)) hBC hN 0 (inv_pos.mpr hB) h₀c n s
      ((abs_le.mpr hs).trans_lt RB))
  let W := {p : ℝ × RoundBall.Boundary d | ‖shape (G p.1) p.2‖ < B}
  have hW : IsOpen W := isOpen_lt (hs G hG).norm continuous_const
  have hKW : ({0} : Set ℝ) ×ˢ univ ⊆ W := by
    rintro ⟨t,n⟩ ⟨ht,_⟩
    obtain rfl : t=0 := ht
    change ‖shape (G 0) n‖ < B
    rw [h₀]; exact hlt n
  obtain ⟨U,V,hU,_,hU₀,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hW hKW
  filter_upwards [hti,hU.mem_nhds (hU₀ (mem_singleton (0:ℝ)))] with t hi ht
  exact ⟨(cb (G t) (fun x => hUV (a:=(t,x)) ⟨ht,hV (mem_univ x)⟩)).mono RB.le,hi⟩

end ExtendibilityPaper.SectionNine.CapTubeStability

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.CapTubeStability.exists_stable_radius do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
