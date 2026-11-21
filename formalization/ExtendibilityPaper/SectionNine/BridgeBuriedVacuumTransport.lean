import ExtendibilityPaper.SectionNine.BridgeBuriedVacuumShell
import ExtendibilityPaper.SectionNine.BridgeBuriedVacuumSector
import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferReadout
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarPropagation

/-! Transport of the vacuum on the buried bands of the two outer faces along
a deformation whose outer fillings are tame as regions at the radius `R` of
the bridge. The moving readouts are the buried shells at depths `[lo,hi]`
with `8r<lo` and `hi<R/2`. Their working completions stay at positive depth
below `R`, so no exterior tube of any radius occurs. The channel is the
original Section 7 channel at the original control radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe
open BridgeFrame MovingAnnuli TameSelectedTransportReadoutPath
universe u v w

section Path
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R lo hi a : ℝ}

private def buriedDepth (hlo : 0≤lo) (hlh : lo≤hi) (u : unitInterval) : Icc (0:ℝ) hi :=
  ⟨lo+(hi-lo)*u.val,add_nonneg hlo (mul_nonneg (sub_nonneg.mpr hlh) u.property.1),by
    nlinarith [mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hlh)]⟩

/-- The moving buried shells of a deformation with inward-tame outer
fillings. Each has an embedded completion at every width below `R/8` and
`lo`, and its material occurrence is exactly the buried band. -/
theorem buried_readout_path
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (col : ∀ i t, (F i t).toImmersedRegion.InnerNormalCollar (ν i t) R)
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (hlo : 0<lo) (width : lo+R/4≤hi) (room : 2*hi≤7*R/8+lo) (half : hi<R/2)
    (ha : 0≤a) (haR : a<R/8) (alo : a<lo) :
    ∃ (A : Bool → unitInterval → Point (RoundAnnulus.boundary d) (R/8))
      (m : Bool → C(unitInterval × RoundAnnulus.Source d,M)),
      (∀ i, Continuous (A i)) ∧
      (∀ i t x, (p t).f.map (m i (t,x))=(A i t).f.map x) ∧
      (∀ i t, Injective ((A i t).completedMap a)) ∧
      (∀ t, Disjoint (range (fun x => m false (t,x))) (range (fun x => m true (t,x)))) ∧
      ∀ t i, range (fun x => m i (t,x))=buriedBand (p t) (range (j i)) lo hi := by
  have hR := (p 0).positive
  have hlh : lo<hi := by linarith
  have hhR : hi<R := by linarith
  have hq : 0<R/8 := by linarith
  have wd : R/8≤(hi-lo)/2 := by linarith
  have rm : R/8≤(R-hi)-(hi-lo) := by linarith
  let A (i : Bool) (t : unitInterval) :=
    buriedPoint (p t).normal (j i) (sj i) (rj i) hlo hlh hhR (p t).curvature hq wd rm
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  have cd : Continuous (buriedDepth hlo.le hlh.le) :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let m (i : Bool) : C(unitInterval × RoundAnnulus.Source d,M) :=
    ⟨fun z => (p z.1).inwardStrip hi (j i z.2.1,buriedDepth hlo.le hlh.le z.2.2),
      (Point.continuous_inwardStrip_joint (hlo.le.trans hlh.le) hhR).comp
        ((hp.comp continuous_fst).prodMk (((sj i).continuous.comp continuous_snd.fst).prodMk
          (cd.comp continuous_snd.snd)))⟩
  have ranges (t : unitInterval) (i : Bool) :
      range (fun x => m i (t,x))=buriedBand (p t) (range (j i)) lo hi := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      have low : lo ≤ lo+(hi-lo)*z.2.val := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlh.le) z.2.property.1)
      exact mem_buriedBand (mem_range_self z.1) (buriedDepth hlo.le hlh.le z.2).property.1 low
        (buriedDepth hlo.le hlh.le z.2).property.2
    · rintro ⟨⟨_,τ⟩,⟨⟨k,rfl⟩,low,high⟩,rfl⟩
      change lo ≤ τ.val 0 at low
      change τ.val 0≤hi at high
      have ne : hi-lo≠0 := (sub_pos.mpr hlh).ne'
      let s : unitInterval := ⟨(τ.val 0-lo)/(hi-lo),div_nonneg (sub_nonneg.mpr low) (sub_pos.mpr hlh).le,
        (div_le_one (sub_pos.mpr hlh)).mpr (by linarith)⟩
      refine ⟨(k,s),?_⟩
      change (p t).collar.chart (j i k,inwardHalf (lo+(hi-lo)*((τ.val 0-lo)/(hi-lo))))=
        (p t).collar.chart (j i k,τ)
      rw [show lo+(hi-lo)*((τ.val 0-lo)/(hi-lo))=τ.val 0 by field_simp; ring,inwardHalf_of_half]
  have inside (t : unitInterval) (i : Bool) :
      range (fun x => m i (t,x)) ⊆ halfCollar (p t) (range (j i)) := by
    rw [ranges]
    exact buriedBand_subset_halfCollar (p t) (range (j i)) half
  have formula (i : Bool) (t : unitInterval) (x : RoundAnnulus.Source d) :
      (A i t).f.map x=(p t).f.boundaryMap (j i x.1)-(lo+(hi-lo)*x.2.val) • (p t).normal.map (j i x.1) :=
    buriedPoint_map (p t).normal (j i) (sj i) (rj i) hlo hlh hhR (p t).curvature hq wd rm x
  have hit (i : Bool) (t : unitInterval) (x : RoundAnnulus.Source d) :
      (p t).f.map (m i (t,x))=(A i t).f.map x := by
    rw [formula]
    refine ((p t).map_inwardStrip hhR (j i x.1,buriedDepth hlo.le hlh.le x.2)).trans ?_
    change (p t).f.map (b.inclusion (j i x.1))-(lo+(hi-lo)*x.2.val) • _=
      (p t).f.map ((p t).f.boundary.inclusion (j i x.1))-(lo+(hi-lo)*x.2.val) • _
    rw [(p t).boundary_eq]
  have cA (i : Bool) : Continuous (A i) := by
    apply Point.continuous_of_jointly_smooth_immersion (IP:=𝓡∂ 1)
    have bn := Point.contMDiff_normal_joint p hs
    have refr : ContMDiff ((𝓡∂ 1).prod (𝓡 (d-1))) (𝓡 d) ∞
        (fun z : unitInterval × N => (p z.1).f.boundaryMap z.2) := by
      have H := hs.comp (contMDiff_fst.prodMk (b.inclusion.contMDiff.comp contMDiff_snd))
      exact H.congr (fun z => by change (p z.1).f.map ((p z.1).f.boundary.inclusion z.2)=_; rw [(p z.1).boundary_eq]; rfl)
    have pars := smooth_readout_parameters (j i) (sj i) 1
    have ang : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) ((𝓡∂ 1).prod (𝓡 (d-1))) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => (z.1,j i z.2.1)) :=
      contMDiff_fst.prodMk ((contMDiff_fst.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞)))
    have sd : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => readoutDepth 1 z.2.2) :=
      (contMDiff_snd.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞))
    have depth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => lo+(hi-lo)*(readoutDepth 1 z.2.2+1)) :=
      contMDiff_const.add (contMDiff_const.mul (sd.add contMDiff_const))
    refine ((refr.comp ang).sub (depth.smul (bn.comp ang))).congr (fun z => ?_)
    refine (formula i z.1 z.2).trans ?_
    change (p z.1).f.boundaryMap (j i z.2.1)-(lo+(hi-lo)*z.2.2.val) • (p z.1).normal.map (j i z.2.1)=
      (p z.1).f.boundaryMap (j i z.2.1)-(lo+(hi-lo)*(readoutDepth 1 z.2.2+1)) • (p z.1).normal.map (j i z.2.1)
    rw [show readoutDepth 1 z.2.2+1=z.2.2.val by unfold readoutDepth; ring]
  refine ⟨A,m,cA,hit,fun i t => ?_,fun t => ?_,ranges⟩
  · exact buried_completion_injective (p t).normal (j i) (sj i) (rj i) hlo hlh hhR (p t).curvature hq wd rm
      ha haR alo (inward_signed_rays_injective (p t) (F i t) (j i) (jo i) (face i t) (inward i t)
        (col i t) (emb i t))
  · exact (disjoint_materialBand (p t) di (by linarith : R/2≤R)).mono (inside t false) (inside t true)

end Path

section Propagation
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r micro : ℝ}
  (p : unitInterval → Point b R) (hp : Continuous p) (hQ : 0<Q) (hQR : Q≤R)
  (A : Bool → unitInterval → Point (RoundAnnulus.boundary d) Q) (cA : ∀ i, Continuous (A i))
  (m : Bool → C(unitInterval × RoundAnnulus.Source d,M))
  (hit : ∀ i t x, (p t).f.map (m i (t,x))=(A i t).f.map x)
  (comp : ∀ i t, Injective ((A i t).completedMap (8*r)))
  {U : Set (Ambient d)}
  (buf : ∀ t, (p t).HasDataBuffer U (8*r))
  (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
  (sq : r≤(MainScales.constants d).macroscopic*Q) (sr : r≤(MainScales.constants d).macroscopic*R)
local notation "widthR" => MainScales.constants_working_width_lt hr sr
local notation "refR" => MainScales.constants_reference_le_data hr sr
local notation "pos8" => (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr))
local notation "src" => (fun t => workingSource H (p t) (8*r) pos8 widthR)
local notation "cutAt" => (fun (t : unitInterval) (i : Bool) => original b (8*r) '' range (fun x => m i (t,x)))
variable (dq : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=Q) hU σ)
      (standardScheduledConfigurations d micro r))
    (dr : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
local notation "Φ" => materialForward p hp 0 1 readoutInterval U buf H hU σ hr hm hsmall sr dr
local notation "Γq" => (fun t => (p t).restrictScale hQ hQR)
local notation "cq" => (Point.continuous_restrictScale hQ hQR).comp hp
local notation "bufq" => (fun t => restrictedBuffer (p t) hQ hQR (buf t))

include hQ hQR cA hit comp dq sq in
/-- The Section 7 channel of the bridge maps the vacuum sector on the
material occurrences of two embedded moving readouts at time zero into the
one at time one. The registers are exactly those occurrences. -/
theorem propagate_vacuum_of_completion
    (dis : ∀ t ∈ ({0,1} : Set unitInterval),
      Disjoint (range (fun x => m false (t,x))) (range (fun x => m true (t,x))))
    (K : unitInterval → Bool → Set (Completion b (8*r)))
    (same : ∀ t ∈ ({0,1} : Set unitInterval), ∀ i, cutAt t i=K t i)
    (vis : ∀ t i, K t i⊆visibleRegion b (8*r))
    (emb : ∀ t i, InjOn (src t).map (K t i)) (win : ∀ t i, (src t).map '' K t i⊆U) :
    MapsTo (Φ).mapState (vacuumSector hU σ (p 0) pos8 widthR hr refR (K 0) (vis 0) (emb 0) (win 0))
      (vacuumSector hU σ (p 1) pos8 widthR hr refR (K 1) (vis 1) (emb 1) (win 1)) := by
  obtain ⟨Y,hy,d₀,d₁,C,forward,_⟩ := material_separate_transport_of_completion
    A Γq cA cq m hit hr comp sq 0 1 readoutInterval (dis 0 (by simp)) (dis 1 (by simp))
    U bufq H hU σ micro hm hsmall dq
  have region (t : unitInterval) (i : Bool) : (Y i).visibleImage t=cutAt t i := by
    rw [visibleImage_material,(hy i).2]
  have endpoint (t : unitInterval) (ht : t∈({0,1}:Set unitInterval)) (dt) :=
    separate_readout_eq_vacuum p hQ hQR 0 t buf hU σ hr sq Y dt (K t)
      (fun i => (region t i).trans (same t ht i)) (vis t) (emb t) (win t)
  intro ρ hρ
  have h := (endpoint 1 (by simp) d₁).subset (C.forward_mem ρ ((endpoint 0 (by simp) d₀).symm.subset hρ))
  rw [forward] at h
  exact (material_forward_scale p hp hQ hQR 0 1 readoutInterval U buf H hU σ hr hm hsmall sq sr dq dr ρ hρ.1).symm ▸ h

end Propagation

section Transport
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R r micro lo hi : ℝ}

/-- The Section 7 channel for the path maps the vacuum sector of the two
buried bands at time zero into the one at time one. -/
def TransportsBuriedSectors (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (ends : Bool → Set N) (lo hi : ℝ) (hr : 0<r) (hm : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r) (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) : Prop :=
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [(p 0).positive] : R/8≤R)
      (MainScales.constants d).macroscopic_pos.le)
    let src := fun t => workingSource H (p t) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) (MainScales.constants_working_width_lt hr sr)
    let K := fun t i => buriedOccurrence (p t) (8*r) (ends i) lo hi
    let Φ := materialForward p (Point.continuous_of_jointly_smooth_immersion p hs) 0 1 readoutInterval U buf
      H hU σ hr hm hsmall sr (hσ.ofFiniteState R)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    ∃ (ei : ∀ t i, InjOn (src t).map (K t i)) (wi : ∀ t i, (src t).map '' K t i ⊆ U),
      MapsTo Φ.mapState
        (vacuumSector hU σ (p 0) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref (K 0)
          (fun i => buriedOccurrence_visible (p 0) (8*r) (ends i) lo hi) (ei 0) (wi 0))
        (vacuumSector hU σ (p 1) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref (K 1)
          (fun i => buriedOccurrence_visible (p 1) (8*r) (ends i) lo hi) (ei 1) (wi 1))

/-- Proposition 9.5 for the buried bands. At each time the two fillings
have the inward collar at `R`. Their exteriors are unconstrained and the
two fillings may intersect. -/
theorem buried_outer_transport
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (col : ∀ i t, (F i t).toImmersedRegion.InnerNormalCollar (ν i t) R)
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    (low : 8*r<lo) (width : lo+R/4≤hi) (room : 2*hi≤7*R/8+lo) (half : hi<R/2)
    {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    TransportsBuriedSectors p hs (fun i => range (j i)) lo hi hr hm hsmall sq buf H hU σ hσ := by
  unfold TransportsBuriedSectors
  intro sr src K Φ hw ref
  have hR := (p 0).positive
  have hQ : 0<R/8 := by linarith
  have hQR : R/8≤R := by linarith
  have w8 : 8*r<R/8 := MainScales.constants_working_width_lt hr sq
  have hlo : 0<lo := lt_trans (by positivity) low
  have ei (t : unitInterval) (i : Bool) : InjOn (src t).map (K t i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    change (p t).completedMap (8*r) _=(p t).completedMap (8*r) _ at eq
    rw [Point.completedMap_original,Point.completedMap_original] at eq
    exact congrArg _ (embedded_halfCollar_of_inward (p t) (F i t) (j i) (jo i) (face i t) (inward i t)
      (col i t) (emb i t) (buriedBand_subset_halfCollar (p t) _ half hx)
      (buriedBand_subset_halfCollar (p t) _ half hy) eq)
  have wi (t : unitInterval) (i : Bool) : (src t).map '' K t i ⊆ U :=
    (image_subset_range _ _).trans (buf t).range_subset
  obtain ⟨A,m,cA,hit,comp,dis,ranges⟩ := buried_readout_path p hs j sj rj jo di F ν col emb face inward
    hlo width room half (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) w8 low
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  exact ⟨ei,wi,propagate_vacuum_of_completion p hp hQ hQR A cA m hit comp buf H hU σ hr hm hsmall sq sr
    (hσ.ofFiniteState _) (hσ.ofFiniteState _) (fun t _ => dis t) K
    (fun t _ i => congrArg (fun S => original b (8*r) '' S) (ranges t i))
    (fun t i => buriedOccurrence_visible (p t) (8*r) (range (j i)) lo hi) ei wi⟩

end Transport
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.buried_readout_path,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.propagate_vacuum_of_completion,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.TransportsBuriedSectors,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buried_outer_transport] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
