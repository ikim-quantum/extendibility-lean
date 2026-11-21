import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferTube
import ExtendibilityPaper.SectionNine.BridgeStandardOuterTransport

/-! Proposition 9.5 for standard outer faces whose fillings have only the
manuscript inward collar at the radius `R` of the bridge. Their exterior
normal tubes are assumed at one further radius `e`, which only has to
exceed the working width `8r`. Both sectors are on the original half-collars
of depth `R/2`, with the original numerical hierarchy and channel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameSelectedQuantumChart
open ExtendibilityPaper.Geometry.MicroRecipe
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath
universe u v w vH wH
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- The separate comparison when each readout has an embedded completion at
the working width. No tube at the tame radius of the readouts is used. -/
theorem material_separate_transport_of_completion (p : Bool → P → Point b R) (q : P → Point bH R)
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) (j : Bool → C(P × M,MH))
    (hj : ∀ i t x, (q t).f.map (j i (t,x))=(p i t).f.map x)
    {r : ℝ} (hr : 0<r) (hi : ∀ i t, Function.Injective ((p i t).completedMap (8*r)))
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (h₀ : Disjoint (range (fun x => j false (t₀,x))) (range (fun x => j true (t₀,x))))
      (h₁ : Disjoint (range (fun x => j false (t₁,x))) (range (fun x => j true (t₁,x))))
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (hm : 0 < micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
      (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)) :
      ∃ Y : Bool → Family (b:=b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        (∀ i, (Y i).point=p i ∧ (Y i).occurrence=j i) ∧
        ∃ (h₀ : Disjoint ((Y false).visibleImage t₀) ((Y true).visibleImage t₀))
          (h₁ : Disjoint ((Y false).visibleImage t₁) ((Y true).visibleImage t₁)),
          ∃ C : ChannelIso
            (separateAt t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₀)
            (separateAt t₁ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₁),
            C.forward=materialForward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata ∧
            C.backward=materialBackward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata := by
  have hw := MainScales.constants_working_width_lt hr hscale
  choose Y hP hJ using fun i => material_readout_at_scale (p i) q (hp i) hq (j i) (hj i) hr hw
    (hi i) t₀ U guard H
  have hd (t : P) (h : Disjoint (range (fun x => j false (t,x))) (range (fun x => j true (t,x)))) :
      Disjoint ((Y false).visibleImage t) ((Y true).visibleImage t) := by
    rw [visibleImage_material,visibleImage_material,hJ false,hJ true]
    exact Set.disjoint_image_of_injective (original_injective _ _) h
  exact ⟨Y,fun i => ⟨hP i,hJ i⟩,hd t₀ h₀,hd t₁ h₁,
    sigmaSeparateComparison t₀ hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y
      (continuous_materialHost hq t₀ guard) hm hsmall isClopen_empty (fun _ => isClopen_empty)
      hdata γ (hd t₀ h₀) (hd t₁ h₁),rfl,rfl⟩

/-- The joint comparison under the same completion hypothesis. -/
theorem separated_material_joint_transport_of_completion (p : Bool → P → Point b R) (q : P → Point bH R)
    (hp : ∀ i,Continuous (p i)) (hq : Continuous q) (j : Bool → C(P × M,MH))
    (hj : ∀ i t x, (q t).f.map (j i (t,x))=(p i t).f.map x)
    {r : ℝ} (hr : 0<r) (hi : ∀ i t, Function.Injective ((p i t).completedMap (8*r)))
    (hs : ∀ t x y, 16*r<dist ((p false t).f.map x) ((p true t).f.map y))
      (hscale : r ≤ (MainScales.constants d).macroscopic*R) (t₀ t₁ : P) (γ : Path t₀ t₁)
      (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
      (micro : ℝ) (hm : 0 < micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
      (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
        (standardScheduledConfigurations d micro r)) :
      ∃ Y : Family (b:=MaterialSum.boundary b) (H:=H) (X₀:=U) (hr:=hr)
        (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost q t₀ guard) ∅,
        Y.point=(fun t => MaterialSum.point (fun i => p i t)) ∧
        (∀ t i x, Y.occurrence (t,MaterialSum.tag i x)=j i (t,x)) ∧
        (∀ t, Y.visibleImage t=original bH (8*r) ''
          (range (fun x => j false (t,x)) ∪ range (fun x => j true (t,x)))) ∧
        ∃ C : ChannelIso
          (jointAt hU t₀ hscale hU σ Subset.rfl Y) (jointAt hU t₁ hscale hU σ Subset.rfl Y),
          C.forward=materialForward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata ∧
          C.backward=materialBackward q hq t₀ t₁ γ U guard H hU σ hr hm hsmall hscale hdata := by
  let J : C(P × (M⊕M),MH) :=
    ⟨fun z => MaterialSum.merge (fun i x => j i (z.1,x)) z.2,
      MaterialSum.continuous_merge (fun i => (j i).continuous)⟩
  have horig (t : P) (i : Bool) (x : M) : J (t,MaterialSum.tag i x)=j i (t,x) :=
    MaterialSum.merge_tag (fun i x => j i (t,x)) i x
  obtain ⟨Y,hP,hJ,C,hF,hB⟩ := material_joint_transport_at_scale
    (fun t => MaterialSum.point (fun i => p i t)) q (MaterialSum.continuous_point p hp) hq J (by
      intro t z
      obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj z
      rw [horig,hj]
      exact (MaterialSum.merge_tag (fun i => (p i t).f.map) i x).symm) hr
    (fun t => MaterialSum.embedded_separated_union (fun i => p i t) (by positivity)
      (fun i => hi i t) (fun x y => by linarith [hs t x y])) hscale t₀ t₁ γ U guard H hU σ micro hm hsmall hdata
  refine ⟨Y,hP,fun t i x => hJ ▸ horig t i x,?_,C,hF,hB⟩
  intro t
  rw [visibleImage_material,hJ]
  apply congrArg (fun S => original bH (8*r) '' S)
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,x,rfl⟩ := MaterialSum.tag_surj z
    change J (t,MaterialSum.tag i x)∈_
    rw [horig]
    cases i
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨MaterialSum.tag false x,horig t false x⟩
    · exact ⟨MaterialSum.tag true x,horig t true x⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli

namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace WorkingCollar

section Path
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R w δ e a : ℝ}

private def shellDepth {w : ℝ} (hw : 0<w) (u : unitInterval) : Icc (0:ℝ) w :=
  ⟨w*(1-u.val),mul_nonneg hw.le (sub_nonneg.mpr u.property.2),by nlinarith [mul_nonneg hw.le u.property.1]⟩

private theorem shellDepth_onto {w : ℝ} (hw : 0<w) : Surjective (shellDepth hw) := by
  intro s
  have h : s.val/w≤1 := (div_le_one hw).mpr s.property.2
  have h' := div_nonneg s.property.1 hw.le
  refine ⟨⟨1-s.val/w,by constructor <;> linarith⟩,Subtype.ext ?_⟩
  change w*(1-(1-s.val/w))=s.val
  field_simp
  ring

/-- The moving shells of one common thickness below a deformation whose
outer fillings are tame as regions at `R` and have exterior tubes at `e`.
Each shell has an embedded completion at every width below `R/8` and `e`. -/
theorem inward_readout_path
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (col : ∀ i t, (F i t).toImmersedRegion.InnerNormalCollar (ν i t) R)
    (ext : ∀ i t, (F i t).IsTameBoundary e)
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (lo : R/4≤w) (hi : w<R/2) (ha : 0≤a) (haR : a<R/8) (hae : a<e) :
    ∃ (A : Bool → unitInterval → Point (RoundAnnulus.boundary d) (R/8))
      (m : Bool → C(unitInterval × RoundAnnulus.Source d,M)),
      (∀ i, Continuous (A i)) ∧
      (∀ i t x, (p t).f.map (m i (t,x))=(A i t).f.map x) ∧
      (∀ i t, Injective ((A i t).completedMap a)) ∧
      (∀ t, Disjoint (range (fun x => m false (t,x))) (range (fun x => m true (t,x)))) ∧
      (∀ t x y, δ≤dist ((A false t).f.map x) ((A true t).f.map y)) ∧
      ∀ t i, range (fun x => m i (t,x))=ProtectedInnerCollar.region (p t) (range (j i)) w := by
  have hR := (p 0).positive
  have hw : 0<w := by linarith
  have hwR : w<R := by linarith
  have hq : 0<R/8 := by linarith
  have width : R/8≤w/2 := by linarith
  have room : R/8≤R-w := by linarith
  let A (i : Bool) (t : unitInterval) :=
    shellPoint (p t).normal (j i) (sj i) (rj i) hw hwR (p t).curvature hq width room
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  have cd : Continuous (shellDepth hw) :=
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _
  let m (i : Bool) : C(unitInterval × RoundAnnulus.Source d,M) :=
    ⟨fun z => (p z.1).inwardStrip w (j i z.2.1,shellDepth hw z.2.2),
      (Point.continuous_inwardStrip_joint hw.le hwR).comp
        ((hp.comp continuous_fst).prodMk (((sj i).continuous.comp continuous_snd.fst).prodMk
          (cd.comp continuous_snd.snd)))⟩
  have ranges (t : unitInterval) (i : Bool) :
      range (fun x => m i (t,x))=ProtectedInnerCollar.region (p t) (range (j i)) w := by
    ext x
    rw [ProtectedInnerCollar.mem_region_iff]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,mem_range_self z.1,shellDepth hw z.2,rfl⟩
    · rintro ⟨_,⟨k,rfl⟩,s,h⟩
      obtain ⟨u,rfl⟩ := shellDepth_onto hw s
      exact ⟨(k,u),h⟩
  have inside (t : unitInterval) (i : Bool) :
      range (fun x => m i (t,x)) ⊆ halfCollar (p t) (range (j i)) := by
    rw [ranges,ProtectedInnerCollar.region_eq_chart_image]
    exact image_mono (fun z hz => ⟨hz.1,hz.2.trans_lt hi⟩)
  have hit (i : Bool) (t : unitInterval) (x : RoundAnnulus.Source d) :
      (p t).f.map (m i (t,x))=(A i t).f.map x := by
    rw [show (p t).f.map (m i (t,x))=_ from (p t).map_inwardStrip hwR (j i x.1,shellDepth hw x.2)]
    change (p t).f.map (b.inclusion (j i x.1)) - (w*(1-x.2.val)) • _ =
      (p t).f.boundaryMap (j i x.1) + (w*(x.2.val-1)) • _
    rw [show w*(x.2.val-1)= -(w*(1-x.2.val)) by ring,neg_smul,sub_eq_add_neg]
    change _=(p t).f.map ((p t).f.boundary.inclusion (j i x.1))+_
    rw [(p t).boundary_eq]
    rfl
  have cA (i : Bool) : Continuous (A i) := by
    apply Point.continuous_of_jointly_smooth_immersion (IP:=𝓡∂ 1)
    have bn := Point.contMDiff_normal_joint p hs
    have refr : ContMDiff ((𝓡∂ 1).prod (𝓡 (d-1))) (𝓡 d) ∞
        (fun z : unitInterval × N => (p z.1).f.boundaryMap z.2) := by
      have H := hs.comp (contMDiff_fst.prodMk (b.inclusion.contMDiff.comp contMDiff_snd))
      exact H.congr (fun z => by change (p z.1).f.map ((p z.1).f.boundary.inclusion z.2)=_; rw [(p z.1).boundary_eq]; rfl)
    have pars := smooth_readout_parameters (j i) (sj i) w
    have ang : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) ((𝓡∂ 1).prod (𝓡 (d-1))) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => (z.1,j i z.2.1)) :=
      contMDiff_fst.prodMk ((contMDiff_fst.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞)))
    have sd : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => readoutDepth w z.2.2) :=
      (contMDiff_snd.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞))
    exact (refr.comp ang).add (sd.smul (bn.comp ang))
  have disk (t : unitInterval) (i : Bool) (x : RoundAnnulus.Source d) : (A i t).f.map x∈(F i t).image := by
    have im := physical_image_halfCollar_of_inward (p t) (F i t) (j i) (jo i) (face i t)
      (inward i t) (col i t)
    exact (im.subset ⟨_,inside t i (mem_range_self x),hit i t x⟩).1
  refine ⟨A,m,cA,hit,fun i t => ?_,fun t => ?_,fun t x y => gap t _ (disk t false x) _ (disk t true y),ranges⟩
  · exact shell_completion_injective (p t).normal (j i) (sj i) (rj i) hw hwR (p t).curvature hq width room
      ha haR hae (mixed_signed_rays_injective (p t) (F i t) (j i) (jo i) (face i t) (inward i t)
        (col i t) (ext i t) (emb i t))
  · exact (disjoint_materialBand (p t) di (by linarith : R/2≤R)).mono (inside t false) (inside t true)

private def endTime : Bool → unitInterval
  | false => 0
  | true => 1

/-- One thickness realizes all four half-open endpoint registers. -/
theorem inward_readout_registers
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (col : ∀ i t, (F i t).toImmersedRegion.InnerNormalCollar (ν i t) R)
    (ext : ∀ i t, (F i t).IsTameBoundary e)
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (H : AmbientSpinSystem (Ambient d)) (ha : 0≤a) (haR : a<R) (ha8 : a<R/8) (hae : a<e) :
    ∃ (A : Bool → unitInterval → Point (RoundAnnulus.boundary d) (R/8))
      (m : Bool → C(unitInterval × RoundAnnulus.Source d,M)),
      (∀ i, Continuous (A i)) ∧
      (∀ i t x, (p t).f.map (m i (t,x))=(A i t).f.map x) ∧
      (∀ i t, Injective ((A i t).completedMap a)) ∧
      (∀ t, Disjoint (range (fun x => m false (t,x))) (range (fun x => m true (t,x)))) ∧
      (∀ t x y, δ≤dist ((A false t).f.map x) ((A true t).f.map y)) ∧
      ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
        let s := TameStateFamily.workingSource H (p t) a ha haR
        let C := original b a '' range (fun x => m i (t,x))
        C ⊆ occurrence (p t) a (range (j i)) ∧ s.regionSites C=s.regionSites (occurrence (p t) a (range (j i))) := by
  obtain ⟨w,hw,sites⟩ := common_closed_endpoint_registers H ha haR (p ∘ endTime)
    (fun _ i => range (j i)) (lo:=R/4) (by linarith [(p 0).positive])
  obtain ⟨A,m,cA,hit,comp,dis,far,marks⟩ := inward_readout_path p hs j sj rj jo di F ν col ext emb face
    inward gap hw.1.le hw.2 ha ha8 hae
  refine ⟨A,m,cA,hit,comp,dis,far,?_⟩
  intro t ht i
  dsimp only
  rw [marks]
  constructor
  · apply image_mono
    rw [ProtectedInnerCollar.region_eq_chart_image]
    exact image_mono (fun z hz => ⟨hz.1,hz.2.trans_lt hw.2⟩)
  · rcases ht with h | h
    · subst t; exact sites false i
    · have e' : t=1 := h
      subst t; exact sites true i

end Path
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.MovingAnnuli.material_separate_transport_of_completion,
      ``ExtendibilityPaper.SectionNine.MovingAnnuli.separated_material_joint_transport_of_completion,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_readout_path,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_readout_registers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
