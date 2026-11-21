import ExtendibilityPaper.Quantum.TameSelectedTransportReadoutReference
import ExtendibilityPaper.Quantum.TameSelectedReadoutLiftAlignment
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource
import ExtendibilityPaper.Quantum.TameSelectedTransport
import ExtendibilityPaper.Transport.AtlasPredicate

/-! Moving native readouts retain a prescribed finite physical reference
under the already constructed selected host transport. The geometric inputs
are actual completed inclusions and their collar placement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedTransportReadoutPath
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open ImmersedConstraints TameStateFamily TameCoreReadout FiniteSystem
open TameSelectedQuantumChart TameSelectedTransportReadoutReference Transport
universe u v w vH wH uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

/-- Completed readouts with identical original occurrences induce the same
physical original-coordinate channel, independently of completion widths. -/
theorem nativeReadout_eq_of_original
    {p : Point b R} {q : Point bH R} {a c₁ c₂ : ℝ}
    {ha : 0≤a} {haR : a<R} {hc₁ : 0≤c₁} {hc₁R : c₁<R}
    {hc₂ : 0≤c₂} {hc₂R : c₂<R}
    (e₁ : SourceEmbedding (workingSource H p a ha haR) (workingSource H q c₁ hc₁ hc₁R))
    (e₂ : SourceEmbedding (workingSource H p a ha haR) (workingSource H q c₂ hc₂ hc₂R))
    (hv₁ : e₁.map '' visibleRegion b a⊆visibleRegion bH c₁)
    (hv₂ : e₂.map '' visibleRegion b a⊆visibleRegion bH c₂)
    (he : ∀x,(e₁.map (original b a x)).val.1=(e₂.map (original b a x)).val.1)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A×OriginalBasis (H:=H) q)) :
    ((nativeReadout e₁ hv₁).ancilla A).mapState ρ=
      ((nativeReadout e₂ hv₂).ancilla A).mapState ρ := by
  have hemb : SelectedOriginalSubsource.embedding e₁ hv₁=SelectedOriginalSubsource.embedding e₂ hv₂ := by
    have hm : (SelectedOriginalSubsource.embedding e₁ hv₁).map=
        (SelectedOriginalSubsource.embedding e₂ hv₂).map := funext he
    generalize SelectedOriginalSubsource.embedding e₁ hv₁=e at hm ⊢
    generalize SelectedOriginalSubsource.embedding e₂ hv₂=e' at hm ⊢
    cases e
    cases e'
    cases hm
    rfl
  have hc : SelectedOriginalSubsource.channel e₁ hv₁=SelectedOriginalSubsource.channel e₂ hv₂ := by
    unfold SelectedOriginalSubsource.channel SelectedOriginalSubsource.originalCoordinates
    rw [hemb]
  simp only [nativeReadout,QChannel.mapState_ancilla_comp]
  rw [SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state,
    SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state,hc]

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {hw : 8*r<R}
variable (host : P→BufferedRelativePoint f KH (8*r) U)

/-- Concrete moving geometry for a single native readout. Every map is in
source coordinates. In particular, the original occurrence is retained. -/
structure Family (K : Set N) where
  point : P→Point b R
  continuous_point : Continuous point
  stationary : ∀q s n,n∈K →
    (point q).f.map (b.inclusion n)=(point s).f.map (b.inclusion n) ∧
      (point q).normal.map n=(point s).normal.map n
  buffer : ∀t,(point t).HasDataBuffer U (8*r)
  occurrence : P×M→MH
  continuous_occurrence : Continuous occurrence
  completion : P×Completion b (4*r)→Completion bH (4*r)
  continuous_completion : Continuous completion
  completion_physical : ∀t z,(host t).val.completedMap (4*r) (completion (t,z))=
    (point t).completedMap (4*r) z
  completion_original : ∀t x,completion (t,original b (4*r) x)=
    original bH (4*r) (occurrence (t,x))
  small : ∀t,SourceEmbedding
    (workingSource H (point t) (3*r) (by linarith) (by linarith))
    (workingSource H (host t).val (3*r) (by linarith) (by linarith))
  small_embedding : ∀t,IsEmbedding (small t).map
  small_original : ∀t x,(small t).map (original b (3*r) x)=
    original bH (3*r) (occurrence (t,x))
  small_witness : ∀t,(small t).map '' selectedWitnessRegion b (3*r) K (2*r)⊆
    selectedWitnessRegion bH (3*r) KH (2*r)
  deep : ∀t x,x∈selectedDeepOriginal (point t).collar K (5*r) →
    occurrence (t,x)∈selectedDeepOriginal (host t).val.collar KH (5*r)
  embedded : ∀t,InjOn (workingSource H (point t) (3*r) (by linarith) (by linarith)).map
    (selectedWitnessRegion b (3*r) K (2*r))
  enclosed : ∀t,(workingSource H (point t) (3*r) (by linarith) (by linarith)).map ''
    selectedWitnessRegion b (3*r) K (2*r)⊆X₀

variable {host} {K : Set N} (Y : Family (b:=b) (H:=H) (X₀:=X₀) (hr:=hr) (hw:=hw) host K)

theorem Family.small_visible (t : P) :
    (Y.small t).map '' visibleRegion b (3*r)⊆visibleRegion bH (3*r) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,(Y.small_original t x).symm⟩

def Family.readout (t : P) := nativeReadout (Y.small t) (Y.small_visible t)

def Family.large (t : P) : SourceEmbedding
    (workingSource H (Y.point t) (3*r) (by linarith) (by linarith))
    (workingSource H (host t).val (8*r) (by linarith) hw) :=
  (Y.small t).comp {
    map := inclusion (by linarith : 3*r≤8*r)
    injective := inclusion_injective (by linarith)
    physical := fun z=>(host t).val.completedMap_inclusion (by linarith : 3*r≤8*r) z }

@[simp] theorem Family.large_original (t : P) (x : M) :
    (Y.large t).map (original b (3*r) x)=original bH (8*r) (Y.occurrence (t,x)) := by
  change inclusion (by linarith : 3*r≤8*r) ((Y.small t).map (original b (3*r) x))=_
  rw [Y.small_original]
  rfl

theorem Family.large_visible (t : P) :
    (Y.large t).map '' visibleRegion b (3*r)⊆visibleRegion bH (8*r) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [Y.large_original]
  exact ⟨_,rfl⟩

theorem Family.large_readout (t : P) (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A×OriginalBasis (H:=H) (host t).val)) :
    ((nativeReadout (Y.large t) (Y.large_visible t)).ancilla A).mapState ρ=
      ((Y.readout t).ancilla A).mapState ρ := by
  apply nativeReadout_eq_of_original
  intro x
  rw [Y.large_original,Y.small_original]
  rfl

def Family.visibleImage (t : P) : Set (Completion bH (8*r)) :=
  (Y.large t).map '' visibleRegion b (3*r)

theorem Family.visibleImage_embedded (t : P) :
    InjOn (workingSource H (host t).val (8*r) (by linarith) hw).map (Y.visibleImage t) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ he
  rw [(Y.large t).physical,(Y.large t).physical] at he
  exact congrArg (Y.large t).map (Y.embedded t
    (visibleRegion_subset_selectedWitnessRegion b (3*r) K (2*r) hx)
    (visibleRegion_subset_selectedWitnessRegion b (3*r) K (2*r) hz) he)

theorem Family.visibleImage_enclosed (t : P) :
    (workingSource H (host t).val (8*r) (by linarith) hw).map '' Y.visibleImage t⊆X₀ := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rw [(Y.large t).physical]
  exact Y.enclosed t ⟨z,visibleRegion_subset_selectedWitnessRegion b (3*r) K (2*r) hz,rfl⟩

/-- Both protected-core containments follow from the actual anchor lifts.
The comparison is the chart already chosen by the selected host atlas. -/
theorem Family.exists_open_chart_core
    (hhost : Continuous host) (t₀ : P)
    {data : BallDataOn H U R} {hrR : r≤R}
    (C : Chart.{u,vH,wH,uA} data f KH hr hw hrR (host t₀)) :
    ∃V:Set P, IsOpen V ∧ t₀∈V ∧ ∃hV:V⊆host ⁻¹' C.domain,
      ∀q (hq:q∈V) s (hs:s∈V),
        (transportedEmbedding C (hV hq) (hV hs) (Y.small s)).map ''
            (original b (3*r) '' selectedDeepOriginal (Y.point s).collar K (5*r))⊆Y.visibleImage q ∧
        (transportedEmbedding C (hV hq) (hV hs) (Y.small s)).map ''
            (original b (3*r) '' selectedDeepOriginal (Y.point s).collar K (5*r))⊆
          TameSelectedMacroRecovery.cut (host q).val (8*r) KH (-3*r) := by
  obtain ⟨aY⟩ := TameSelectedAnchoredChannel.exists_anchor (Y.point t₀) K hr hw
  let ystat : P→TameSelectedAnchoredChannel.stationaryRegion (Y.point t₀) K :=
    fun t=>⟨Y.point t,Y.stationary t t₀⟩
  have hystat : Continuous ystat := Y.continuous_point.subtype_mk _
  have hYo : IsOpen (Y.point ⁻¹' aY.domain) :=
    (aY.isOpen_preimage_stationaryRegion (Y.point t₀) (by intro n hn; exact ⟨rfl,rfl⟩)).preimage hystat
  let O : Set P := host ⁻¹' C.domain ∩ Y.point ⁻¹' aY.domain
  have hOo : IsOpen O := (C.isOpen_domain.preimage hhost).inter hYo
  have htO : t₀∈O := ⟨C.mem_domain,aY.mem_domain⟩
  let h : O→C.anchor.domain := fun t=>⟨(host t.val).val,t.property.1⟩
  let y : O→aY.domain := fun t=>⟨Y.point t.val,t.property.2⟩
  have hh : Continuous h := ((continuous_subtype_val.comp hhost).comp continuous_subtype_val).subtype_mk _
  have hy : Continuous y := (Y.continuous_point.comp continuous_subtype_val).subtype_mk _
  let J : O×Completion b (4*r)→Completion bH (4*r) := fun tz=>Y.completion (tz.1.val,tz.2)
  let j : O×M→MH := fun tx=>Y.occurrence (tx.1.val,tx.2)
  have hJ : Continuous J := Y.continuous_completion.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hj : Continuous j := Y.continuous_occurrence.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨W,hWo,htW,hW⟩ := TameSelectedReadoutLiftAlignment.exists_open_original_core_containment
    C.anchor aY h y hh hy J hJ j hj (fun t z=>Y.completion_physical t.val z)
    (fun t x=>Y.completion_original t.val x) (⟨t₀,htO⟩:O)
  let V : Set P := Subtype.val '' W
  have hVO : V⊆O := by rintro t ⟨t',_,rfl⟩; exact t'.property
  refine ⟨V,hOo.isOpenEmbedding_subtypeVal.isOpenMap _ hWo,⟨⟨t₀,htO⟩,htW,rfl⟩,
    fun t ht=>(hVO ht).1,?_⟩
  intro q hq s hs
  obtain ⟨qO,hqW,hqeq⟩ := (show ∃t∈W,t.val=q from hq)
  obtain ⟨sO,hsW,hseq⟩ := (show ∃t∈W,t.val=s from hs)
  have hqO : qO=(⟨q,hVO hq⟩:O) := Subtype.ext hqeq
  have hsO : sO=(⟨s,hVO hs⟩:O) := Subtype.ext hseq
  subst qO sO
  constructor
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨z,hz,he⟩ := hW ⟨q,hVO hq⟩ hqW ⟨s,hVO hs⟩ hsW x hx
    refine ⟨original b (3*r) z,⟨z,rfl⟩,?_⟩
    change (Y.large q).map (original b (3*r) z)=
      inclusion (by linarith : 4*r≤8*r)
        (anchoredTransition C.anchor.map hr C.anchor.cover C.anchor.height
          ⟨(host q).val,(hVO hq).1⟩ ⟨(host s).val,(hVO hs).1⟩
          ((Y.small s).map (original b (3*r) x)))
    rw [Y.large_original,Y.small_original,he]
    rfl
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply C.anchor.embedding_deep_core ⟨(host q).val,(hVO hq).1⟩ ⟨(host s).val,(hVO hs).1⟩
    refine ⟨original bH (3*r) (Y.occurrence (s,x)),⟨_,Y.deep s x hx,rfl⟩,?_⟩
    change (C.anchor.embedding (H:=H) _ _).map (original bH (3*r) (Y.occurrence (s,x)))=
      (C.anchor.embedding (H:=H) _ _).map ((Y.small s).map (original b (3*r) x))
    rw [Y.small_original]

def Family.reference (hX : Bornology.IsBounded X₀) (t : P) :
    QChannel (H.RegionBasis X₀ hX) (OriginalBasis (H:=H) (Y.point t)) :=
  FiniteSelectedReference.channel (Y.point t) (3*r) (by linarith) (by linarith) K r hX
    (Y.embedded t) (Y.enclosed t)

def Family.Known (hX : Bornology.IsBounded X₀)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρref : QState (A×H.RegionBasis X₀ hX)) (t : P)
    (ρ : QState (A×OriginalBasis (H:=H) (host t).val)) : Prop :=
  ((Y.readout t).ancilla A).mapState ρ=((Y.reference hX t).ancilla A).mapState ρref

theorem Family.known_on_visibleImage
    (hX : Bornology.IsBounded X₀) (t : P)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρref : QState (A×H.RegionBasis X₀ hX))
    (ρ : QState (A×OriginalBasis (H:=H) (host t).val)) (hknown : Y.Known hX A ρref t ρ) :
    (((workingSource H (host t).val (8*r) (by linarith) hw).restriction
      (Y.large_visible t)).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) hw (host t).val).ancilla A).mapState ρ)=
    ((FiniteEmbeddedWitness.toSource (workingSource H (host t).val (8*r) (by linarith) hw)
      (Y.visibleImage_embedded t) hX (Y.visibleImage_enclosed t)).ancilla A).mapState ρref := by
  apply TameSelectedReadoutReferencePropagation.known_reference_on_visible_image (Y.point t)
    (Y.large t) (Y.large_visible t) (Y.visibleImage_embedded t) hX (Y.visibleImage_enclosed t)
    K r (Y.embedded t) (Y.enclosed t) A _ ρref
  change ((nativeReadout (Y.large t) (Y.large_visible t)).ancilla A).mapState ρ=_
  rw [Y.large_readout]
  exact hknown

/-- The actual chart macro and the proved two core containments preserve
the full correlated native readout reference. -/
theorem Family.reference_of_chart_core
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU) {hrR : r≤R}
    (t₀ : P) (C : Chart.{u,vH,wH,uA} (BallDataOn.ofFiniteState (R:=R) hU σ)
      f KH hr hw hrR (host t₀))
    (q s : P) (hq : host q∈C.domain) (hs : host s∈C.domain)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(packingBound d 32:ℝ)^2)) (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    (hDB : (transportedEmbedding C hq hs (Y.small s)).map ''
      (original b (3*r) '' selectedDeepOriginal (Y.point s).collar K (5*r))⊆Y.visibleImage q)
    (hDcore : (transportedEmbedding C hq hs (Y.small s)).map ''
      (original b (3*r) '' selectedDeepOriginal (Y.point s).collar K (5*r))⊆
      TameSelectedMacroRecovery.cut (host q).val (8*r) KH (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρref : QState (A×H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref=(H.restriction hX hU hXU).mapState σ)
    (ρ : QState (A×OriginalBasis (H:=H) (host q).val))
    (hρ : ρ∈TameSelectedNearbyChannel.statesA (BallDataOn.ofFiniteState (R:=R) hU σ)
      KH hr hw hrR (host q).val A)
    (hknown : Y.Known hX A ρref q ρ) :
    Y.Known hX A ρref s (((C.channel hq hs).ancilla A).mapState ρ) := by
  exact reference_of_chart_channel hU hX hXU σ C hq hs (Y.point s) K
    hscale hmicro hsmall hK (Y.buffer s) (by linarith : 2*r<3*r)
    (Y.small s) (Y.small_embedding s) (Y.small_visible s)
    (Y.small_witness s)
    hdata (Y.large_visible q) (Y.visibleImage_embedded q) (Y.visibleImage_enclosed q)
    hDB hDcore (Y.embedded s) (Y.enclosed s) A ρ hρ ρref hmarginal
    (Y.known_on_visibleImage hX q A ρref ρ hknown)

/-- The native-reference predicate is preserved on an actual open germ of
each chosen chart. No propagation law is supplied as a premise. -/
theorem Family.locally_known
    (hhost : Continuous host)
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r)
    (hscale : r≤MainScales.macroscopic d*R) (hK : IsClopen K) (hKH : IsClopen KH)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρref : QState (A×H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref=(H.restriction hX hU hXU).mapState σ) :
    ((atlasWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ) f KH hr hmicro hsmall hscale hKH hdata A).pullback
      host hhost).LocallyPreservesPredicate (fun t ρ=>Y.Known hX A ρref t ρ.val) := by
  intro t₀
  let C := chosenChart.{u,vH,wH,uA} (BallDataOn.ofFiniteState (R:=R) hU σ)
    f KH hr hmicro hsmall hscale hKH hdata (host t₀)
  obtain ⟨V,hVo,htV,hV,hcore⟩ := Y.exists_open_chart_core hhost t₀ C
  refine ⟨host t₀,V,hVo,htV,hV,?_⟩
  intro q s hq hs ρ hknown
  change Y.Known hX A ρref s (((C.channel (hV hq) (hV hs)).ancilla A).mapState ρ.val)
  exact Y.reference_of_chart_core hU hX hXU σ t₀ C q s (hV hq) (hV hs)
    (MainScales.reconstruction_bound hr hscale) hmicro (MainScales.microscopic_bound hsmall)
    hK hdata (hcore q hq s hs).1 (hcore q hq s hs).2 A ρref hmarginal ρ.val ρ.property hknown

/-- The original selected host path channel preserves a moving readout's
entire finite physical reference, including an arbitrary correlated spectator.
The same channel and subdivision are retained. -/
theorem Family.path_reference
    (hhost : Continuous host)
    (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀) (hXU : X₀⊆U)
    (σ : H.RegionState U hU) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hscale : r≤(MainScales.constants d).macroscopic*R) (hK : IsClopen K) (hKH : IsClopen KH)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
    {q s : P} (γ : Path q s)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρref : QState (A×H.RegionBasis X₀ hX))
    (hmarginal : (QChannel.traceLeft A _).mapState ρref=(H.restriction hX hU hXU).mapState σ)
    (ρ : QState (A×OriginalBasis (H:=H) (host q).val))
    (hρ : ρ∈TameSelectedNearbyChannel.statesA (BallDataOn.ofFiniteState (R:=R) hU σ)
      KH hr hw (by linarith) (host q).val A)
    (hknown : Y.Known hX A ρref q ρ) :
    Y.Known hX A ρref s
      (((((TameSelectedTransport.bufferedTransport.{u,vH,wH,uA}
        (BallDataOn.ofFiniteState (R:=R) hU σ) f KH hr hmicro hsmall hscale hKH hdata).comparison
          (γ.map hhost)).forward).ancilla A).mapState ρ) := by
  let data := BallDataOn.ofFiniteState (R:=R) hU σ
  let hm := MainScales.constants_transport_bound hr hscale
  let L := atlasWithAncilla data f KH hr hmicro hsmall hm hKH hdata A
  have hlocal := Y.locally_known hhost hU hX hXU σ hmicro hsmall hm hK hKH hdata A ρref hmarginal
  have he := L.imagePath_preserves_predicate host hhost
    (fun t ρ=>Y.Known hX A ρref t ρ.val) hlocal γ ⟨ρ,hρ⟩ hknown
  rw [←TameSelectedTransport.bufferedTransportWithAncilla_toEquiv data f KH hr hmicro hsmall hscale hKH hdata A] at he
  change Y.Known hX A ρref s
    ((((TameSelectedTransport.bufferedTransportWithAncilla data f KH hr hmicro hsmall hscale hKH hdata A).comparison
      (γ.map hhost)).forward).mapState ρ) at he
  rw [TameSelectedTransport.bufferedTransportWithAncilla_forward] at he
  exact he

end ExtendibilityPaper.TameSelectedTransportReadoutPath

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.nativeReadout_eq_of_original,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.large_readout,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.visibleImage_embedded,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.visibleImage_enclosed,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.exists_open_chart_core,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.known_on_visibleImage,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.reference_of_chart_core,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.locally_known,
      ``ExtendibilityPaper.TameSelectedTransportReadoutPath.Family.path_reference] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in moving readout transport"
