import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportCore
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportPrescribed
import ExtendibilityPaper.SectionNine.FiberCoordinates

/-! Section 7's native moving readout, constructed from the material
occurrence in the bridge and injectivity of its physical restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar TameSelectedQuantumChart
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

/-- The same map of host points, viewed with its finite data buffer and no
fixed boundary labels, as used in unrestricted bridge transport. -/
def materialHost (q : P → Point bH R) (t₀ : P) {U : Set (Ambient d)} {a : ℝ}
    (guard : ∀ t, (q t).HasDataBuffer U a) (t : P) : BufferedRelativePoint (q t₀) ∅ a U :=
  ⟨q t,fun _ h => h.elim,guard t⟩

theorem continuous_materialHost {q : P → Point bH R} (hq : Continuous q) (t₀ : P)
    {U : Set (Ambient d)} {a : ℝ} (guard : ∀ t, (q t).HasDataBuffer U a) :
    Continuous (materialHost q t₀ guard) := hq.subtype_mk _

private theorem empty_deep (p : Point b R) (k : ℝ) :
    selectedDeepOriginal p.collar ∅ k=deepOriginal p.collar k := by
  simp [selectedDeepOriginal,deepOriginal]

/-- At a prescribed quantum scale it suffices that the actual material
completion of width eight is embedded. Every host witness field is derived
from the original material occurrence in the immersed host. -/
theorem material_readout_at_scale (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    {r : ℝ} (hr : 0<r) (hw : 8*r<R) (hi : ∀ t, Function.Injective ((p t).completedMap (8*r)))
    (t₀ : P) (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) :
    ∃ Y : Family (b:=b) (H:=H) (X₀:=U) (hr:=hr) (hw:=hw)
      (materialHost q t₀ guard) ∅, Y.point=p ∧ Y.occurrence=j := by
  have hI (t : P) (a : ℝ) (ha : a≤8*r) : Function.Injective ((p t).completedMap a) := by
    intro x y he
    apply WorkingCollar.inclusion_injective ha
    apply hi t
    simpa only [Point.completedMap_inclusion] using he
  obtain ⟨J₃,hP₃,hO₃,hW₃⟩ := exists_prescribed_width_lift p q hp hq j hj (w:=3*r) (by positivity) (by linarith)
  obtain ⟨J₄,hP₄,hO₄,_⟩ := exists_prescribed_width_lift p q hp hq j hj (w:=4*r) (by positivity) (by linarith)
  obtain ⟨J₈,hP₈,_,_⟩ := exists_prescribed_width_lift p q hp hq j hj (w:=8*r) (by positivity) hw
  have hJ₃ (t : P) : IsClosedEmbedding (fun z => J₃ (t,z)) :=
    (J₃.continuous.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
      (fun x y h => hI t _ (by linarith) ((hP₃ t x).symm.trans ((congrArg _ h).trans (hP₃ t y))))
  have hbuf (t : P) : (p t).HasDataBuffer U (8*r) := fun z => hP₈ t z ▸ guard t (J₈ (t,z))
  refine ⟨{
    point := p
    continuous_point := hp
    stationary := fun _ _ _ h => h.elim
    buffer := hbuf
    occurrence := j
    continuous_occurrence := j.continuous
    completion := J₄
    continuous_completion := J₄.continuous
    completion_physical := hP₄
    completion_original := hO₄
    small := fun t => ⟨fun z => J₃ (t,z),(hJ₃ t).injective,hP₃ t⟩
    small_embedding := fun t => (hJ₃ t).isEmbedding
    small_original := hO₃
    small_witness := ?_
    deep := ?_
    embedded := fun t => (hI t (3*r) (by linarith)).injOn
    enclosed := ?_ },rfl,rfl⟩
  · intro t
    rw [selectedWitnessRegion_empty _ _ (by positivity),selectedWitnessRegion_empty _ _ (by positivity)]
    rintro _ ⟨z,hz,rfl⟩
    exact hz.trans_le (hW₃ t z)
  · intro t x hx
    rw [empty_deep] at hx
    change j (t,x) ∈ selectedDeepOriginal (q t).collar ∅ (5*r)
    rw [empty_deep]
    exact occurrence_deep (p t) (q t) (a:=8*r) (by positivity) (by linarith) hw
      (hi t) ⟨fun y => j (t,y),
        j.continuous.comp (continuous_const.prodMk continuous_id)⟩ (hj t) hx
  · rintro t _ ⟨z,_,rfl⟩
    exact ((hbuf t).restrict (by linarith : 3*r≤8*r)).range_subset ⟨z,rfl⟩

/-- The original embedded annular occurrence supplies all geometric fields
of the Section 7 moving-readout family on one positive interval of scales. -/
theorem exists_material_readout (p : P → Point b R) (q : P → Point bH R)
    (hp : Continuous p) (hq : Continuous q) (j : C(P × M,MH))
    (hj : ∀ t x, (q t).f.map (j (t,x))=(p t).f.map x)
    (hi : ∀ t, Function.Injective (p t).f.map) (hR : 0<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ r (hr : 0<r) (h8 : 8*r≤ε) (hw : 8*r<R)
      (t₀ : P) (U : Set (Ambient d)) (guard : ∀ t, (q t).HasDataBuffer U (8*r))
      (H : AmbientSpinSystem.{0,u} (Ambient d)),
      ∃ Y : Family (b:=b) (H:=H) (X₀:=U) (hr:=hr) (hw:=hw)
        (materialHost q t₀ guard) ∅, Y.point=p ∧ Y.occurrence=j := by
  obtain ⟨ε,hε,hεR,hiε⟩ := Point.exists_uniform_small_embedded_completion p hp hR hi
  exact ⟨ε,hε,hεR,fun r hr h8 hw t₀ U guard H => material_readout_at_scale p q hp hq j hj hr hw
    (fun t => (hiε t _ (by positivity) h8).injective) t₀ U guard H⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli
