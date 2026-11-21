import ExtendibilityPaper.SectionNine.FilledAnnulusSlide
import ExtendibilityPaper.SectionNine.FilledDiskIsotopy

/-! An entire marked spherical shell whose outer ball has a smooth filling
can be moved inside that ball to a concentric round shell. The isotopy here
is by embeddings of the full closed cylinder, smooth and regular on each
material sphere. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry Set Metric Topology
open scoped Manifold ContDiff unitInterval
variable {d : ℕ} [NeZero d] {E Y S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] (J : ModelWithCorners ℝ E Y) [TopologicalSpace S] [ChartedSpace Y S] [CompactSpace S]

private def regularLeaf (f : S → Ambient d) : Prop :=
  ContMDiff J (𝓡 d) ∞ f ∧ ∀ x, Function.Injective (mfderiv J (𝓡 d) f x)

omit [NeZero d] [CompactSpace S] in
private theorem radial_regular (c : Ambient d) {k : ℝ} (hk : k ≠ 0) {f : S → Ambient d}
    (hf : regularLeaf J f) : regularLeaf J (radial c k ∘ f) := by
  have hs (b : ℝ) : ContMDiff (𝓡 d) (𝓡 d) ∞ (radial c b) := by
    apply ContDiff.contMDiff
    unfold radial
    fun_prop
  have hp := (hs k).comp hf.1
  refine ⟨hp,fun x => ?_⟩
  have he : radial c k⁻¹ ∘ (radial c k ∘ f) = f := by
    funext z; simp only [Function.comp_apply,radial_comp,inv_mul_cancel₀ hk,radial_one]
  have hd := hf.2 x
  rw [← he,mfderiv_comp x ((hs _).mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))] at hd
  exact fun v w h => hd (congrArg (mfderiv (𝓡 d) (𝓡 d) (radial c k⁻¹) ((radial c k ∘ f) x)) h)

private def goodCylinder (U : Set (Ambient d)) (p : C(I × S, Ambient d)) : Prop :=
  IsClosedEmbedding p ∧ range p ⊆ U ∧ ∀ s : I, regularLeaf J (fun x => p (s,x))

theorem exists_filledAnnulus_isotopy (F : SmoothDiskEmbedding d)
    (a : C(I × S, Ambient d)) (hi : Function.Injective a) (hsub : range a ⊆ F.image)
    (houter : range (fun x => a (1,x)) = range F.boundaryMap)
    (hleaf : ∀ s : I, ContMDiff J (𝓡 d) ∞ (fun x => a (s,x)) ∧
      ∀ x, Function.Injective (mfderiv J (𝓡 d) (fun y => a (s,y)) x)) :
    ∃ (H : I → I × S → Ambient d) (R : ℝ), 0 < R ∧
      Continuous (fun z : I × (I × S) => H z.1 z.2) ∧
      (∀ p, H 0 p = a p) ∧ (∀ t, IsClosedEmbedding (H t) ∧ range (H t) ⊆ F.image ∧
        ∀ s : I, ContMDiff J (𝓡 d) ∞ (fun x => H t (s,x)) ∧
          ∀ x, Function.Injective (mfderiv J (𝓡 d) (fun y => H t (s,y)) x)) ∧
      range (H 1) = closedBall (F.map center) R \ ball (F.map center) (R/2) := by
  obtain ⟨G,R,hR,hG,hstart,hinside,hrange⟩ := exists_filledDisk_isotopy F
  let c := F.map center
  let m := sourceCoordinates F a hsub
  have hm : F.map ∘ m = a := funext (sourceCoordinates_spec F a hsub)
  have hmemb : IsEmbedding m := (F.isClosedEmbedding_map.isEmbedding.of_comp_iff (f := m)).mp
    (hm ▸ (a.continuous.isClosedEmbedding hi).isEmbedding)
  let first (t : I) (w : I × S) := (G t).map (m w)
  have hfirst : Continuous (fun w : I × (I × S) => first w.1 w.2) :=
    hG.comp (continuous_fst.prodMk (hmemb.continuous.comp continuous_snd))
  have hff (t : I) (s : I) : regularLeaf J (fun x => first t (s,x)) := by
    let p (x : S) := a (s,x)
    have hp : range p ⊆ F.image := fun _ ⟨x,h⟩ => hsub ⟨(s,x),h⟩
    have hcoords := smooth_sourceCoordinates J F hp (hleaf s).1
    refine ⟨(G t).map.contMDiff.comp hcoords,fun x => ?_⟩
    change Function.Injective (mfderiv J (𝓡 d) ((G t).map ∘ sourceCoordinates F p hp) x)
    rw [mfderiv_comp x ((G t).map.contMDiff.mdifferentiableAt (by simp)) (hcoords.mdifferentiableAt (by simp))]
    exact ((G t).differential_injective _).comp (regular_sourceCoordinates J F hp (hleaf s).1 x ((hleaf s).2 x))
  let b : C(I × S, Ambient d) := ⟨first 1,hfirst.comp (continuous_const.prodMk continuous_id)⟩
  have bIn (p : I × S) : b p ∈ (G 1).image := ⟨m p,rfl⟩
  have bBound (p : I × S) : dist (b p) c ≤ R := mem_closedBall.mp (hrange ▸ bIn p)
  have bOuter : range (fun x => b (1,x)) = sphere c R := by
    have e : range (fun x => b (1,x)) = range (G 1).boundaryMap := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨y,hy⟩ := houter ▸ mem_range_self (f := fun x => a (1,x)) x
        have he : RoundBall.boundaryInclusion d y = m (1,x) := F.injective
          (hy.trans (sourceCoordinates_spec F a hsub (1,x)).symm)
        exact ⟨y,congrArg (G 1).map he⟩
      · rintro ⟨y,rfl⟩
        obtain ⟨x,hx⟩ := houter.symm ▸ mem_range_self (f := F.boundaryMap) y
        have he : m (1,x) = RoundBall.boundaryInclusion d y := F.injective
          ((sourceCoordinates_spec F a hsub (1,x)).trans hx)
        exact ⟨x,congrArg (G 1).map he⟩
    rw [e,(G 1).boundaryMap_range_eq_frontier,hrange,frontier_closedBall _ hR.ne']
  have hbo (x : S) : dist (b (1,x)) c = R := mem_sphere.mp (bOuter ▸ mem_range_self x)
  let last : C(I × S, Ambient d) :=
    ⟨slide b c 1,(continuous_slide _ _ b.continuous).comp (continuous_const.prodMk continuous_id)⟩
  let firstMotion : ContinuousMap.HomotopyWith a b (goodCylinder J F.image) :=
    { toFun := fun w => first w.1 w.2
      continuous_toFun := hfirst
      map_zero_left := fun p => (hstart _).trans (sourceCoordinates_spec F a hsub p)
      map_one_left := fun _ => rfl
      prop' := fun t => ⟨(G t).isClosedEmbedding_map.comp (hmemb.continuous.isClosedEmbedding hmemb.injective),
        fun _ ⟨p,hp⟩ => hinside t ⟨m p,hp⟩,hff t⟩ }
  let lastMotion : ContinuousMap.HomotopyWith b last (goodCylinder J F.image) :=
    { toFun := fun w => slide b c w.1 w.2
      continuous_toFun := continuous_slide _ _ b.continuous
      map_zero_left := slide_zero _ _
      map_one_left := fun _ => rfl
      prop' := fun t => by
        refine ⟨slide_embedding _ c hR b.continuous ((G 1).injective.comp hmemb.injective) bBound hbo t,
          fun _ ⟨p,hp⟩ => hinside 1 (hrange.symm ▸ (hp ▸ slide_confined _ c hR.le bBound t p)),?_⟩
        intro s
        have hpos : 0 < 1+(t:ℝ) := by linarith [t.2.1]
        have hmax : 0 < max 1 ((t:ℝ)+s) := zero_lt_one.trans_le (le_max_left _ _)
        apply radial_regular J c (inv_ne_zero hpos.ne')
        exact radial_regular J c hmax.ne' (hff 1 (shellParameter ((t : ℝ) + s))) }
  let K := firstMotion.trans lastMotion
  refine ⟨fun t p => K (t,p),R,hR,K.continuous,K.map_zero_left,fun t => K.prop t,?_⟩
  have he : (fun p => K (1,p)) = last := funext K.map_one_left
  change range (fun p => K (1,p)) = _
  rw [he]
  exact slide_end_range _ _ hR bOuter

end ExtendibilityPaper.SectionNine.BridgeDisk
