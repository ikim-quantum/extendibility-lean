import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoreReadout

/-! Exact preservation of the one fixed anchor-core readout by the physical
anchored channel. Only the actual protected macro identity is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedAnchoredCoreReadout
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedMacroRecovery TameSelectedNearbyChannel ImmersedConstraints
open TameCoreReadout TameSelectedAnchoredChannel FiniteSystem

private theorem fromTarget_cast_coordinates
    {E : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q]
    {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)
    (V : Set P) (K : Set Q) (hK : e.map '' V = K)
    (X : Operator (s.RegionBasis V)) :
    (e.fromTarget V).toLinearMap ((t.restriction hK.subset).toLinearMap
      ((QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hK)
        (e.basisEquiv V))).toLinearMap X)) = X := by
  subst K
  rw [show (t.restriction (by rfl : e.map '' V ⊆ e.map '' V)).toLinearMap = LinearMap.id from
    restriction_self_linearMap]
  exact e.fromTarget_toTarget V X

private theorem cast_coordinates_fromTarget
    {E : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q]
    {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)
    (V : Set P) (K : Set Q) (hK : e.map '' V = K)
    (X : Operator (t.RegionBasis K)) :
    (QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hK)
      (e.basisEquiv V))).toLinearMap
      ((e.fromTarget V).toLinearMap ((t.restriction hK.subset).toLinearMap X)) = X := by
  subst K
  rw [show (t.restriction (by rfl : e.map '' V ⊆ e.map '' V)).toLinearMap = LinearMap.id from
    restriction_self_linearMap]
  exact e.toTarget_fromTarget V X

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
variable {K : Set N}
/-- The retained selected macro identity restricts to every actual subset
of the selected protected cut, preserving all spectator correlations. -/
theorem macroCore_restrict
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} p K Ψ)
    {D : Set (Completion b (8*r))} (hD : D ⊆ cut p (8*r) K (-3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans (cut_mono p (8*r) K (by linarith : -3*r ≤ 3*r)))).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) =
    (((workingSource H p (8*r) (by linarith) hw).restriction
      (hD.trans (cut_subset_visible p (by linarith) K (by linarith : -3*r ≤ 0)))).ancilla A).mapState
      (((fromOriginal (8*r) (by linarith) hw p).ancilla A).mapState ρ) := by
  let s := workingSource H p (8*r) (by linarith) hw
  have h := congrArg (((s.restriction hD).ancilla A).mapState) (hΨ (-3*r) le_rfl A ρ)
  change ((s.restriction hD).ancilla A).mapState
      (((s.restriction (cut_mono p (8*r) K (by linarith : -3*r ≤ 3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ)) =
    ((s.restriction hD).ancilla A).mapState
      (((TameSelectedNearbyChannel.coreReadout p K hr hw le_rfl).ancilla A).mapState ρ) at h
  rw [TameSelectedNearbyChannel.coreReadout, TameSelectedMacroWitnessReadout.deepReadout,
    QChannel.mapState_ancilla_comp] at h
  rw [s.restriction_trans_ancilla, s.restriction_trans_ancilla] at h
  exact h

variable (a : Anchor p K hr hw)

def smallAnchor (q : a.domain) : SourceEmbedding
    (workingSource H q.val (4*r) (by linarith) (by linarith))
    (workingSource H p (8*r) (by linarith) hw) where
  map := a.map q
  injective := (a.closed_map q).injective
  physical := a.physical q

def smallCore (q : a.domain) : Set (Completion b (4*r)) :=
  original b (4*r) '' sourceCore a q

theorem smallAnchor_core_image (q : a.domain) :
    (smallAnchor (H:=H) a q).map '' smallCore a q = fixedCore a := by
  rw [smallCore,Set.image_image]
  exact originalAnchor_image (H:=H) a q

def corePullback (q : a.domain) :
    QChannel (FixedBasis (H:=H) a) ((originalSource H q.val).RegionBasis (sourceCore a q)) :=
  ((originalAnchor a q).fromTarget (sourceCore a q)).comp
    ((workingSource H p (8*r) (by linarith) hw).restriction (originalAnchor_image a q).subset)

theorem corePullback_coreCoordinates (q : a.domain)
    (X : Operator ((originalSource H q.val).RegionBasis (sourceCore a q))) :
    (corePullback a q).toLinearMap ((coreCoordinates a q).toLinearMap X) = X :=
  fromTarget_cast_coordinates (originalAnchor a q) (sourceCore a q) (fixedCore a)
    (originalAnchor_image a q) X

theorem coreCoordinates_corePullback (q : a.domain) (X : Operator (FixedBasis (H:=H) a)) :
    (coreCoordinates a q).toLinearMap ((corePullback a q).toLinearMap X) = X :=
  cast_coordinates_fromTarget (originalAnchor a q) (sourceCore a q) (fixedCore a)
    (originalAnchor_image a q) X

def smallCorePullback (q : a.domain) :
    QChannel (FixedBasis (H:=H) a)
      ((workingSource H q.val (4*r) (by linarith) (by linarith)).RegionBasis (smallCore a q)) :=
  ((smallAnchor a q).fromTarget (smallCore a q)).comp
    ((workingSource H p (8*r) (by linarith) hw).restriction (smallAnchor_core_image a q).subset)

theorem smallCorePullback_coreReadout (q : a.domain) (X : Operator (OriginalBasis (H:=H) q.val)) :
    (smallCorePullback a q).toLinearMap ((coreReadout a q).toLinearMap X) =
      ((workingSource H q.val (4*r) (by linarith) (by linarith)).restriction
        (original_image_subset_visible (4*r) (sourceCore a q))).toLinearMap
        ((fromOriginal (4*r) (by linarith) (by linarith) q.val).toLinearMap X) := by
  let o := originalEmbedding (H:=H) (4*r) (by linarith) (by linarith : 4*r<R) q.val
  apply reindex_injective (o.basisEquiv (sourceCore a q)).symm
  change (o.fromTarget (sourceCore a q)).toLinearMap
      ((smallCorePullback a q).toLinearMap ((coreReadout a q).toLinearMap X)) = _
  have h := SourceEmbedding.fromTarget_compOn o (smallAnchor a q) (originalAnchor a q)
    (sourceCore a q) (fixedCore a) (fun _ _ => rfl)
    (smallAnchor_core_image a q).subset (originalAnchor_image a q).subset
    ((coreReadout a q).toLinearMap X)
  change _ = (corePullback a q).toLinearMap ((coreReadout a q).toLinearMap X) at h
  calc
    _ = (corePullback a q).toLinearMap ((coreReadout a q).toLinearMap X) := h
    _ = (originalSubsetReadout q.val (sourceCore a q)).toLinearMap X := by
      change (corePullback (H:=H) a q).toLinearMap ((coreCoordinates a q).toLinearMap
        ((originalSubsetReadout q.val (sourceCore a q)).toLinearMap X)) = _
      exact corePullback_coreCoordinates (H:=H) a q
        ((originalSubsetReadout q.val (sourceCore a q)).toLinearMap X)
    _ = _ := by
      rw [originalSubsetReadout_toTarget]
      exact (o.fromTarget_toTarget (sourceCore a q) _).symm

/-- The actual transition on the whole original source, before increasing width. -/
def transitionOriginal (q s : a.domain) : SourceEmbedding
    (originalSource H s.val) (workingSource H q.val (4*r) (by linarith) (by linarith)) where
  map x := anchoredTransition a.map hr a.cover a.height q s (original b (3*r) x)
  injective := (anchoredTransition_injective a.map hr a.cover a.height
    (fun q => (a.closed_map q).injective) q s).comp (original_injective b (3*r))
  physical x := (anchoredTransition_physical a.map hr a.cover a.height p Subtype.val
    a.physical q s (original b (3*r) x)).trans (s.val.completedMap_original (3*r) x)

theorem transitionOriginal_anchor (q s : a.domain) (x : M) :
    (smallAnchor (H:=H) a q).map ((transitionOriginal (H:=H) a q s).map x) =
      (originalAnchor (H:=H) a s).map x := by
  exact anchoredTransition_right a.map hr a.cover a.height q s (original b (3*r) x)

theorem transitionOriginal_core_subset (q s : a.domain) :
    (transitionOriginal (H:=H) a q s).map '' sourceCore a s ⊆ smallCore a q := by
  rintro _ ⟨x,hx,rfl⟩
  have hxK : a.map s (original b (4*r) x) ∈ fixedCore a := hx
  obtain ⟨_,⟨m,hm,rfl⟩,he⟩ := a.deep_cover q hxK
  have hpoint : original b (4*r) m = (transitionOriginal (H:=H) a q s).map x := by
    apply (a.closed_map q).injective
    exact he.trans (transitionOriginal_anchor (H:=H) a q s x).symm
  refine ⟨m,?_,hpoint⟩
  change a.map q (original b (4*r) m) ∈ fixedCore a
  rwa [he]

theorem transitionOriginal_readout (q s : a.domain) (X : Operator (OriginalBasis (H:=H) q.val)) :
    (coreCoordinates a s).toLinearMap
      (((transitionOriginal a q s).fromTarget (sourceCore a s)).toLinearMap
        (((workingSource H q.val (4*r) (by linarith) (by linarith)).restriction
          ((transitionOriginal_core_subset a q s).trans
            (original_image_subset_visible (4*r) (sourceCore a q)))).toLinearMap
          ((fromOriginal (4*r) (by linarith) (by linarith) q.val).toLinearMap X))) =
      (coreReadout a q).toLinearMap X := by
  let t := workingSource H q.val (4*r) (by linarith) (by linarith : 4*r<R)
  have h := SourceEmbedding.restriction_fromTarget_compOn
    (transitionOriginal a q s) (smallAnchor a q) (originalAnchor a s)
    (sourceCore a s) (smallCore a q) (fixedCore a)
    (fun x _ => transitionOriginal_anchor a q s x)
    (transitionOriginal_core_subset a q s) (smallAnchor_core_image a q).subset
    (originalAnchor_image a s).subset ((coreReadout a q).toLinearMap X)
  change ((transitionOriginal a q s).fromTarget (sourceCore a s)).toLinearMap
    ((t.restriction (transitionOriginal_core_subset a q s)).toLinearMap
      ((smallCorePullback a q).toLinearMap ((coreReadout a q).toLinearMap X))) =
    (corePullback a s).toLinearMap ((coreReadout a q).toLinearMap X) at h
  rw [smallCorePullback_coreReadout] at h
  have hcomp := restriction_comp (H:=t.localBasis) (t.regionSites_mono
    (original_image_subset_visible (4*r) (sourceCore a q)))
    (t.regionSites_mono (transitionOriginal_core_subset (H:=H) a q s))
    ((fromOriginal (H:=H) (4*r) (by linarith) (by linarith) q.val).toLinearMap X)
  have hh := (congrArg ((transitionOriginal a q s).fromTarget (sourceCore a s)).toLinearMap
    hcomp).symm.trans h
  exact (congrArg (coreCoordinates a s).toLinearMap hh).trans
    (coreCoordinates_corePullback a s _)

/-- The same transition, in the actual grown width-eight host. -/
def hostOriginal (q s : a.domain) : SourceEmbedding
    (originalSource H s.val) (workingSource H q.val (8*r) (by linarith) hw) where
  map x := (a.embedding (H:=H) q s).map (original b (3*r) x)
  injective := (a.embedding q s).injective.comp (original_injective b (3*r))
  physical x := ((a.embedding q s).physical (original b (3*r) x)).trans
    (s.val.completedMap_original (3*r) x)

theorem hostOriginal_core_protected (q s : a.domain) :
    (hostOriginal (H:=H) a q s).map '' sourceCore a s ⊆ cut q.val (8*r) K (-3*r) := by
  have hcut : cut q.val (8*r) K (-3*r) = original b (8*r) '' selectedDeepOriginal q.val.collar K (3*r) := by
    simpa only [neg_mul] using cut_eq_original_image q.val (8*r) (3*r) K
      (by linarith) hw (by linarith) (by linarith)
  rw [hcut]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm,he⟩ := transitionOriginal_core_subset (H:=H) a q s ⟨x,hx,rfl⟩
  refine ⟨m,(sourceCore_sandwich a q).2 hm,?_⟩
  exact congrArg (WorkingCollar.inclusion (by linarith : 4*r≤8*r)) he

theorem hostOriginal_core_visible (q s : a.domain) :
    (hostOriginal (H:=H) a q s).map '' sourceCore a s ⊆ visibleRegion b (8*r) :=
  (hostOriginal_core_protected a q s).trans
    ((cut_mono q.val (8*r) K (by linarith : -3*r≤-2*r)).trans
      (TameSelectedMacroRecovery.cut_subset_visible q.val (by linarith) K (by linarith : -2*r≤0)))

theorem hostOriginal_readout (q s : a.domain)
    (X : Operator (OriginalBasis (H:=H) q.val)) :
    (coreCoordinates a s).toLinearMap
      (((hostOriginal a q s).fromTarget (sourceCore a s)).toLinearMap
        (((workingSource H q.val (8*r) (by linarith) hw).restriction
          (hostOriginal_core_visible a q s)).toLinearMap
          ((fromOriginal (8*r) (by linarith) hw q.val).toLinearMap X))) =
      (coreReadout a q).toLinearMap X := by
  let w := widthEmbedding (H:=H) (by linarith : 0≤4*r) (by linarith : 4*r<R)
    (by linarith : 0≤8*r) hw q.val (by linarith : 4*r≤8*r)
  have hV := (transitionOriginal_core_subset (H:=H) a q s).trans
    (original_image_subset_visible (4*r) (sourceCore a q))
  have hW : w.map '' ((transitionOriginal (H:=H) a q s).map '' sourceCore a s) ⊆ visibleRegion b (8*r) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hostOriginal_core_visible (H:=H) a q s ⟨x,hx,rfl⟩
  have h := SourceEmbedding.fromTarget_compOn (transitionOriginal a q s) w (hostOriginal a q s)
    (sourceCore a s) (visibleRegion b (8*r)) (fun _ _ => rfl) hW
    (hostOriginal_core_visible a q s) ((fromOriginal (8*r) (by linarith) hw q.val).toLinearMap X)
  have hwidth := widthSubsetReadout_fromOriginal (H:=H)
    (by linarith : 0≤4*r) (by linarith : 4*r<R) (by linarith : 0≤8*r) hw q.val
    (by linarith : 4*r≤8*r) ((transitionOriginal a q s).map '' sourceCore a s) hV hW X
  have hh := congrArg ((transitionOriginal a q s).fromTarget (sourceCore a s)).toLinearMap hwidth
  exact (congrArg (coreCoordinates a s).toLinearMap (h.symm.trans hh)).trans
    (transitionOriginal_readout a q s X)

theorem hostOriginal_readout_ancilla (q s : a.domain)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × OriginalBasis (H:=H) q.val)) :
    ((coreCoordinates a s).ancilla A).toLinearMap
      ((((hostOriginal a q s).fromTarget (sourceCore a s)).ancilla A).toLinearMap
        ((((workingSource H q.val (8*r) (by linarith) hw).restriction
          (hostOriginal_core_visible a q s)).ancilla A).toLinearMap
          (((fromOriginal (8*r) (by linarith) hw q.val).ancilla A).toLinearMap X))) =
      ((coreReadout a q).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (hostOriginal_readout a q s (Matrix.bipartiteBlock X i j)) x) y

theorem originalSubset_channel_host (q s : a.domain)
    (X : Operator (Host (H:=H) q.val K hr hw)) :
    (originalSubsetReadout s.val (sourceCore a s)).toLinearMap
      ((TameNearbyWitnessRestriction.channel (a.embedding q s)
        (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K
          (a.embedding_witness q s))).toLinearMap X) =
      ((hostOriginal a q s).fromTarget (sourceCore a s)).toLinearMap
        (((workingSource H q.val (8*r) (by linarith) hw).restriction
          ((hostOriginal_core_protected a q s).trans
            (cut_mono q.val (8*r) K (by linarith : -3*r≤3*r)))).toLinearMap X) := by
  rw [TameNearbyCoreReadout.originalSubsetReadout_channel]
  exact SourceEmbedding.fromTarget_compOn
    (originalEmbedding (H:=H) (3*r) (by linarith) (by linarith) s.val)
    (a.embedding q s) (hostOriginal a q s) (sourceCore a s) (cut q.val (8*r) K (3*r))
    (fun _ _ => rfl)
    (TameNearbyCoreReadout.subsetImage_subset (a.embedding q s)
      (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K
        (a.embedding_witness q s)) (sourceCore a s))
    ((hostOriginal_core_protected (H:=H) a q s).trans
      (cut_mono q.val (8*r) K (by linarith : -3*r≤3*r))) X

theorem originalSubset_channel_host_ancilla (q s : a.domain)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × Host (H:=H) q.val K hr hw)) :
    ((originalSubsetReadout s.val (sourceCore a s)).ancilla A).toLinearMap
      (((TameNearbyWitnessRestriction.channel (a.embedding q s)
        (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K
          (a.embedding_witness q s))).ancilla A).toLinearMap X) =
      (((hostOriginal a q s).fromTarget (sourceCore a s)).ancilla A).toLinearMap
        ((((workingSource H q.val (8*r) (by linarith) hw).restriction
          ((hostOriginal_core_protected a q s).trans
            (cut_mono q.val (8*r) K (by linarith : -3*r≤3*r)))).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (originalSubset_channel_host a q s
    (Matrix.bipartiteBlock X i j)) x) y

/-- The same fixed core is preserved for every joint state by the actual
anchored channel and its preselected macro channel. -/
theorem coreReadout_channel (q s : a.domain)
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (hΨ : MacroCore.{u,v,w,uA} q.val K Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) :
    ((coreReadout a s).ancilla A).mapState (((a.channel q s Ψ).ancilla A).mapState ρ) =
      ((coreReadout a q).ancilla A).mapState ρ := by
  rw [coreReadout,Anchor.channel,QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
  apply QState.ext
  have hm := macroCore_restrict Ψ hΨ
    (hostOriginal_core_protected (H:=H) a q s) A ρ
  have hmacro := congrArg QState.val hm
  change ((coreCoordinates a s).ancilla A).toLinearMap
    (((originalSubsetReadout s.val (sourceCore a s)).ancilla A).toLinearMap
      (((TameNearbyWitnessRestriction.channel (a.embedding q s)
        (TameSelectedWitnessRestriction.visible_subset_host (a.embedding q s) K
          (a.embedding_witness q s))).ancilla A).toLinearMap
          ((Ψ.ancilla A).toLinearMap ρ.val))) = _
  rw [originalSubset_channel_host_ancilla]
  exact (congrArg ((coreCoordinates a s).ancilla A).toLinearMap
    (congrArg (((hostOriginal a q s).fromTarget (sourceCore a s)).ancilla A).toLinearMap
      hmacro)).trans (hostOriginal_readout_ancilla a q s A ρ.val)

end ExtendibilityPaper.TameSelectedAnchoredCoreReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.macroCore_restrict,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.smallCorePullback_coreReadout,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.transitionOriginal_readout,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.hostOriginal_core_protected,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.hostOriginal_readout_ancilla,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout_channel] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
