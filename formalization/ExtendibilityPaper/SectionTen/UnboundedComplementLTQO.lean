import ExtendibilityPaper.SectionTen.UnboundedComplementExterior

/-! Lemmas `lemma:ltqo_to_sltqo` and `lemma:sltqo_to_larger_ltqo` of
Section 10 with an unbounded exterior.

The manuscript's proofs take a pure ground state `ψ` of the whole system and
use the complement of the window `W = A^{+L}` as the purifying system of
`ψ` on `W`. Definition `definition:spherical_ltqo` is formalized with
arbitrary finite purifications. The two forms of the equality test agree
for a pure global state: every state of the collar and the exterior that
agrees with `ψ` on the exterior is the image of `ψ` under a channel on `W`,
and such a channel is determined on every finite purification by its action
on `ψ`. Both statements use purity of `ψ` as a state of the unbounded
system and fail on each finite part of the exterior. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Matrix LocalPurifiabilityEntropy MarkovTensor
open scoped ComplexOrder

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

section Restriction

variable {D P K : Finset Ω}

/-- The coordinates discarded when the first of two disjoint regions is
restricted. -/
def unionLeftDiscard (hDP : Disjoint D P) (_hKD : K ⊆ D) :
    Basis H ((D ∪ P) \ (K ∪ P)) ≃ Basis H (D \ K) where
  toFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hiD, hiK⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left P hiD, ?_⟩
    intro hi
    rcases Finset.mem_union.mp hi with hiK' | hiP
    · exact hiK hiK'
    · exact Finset.disjoint_left.mp hDP hiD hiP⟩
  invFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hi, hnot⟩
    have hiP : i.val ∉ P := fun hiP => hnot (Finset.mem_union_right K hiP)
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_right hiP, ?_⟩
    exact fun hiK => hnot (Finset.mem_union_left P hiK)⟩
  left_inv _z := rfl
  right_inv _z := rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionLeft_paste (hDP : Disjoint D P) (hKD : K ⊆ D)
    (k : Basis H K) (p : Basis H P) (z : Basis H (D \ K)) :
    paste (Finset.union_subset_union hKD (Finset.Subset.refl P))
      ((unionSplit (hDP.mono_left hKD)).symm (k, p))
      ((unionLeftDiscard hDP hKD).symm z) =
      (unionSplit hDP).symm (paste hKD k z, p) := by
  funext i
  by_cases hiK : i.val ∈ K
  · simp [paste, unionSplit, Finset.mem_union, hiK, hKD hiK]
  · by_cases hiD : i.val ∈ D
    · have hiP : i.val ∉ P := fun h => Finset.disjoint_left.mp hDP hiD h
      simp [paste, unionSplit, unionLeftDiscard, Finset.mem_union, hiK, hiD, hiP]
    · have hiP : i.val ∈ P := (Finset.mem_union.mp i.property).resolve_left hiD
      simp [paste, unionSplit, Finset.mem_union, hiK, hiD, hiP]

/-- Restricting the first of two disjoint regions acts on the first tensor
factor. -/
theorem restriction_union_left_subregion (hDP : Disjoint D P) (hKD : K ⊆ D)
    (X : Operator (Basis H (D ∪ P))) :
    (QChannel.reindex (unionSplit (hDP.mono_left hKD))).toLinearMap
      ((restriction (Finset.union_subset_union hKD (Finset.Subset.refl P))).toLinearMap X) =
    tensorMapId (restriction hKD).toLinearMap
      ((QChannel.reindex (unionSplit hDP)).toLinearMap X) := by
  ext ⟨k, p⟩ ⟨k', p'⟩
  change (restriction _).toLinearMap X
    ((unionSplit (hDP.mono_left hKD)).symm (k, p))
    ((unionSplit (hDP.mono_left hKD)).symm (k', p')) =
    (restriction hKD).toLinearMap
      (bipartiteSlice ((QChannel.reindex (unionSplit hDP)).toLinearMap X) p p') k k'
  simp only [restriction_apply]
  change (∑ z, X (paste _ ((unionSplit _).symm (k, p)) z)
      (paste _ ((unionSplit _).symm (k', p')) z)) =
    ∑ z : Basis H (D \ K), X ((unionSplit hDP).symm (paste hKD k z, p))
      ((unionSplit hDP).symm (paste hKD k' z, p'))
  have hs := Equiv.sum_comp (unionLeftDiscard (H := H) hDP hKD).symm
    (fun z => X (paste (Finset.union_subset_union hKD (Finset.Subset.refl P))
      ((unionSplit (hDP.mono_left hKD)).symm (k, p)) z)
      (paste (Finset.union_subset_union hKD (Finset.Subset.refl P))
        ((unionSplit (hDP.mono_left hKD)).symm (k', p')) z))
  simp_rw [unionLeft_paste] at hs
  exact hs.symm

theorem split_restrictState_left (hDP : Disjoint D P) (hKD : K ⊆ D)
    (ρ : QState (Basis H (D ∪ P))) :
    (QChannel.reindex (unionSplit (hDP.mono_left hKD))).mapState
      (restrictState (Finset.union_subset_union hKD (Finset.Subset.refl P)) ρ) =
    (amplifyLeft (restriction hKD)).mapState
      ((QChannel.reindex (unionSplit hDP)).mapState ρ) :=
  QState.ext (restriction_union_left_subregion hDP hKD ρ.val)

theorem split_injective {S T : Finset Ω} (hd : Disjoint S T) :
    Function.Injective fun ρ : QState (Basis H (S ∪ T)) =>
      (QChannel.reindex (unionSplit hd)).mapState ρ := by
  intro ρ τ h
  exact QState.ext (reindex_injective _ (congrArg QState.val h))

end Restriction

section Channels

variable {A B C Z : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z]

theorem ancilla_comp_mapState (Φ₂ : QChannel B C) (Φ₁ : QChannel A B) (ρ : QState (Z × A)) :
    ((Φ₂.comp Φ₁).ancilla Z).mapState ρ =
      (Φ₂.ancilla Z).mapState ((Φ₁.ancilla Z).mapState ρ) :=
  QState.ext (LinearMap.congr_fun
    (idTensorMapLM_comp (δ := Z) Φ₁.toLinearMap Φ₂.toLinearMap) ρ.val)

theorem amplifyLeft_comp_mapState (Φ₂ : QChannel B C) (Φ₁ : QChannel A B)
    (ρ : QState (A × Z)) :
    (amplifyLeft (Φ₂.comp Φ₁)).mapState ρ =
      (amplifyLeft Φ₂).mapState ((amplifyLeft Φ₁).mapState ρ) :=
  QState.ext (LinearMap.congr_fun
    (tensorMapIdLM_comp (δ := Z) Φ₁.toLinearMap Φ₂.toLinearMap) ρ.val)

/-- A channel on the first factor commutes with discarding the second. -/
theorem traceRight_amplifyLeft (Φ : QChannel A B) (ρ : QState (A × Z)) :
    (QChannel.traceRight B Z).mapState ((amplifyLeft Φ).mapState ρ) =
      Φ.mapState ((QChannel.traceRight A Z).mapState ρ) := by
  apply QState.ext
  change partialTraceRight (tensorMapId Φ.toLinearMap ρ.val) =
    Φ.toLinearMap (partialTraceRight ρ.val)
  have hX : partialTraceRight ρ.val = ∑ d, bipartiteSlice ρ.val d d := by
    ext i j
    simp only [partialTraceRight_apply, Matrix.sum_apply, bipartiteSlice_apply]
  rw [hX, map_sum]
  ext i j
  simp only [partialTraceRight_apply, tensorMapId_apply, Matrix.sum_apply]

/-- A channel on the second factor commutes with discarding the first. -/
theorem traceLeft_ancilla (Φ : QChannel A B) (ρ : QState (Z × A)) :
    (QChannel.traceLeft Z B).mapState ((Φ.ancilla Z).mapState ρ) =
      Φ.mapState ((QChannel.traceLeft Z A).mapState ρ) := by
  apply QState.ext
  change (QChannel.traceLeft Z B).toLinearMap ((Φ.ancilla Z).toLinearMap ρ.val) =
    Φ.toLinearMap ((QChannel.traceLeft Z A).toLinearMap ρ.val)
  rw [QChannel.traceLeft_apply, QChannel.traceLeft_apply]
  exact ancilla_traceLeft Φ ρ.val

/-- Exchanging the two factors turns a channel on the second factor into
the same channel on the first. -/
theorem amplifyLeft_relabel_prodComm (Φ : QChannel A B) (ρ : QState (Z × A)) :
    (amplifyLeft Φ).mapState (relabel (Equiv.prodComm Z A) ρ) =
      relabel (Equiv.prodComm Z B) ((Φ.ancilla Z).mapState ρ) := by
  apply QState.ext
  ext ⟨b, z⟩ ⟨b', z'⟩
  rfl

end Channels

variable {O M C W X : Finset Ω}

/-- The marginal on the window of the separated state of the window and a
finite part of its exterior. -/
theorem traceRight_windowState (ψ : GlobalState H) (F : ExteriorIndex W) :
    (QChannel.traceRight (Basis H W) (Basis H F.1)).mapState (windowState ψ W F) =
      ψ.state W := by
  rw [windowState, ← restrictState_union_left F.2]
  exact ψ.consistent Finset.subset_union_left

/-- The separated state on a subregion of the window and a finite part of
the exterior is a restriction on the first factor. -/
theorem split_state_union {S : Finset Ω} (hSW : S ⊆ W) (ψ : GlobalState H)
    (F : ExteriorIndex W) :
    (QChannel.reindex (unionSplit (F.2.mono_left hSW))).mapState (ψ.state (S ∪ F.1)) =
      (amplifyLeft (restriction hSW)).mapState (windowState ψ W F) := by
  rw [windowState, ← split_restrictState_left F.2 hSW,
    ψ.consistent (Finset.union_subset_union hSW (Finset.Subset.refl F.1))]

/-- Two channels on the window that agree on one finite purification of a
global state on the window agree on that state together with every finite
part of the exterior. This direction holds for every global state. -/
theorem window_channel_eq_of_purification (ψ : GlobalState H)
    {Z : Type u} [Fintype Z] [DecidableEq Z] (φ : QState (Z × Basis H W)) (hφ : IsPure φ)
    (hm : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W)
    {B : Type u} [Fintype B] [DecidableEq B] (Φ₁ Φ₂ : QChannel (Basis H W) B)
    (h : (Φ₁.ancilla Z).mapState φ = (Φ₂.ancilla Z).mapState φ) (F : ExteriorIndex W) :
    (amplifyLeft Φ₁).mapState (windowState ψ W F) =
      (amplifyLeft Φ₂).mapState (windowState ψ W F) := by
  have hmarg : partialTraceRight (relabel (Equiv.prodComm Z (Basis H W)) φ).val =
      partialTraceRight (windowState ψ W F).val := by
    have h1 : partialTraceRight (windowState ψ W F).val = (ψ.state W).val :=
      congrArg QState.val (traceRight_windowState ψ F)
    have h2 := congrArg QState.val hm
    change (QChannel.traceLeft Z (Basis H W)).toLinearMap φ.val = (ψ.state W).val at h2
    rw [QChannel.traceLeft_apply] at h2
    rw [h1, ← h2]
    rfl
  obtain ⟨Λ, hΛ⟩ := ImmersedStateRecovery.exists_channel_of_pure_extension
    (relabel (Equiv.prodComm Z (Basis H W)) φ) (windowState ψ W F) (hφ.relabel _) hmarg
  rw [← hΛ, ← PureReferenceRecovery.ancilla_amplifyLeft,
    ← PureReferenceRecovery.ancilla_amplifyLeft, amplifyLeft_relabel_prodComm,
    amplifyLeft_relabel_prodComm, h]

/-- For a pure global state the converse holds: the action of a channel on
the window is determined on every finite purification by its action on the
state together with the finite parts of the exterior. -/
theorem window_channel_eq_on_purification {ψ : GlobalState H} (hpure : ψ.IsPure)
    {Z : Type u} [Fintype Z] [DecidableEq Z] (φ : QState (Z × Basis H W)) (hφ : IsPure φ)
    (hm : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W)
    {B : Type u} [Fintype B] [DecidableEq B] (Φ₁ Φ₂ : QChannel (Basis H W) B)
    (h : ∀ F : ExteriorIndex W, (amplifyLeft Φ₁).mapState (windowState ψ W F) =
      (amplifyLeft Φ₂).mapState (windowState ψ W F)) :
    (Φ₁.ancilla Z).mapState φ = (Φ₂.ancilla Z).mapState φ := by
  let i0 : ExteriorIndex W := ⟨∅, Finset.disjoint_empty_right W⟩
  refine (exteriorTower_pure hpure W).channel_eq_on_purification
    (windowState_compatible ψ W) Φ₁ Φ₂ h φ hφ i0 ?_
  have h1 : partialTraceRight (windowState ψ W i0).val = (ψ.state W).val :=
    congrArg QState.val (traceRight_windowState ψ i0)
  have h2 := congrArg QState.val hm
  change (QChannel.traceLeft Z (Basis H W)).toLinearMap φ.val = (ψ.state W).val at h2
  rw [QChannel.traceLeft_apply] at h2
  rw [h1, h2]

/-- The state of the collar and a finite part of the exterior obtained from
a global state by a channel from the window to the collar. -/
def channelFamily (ψ : GlobalState H) (hCW : C ⊆ W) (D : QChannel (Basis H W) (Basis H C))
    (F : ExteriorIndex W) : QState (Basis H (C ∪ F.1)) :=
  (QChannel.reindex (unionSplit (F.2.mono_left hCW)).symm).mapState
    ((amplifyLeft D).mapState (windowState ψ W F))

theorem split_channelFamily (ψ : GlobalState H) (hCW : C ⊆ W)
    (D : QChannel (Basis H W) (Basis H C)) (F : ExteriorIndex W) :
    (QChannel.reindex (unionSplit (F.2.mono_left hCW))).mapState (channelFamily ψ hCW D F) =
      (amplifyLeft D).mapState (windowState ψ W F) :=
  QState.ext (reindex_inverse_apply _ _)

theorem channelFamily_restrict (ψ : GlobalState H) (hCW : C ⊆ W)
    (D : QChannel (Basis H W) (Basis H C)) {F F' : ExteriorIndex W} (h : F ≤ F') :
    restrictState (Finset.union_subset_union (Finset.Subset.refl C) h)
      (channelFamily ψ hCW D F') = channelFamily ψ hCW D F := by
  apply split_injective (H := H) (F.2.mono_left hCW)
  change (QChannel.reindex (unionSplit (F.2.mono_left hCW))).mapState _ =
    (QChannel.reindex (unionSplit (F.2.mono_left hCW))).mapState _
  rw [split_channelFamily]
  apply QState.ext
  have hr := restriction_union_subregion (F'.2.mono_left hCW) h (channelFamily ψ hCW D F').val
  have hs := congrArg QState.val (split_channelFamily ψ hCW D F')
  change (QChannel.reindex (unionSplit (F'.2.mono_left hCW))).toLinearMap
    (channelFamily ψ hCW D F').val = tensorMapIdLM D.toLinearMap (windowState ψ W F').val at hs
  rw [hs] at hr
  refine hr.trans ?_
  change idTensorMapLM (restriction h).toLinearMap
    (tensorMapIdLM D.toLinearMap (windowState ψ W F').val) =
    tensorMapIdLM D.toLinearMap (windowState ψ W F).val
  rw [MarkovTensor.interchange]
  exact congrArg (tensorMapIdLM D.toLinearMap) (windowState_compatible ψ W h)

/-- The state of the collar and the whole exterior obtained from a global
state by a channel from the window to the collar. -/
def channelRegion (ψ : GlobalState H) (hCW : C ⊆ W) (D : QChannel (Basis H W) (Basis H C)) :
    RegionState H (exterior W C) where
  state s hs := restrictState (subset_union_sdiff_of_exterior hs)
    (channelFamily ψ hCW D ⟨s \ W, Finset.disjoint_sdiff⟩)
  consistent {s t} hs h := by
    have hF : (⟨t \ W, Finset.disjoint_sdiff⟩ : ExteriorIndex W) ≤
        ⟨s \ W, Finset.disjoint_sdiff⟩ := Finset.sdiff_subset_sdiff h (Finset.Subset.refl W)
    rw [restrictState_trans, ← channelFamily_restrict ψ hCW D hF, restrictState_trans]

theorem channelRegion_state (ψ : GlobalState H) (hCW : C ⊆ W)
    (D : QChannel (Basis H W) (Basis H C)) {s : Finset Ω} (hs : (↑s : Set Ω) ⊆ exterior W C)
    (F : ExteriorIndex W) (h : s ⊆ C ∪ F.1) :
    (channelRegion ψ hCW D).state s hs = restrictState h (channelFamily ψ hCW D F) := by
  let F2 : ExteriorIndex W := ⟨F.1 ∪ s \ W, Finset.disjoint_union_right.mpr
    ⟨F.2, Finset.disjoint_sdiff⟩⟩
  have h1 : F ≤ F2 := Finset.subset_union_left
  have h2 : (⟨s \ W, Finset.disjoint_sdiff⟩ : ExteriorIndex W) ≤ F2 := Finset.subset_union_right
  change restrictState _ (channelFamily ψ hCW D ⟨s \ W, Finset.disjoint_sdiff⟩) = _
  rw [← channelFamily_restrict ψ hCW D h1, ← channelFamily_restrict ψ hCW D h2,
    restrictState_trans, restrictState_trans]

variable (K : LocalHamiltonian H ι)

/-- The collar marginal of the state produced by a channel. -/
theorem channelRegion_state_collar (ψ : GlobalState H) (hCW : C ⊆ W)
    (D : QChannel (Basis H W) (Basis H C)) :
    (channelRegion ψ hCW D).state C (coe_subset_exterior W C) = D.mapState (ψ.state W) := by
  let i0 : ExteriorIndex W := ⟨∅, Finset.disjoint_empty_right W⟩
  rw [channelRegion_state ψ hCW D _ i0 Finset.subset_union_left,
    restrictState_union_left (i0.2.mono_left hCW), split_channelFamily, traceRight_amplifyLeft,
    traceRight_windowState]

/-- On a subregion of the collar and a finite part of the exterior, the
state produced by a channel agrees with the global state exactly when the
restricted channel and the restriction act equally. -/
theorem channelRegion_agree_iff (ψ : GlobalState H) (hCW : C ⊆ W)
    (D : QChannel (Basis H W) (Basis H C)) {S : Finset Ω} (hSC : S ⊆ C)
    (F : ExteriorIndex W) :
    (channelRegion ψ hCW D).state (S ∪ F.1)
        ((coe_union_subset_exterior F.2).trans (exterior_mono W hSC)) = ψ.state (S ∪ F.1) ↔
      (amplifyLeft ((restriction hSC).comp D)).mapState (windowState ψ W F) =
        (amplifyLeft (restriction (hSC.trans hCW))).mapState (windowState ψ W F) := by
  rw [channelRegion_state ψ hCW D _ F (Finset.union_subset_union hSC (Finset.Subset.refl F.1)),
    ← (split_injective (H := H) (F.2.mono_left (hSC.trans hCW))).eq_iff]
  change (QChannel.reindex (unionSplit ((F.2.mono_left hCW).mono_left hSC))).mapState _ =
    (QChannel.reindex (unionSplit (F.2.mono_left (hSC.trans hCW)))).mapState _ ↔ _
  rw [split_restrictState_left (F.2.mono_left hCW) hSC, split_channelFamily,
    split_state_union (hSC.trans hCW), amplifyLeft_comp_mapState]

/-- For a pure global state, the spherical test on the physical exterior
implies the test on every finite purification. -/
theorem sphericalAt_of_exteriorSphericalAt (hOC : O ⊆ C) (hMC : M ⊆ C) (hCW : C ⊆ W)
    {ψ : GlobalState H} (hpure : ψ.IsPure) {Z : Type u} [Fintype Z] [DecidableEq Z]
    (φ : QState (Z × Basis H W)) (hφ : IsPure φ)
    (hm : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W)
    (hext : ExteriorSphericalAt (W := W) K hOC hMC ψ) : SphericalAt K hOC hMC hCW φ := by
  intro σ' hz he
  have hmσ : partialTraceRight φ.val = partialTraceRight σ'.val :=
    (ancilla_traceRight (restriction (hOC.trans hCW)) φ.val).symm.trans
      ((congrArg (fun s : QState (Z × Basis H O) => partialTraceRight s.val) he.symm).trans
        (ancilla_traceRight (restriction hOC) σ'.val))
  obtain ⟨D, hD⟩ := ImmersedStateRecovery.exists_channel_of_pure_extension φ σ' hφ hmσ
  have hzC : K.ZeroEnergy ((channelRegion ψ hCW D).state C (coe_subset_exterior W C)) := by
    rw [channelRegion_state_collar, ← hm, ← traceLeft_ancilla, hD]
    exact hz
  have hO : ∀ (s : Finset Ω) (hs : (↑s : Set Ω) ⊆ exterior W O),
      (channelRegion ψ hCW D).state s (hs.trans (exterior_mono W hOC)) = ψ.state s := by
    rw [agree_on_exterior_iff hOC]
    intro F hF
    refine (channelRegion_agree_iff ψ hCW D hOC ⟨F, hF⟩).mpr ?_
    refine window_channel_eq_of_purification ψ φ hφ hm _ _ ?_ ⟨F, hF⟩
    rw [ancilla_comp_mapState, hD]
    exact he
  have hM := (agree_on_exterior_iff hMC _ ψ).mp (hext (channelRegion ψ hCW D) hzC hO)
  have hM' : (((restriction hMC).comp D).ancilla Z).mapState φ =
      ((restriction (hMC.trans hCW)).ancilla Z).mapState φ :=
    window_channel_eq_on_purification hpure φ hφ hm _ _ fun F =>
      (channelRegion_agree_iff ψ hCW D hMC F).mp (hM F.1 F.2)
  rw [ancilla_comp_mapState, hD] at hM'
  exact hM'

/-- For a pure global state, the spherical test on one finite purification
implies the test on the physical exterior. -/
theorem exteriorSphericalAt_of_sphericalAt (hOC : O ⊆ C) (hMC : M ⊆ C) (hCW : C ⊆ W)
    {ψ : GlobalState H} (hpure : ψ.IsPure) {Z : Type u} [Fintype Z] [DecidableEq Z]
    (φ : QState (Z × Basis H W)) (hφ : IsPure φ)
    (hm : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W)
    (hs : SphericalAt K hOC hMC hCW φ) : ExteriorSphericalAt (W := W) K hOC hMC ψ := by
  intro θ hθC hθO
  have hO' := (agree_on_exterior_iff hOC θ ψ).mp hθO
  rw [agree_on_exterior_iff hMC θ ψ]
  let fam : ∀ F : ExteriorIndex W, QState (Basis H C × Basis H F.1) := fun F =>
    (QChannel.reindex (unionSplit (F.2.mono_left hCW))).mapState
      (θ.state (C ∪ F.1) (coe_union_subset_exterior F.2))
  have hfamc : (exteriorTower H W).Compatible fun F => (fam F).val := by
    intro F F' h
    have hc : (restriction (Finset.union_subset_union (Finset.Subset.refl C) h)).toLinearMap
        (θ.state (C ∪ F'.1) (coe_union_subset_exterior F'.2)).val =
        (θ.state (C ∪ F.1) (coe_union_subset_exterior F.2)).val :=
      congrArg QState.val (θ.consistent (coe_union_subset_exterior F'.2)
        (Finset.union_subset_union (Finset.Subset.refl C) h))
    have hr := restriction_union_subregion (F'.2.mono_left hCW) h
      (θ.state (C ∪ F'.1) (coe_union_subset_exterior F'.2)).val
    rw [hc] at hr
    exact hr.symm
  have hsplit : ∀ {S : Finset Ω} (hSC : S ⊆ C) (F : ExteriorIndex W),
      (QChannel.reindex (unionSplit (F.2.mono_left (hSC.trans hCW)))).mapState
        (θ.state (S ∪ F.1) ((coe_union_subset_exterior F.2).trans (exterior_mono W hSC))) =
      (amplifyLeft (restriction hSC)).mapState (fam F) := by
    intro S hSC F
    change _ = (amplifyLeft (restriction hSC)).mapState
      ((QChannel.reindex (unionSplit (F.2.mono_left hCW))).mapState _)
    rw [← split_restrictState_left (F.2.mono_left hCW) hSC,
      θ.consistent (coe_union_subset_exterior F.2)
        (Finset.union_subset_union hSC (Finset.Subset.refl F.1))]
  have hfamm : ∀ F : ExteriorIndex W,
      (fam F).val.partialTraceLeft = (windowState ψ W F).val.partialTraceLeft := by
    intro F
    have h1 : (fam F).val.partialTraceLeft = (ψ.state F.1).val := by
      have h2 := restriction_union_right (F.2.mono_left hCW)
        (θ.state (C ∪ F.1) (coe_union_subset_exterior F.2)).val
      have h3 := congrArg QState.val (θ.consistent (coe_union_subset_exterior F.2)
        (Finset.subset_union_right (s₁ := C) (s₂ := F.1)))
      have h4 : (↑F.1 : Set Ω) ⊆ exterior W O := fun x hx hW =>
        (Finset.disjoint_left.mp F.2 hW (Finset.mem_coe.mp hx)).elim
      have h5 := congrArg QState.val (hθO F.1 h4)
      exact h2.symm.trans (h3.trans h5)
    have h6 : (windowState ψ W F).val.partialTraceLeft = (ψ.state F.1).val := by
      have h2 := restriction_union_right F.2 (ψ.state (W ∪ F.1)).val
      exact h2.symm.trans (congrArg QState.val (ψ.consistent Finset.subset_union_right))
    rw [h1, h6]
  obtain ⟨Φ, hΦ⟩ := (exteriorTower_pure hpure W).exists_channel_of_extension
    (windowState_compatible ψ W) fam hfamc hfamm
  have hz : K.ZeroEnergy ((QChannel.traceLeft Z (Basis H C)).mapState
      ((Φ.ancilla Z).mapState φ)) := by
    let i0 : ExteriorIndex W := ⟨∅, Finset.disjoint_empty_right W⟩
    have h1 : θ.state C (coe_subset_exterior W C) = Φ.mapState (ψ.state W) := by
      rw [← θ.consistent (coe_union_subset_exterior i0.2) Finset.subset_union_left,
        restrictState_union_left (i0.2.mono_left hCW)]
      change (QChannel.traceRight _ _).mapState (fam i0) = _
      rw [hΦ, traceRight_amplifyLeft, traceRight_windowState]
    rw [traceLeft_ancilla, hm, ← h1]
    exact hθC
  have he : readWith Z hOC ((Φ.ancilla Z).mapState φ) = readWith Z (hOC.trans hCW) φ := by
    have h1 := window_channel_eq_on_purification hpure φ hφ hm
      ((restriction hOC).comp Φ) (restriction (hOC.trans hCW)) fun F => by
        rw [amplifyLeft_comp_mapState, ← hΦ, ← hsplit hOC F, hO' F.1 F.2,
          split_state_union (hOC.trans hCW)]
    rw [ancilla_comp_mapState] at h1
    exact h1
  have hM := hs _ hz he
  intro F hF
  apply split_injective (H := H) ((show Disjoint W F from hF).mono_left (hMC.trans hCW))
  have h1 := window_channel_eq_of_purification ψ φ hφ hm
    ((restriction hMC).comp Φ) (restriction (hMC.trans hCW))
    (by rw [ancilla_comp_mapState]; exact hM) ⟨F, hF⟩
  rw [amplifyLeft_comp_mapState, ← hΦ, ← hsplit hMC ⟨F, hF⟩,
    ← split_state_union (hMC.trans hCW)] at h1
  exact h1

/-- For a pure global state, the equality test of
`definition:spherical_ltqo` on a finite purification is the test with the
exterior of the window as purifying system. -/
theorem sphericalAt_iff_exteriorSphericalAt (hOC : O ⊆ C) (hMC : M ⊆ C) (hCW : C ⊆ W)
    {ψ : GlobalState H} (hpure : ψ.IsPure) {Z : Type u} [Fintype Z] [DecidableEq Z]
    (φ : QState (Z × Basis H W)) (hφ : IsPure φ)
    (hm : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W) :
    SphericalAt K hOC hMC hCW φ ↔ ExteriorSphericalAt (W := W) K hOC hMC ψ :=
  ⟨exteriorSphericalAt_of_sphericalAt K hOC hMC hCW hpure φ hφ hm,
    sphericalAt_of_exteriorSphericalAt K hOC hMC hCW hpure φ hφ hm⟩

/-- Lemma `lemma:ltqo_to_sltqo` with an unbounded exterior. The window is
`W = A^{+L}` inside the bounded region `X = A^{+(L+ℓ)}`, and `O ⊆ M ⊆ C`
are the outer shell, the outer two shells and the collar. The hypotheses
are a pure zero-energy state of the whole system, LTQO for `W ⊆ X`, LTQO
for the unbounded pair `A^{[ℓ,∞)} ⊆ A^{[0,∞)}`, and the consequence of the
range bound for the terms in `A^{[0,∞)}`. The conclusion is the finite
definition of spherical LTQO, for every ground state on `X` and every
finite purification. -/
theorem ltqo_to_sphericalLTQO_unbounded (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W)
    (hWX : W ⊆ X) (ψ : GlobalState H) (hp : ψ.IsPure) (hz : ψ.ZeroEnergy K)
    (hin : K.LTQO hWX) (hout : RegionLTQO K (exterior_mono W hMC))
    (cover : ∀ i, K.Q i ≠ 1 → (↑(K.support i) : Set Ω) ⊆ exterior W C →
      K.support i ⊆ C ∨ (↑(K.support i) : Set Ω) ⊆ exterior W O) :
    SphericalLTQO K hOM hMC hCW hWX := by
  intro ρ hρ Z _ _ φ hφ hmφ
  have hW : (QChannel.traceLeft Z (Basis H W)).mapState φ = ψ.state W := by
    rw [hmφ, ← ψ.consistent hWX]
    exact (hin (ψ.state X) ρ (hz X) hρ).symm
  exact sphericalAt_of_exteriorSphericalAt K (hOM.trans hMC) hMC hCW hp φ hφ hW
    (exteriorSphericalAt_of_exterior_ltqo K (hOM.trans hMC) hMC ψ hz hout cover)

/-- Lemma `lemma:sltqo_to_larger_ltqo` with an unbounded exterior. The
hypotheses are a pure zero-energy state of the whole system, spherical LTQO
on the bounded region `X`, and LTQO for the unbounded region `A^{[L-ℓ,∞)}`
inside any region `V` between it and `A^{[0,∞)}`. The conclusion is LTQO
for the unbounded pair `A^{[ℓ,∞)} ⊆ A^{[0,∞)}`. -/
theorem sphericalLTQO_to_larger_ltqo_unbounded (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W)
    (hWX : W ⊆ X) {V : Set Ω} (hOV : exterior W O ⊆ V) (hVC : V ⊆ exterior W C)
    (ψ : GlobalState H) (hp : ψ.IsPure) (hz : ψ.ZeroEnergy K)
    (hs : SphericalLTQO K hOM hMC hCW hWX) (ho : RegionLTQO K hOV) :
    RegionLTQO K (exterior_mono W hMC) := by
  have hφ : IsPure (ψ.state W).purification :=
    ⟨purificationVector ((ψ.state W).positive.isHermitian.cfc Real.sqrt), rfl⟩
  have hm : (QChannel.traceLeft (Basis H W) (Basis H W)).mapState (ψ.state W).purification =
      ψ.state W := by
    apply QState.ext
    change (QChannel.traceLeft _ _).toLinearMap _ = _
    rw [QChannel.traceLeft_apply]
    exact canonicalPurification_marginal (ψ.state W)
  have hat := hs (ψ.state X) (hz X) (Basis H W) (ψ.state W).purification hφ
    (hm.trans (ψ.consistent hWX).symm)
  exact exterior_ltqo_of_exteriorSphericalAt K (hOM.trans hMC) hMC hOV hVC ψ hz
    (exteriorSphericalAt_of_sphericalAt K (hOM.trans hMC) hMC hCW hp _ hφ hm hat) ho


/-- Lemma `lemma:ltqo_to_sltqo` with the manuscript's radii and an unbounded
exterior. Every site outside the window is at distance at least `L` from
`T`, the collar sites outside the outer shell are within `L - ℓ`, and the
nontrivial terms have diameter at most `r ≤ ℓ`. -/
theorem radial_ltqo_to_spherical_unbounded {E : Type*} [PseudoMetricSpace E] (pos : Ω → E)
    {T : Set E} (hT : T.Nonempty) {r ℓ L : ℝ} (hr : r ≤ ℓ)
    (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X)
    (hY : ∀ x, x ∉ W → pos x ∉ Metric.thickening L T)
    (hinner : ∀ y ∈ C, y ∉ O → pos y ∈ Metric.thickening (L - ℓ) T)
    (hdiam : ∀ i, K.Q i ≠ 1 → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (pos x) (pos y) ≤ r)
    (ψ : GlobalState H) (hp : ψ.IsPure) (hz : ψ.ZeroEnergy K)
    (hin : K.LTQO hWX) (hout : RegionLTQO K (exterior_mono W hMC)) :
    SphericalLTQO K hOM hMC hCW hWX := by
  apply ltqo_to_sphericalLTQO_unbounded K hOM hMC hCW hWX ψ hp hz hin hout
  intro i hq hi
  by_cases h : K.support i ⊆ C
  · exact Or.inl h
  obtain ⟨x, hx, hxC⟩ := Finset.not_subset.mp h
  have hxW : x ∉ W := fun hW => hxC (hi (Finset.mem_coe.mpr hx) hW)
  right
  intro y hy hyW
  by_contra hyO
  have hyC : y ∈ C := hi hy hyW
  have hxL : L ≤ Metric.infDist (pos x) T := le_of_not_gt fun h =>
    hY x hxW ((Metric.mem_thickening_iff_infDist_lt hT).mpr h)
  have hyL := (Metric.mem_thickening_iff_infDist_lt hT).mp (hinner y hyC hyO)
  have hxy : Metric.infDist (pos x) T ≤ Metric.infDist (pos y) T + dist (pos x) (pos y) :=
    Metric.infDist_le_infDist_add_dist
  linarith [hdiam i hq x hx y (Finset.mem_coe.mp hy)]

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionTen.exteriorSphericalAt_of_exterior_ltqo,
      ``ExtendibilityPaper.SectionTen.exterior_ltqo_of_exteriorSphericalAt,
      ``ExtendibilityPaper.SectionTen.regionLTQO_coe_iff,
      ``ExtendibilityPaper.GlobalState.isPure_iff_dominated,
      ``ExtendibilityPaper.SectionTen.exteriorTower_pure,
      ``ExtendibilityPaper.SectionTen.Tower.Pure.exists_channel_of_extension,
      ``ExtendibilityPaper.SectionTen.Tower.Pure.channel_eq_on_purification,
      ``ExtendibilityPaper.SectionTen.sphericalAt_iff_exteriorSphericalAt,
      ``ExtendibilityPaper.SectionTen.ltqo_to_sphericalLTQO_unbounded,
      ``ExtendibilityPaper.SectionTen.radial_ltqo_to_spherical_unbounded,
      ``ExtendibilityPaper.SectionTen.sphericalLTQO_to_larger_ltqo_unbounded] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
