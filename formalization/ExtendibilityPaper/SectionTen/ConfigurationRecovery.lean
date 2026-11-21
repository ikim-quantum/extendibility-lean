import ExtendibilityPaper.SectionTen.SphericalLTQO
import ExtendibilityPaper.Quantum.MicroMonotonicity
import ExtendibilityPaper.Quantum.PureReferenceRecovery
import ExtendibilityPaper.Quantum.FiniteSystemLocality

/-! Turning recovery on a physical window into a recovery channel for a
configuration, including every correlation with its purification. -/

noncomputable section
set_option maxHeartbeats 1500000
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem Matrix FiniteLocalAxioms LocalPurifiabilityEntropy PureReferenceRecovery

variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W D Y I L V S : Finset Ω}

/-- The joint physical marginal in purifier/region tensor coordinates. -/
private abbrev jointRead (hd : Disjoint Y S) (h : Y ∪ S ⊆ W) (ρ : QState (Basis H W)) :
    QState (Basis H Y × Basis H S) :=
  (QChannel.reindex (unionSplit hd)).mapState (restrictState h ρ)

private theorem jointRead_restrict (hd : Disjoint Y S) (h : Y ∪ S ⊆ W)
    (hv : V ⊆ S) (ρ : QState (Basis H W)) :
    readWith (Basis H Y) hv (jointRead hd h ρ) =
      jointRead (hd.mono_right hv) ((Finset.union_subset_union (Finset.Subset.refl Y) hv).trans h) ρ := by
  have hh : (QChannel.reindex (unionSplit (hd.mono_right hv))).mapState
    (restrictState (Finset.union_subset_union (Finset.Subset.refl Y) hv) (restrictState h ρ)) =
      readWith (Basis H Y) hv (jointRead hd h ρ) :=
    QState.ext (restriction_union_subregion hd hv (restrictState h ρ).val)
  rw [restrictState_trans] at hh
  exact hh.symm

private theorem pure_restrict_eq {S W : Finset Ω} (he : S = W) (hs : S ⊆ W)
    (ψ : QState (Basis H W)) (hp : IsPure ψ) : IsPure (restrictState hs ψ) := by
  subst W
  simpa only [restrictState_self] using hp

/-- The local map acts on `I ⊆ BE` and outputs `L ⊇ BC`. On the larger
physical spectator `D` it reproduces the joint marginal of the true
purifier `Y` with `BC`. Restricting spectator and input gives one channel
on the requested configuration. -/
theorem configuration_recovery_of_joint_marginal (q : Configuration Ω)
    (hsW : q.support ⊆ W) (hYW : Y ∪ q.support = W) (hyq : Disjoint Y q.support)
    (hDI : Disjoint D I) (hDL : Disjoint D L) (hyD : Y ⊆ D)
    (hIn : I ⊆ q.input) (hOut : q.output ⊆ L) (hDIW : D ∪ I ⊆ W)
    (ψ : QState (Basis H W)) (hp : IsPure ψ) (R : QChannel (Basis H I) (Basis H L))
    (matchJoint : restrictState (Finset.union_subset_union hyD hOut)
        ((extendOnUnion hDI hDL R).mapState (restrictState hDIW ψ)) =
      restrictState (Finset.union_subset_union (Finset.Subset.refl Y) q.output_subset
        |>.trans hYW.subset) ψ) :
    q.Extendible H (restrictState hsW ψ) := by
  let φ := jointRead hyq hYW.subset ψ
  have hpφ : IsPure φ := (pure_restrict_eq hYW hYW.subset ψ hp).relabel _
  have hmφ : partialTraceLeft φ.val = (restrictState hsW ψ).val := by
    have h := restriction_union_right hyq (restrictState hYW.subset ψ).val
    change (restrictState Finset.subset_union_right (restrictState hYW.subset ψ)).val =
      partialTraceLeft φ.val at h
    rw [restrictState_trans] at h
    exact h.symm
  let chan := (restriction (H := H) hOut).comp (R.comp (restriction hIn))
  refine ⟨chan, (recoveryFor_iff_on_pure_extension _ _ _ _ φ hpφ hmφ).mpr ?_⟩
  let input := restrictState hDIW ψ
  let τ := (extendOnUnion hDI hDL R).mapState input
  let hyI := hDI.mono_left hyD
  let hyL := hDL.mono_left hyD
  have hAct : jointRead hyL (Finset.union_subset_union hyD (Finset.Subset.refl L)) τ =
      (R.ancilla (Basis H Y)).mapState
        (jointRead hyI ((Finset.union_subset_union hyD (Finset.Subset.refl I)).trans hDIW) ψ) := by
    change (QChannel.reindex (unionSplit hyL)).mapState (restrictState _ ((extendOnUnion hDI hDL R).mapState input)) = _
    rw [extendOnUnion_restrict_exterior_state hDI hDL hyD]
    let hsub := Finset.union_subset_union hyD (Finset.Subset.refl I)
    let μ := restrictState hsub input
    calc
      _ = (R.ancilla (Basis H Y)).mapState ((QChannel.reindex (unionSplit hyI)).mapState μ) :=
        QState.ext (extendOnUnion_tensor hyI hyL R μ.val)
      _ = _ := congrArg (fun s : QState (Basis H (Y ∪ I)) =>
        (R.ancilla (Basis H Y)).mapState ((QChannel.reindex (unionSplit hyI)).mapState s))
        (restrictState_trans hDIW hsub ψ)
  have hOutJoint := congrArg ((QChannel.reindex (unionSplit (hyL.mono_right hOut))).mapState) matchJoint
  have htest := congrArg (readWith (H := H) (Basis H Y) hOut) hAct
  rw [jointRead_restrict] at htest
  simp only [chan, QChannel.mapState_ancilla_comp]
  change readWith (Basis H Y) hOut ((R.ancilla (Basis H Y)).mapState
    (readWith (Basis H Y) hIn (readWith (Basis H Y) q.input_subset φ))) =
    readWith (Basis H Y) q.output_subset φ
  rw [show φ = jointRead hyq hYW.subset ψ from rfl, jointRead_restrict, jointRead_restrict, jointRead_restrict]
  exact htest.symm.trans hOutJoint

end ExtendibilityPaper.SectionTen
