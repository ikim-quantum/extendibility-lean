import ExtendibilityPaper.SectionEight.VisibleRecovery
import ExtendibilityPaper.SectionEight.RelativeGluing

/-! The oriented collar circuit on the right reconstructs B from C with
D as its spectator. This is the reversed endpoint order of the right
state in the usual four-register merging theorem. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open MarkovTensor MarkovGluing ImmersedConstraints Matrix
open scoped ComplexOrder
variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def ForwardRecovers (F : QChannel B (B × C)) (ρ : QState (A × B × C)) : Prop :=
  (F.ancilla A).mapState (marginalAB ρ) = ρ

def reversed (σ : QState (B × C × D)) : QState (D × C × B) :=
  relabel (reverseEndpoints B C D).symm σ

def BackwardRecovers (G : QChannel C (C × B)) (σ : QState (B × C × D)) : Prop :=
  ForwardRecovers G (reversed σ)

theorem ForwardRecovers.cmi {F : QChannel B (B × C)} {ρ : QState (A × B × C)}
    (h : ForwardRecovers F ρ) : conditionalMutualInfo ρ = 0 :=
  cmi_eq_zero_of_recovery ρ F (congrArg QState.val h)

theorem BackwardRecovers.cmi {G : QChannel C (C × B)} {σ : QState (B × C × D)}
    (h : BackwardRecovers G σ) : conditionalMutualInfo σ = 0 := by
  have hm := (conditionalMutualInfo_eq_zero_iff _).mp (ForwardRecovers.cmi h)
  exact (conditionalMutualInfo_eq_zero_iff σ).mpr
    (isMarkov_reverseTripartiteTypes (reversed σ).val (reversed σ).positive.isHermitian hm)

theorem ForwardRecovers.marginal {F : QChannel B (B × C)} {ρ : QState (A × B × C)}
    (h : ForwardRecovers F ρ) :
    F.mapState (discardLeftChannel.mapState (marginalAB ρ)) = marginalBC ρ := by
  have he := congrArg (Source.ptQ A) h
  rw [Source.ptQ_ancilla] at he
  exact he

def orderedBackward (G : QChannel C (C × B)) : QChannel C (B × C) :=
  (QChannel.reindex (Equiv.prodComm C B)).comp G

theorem BackwardRecovers.marginal {G : QChannel C (C × B)} {σ : QState (B × C × D)}
    (h : BackwardRecovers G σ) :
    (orderedBackward G).mapState (discardRightChannel.mapState (marginalBC σ)) = marginalAB σ := by
  have he := ForwardRecovers.marginal h
  have hc : discardRightChannel.mapState (marginalBC σ) =
      discardLeftChannel.mapState (marginalAB (reversed σ)) := by
    apply QState.ext
    ext c c'
    change (∑ d, ∑ b, σ.val (b,c,d) (b,c',d)) = _
    rw [show (discardLeftChannel.mapState (marginalAB (reversed σ))).val =
        partialTraceLeft (partialTraceRight (groupLeft (reversed σ)).val) from rfl]
    rfl
  rw [orderedBackward,QChannel.mapState_comp,hc,he]
  apply QState.ext
  ext ⟨b,c⟩ ⟨b',c'⟩
  rfl

/-- The two local channels in the visible-parent formula use only the
visible marginals AB and CD and the universal half-collar channels. -/
def fromVisibleRight (G : QChannel C (C × B)) (cd : QState (C × D)) :
    QChannel B (B × C × D) :=
  ((petzFromMarginal cd).ancilla B).comp
    (petzFromMarginal ((orderedBackward G).mapState (discardRightChannel.mapState cd)))

def fromVisibleLeft (F : QChannel B (B × C)) (ab : QState (A × B)) :
    QChannel C ((A × B) × C) :=
  (amplifyLeft (C := C) (petzFromLeftMarginal ab)).comp
    (petzFromLeftMarginal (F.mapState (discardLeftChannel.mapState ab)))

theorem visible_register_recoveries {F : QChannel B (B × C)} {G : QChannel C (C × B)}
    (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (agree : marginalBC ρ = marginalAB σ) (hL : ForwardRecovers F ρ) (hR : BackwardRecovers G σ) :
    let τ := ((fromVisibleRight G (marginalBC σ)).ancilla A).mapState (marginalAB ρ)
    retainABCChannelTypes.mapState τ = ρ ∧ discardLeftChannel.mapState τ = σ ∧
      groupLeft (groupLeft τ) = (amplifyLeft (C := D) (fromVisibleLeft F (marginalAB ρ))).mapState
        (marginalBC σ) :=
  glue_with_visible_parent_channels F (orderedBackward G) ρ σ agree hL.marginal hR.marginal hL.cmi hR.cmi

end ExtendibilityPaper.SectionEight
