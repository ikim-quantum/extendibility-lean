import ExtendibilityPaper.SectionEight.GluedExtensionMarkov

/-! Erasing the exterior registers of a Markov gluing preserves its
two exact Markov equalities. The remaining visible state is therefore
recovered by the Petz channels of its own two visible marginals. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open MarkovTensor MarkovGluing ImmersedConstraints Matrix
open scoped ComplexOrder
variable {A A₀ B C D D₀ : Type*}
  [Fintype A] [DecidableEq A] [Fintype A₀] [DecidableEq A₀]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype D₀] [DecidableEq D₀]

def eraseEnds (α : QChannel A A₀) (δ : QChannel D D₀) (τ : QState (A × B × C × D)) :
    QState (A₀ × B × C × D₀) :=
  ((((δ.ancilla C).ancilla B).ancilla A₀)).mapState ((amplifyLeft α).mapState τ)

theorem eraseEnds_markov (α : QChannel A A₀) (δ : QChannel D D₀) (τ : QState (A × B × C × D))
    (hm : conditionalMutualInfo τ = 0) (hm' : conditionalMutualInfo (groupLeft τ) = 0) :
    conditionalMutualInfo (eraseEnds α δ τ) = 0 ∧ conditionalMutualInfo (groupLeft (eraseEnds α δ τ)) = 0 := by
  let τ₁ := (amplifyLeft (C := B × C × D) α).mapState τ
  have h₁ : IsMarkov τ₁.val τ₁.positive.isHermitian := isMarkov_leftEndpointMap α.toLinearMap α.cptp
    τ.val ⟨τ.positive,τ.trace_one⟩ ((conditionalMutualInfo_eq_zero_iff τ).mp hm)
  have h₂ : IsMarkov (groupLeft τ₁).val (groupLeft τ₁).positive.isHermitian :=
    isMarkov_leftEndpointMap (amplifyLeft (C := B) α).toLinearMap (amplifyLeft (C := B) α).cptp
      (groupLeft τ).val ⟨(groupLeft τ).positive,(groupLeft τ).trace_one⟩ ((conditionalMutualInfo_eq_zero_iff _).mp hm')
  exact ⟨(conditionalMutualInfo_eq_zero_iff _).mpr (isMarkov_rightEndpointMap (δ.ancilla C).toLinearMap (δ.ancilla C).cptp
          τ₁.val ⟨τ₁.positive,τ₁.trace_one⟩ h₁),
    (conditionalMutualInfo_eq_zero_iff _).mpr (isMarkov_rightEndpointMap δ.toLinearMap δ.cptp (groupLeft τ₁).val
      ⟨(groupLeft τ₁).positive,(groupLeft τ₁).trace_one⟩ h₂)⟩

/-- A four-register Markov state is determined by its two tripartite
marginals. This gives a convenient uniqueness argument after discarding
the outer strips of both parents. -/
theorem markov_equals_glued (τ : QState (A × B × C × D))
    (hM : conditionalMutualInfo (groupLeft τ) = 0) :
    τ = gluedStateTypes (rightRecovery (discardLeftChannel.mapState τ)) (retainABCChannelTypes.mapState τ) := by
  let q := groupLeft τ
  have hrec := rightRecovery_recovers q ((conditionalMutualInfo_eq_zero_iff q).mp hM)
  have he : marginalBC q = marginalBC (discardLeftChannel.mapState τ) := by
    apply QState.ext
    ext ⟨c,d⟩ ⟨c',d'⟩
    change (∑ p : A × B, τ.val (p.1,p.2,c,d) (p.1,p.2,c',d')) =
      ∑ b, ∑ a, τ.val (a,b,c,d) (a,b,c',d')
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [rightRecovery_eq_petzFromMarginal,he,←rightRecovery_eq_petzFromMarginal] at hrec
  apply QState.ext
  ext ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
  exact (congrFun (congrFun hrec ((a,b),c,d)) ((a',b'),c',d')).symm

theorem visible_state_from_parents (τ : QState (A × B × C × D))
    (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (hl : retainABCChannelTypes.mapState τ = ρ) (hr : discardLeftChannel.mapState τ = σ)
    (hM : conditionalMutualInfo (groupLeft τ) = 0)
    {F : QChannel B (B × C)} {G : QChannel C (C × B)}
    (hF : ForwardRecovers F ρ) (hG : BackwardRecovers G σ) :
    τ = ((fromVisibleRight G (marginalBC σ)).ancilla A).mapState (marginalAB ρ) ∧
    groupLeft (groupLeft τ) = (amplifyLeft (C := D) (fromVisibleLeft F (marginalAB ρ))).mapState (marginalBC σ) := by
  have eq := markov_equals_glued τ hM
  rw [hl,hr] at eq
  have agree : marginalBC ρ = marginalAB σ := by
    rw [←hl,←hr]
    apply QState.ext
    ext ⟨b,c⟩ ⟨b',c'⟩
    change (∑ a, ∑ d, τ.val (a,b,c,d) (a,b',c',d)) = ∑ d, ∑ a, τ.val (a,b,c,d) (a,b',c',d)
    rw [Finset.sum_comm]
  have h := visible_register_recoveries ρ σ agree hF hG
  have hrec := rightRecovery_recovers ρ ((conditionalMutualInfo_eq_zero_iff _).mp hF.cmi)
  rw [rightRecovery_eq_petzFromMarginal,agree] at hrec
  have ht : ((fromVisibleRight G (marginalBC σ)).ancilla A).mapState (marginalAB ρ) =
      gluedStateTypes (rightRecovery σ) ρ := by
    unfold fromVisibleRight
    rw [hG.marginal,←rightRecovery_eq_petzFromMarginal,QChannel.mapState_ancilla_comp]
    exact congrArg (((rightRecovery σ).ancilla B).ancilla A).mapState (QState.ext hrec)
  exact ⟨eq.trans ht.symm,(congrArg (fun q => groupLeft (groupLeft q)) (eq.trans ht.symm)).trans h.2.2⟩

theorem ForwardRecovers.erase {F : QChannel B (B × C)} {ρ : QState (A × B × C)}
    (h : ForwardRecovers F ρ) (α : QChannel A A₀) :
    ForwardRecovers F ((amplifyLeft α).mapState ρ) := by
  have hc : marginalAB ((amplifyLeft α).mapState ρ) = (amplifyLeft α).mapState (marginalAB ρ) :=
    QState.ext (interchange α.toLinearMap discardRightChannel.toLinearMap ρ.val)
  unfold ForwardRecovers
  rw [hc]
  apply QState.ext
  exact (interchange α.toLinearMap F.toLinearMap (marginalAB ρ).val).trans
    (congrArg (tensorMapIdLM α.toLinearMap) (congrArg QState.val h))

theorem BackwardRecovers.erase {G : QChannel C (C × B)} {σ : QState (B × C × D)}
    (h : BackwardRecovers G σ) (δ : QChannel D D₀) :
    BackwardRecovers G (((δ.ancilla C).ancilla B).mapState σ) := by
  exact (show ForwardRecovers G ((amplifyLeft δ).mapState (reversed σ)) from ForwardRecovers.erase h δ)

theorem eraseEnds_parents (α : QChannel A A₀) (δ : QChannel D D₀) (τ : QState (A × B × C × D)) :
    retainABCChannelTypes.mapState (eraseEnds α δ τ) =
      (amplifyLeft α).mapState (retainABCChannelTypes.mapState τ) ∧
    discardLeftChannel.mapState (eraseEnds α δ τ) =
      (((δ.ancilla C).ancilla B)).mapState (discardLeftChannel.mapState τ) := by
  let q := (amplifyLeft (C := B × C × D) α).mapState τ
  constructor
  · have he : retainABCChannelTypes.mapState (eraseEnds α δ τ) = retainABCChannelTypes.mapState q := by
      apply QState.ext
      ext ⟨a,b,c⟩ ⟨a',b',c'⟩
      change Matrix.trace (δ.toLinearMap (fun d d' => q.val (a,b,c,d) (a',b',c',d'))) =
        Matrix.trace (fun d d' => q.val (a,b,c,d) (a',b',c',d'))
      exact δ.cptp.trace_map _
    exact he.trans (QState.ext (interchange α.toLinearMap (discardRightChannel.ancilla B).toLinearMap τ.val))
  · have he : discardLeftChannel.mapState (eraseEnds α δ τ) =
        (((δ.ancilla C).ancilla B)).mapState (discardLeftChannel.mapState q) :=
      QState.ext (FiniteSystem.ancilla_traceLeft _ q.val)
    have hh : discardLeftChannel.mapState q = discardLeftChannel.mapState τ := by
      apply QState.ext
      ext i j
      change Matrix.trace (α.toLinearMap (fun a a' => τ.val (a,i) (a',j))) =
        Matrix.trace (fun a a' => τ.val (a,i) (a',j))
      exact α.cptp.trace_map _
    rwa [hh] at he

theorem erased_visible_formulas (α : QChannel A A₀) (δ : QChannel D D₀)
    (τ : QState (A × B × C × D)) (hm : conditionalMutualInfo τ = 0)
    (hm' : conditionalMutualInfo (groupLeft τ) = 0)
    {F : QChannel B (B × C)} {G : QChannel C (C × B)}
    (hF : ForwardRecovers F (retainABCChannelTypes.mapState τ))
    (hG : BackwardRecovers G (discardLeftChannel.mapState τ)) :
    let ω := eraseEnds α δ τ
    let ab := marginalAB (retainABCChannelTypes.mapState ω)
    let cd := marginalBC (discardLeftChannel.mapState ω)
    ω = ((fromVisibleRight G cd).ancilla A₀).mapState ab ∧
      groupLeft (groupLeft ω) = (amplifyLeft (C := D₀) (fromVisibleLeft F ab)).mapState cd := by
  let ω := eraseEnds α δ τ
  have hp := eraseEnds_parents α δ τ
  have f : ForwardRecovers F (retainABCChannelTypes.mapState ω) := hp.1.symm ▸ hF.erase α
  have g : BackwardRecovers G (discardLeftChannel.mapState ω) := hp.2.symm ▸ hG.erase δ
  exact visible_state_from_parents ω _ _ rfl rfl (eraseEnds_markov α δ τ hm hm').2 f g

end ExtendibilityPaper.SectionEight
