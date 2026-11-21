import ExtendibilityPaper.Quantum.TameStateFamilyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla

/-! Changing a working completion wider than the strict witness collar changes
only occurrence coordinates. Every branch constraint and the full joint positive
witness are transported by the literal source inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameStateFamily
open Geometry Geometry.TameParameterSpace
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {a c : ℝ} (ha : 0 ≤ a) (haR : a < R) (hc : 0 ≤ c) (hcR : c < R)

/-- Literal inclusion, retaining every distinct source occurrence. -/
def widthEmbedding (p : Point b R) (hac : a ≤ c) :
    ImmersedConstraints.SourceEmbedding (workingSource H p a ha haR)
      (workingSource H p c hc hcR) where
  map := WorkingCollar.inclusion hac
  injective := WorkingCollar.inclusion_injective hac
  physical := p.completedMap_inclusion hac

private theorem cast_basisEquiv_symm_apply {α β : Type*} (A : α → Type*) (B : β → Type*)
    {s s' : Finset α} {t t' : Finset β} (hs : s = s') (ht : t = t')
    (e : FiniteSystem.Basis A s ≃ FiniteSystem.Basis B t)
    (ψ : FiniteSystem.Basis B t') (i : s') :
    (cast (by rw [hs, ht]) e : FiniteSystem.Basis A s' ≃ FiniteSystem.Basis B t').symm ψ i =
      e.symm (fun j => ψ ⟨j.val, ht ▸ j.property⟩) ⟨i.val, hs.symm ▸ i.property⟩ := by
  cases hs
  cases ht
  rfl

 theorem originalBasisEquiv_symm_apply (p : Point b R)
    (ψ : VisibleBasis (H := H) a ha haR p)
    (i : H.Occurrence (p.f.map : M → Ambient d)) :
    (originalBasisEquiv a ha haR p).symm ψ i =
      ψ ⟨(originalEmbedding (H := H) a ha haR p).occurrenceMap i,
        (workingSource H p a ha haR).mem_regionSites _ _ |>.mpr ⟨i.val.2, rfl⟩⟩ := by
  exact (cast_basisEquiv_symm_apply _ _ ((originalSource H p).regionSites_univ)
    (congrArg (workingSource H p a ha haR).regionSites (Set.image_univ))
    ((originalEmbedding (H := H) a ha haR p).basisEquiv Set.univ)
    ψ ⟨i, (originalSource H p).mem_allSites i⟩).trans
      ((originalEmbedding (H := H) a ha haR p).basisEquiv_symm_apply _ _ _)

/-- The exact visible coordinate change induced by inclusion. -/
def widthVisibleEquiv (p : Point b R) (hac : a ≤ c) :
    VisibleBasis (H := H) a ha haR p ≃ VisibleBasis (H := H) c hc hcR p :=
  cast (congrArg (fun V => VisibleBasis (H := H) a ha haR p ≃
    (workingSource H p c hc hcR).RegionBasis V)
    (WorkingCollar.inclusion_image_visibleRegion b hac))
    ((widthEmbedding (H := H) ha haR hc hcR p hac).basisEquiv
      (WorkingCollar.visibleRegion b a))

theorem widthVisibleEquiv_original (p : Point b R) (hac : a ≤ c)
    (ψ : VisibleBasis (H := H) c hc hcR p) :
    (originalBasisEquiv a ha haR p).symm
      ((widthVisibleEquiv ha haR hc hcR p hac).symm ψ) =
      (originalBasisEquiv c hc hcR p).symm ψ := by
  funext i
  rw [originalBasisEquiv_symm_apply, originalBasisEquiv_symm_apply]
  exact (cast_basisEquiv_symm_apply _ _ rfl
    (congrArg (workingSource H p c hc hcR).regionSites
      (WorkingCollar.inclusion_image_visibleRegion b hac))
    ((widthEmbedding (H := H) ha haR hc hcR p hac).basisEquiv
      (WorkingCollar.visibleRegion b a)) ψ _).trans
    ((widthEmbedding (H := H) ha haR hc hcR p hac).basisEquiv_symm_apply _ _ _)

def widthVisibleChannel (p : Point b R) (hac : a ≤ c) :
    QChannel (VisibleBasis (H := H) a ha haR p) (VisibleBasis (H := H) c hc hcR p) :=
  QChannel.reindex (widthVisibleEquiv ha haR hc hcR p hac)

theorem widthVisibleChannel_fromOriginal (p : Point b R) (hac : a ≤ c)
    (X : Operator (OriginalBasis (H := H) p)) :
    (widthVisibleChannel ha haR hc hcR p hac).toLinearMap
      ((fromOriginal a ha haR p).toLinearMap X) =
      (fromOriginal c hc hcR p).toLinearMap X := by
  ext x y
  change X ((originalBasisEquiv a ha haR p).symm
      ((widthVisibleEquiv ha haR hc hcR p hac).symm x))
    ((originalBasisEquiv a ha haR p).symm
      ((widthVisibleEquiv ha haR hc hcR p hac).symm y)) = _
  rw [widthVisibleEquiv_original, widthVisibleEquiv_original]
  rfl


private theorem informationConvex_cast_toTarget_iff
    {E : Type*} [MetricSpace E] [ProperSpace E] {K : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q]
    {s : ImmersedConstraints.Source K P} {t : ImmersedConstraints.Source K Q}
    (e : ImmersedConstraints.SourceEmbedding s t) (he : IsEmbedding e.map)
    {U : Set E} {R r : ℝ} (data : BallDataOn K U R)
    (V W : Set P) (V' W' : Set Q) (hV : e.map '' V = V') (hW : e.map '' W = W')
    (hVW : V ⊆ W) (hVW' : V' ⊆ W') (hr : r ≤ R) (ρ : s.RegionState V) :
    ρ ∈ ImmersedConstraints.informationConvexOn s data V W hVW r hr ↔
      (QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hV)
        (e.basisEquiv V))).mapState ρ ∈
      ImmersedConstraints.informationConvexOn t data V' W' hVW' r hr := by
  subst V'
  subst W'
  exact e.informationConvexOn_toTarget_iff he data V W hVW hr ρ

variable (data : BallDataOn H U R)

theorem mem_rawStateSet_width_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c)
    (ρ : QState (VisibleBasis (H := H) a ha haR p)) :
    ρ ∈ rawStateSet data a ha haR hr hrR hwa p ↔
      (widthVisibleChannel ha haR hc hcR p hac).mapState ρ ∈
        rawStateSet data c hc hcR hr hrR hwc p := by
  exact informationConvex_cast_toTarget_iff
    (widthEmbedding (H := H) ha haR hc hcR p hac)
    (WorkingCollar.inclusion_isClosedEmbedding hac).isEmbedding data
    (WorkingCollar.visibleRegion b a) (WorkingCollar.witnessRegion b a (2*r))
    (WorkingCollar.visibleRegion b c) (WorkingCollar.witnessRegion b c (2*r))
    (WorkingCollar.inclusion_image_visibleRegion b hac)
    (WorkingCollar.inclusion_image_witnessRegion b hac hwa.le) _ _ hrR ρ

/-- Equality on the literal original occurrence factors; no nonemptiness is needed. -/
theorem stateSet_width_eq_of_le {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c) :
    stateSet data a ha haR hr hrR hwa p = stateSet data c hc hcR hr hrR hwc p := by
  ext ρ
  change (fromOriginal a ha haR p).mapState ρ ∈ rawStateSet data a ha haR hr hrR hwa p ↔
    (fromOriginal c hc hcR p).mapState ρ ∈ rawStateSet data c hc hcR hr hrR hwc p
  rw [mem_rawStateSet_width_iff ha haR hc hcR data hr hrR hwa hwc p hac]
  have he : (widthVisibleChannel ha haR hc hcR p hac).mapState
      ((fromOriginal a ha haR p).mapState ρ) = (fromOriginal c hc hcR p).mapState ρ := by
    apply QState.ext
    exact widthVisibleChannel_fromOriginal ha haR hc hcR p hac ρ.val
  rw [he]

theorem stateSet_width_eq {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) :
    stateSet data a ha haR hr hrR hwa p = stateSet data c hc hcR hr hrR hwc p := by
  rcases le_total a c with hac | hca
  · exact stateSet_width_eq_of_le ha haR hc hcR data hr hrR hwa hwc p hac
  · exact (stateSet_width_eq_of_le hc hcR ha haR data hr hrR hwc hwa p hca).symm


/-- Reversible physical relabeling between raw visible coordinates. -/
def rawStateSet_width_iso {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c) :
    ChannelIso (rawStateSet data a ha haR hr hrR hwa p)
      (rawStateSet data c hc hcR hr hrR hwc p) where
  forward := widthVisibleChannel ha haR hc hcR p hac
  backward := QChannel.reindex (widthVisibleEquiv ha haR hc hcR p hac).symm
  forward_mem ρ hρ := (mem_rawStateSet_width_iff ha haR hc hcR data hr hrR hwa hwc p hac ρ).mp hρ
  backward_mem ρ hρ := by
    apply (mem_rawStateSet_width_iff ha haR hc hcR data hr hrR hwa hwc p hac _).mpr
    have he : (widthVisibleChannel ha haR hc hcR p hac).mapState
        ((QChannel.reindex (widthVisibleEquiv ha haR hc hcR p hac).symm).mapState ρ) = ρ := by
      apply QState.ext
      exact FiniteSystem.reindex_inverse_apply (widthVisibleEquiv ha haR hc hcR p hac) ρ.val
    rwa [he]
  backward_forward ρ _ := by
    apply QState.ext
    exact FiniteSystem.reindex_inverse_apply (widthVisibleEquiv ha haR hc hcR p hac).symm ρ.val
  forward_backward ρ _ := by
    apply QState.ext
    exact FiniteSystem.reindex_inverse_apply (widthVisibleEquiv ha haR hc hcR p hac) ρ.val

private theorem informationConvexAncilla_cast_toTarget_iff
    {E : Type*} [MetricSpace E] [ProperSpace E] {K : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q]
    {s : ImmersedConstraints.Source K P} {t : ImmersedConstraints.Source K Q}
    (e : ImmersedConstraints.SourceEmbedding s t) (he : IsEmbedding e.map)
    {U : Set E} {R r : ℝ} (data : BallDataOn K U R)
    (V W : Set P) (V' W' : Set Q) (hV : e.map '' V = V') (hW : e.map '' W = W')
    (hVW : V ⊆ W) (hVW' : V' ⊆ W') (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis V)) :
    ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
      A (s.regionSites_mono hVW) ↔
      ((QChannel.reindex (cast (congrArg (fun Z => s.RegionBasis V ≃ t.RegionBasis Z) hV)
        (e.basisEquiv V))).ancilla A).mapState ρ ∈
      (ImmersedConstraints.constraints t data W' r hr).informationConvexWithAncilla
        A (t.regionSites_mono hVW') := by
  subst V'
  subst W'
  exact e.informationConvexWithAncilla_toTarget_iff he data V W hVW hr A ρ

variable (A : Type*) [Fintype A] [DecidableEq A]

theorem widthVisibleChannel_fromOriginal_ancilla (p : Point b R) (hac : a ≤ c)
    (X : Operator (A × OriginalBasis (H := H) p)) :
    ((widthVisibleChannel ha haR hc hcR p hac).ancilla A).toLinearMap
      (((fromOriginal a ha haR p).ancilla A).toLinearMap X) =
      ((fromOriginal c hc hcR p).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (widthVisibleChannel_fromOriginal ha haR hc hcR p hac
    (Matrix.bipartiteBlock X i j)) x) y

theorem mem_rawStateSetWithAncilla_width_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c)
    (ρ : QState (A × VisibleBasis (H := H) a ha haR p)) :
    ρ ∈ rawStateSetWithAncilla data a ha haR A hr hrR hwa p ↔
      ((widthVisibleChannel ha haR hc hcR p hac).ancilla A).mapState ρ ∈
        rawStateSetWithAncilla data c hc hcR A hr hrR hwc p := by
  exact informationConvexAncilla_cast_toTarget_iff
    (widthEmbedding (H := H) ha haR hc hcR p hac)
    (WorkingCollar.inclusion_isClosedEmbedding hac).isEmbedding data
    (WorkingCollar.visibleRegion b a) (WorkingCollar.witnessRegion b a (2*r))
    (WorkingCollar.visibleRegion b c) (WorkingCollar.witnessRegion b c (2*r))
    (WorkingCollar.inclusion_image_visibleRegion b hac)
    (WorkingCollar.inclusion_image_witnessRegion b hac hwa.le)
    (WorkingCollar.visibleRegion_subset_witnessRegion b a (by positivity))
    (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity)) hrR A ρ

theorem stateSetWithAncilla_width_eq_of_le {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) (hac : a ≤ c) :
    stateSetWithAncilla data a ha haR A hr hrR hwa p =
      stateSetWithAncilla data c hc hcR A hr hrR hwc p := by
  ext ρ
  change ((fromOriginal a ha haR p).ancilla A).mapState ρ ∈
      rawStateSetWithAncilla data a ha haR A hr hrR hwa p ↔
    ((fromOriginal c hc hcR p).ancilla A).mapState ρ ∈
      rawStateSetWithAncilla data c hc hcR A hr hrR hwc p
  rw [mem_rawStateSetWithAncilla_width_iff ha haR hc hcR data A hr hrR hwa hwc p hac]
  have he : ((widthVisibleChannel ha haR hc hcR p hac).ancilla A).mapState
      (((fromOriginal a ha haR p).ancilla A).mapState ρ) =
      ((fromOriginal c hc hcR p).ancilla A).mapState ρ := by
    apply QState.ext
    exact widthVisibleChannel_fromOriginal_ancilla ha haR hc hcR A p hac ρ.val
  rw [he]

/-- Width independence preserves arbitrary correlations with an external finite system. -/
theorem stateSetWithAncilla_width_eq {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hwa : 2*r < a) (hwc : 2*r < c) (p : Point b R) :
    stateSetWithAncilla data a ha haR A hr hrR hwa p =
      stateSetWithAncilla data c hc hcR A hr hrR hwc p := by
  rcases le_total a c with hac | hca
  · exact stateSetWithAncilla_width_eq_of_le ha haR hc hcR data A hr hrR hwa hwc p hac
  · exact (stateSetWithAncilla_width_eq_of_le hc hcR ha haR data A hr hrR hwc hwa p hca).symm


end ExtendibilityPaper.TameStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameStateFamily.widthEmbedding,
      ``ExtendibilityPaper.TameStateFamily.originalBasisEquiv_symm_apply,
      ``ExtendibilityPaper.TameStateFamily.widthVisibleEquiv_original,
      ``ExtendibilityPaper.TameStateFamily.widthVisibleChannel_fromOriginal,
      ``ExtendibilityPaper.TameStateFamily.mem_rawStateSet_width_iff,
      ``ExtendibilityPaper.TameStateFamily.rawStateSet_width_iso,
      ``ExtendibilityPaper.TameStateFamily.stateSet_width_eq,
      ``ExtendibilityPaper.TameStateFamily.widthVisibleChannel_fromOriginal_ancilla,
      ``ExtendibilityPaper.TameStateFamily.mem_rawStateSetWithAncilla_width_iff,
      ``ExtendibilityPaper.TameStateFamily.stateSetWithAncilla_width_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
