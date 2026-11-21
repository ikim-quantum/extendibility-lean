import ExtendibilityPaper.Quantum.TameNearbyCoreReadout
import ExtendibilityPaper.Quantum.TameMacroExtension

/-!
# Exact covariance of original-subset readouts under nearby restriction

The original subsets may differ. Equality of their actual embedded source
images identifies their occurrence factors, and their density matrices agree
under this coordinate change, including every correlated finite spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameNearbyFixedReadout
open Geometry Geometry.TameParameterSpace TameStateFamily TameCoreReadout
open ImmersedConstraints FiniteSystem TameNearbyCoreReadout

private theorem reindex_cast_restriction {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {s t v : Finset Ω}
    (h : s = t) (hs : s ⊆ v) (ht : t ⊆ v) (X : Operator (Basis H v)) :
    (QChannel.reindex (Equiv.cast (congrArg (Basis H) h))).toLinearMap
        ((restriction hs).toLinearMap X) = (restriction ht).toLinearMap X := by
  subst t
  ext i j
  rfl

private theorem cast_basis_symm_apply {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    {s t : Finset Ω} (h : s = t) (ψ : Basis H t) (i : s) :
    HEq ((Equiv.cast (congrArg (Basis H) h)).symm ψ i)
      (ψ (Equiv.cast (congrArg (fun v : Finset Ω => ↥v) h) i)) := by
  subst t
  rfl

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p q : Point b R} {a c : ℝ}
variable {ha : 0 ≤ a} {haR : a < R} {hc : 0 ≤ c} {hcR : c < R}
variable (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p a ha haR))
variable (Kq Kp : Set M)
variable (himage : e.map '' (WorkingCollar.original b c '' Kq) =
  WorkingCollar.original b a '' Kp)

/-- The actual original occurrence bijection, passing through the common
embedded region while retaining each physical spin label. -/
def occurrenceEquiv : (originalSource H q).regionSites Kq ≃
    (originalSource H p).regionSites Kp :=
  ((originalEmbedding (H := H) c hc hcR q).occurrenceEquiv Kq).trans
    ((e.occurrenceEquiv (WorkingCollar.original b c '' Kq)).trans
      ((Equiv.cast (congrArg (fun V => ↥((workingSource H p a ha haR).regionSites V)) himage)).trans
        ((originalEmbedding (H := H) a ha haR p).occurrenceEquiv Kp).symm))

omit [NeZero d] in
private theorem cast_regionSites_val {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (s : ImmersedConstraints.Source H P) {V W : Set P} (h : V = W) (i : s.regionSites V) :
    (Equiv.cast (congrArg (fun V => ↥(s.regionSites V)) h) i).val = i.val := by
  subst W
  rfl

theorem occurrenceEquiv_label (i : (originalSource H q).regionSites Kq) :
    (occurrenceEquiv e Kq Kp himage i).val.val.1 = i.val.val.1 := by
  let j := (e.occurrenceEquiv (WorkingCollar.original b c '' Kq))
    (((originalEmbedding (H := H) c hc hcR q).occurrenceEquiv Kq) i)
  let k := Equiv.cast
    (congrArg (fun V => ↥((workingSource H p a ha haR).regionSites V)) himage) j
  change (((originalEmbedding (H := H) a ha haR p).occurrenceEquiv Kp).symm k).val.val.1 = _
  calc
    _ = k.val.val.1 := (originalEmbedding (H := H) a ha haR p).occurrenceEquiv_symm_label Kp k
    _ = j.val.val.1 := congrArg (fun x => x.val.1)
      (cast_regionSites_val (workingSource H p a ha haR) himage j)
    _ = _ := rfl

/-- The source point of the occurrence bijection is characterized by the
actual nearby embedding, before any density matrix is chosen. -/
theorem occurrenceEquiv_source (i : (originalSource H q).regionSites Kq) :
    e.map (WorkingCollar.original b c i.val.val.2) =
      WorkingCollar.original b a (occurrenceEquiv e Kq Kp himage i).val.val.2 := by
  let ep := originalEmbedding (H := H) a ha haR p
  let j := (e.occurrenceEquiv (WorkingCollar.original b c '' Kq))
    (((originalEmbedding (H := H) c hc hcR q).occurrenceEquiv Kq) i)
  let k := Equiv.cast
    (congrArg (fun V => ↥((workingSource H p a ha haR).regionSites V)) himage) j
  have hk := congrArg (fun z => z.val.val.2) ((ep.occurrenceEquiv Kp).apply_symm_apply k)
  calc
    _ = j.val.val.2 := rfl
    _ = k.val.val.2 := (congrArg (fun x => x.val.2)
      (cast_regionSites_val (workingSource H p a ha haR) himage j)).symm
    _ = _ := hk.symm

/-- The dependent tensor coordinate change induced by the actual source
images, with no reference state or channel equation as input. -/
def basisEquiv : (originalSource H q).RegionBasis Kq ≃
    (originalSource H p).RegionBasis Kp :=
  ((originalEmbedding (H := H) c hc hcR q).basisEquiv Kq).trans
    ((e.basisEquiv (WorkingCollar.original b c '' Kq)).trans
      ((Equiv.cast (congrArg (Basis (workingSource H p a ha haR).localBasis)
        (congrArg (workingSource H p a ha haR).regionSites himage))).trans
        ((originalEmbedding (H := H) a ha haR p).basisEquiv Kp).symm))

/-- The tensor coordinate change acts on exactly the occurrence bijection
above. Heterogeneous equality records the harmless dependent-fiber cast. -/
theorem basisEquiv_symm_apply (ψ : (originalSource H p).RegionBasis Kp)
    (i : (originalSource H q).regionSites Kq) :
    HEq ((basisEquiv e Kq Kp himage).symm ψ i)
      (ψ (occurrenceEquiv e Kq Kp himage i)) := by
  let ep := originalEmbedding (H := H) a ha haR p
  let eq := originalEmbedding (H := H) c hc hcR q
  let s := workingSource H p a ha haR
  let castEq := Equiv.cast (congrArg (Basis s.localBasis) (congrArg s.regionSites himage))
  change HEq ((eq.basisEquiv Kq).symm
    ((e.basisEquiv (WorkingCollar.original b c '' Kq)).symm
      (castEq.symm ((ep.basisEquiv Kp) ψ))) i) _
  rw [eq.basisEquiv_symm_apply, e.basisEquiv_symm_apply]
  exact cast_basis_symm_apply (congrArg s.regionSites himage) ((ep.basisEquiv Kp) ψ)
    ((e.occurrenceEquiv (WorkingCollar.original b c '' Kq)) ((eq.occurrenceEquiv Kq) i))

def coordinates : QChannel ((originalSource H q).RegionBasis Kq)
    ((originalSource H p).RegionBasis Kp) :=
  QChannel.reindex (basisEquiv e Kq Kp himage)

/-- In common original coordinates, the nearby subset readout is exactly
the host restriction to the original subset image. -/
theorem coordinates_subsetReadout {V : Set (WorkingCollar.Completion b a)}
    (hKq : subsetImage e Kq ⊆ V) (hKp : WorkingCollar.original b a '' Kp ⊆ V)
    (X : Operator ((workingSource H p a ha haR).RegionBasis V)) :
    (coordinates e Kq Kp himage).toLinearMap ((subsetReadout e Kq hKq).toLinearMap X) =
      ((originalEmbedding (H := H) a ha haR p).fromTarget Kp).toLinearMap
        (((workingSource H p a ha haR).restriction hKp).toLinearMap X) := by
  let ep := originalEmbedding (H := H) a ha haR p
  let eq := originalEmbedding (H := H) c hc hcR q
  let s := workingSource H p a ha haR
  let castEq := Equiv.cast (congrArg (Basis s.localBasis) (congrArg s.regionSites himage))
  change (ep.fromTarget Kp).toLinearMap
    ((QChannel.reindex castEq).toLinearMap
      ((e.toTarget (WorkingCollar.original b c '' Kq)).toLinearMap
        ((eq.toTarget Kq).toLinearMap
          ((eq.fromTarget Kq).toLinearMap
            ((e.fromTarget (WorkingCollar.original b c '' Kq)).toLinearMap
              ((s.restriction hKq).toLinearMap X)))))) = _
  rw [eq.toTarget_fromTarget, e.toTarget_fromTarget]
  apply congrArg (ep.fromTarget Kp).toLinearMap
  exact reindex_cast_restriction (congrArg s.regionSites himage)
    (s.regionSites_mono hKq) (s.regionSites_mono hKp) X

/-- Original readout from any host containing the whole original region. -/
def originalHostReadout {V : Set (WorkingCollar.Completion b a)}
    (hV : WorkingCollar.visibleRegion b a ⊆ V) :
    QChannel ((workingSource H p a ha haR).RegionBasis V) (OriginalBasis (H := H) p) :=
  (toOriginal a ha haR p).comp ((workingSource H p a ha haR).restriction hV)

theorem originalSubsetReadout_originalHostReadout {V : Set (WorkingCollar.Completion b a)}
    (hV : WorkingCollar.visibleRegion b a ⊆ V)
    (X : Operator ((workingSource H p a ha haR).RegionBasis V)) :
    (originalSubsetReadout p Kp).toLinearMap ((originalHostReadout hV).toLinearMap X) =
      ((originalEmbedding (H := H) a ha haR p).fromTarget Kp).toLinearMap
        (((workingSource H p a ha haR).restriction
          ((original_image_subset_visible a Kp).trans hV)).toLinearMap X) := by
  change (originalSubsetReadout p Kp).toLinearMap
    ((toOriginal a ha haR p).toLinearMap
      (((workingSource H p a ha haR).restriction hV).toLinearMap X)) = _
  rw [originalSubsetReadout_toOriginal]
  apply congrArg ((originalEmbedding (H := H) a ha haR p).fromTarget Kp).toLinearMap
  exact restriction_comp (H := (workingSource H p a ha haR).localBasis)
    ((workingSource H p a ha haR).regionSites_mono hV)
    ((workingSource H p a ha haR).regionSites_mono (original_image_subset_visible a Kp)) X

/-- Exact covariance for every input operator, derived only from equality
of the embedded original-subset images. -/
theorem originalSubsetReadout_channel {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V)
    (hpV : WorkingCollar.visibleRegion b a ⊆ V)
    (X : Operator ((workingSource H p a ha haR).RegionBasis V)) :
    (coordinates e Kq Kp himage).toLinearMap
      ((originalSubsetReadout q Kq).toLinearMap
        ((TameNearbyWitnessRestriction.channel e hV).toLinearMap X)) =
      (originalSubsetReadout p Kp).toLinearMap ((originalHostReadout hpV).toLinearMap X) := by
  rw [TameNearbyCoreReadout.originalSubsetReadout_channel,
    coordinates_subsetReadout e Kq Kp himage _ ((original_image_subset_visible a Kp).trans hpV),
    originalSubsetReadout_originalHostReadout Kp hpV]

theorem originalSubsetReadout_channel_ancilla {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V)
    (hpV : WorkingCollar.visibleRegion b a ⊆ V)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (workingSource H p a ha haR).RegionBasis V)) :
    ((coordinates e Kq Kp himage).ancilla A).toLinearMap
      (((originalSubsetReadout q Kq).ancilla A).toLinearMap
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).toLinearMap X)) =
      ((originalSubsetReadout p Kp).ancilla A).toLinearMap
        (((originalHostReadout hpV).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (originalSubsetReadout_channel e Kq Kp himage hV hpV (Matrix.bipartiteBlock X i j)) x) y

theorem originalSubsetReadout_channel_state {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V)
    (hpV : WorkingCollar.visibleRegion b a ⊆ V)
    (ρ : (workingSource H p a ha haR).RegionState V) :
    (coordinates e Kq Kp himage).mapState
      ((originalSubsetReadout q Kq).mapState
        ((TameNearbyWitnessRestriction.channel e hV).mapState ρ)) =
      (originalSubsetReadout p Kp).mapState ((originalHostReadout hpV).mapState ρ) :=
  QState.ext (originalSubsetReadout_channel e Kq Kp himage hV hpV ρ.val)

theorem originalSubsetReadout_channel_ancilla_state {V : Set (WorkingCollar.Completion b a)}
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ V)
    (hpV : WorkingCollar.visibleRegion b a ⊆ V)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p a ha haR).RegionBasis V)) :
    ((coordinates e Kq Kp himage).ancilla A).mapState
      (((originalSubsetReadout q Kq).ancilla A).mapState
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState ρ)) =
      ((originalSubsetReadout p Kp).ancilla A).mapState
        (((originalHostReadout hpV).ancilla A).mapState ρ) :=
  QState.ext (originalSubsetReadout_channel_ancilla e Kq Kp himage hV hpV A ρ.val)

/-- If a transition fixes each original point of a chosen subset, its two
embedded subset images coincide. This stronger special case is optional. -/
theorem image_eq_of_fixes (K : Set M)
    (hfix : ∀ x ∈ K, e.map (WorkingCollar.original b c x) = WorkingCollar.original b a x) :
    e.map '' (WorkingCollar.original b c '' K) = WorkingCollar.original b a '' K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hfix x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨WorkingCollar.original b c x, ⟨x, hx, rfl⟩, hfix x hx⟩

/-- The macro-output specialization uses its existing original readout.
No consistency assumption is needed for this exact density equality. -/
theorem originalSubsetReadout_macro_channel_ancilla_state {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R)
    (e : SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p (8*r) (by positivity) hw))
    (Kq Kp : Set M)
    (himage : e.map '' (WorkingCollar.original b c '' Kq) = WorkingCollar.original b (8*r) '' Kp)
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ TameMacroRecovery.cut p (8*r) (3*r))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p (8*r) (by positivity) hw).RegionBasis
      (TameMacroRecovery.cut p (8*r) (3*r)))) :
    ((coordinates e Kq Kp himage).ancilla A).mapState
      (((originalSubsetReadout q Kq).ancilla A).mapState
        (((TameNearbyWitnessRestriction.channel e hV).ancilla A).mapState ρ)) =
      ((originalSubsetReadout p Kp).ancilla A).mapState
        (((TameMacroExtension.originalReadout p hr hw).ancilla A).mapState ρ) :=
  originalSubsetReadout_channel_ancilla_state e Kq Kp himage hV
    (TameMacroExtension.visible_subset_output p hr) A ρ

end ExtendibilityPaper.TameNearbyFixedReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv,
      ``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv_label,
      ``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv_source,
      ``ExtendibilityPaper.TameNearbyFixedReadout.basisEquiv_symm_apply,
      ``ExtendibilityPaper.TameNearbyFixedReadout.coordinates,
      ``ExtendibilityPaper.TameNearbyFixedReadout.coordinates_subsetReadout,
      ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel,
      ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_state,
      ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_ancilla,
      ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_ancilla_state,
      ``ExtendibilityPaper.TameNearbyFixedReadout.image_eq_of_fixes,
      ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_macro_channel_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
