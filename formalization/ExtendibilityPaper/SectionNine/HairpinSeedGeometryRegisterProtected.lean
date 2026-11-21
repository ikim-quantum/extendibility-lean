import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisterMarginals

/-! The fixed proximal parent's marginal agrees exactly with its old
material marginal after the same retained endpoint is used in the store. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open FiniteSystem ImmersedConstraints DoubledReadoutRecovery Retraction Set CutFactors
universe u v w z z'
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (t : Source H P)
variable {X : Type z} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable {Y : Type z'} [TopologicalSpace Y] [CompactSpace Y] {p : Source H Y}
variable (a : SourceEmbedding p t) (b : SourceEmbedding p s) (W : Set Y)
variable (route : X→P⊕E) (hinj : Function.Injective route) (physical : ∀ x,Sum.elim t.map id (route x)=s.map x)
variable {T : Set P} (emb : InjOn t.map T) (hb : Bornology.IsBounded (t.map '' T))
variable {O L I J : Finset H.Site} (sites : H.regionSites (t.map '' T) hb=L ∪ O) (hi : I⊆O)
variable (V : Finset t.Occurrence) (hd : Disjoint I J)
local notation "tag₀" => keptIndex t T
local notation "occ" => occurrence t s route physical
local notation "dst" => b.map '' W
local notation "src" => a.map '' W
local notation "reg" => region t s route physical dst
local notation "kf" => kept t emb hb sites V hi
local notation "zeds" => V \ t.regionSites T
local notation "st" => storeFactors t zeds hd
variable (hw : ∀ i : p.Occurrence,occurrence t s route physical (b.occurrenceMap i)=keptIndex t T (a.occurrenceMap i))

include hw in
theorem kept_region : (t.regionSites src).image tag₀=reg := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    let k := (a.occurrenceEquiv W).symm ⟨i,hi⟩
    have e : a.occurrenceMap k.val=i := congrArg Subtype.val ((a.occurrenceEquiv W).apply_symm_apply ⟨i,hi⟩)
    exact Finset.mem_image.mpr ⟨_,(b.occurrenceEquiv W k).property,(hw k.val).trans (congrArg tag₀ e)⟩
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    let k := (b.occurrenceEquiv W).symm ⟨i,hi⟩
    have e : b.occurrenceMap k.val=i := congrArg Subtype.val ((b.occurrenceEquiv W).apply_symm_apply ⟨i,hi⟩)
    exact Finset.mem_image.mpr ⟨_,(a.occurrenceEquiv W k).property,(hw k.val).symm.trans (congrArg occ e)⟩

local notation "small" => namedImage (localBasis t) tag₀ (kept_injective t emb) (kept_region t s a b W route physical hw)

theorem kept_patch_coordinates : (coordinates t s route hinj physical dst).symm.trans (b.basisEquiv W).symm=
    (small).symm.trans (a.basisEquiv W).symm := by
  apply Equiv.ext
  intro ψ
  funext i
  refine ((b.basisEquiv_symm_apply W _ i).trans ?_).trans (a.basisEquiv_symm_apply W _ i).symm
  change ψ ⟨occ (b.occurrenceMap i.val),_⟩=ψ ⟨tag₀ (a.occurrenceMap i.val),_⟩
  exact eq_of_heq (congr_arg_heq ψ (Subtype.ext (hw i.val)))

include hw in
/-- Arbitrary fixed-parent correlations are pulled back from their original
occurrences, even if different sheets carry the same physical label. -/
theorem kept_patch (hr : reg⊆(st).leftSites) (hsub : t.regionSites src⊆(kf).leftSites)
    (τ : QState (Basis t.localBasis (kf).leftSites)) :
    (b.fromTarget W).mapState ((QChannel.reindex (coordinates t s route hinj physical dst).symm).mapState
      (restrictState hr ((QChannel.reindex (st).leftCoordinates'.symm).mapState
        ((QChannel.reindex (kf).leftCoordinates').mapState τ))))=
    (a.fromTarget W).mapState (restrictState (H:=t.localBasis) hsub τ) := by
  rw [exchange (keptBasis t emb hb sites hi V hd) (st).leftCoordinates' (kf).leftCoordinates'
    (kept_basis_labels t emb hb sites hi V hd)]
  have eq := @restricted_image _ _ _ _ (localBasis t) (fun j => inferInstanceAs (Fintype (localBasis t j))) (fun j => inferInstanceAs (DecidableEq (localBasis t j))) tag₀ (kept_injective t emb) _ _ _ _ hsub hr (kept_image t emb hb sites hi V hd)
    (kept_region t s a b W route physical hw) τ
  change restrictState hr ((QChannel.reindex (keptBasis t emb hb sites hi V hd)).mapState τ)=_ at eq
  rw [eq]
  unfold SourceEmbedding.fromTarget
  rw [compose_state (coordinates t s route hinj physical dst).symm (b.basisEquiv W).symm,
    kept_patch_coordinates t s a b W route hinj physical emb hw,←compose_state]
  have hcancel (ρ : t.RegionState src) : (QChannel.reindex (small).symm).mapState ((QChannel.reindex small).mapState ρ)=ρ :=
    QState.ext (reindex_inverse_apply (small).symm _)
  rw [hcancel]

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Register.kept_patch do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
