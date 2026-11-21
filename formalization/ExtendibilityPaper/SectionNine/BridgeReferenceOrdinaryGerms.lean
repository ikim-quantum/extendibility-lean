import ExtendibilityPaper.SectionNine.BridgeReferenceInteriorPlacements

/-! At ordinary reference points, including points on the exterior sphere
and in the interior of either cutting face, a placement is the restriction
of an ordinary smooth invertible germ. The inverse-by-choice defining each
placement outside its closed disk plays no role. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An ambient smooth inverse chart of an unfolding which reads the actual
placement on a relative neighborhood in the disk. -/
def HasPlacementGerm (unfold pack : V → V) (v : V) : Prop :=
  ∃ e : OpenPartialHomeomorph V V, v ∈ e.source ∧ unfold v ∈ e.target ∧
    (∀ y, e y = unfold y) ∧ ContDiffAt ℝ ∞ e v ∧ ContDiffAt ℝ ∞ e.symm (unfold v) ∧
    pack =ᶠ[𝓝[closedBall 0 1] (unfold v)] e.symm

private theorem hasPlacementGerm_of_regular {unfold pack : V → V} {S : Set V} {v : V}
    (hv : v∈S) (maps : MapsTo unfold S (closedBall 0 1))
    (inv : InvOn pack unfold S (closedBall 0 1))
    (c : ContinuousOn pack (closedBall 0 1))
    (sm : ContDiffAt ℝ ∞ unfold v) (reg : RegularAt unfold v) :
    HasPlacementGerm unfold pack v := by
  let L := ((fderiv ℝ unfold v).toLinearMap.linearEquivOfInjective reg.injective_fderiv rfl).toContinuousLinearEquiv
  have der : HasFDerivAt unfold L.toContinuousLinearMap v := reg.differentiableAt.hasFDerivAt
  let e := sm.toOpenPartialHomeomorph unfold der (by simp)
  have src : v∈e.source := sm.mem_toOpenPartialHomeomorph_source der (by simp)
  have nh : e.source ∈ 𝓝 (pack (unfold v)) := (inv.1 hv).symm ▸ e.open_source.mem_nhds src
  refine ⟨e,src,e.map_source src,fun _ => rfl,sm,sm.to_localInverse der (by simp),?_⟩
  filter_upwards [(c _ (maps hv)).eventually nh,self_mem_nhdsWithin] with y hy hyb
  calc pack y = e.symm (e (pack y)) := (e.left_inv hy).symm
       _ = e.symm y := congrArg e.symm (inv.2 hyb)

variable {p : V}

theorem end0_ordinary_germ (hp : ‖p‖=1) {v : V} (hv : v∈end0 p) (h : v∉rim p) :
    HasPlacementGerm (unfoldEnd0 p) (packEnd0 p) v :=
  hasPlacementGerm_of_regular hv (unfoldEnd0_bijOn hp).mapsTo (packEnd0_invOn hp)
    (continuousOn_packEnd0 hp) (contDiffAt_unfoldEnd0 hp hv) (unfoldEnd0_regularAt hp hv h)

theorem mid_ordinary_germ (hp : ‖p‖=1) {v : V} (hv : v∈mid p) (h₀ : v∉rim p) (h₁ : v∉rim1 p) :
    HasPlacementGerm (unfoldMid p) (packMid p) v :=
  hasPlacementGerm_of_regular hv (unfoldMid_bijOn hp).mapsTo (packMid_invOn hp)
    (continuousOn_packMid hp) (contDiffAt_unfoldMid hp hv) (unfoldMid_regularAt hp hv h₀ h₁)

theorem end1_ordinary_germ (hp : ‖p‖=1) {v : V} (hv : v∈end1 p) (h : v∉rim1 p) :
    HasPlacementGerm (unfoldEnd1 p) (packEnd1 p) v :=
  hasPlacementGerm_of_regular hv (unfoldEnd1_bijOn hp).mapsTo (packEnd1_invOn hp)
    (continuousOn_packEnd1 hp) (contDiffAt_unfoldEnd1 hp hv) (unfoldEnd1_regularAt hp hv h)

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.end0_ordinary_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.mid_ordinary_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.end1_ordinary_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
