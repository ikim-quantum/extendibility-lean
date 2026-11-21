import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletionEmbedding
import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward
import ExtendibilityPaper.Geometry.WorkingCollarLiftInverse
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut

/-! # Joint continuity of actual chosen normal collars

The collar is chosen from an existence proof. Nevertheless physical local
uniqueness identifies its transport with a continuous nearby lift. Joint
embedding of the actual comparison then recovers continuity in the original
source, without assuming any regularity of the choice operation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem exists_open_continuous_inwardStrip (p : Point b R)
    {T : ℝ} (hT : 0≤T) (hTR : T<R) :
    ∃V:Set (Point b R), IsOpen V ∧ p∈V ∧
      Continuous (fun qz:V×(N×Icc (0:ℝ) T)=>qz.1.val.inwardStrip T qz.2) := by
  have hR : 0<R := hT.trans_lt hTR
  obtain ⟨W,hW,hpW,E,hE,hemb,hphys,hbase,_⟩ :=
    p.exists_open_completed_embedded_lift (R/2) (R/4) (by positivity) (by linarith)
      (by linarith) (R/2) (by linarith)
  obtain ⟨V,hV,hpV,hVW,htrans⟩ := p.exists_open_continuous_transported_inward
    (R/2) (R/4) T (by positivity) (by linarith) (by linarith) hT hTR
    W hW hpW E hE hphys hbase
  let j : V→W := fun q=>⟨q.val,hVW q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have htotal := isClosedEmbedding_total_of_compact
    (fun q:V=>fun z:Completion b (R/4)=>E (j q,z))
    (hE.comp ((hj.comp continuous_fst).prodMk continuous_snd))
    (fun q=>(hemb (j q)).injective)
  have hc : Continuous (fun qz:V×(N×Icc (0:ℝ) T)=>
      (qz.1,original b (R/4) (qz.1.val.inwardStrip T qz.2))) := by
    apply htotal.isEmbedding.continuous_iff.mpr
    exact continuous_fst.prodMk htrans
  refine ⟨V,hV,hpV,?_⟩
  apply (original_isClosedEmbedding b (R/4)).isEmbedding.continuous_iff.mpr
  exact continuous_snd.comp hc

/-- Actual inward strips vary jointly continuously in the genuine tame
parameter topology, including the closed depth endpoint below the radius. -/
theorem continuous_inwardStrip_joint {T : ℝ} (hT : 0≤T) (hTR : T<R) :
    Continuous (fun qz:Point b R×(N×Icc (0:ℝ) T)=>qz.1.inwardStrip T qz.2) := by
  apply continuous_iff_continuousAt.mpr
  intro qz
  obtain ⟨V,hV,hqV,hc⟩ := qz.1.exists_open_continuous_inwardStrip hT hTR
  have he := hV.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id : IsOpenEmbedding (id : N×Icc (0:ℝ) T→_))
  exact (he.continuousAt_iff (g:=fun qz:Point b R×(N×Icc (0:ℝ) T)=>
    qz.1.inwardStrip T qz.2) (x:=(⟨qz.1,hqV⟩,qz.2))).mp hc.continuousAt


/-- A compact family has a uniform source clearance from a closed readout
which meets boundary labels only in the fixed open component. This controls
source occurrences, even when other physical sheets overlap the readout. -/
theorem exists_uniform_selectedDeepOriginal_contains
    (hR : 0<R) {Q : Set (Point b R)} (hQ : IsCompact Q)
    (K : Set N) (hK : IsOpen K) (A : Set M) (hA : IsClosed A)
    (hboundary : ∀n:N,b.inclusion n∈A→n∈K) :
    ∃δ:ℝ, 0<δ ∧ δ<R ∧ ∀q∈Q, A⊆selectedDeepOriginal q.collar K δ := by
  let : CompactSpace N := b.compactSpace
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let : CompactSpace (Kᶜ:Set N) := isCompact_iff_compactSpace.mp hK.isClosed_compl.isCompact
  let T : ℝ := R/2
  have hT : 0≤T := by dsimp [T]; positivity
  have hTR : T<R := by dsimp [T]; linarith
  let g : ℝ×(Q×(Kᶜ:Set N))→M := fun tz=>
    tz.2.1.val.inwardStrip T (tz.2.2.val,projIcc 0 T hT tz.1)
  have hg : Continuous g := (continuous_inwardStrip_joint hT hTR).comp
    (((continuous_subtype_val.comp continuous_fst).comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp continuous_snd).prodMk
        (continuous_projIcc.comp continuous_fst)))
  have he : ∀ᶠt:ℝ in 𝓝 0,∀z:Q×(Kᶜ:Set N),g (t,z)∉A := by
    have hu : ∀ᶠt:ℝ in 𝓝 0,∀z∈(univ:Set (Q×(Kᶜ:Set N))),g (t,z)∉A := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      apply hg.continuousAt (hA.isOpen_compl.mem_nhds ?_)
      change g (0,z)∉A
      have hz : projIcc 0 T hT (0:ℝ)=⟨0,le_rfl,hT⟩ := by
        apply Subtype.ext
        simp
      dsimp only [g]
      rw [hz,z.1.val.inwardStrip_zero hT]
      exact fun ha=>z.2.property (hboundary z.2.val ha)
    filter_upwards [hu] with t ht z
    exact ht z (mem_univ _)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (ε/2) (R/4)
  have hδ : 0<δ := lt_min (half_pos hε) (by positivity)
  refine ⟨δ,hδ,lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  intro q hq x hx
  rintro ⟨z,⟨hzK,hzδ⟩,hze⟩
  have ht : ImmersedRegion.collarParameter z∈Icc (0:ℝ) T :=
    ⟨ImmersedRegion.collarParameter_nonneg z, by
      have := min_le_right (ε/2) (R/4)
      dsimp [δ] at hzδ
      dsimp [T]
      linarith⟩
  have hh := hεsub (show ImmersedRegion.collarParameter z∈Metric.ball (0:ℝ) ε from by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have := min_le_left (ε/2) (R/4)
    dsimp [δ] at hzδ
    linarith) (⟨q,hq⟩,⟨z.1,hzK⟩)
  apply hh
  dsimp only [g]
  rw [projIcc_of_mem hT ht]
  change q.collar.chart (z.1,inwardHalf (z.2.val 0))∈A
  rw [inwardHalf_of_half,hze]
  exact hx

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_continuous_inwardStrip,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_inwardStrip_joint,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_selectedDeepOriginal_contains] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
