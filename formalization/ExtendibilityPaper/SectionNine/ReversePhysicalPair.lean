import ExtendibilityPaper.SectionNine.ReversePhysicalMaterial
import ExtendibilityPaper.SectionNine.ReversePhysicalReadout
import ExtendibilityPaper.SectionNine.FilledDiskExteriorOneSided

/-! A common sufficiently large outer enclosure and quantum guard for the
two actual macroscopic readouts in the reverse bridge construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

/-- The physical data of a readout hole, including both its closed and
open occupied sets. -/
structure ReadoutHole (body region : Set (Ambient d)) where
  disk : SmoothDiskEmbedding d
  defining : Ambient d→ℝ
  smooth : ContDiff ℝ ∞ defining
  regular : ∀z, defining z=1 → 0<‖fderiv ℝ defining z‖
  contained : disk.image⊆interior body
  closed_eq : {z | defining z≤1}=disk.image
  open_eq : {z | defining z<1}=interior disk.image
  region_eq : region=body \ interior disk.image

/-- The actual initial reference, terminal path, and finite guard at the
specified round outer radius. -/
def GuardedReadout {body region : Set (Ambient d)} (S : ReadoutHole body region)
    (c : Ambient d) (L Q : ℝ) (hQ : 0<Q) (guard : ℝ) : Prop :=
  ∃ (hL : 0<L) (hscale : 4*Q≤L) (hhole : {z | S.defining z≤1}⊆ball c L),
    let reg := fun z : {z : Ambient d | S.defining z=1} => S.regular z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace S.smooth hL hhole reg
    letI := SmoothHoledBall.boundaryChartedSpace S.smooth hL hhole reg
    letI := SmoothHoledBall.source_isManifold S.smooth hL hhole reg
    letI := SmoothHoledBall.boundary_isManifold S.smooth hL hhole reg
    ∃ ref : Reference (SmoothHoledBall.immersedRegion S.smooth hL hhole reg).boundary Q
          (SmoothHoledBall.outerBoundary S.defining 1 c L),
      (∀x,ref.base.f.map x=x.val) ∧ ∃ W : RoundTerminalPath ref c L hQ hscale, W.guard.radius≤guard

private theorem guarded_of_paths {body region : Set (Ambient d)} (S : ReadoutHole body region)
    (c : Ambient d) {Q : ℝ} (hQ : 0<Q)
    (h : FilledDiskExterior.HasTerminalPaths S.defining S.smooth 1 Q c hQ S.regular) :
    ∃L₀ : ℝ, 0<L₀ ∧ ∀L, L₀≤L → ∃ b : ℝ, ∀guard, b≤guard → GuardedReadout S c L Q hQ guard := by
  obtain ⟨L₀,hL₀,hall⟩ := h
  refine ⟨L₀,hL₀,fun L hlarge => ?_⟩
  obtain ⟨hL,hscale,hhole,ref,href,⟨W⟩⟩ := hall L hlarge
  let reg := fun z : {z : Ambient d | S.defining z=1} => S.regular z.val z.property
  let := SmoothHoledBall.sourceChartedSpace S.smooth hL hhole reg
  let := SmoothHoledBall.boundaryChartedSpace S.smooth hL hhole reg
  let := SmoothHoledBall.source_isManifold S.smooth hL hhole reg
  let := SmoothHoledBall.boundary_isManifold S.smooth hL hhole reg
  exact ⟨W.guard.radius,fun _ hguard => ⟨hL,hscale,hhole,ref,href,W,hguard⟩⟩

private abbrev Ann (d : ℕ) [NeZero d] :=
  ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

private theorem readout_of_material (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d)
    (ha : Function.Injective A.map) {R : ℝ} (htame : A.IsTame R) (F : SmoothDiskEmbedding d)
    (hsub : range A.map⊆F.image) (houter : range F.boundaryMap=range (fun n => A.map (n,1))) :
    ∃ S : ReadoutHole F.image (range A.map), range S.disk.boundaryMap=range (fun n => A.map (n,0)) ∧ ∀c : Ambient d, ∀ Q (hQ : 0<Q), Q<R →
      FilledDiskExterior.HasTerminalPaths S.defining S.smooth 1 Q c hQ S.regular := by
  obtain ⟨G,g,hg,reg,hface,hGF,hS,hO,hA,hall⟩ :=
    exists_material_terminal_paths A hb ha htame F hsub houter
  exact ⟨⟨G,g,hg,reg,hGF,hS,hO,hA⟩,hface,hall⟩

/-- The common scale is exactly R/8. Both native recovery paths fix the
outer sphere of the same enclosure. Its exterior annulus has the actual
outgoing face of the adjoining annulus as its inner boundary. -/
theorem exists_common_guarded_readouts_with_faces (F : SmoothDiskEmbedding d)
    (A B C : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map))
    (hb : B.boundary=RoundAnnulus.boundary d) (hc : C.boundary=RoundAnnulus.boundary d)
    (hib : Function.Injective B.map) (hic : Function.Injective C.map)
    {R : ℝ} (htb : B.IsTame R) (htc : C.IsTame R)
    (hB : range B.map⊆F.image ∪ range A.map) (hC : range C.map⊆F.image ∪ range A.map)
    (hob : range (fun n => A.map (n,1))=range (fun n => B.map (n,1)))
    (hoc : range (fun n => A.map (n,1))=range (fun n => C.map (n,1))) :
    let body := F.image ∪ range A.map
    ∃ (U : ReadoutHole body (range B.map)) (V : ReadoutHole body (range C.map)) (hQ : 0<R/8),
      range U.disk.boundaryMap=range (fun n => B.map (n,0)) ∧
      range V.disk.boundaryMap=range (fun n => C.map (n,0)) ∧
      ∀c : Ambient d, ∃L₀ : ℝ, 0<L₀ ∧ ∀L, L₀≤L →
        ∃ E : FilledDiskExterior.ExteriorAnnulus body (interior body) c L (R/8),
          range (E.map ∘ RoundAnnulus.innerInclusion d)=range (fun n => A.map (n,1)) ∧
          ∃guard : ℝ, GuardedReadout U c L (R/8) hQ guard ∧ GuardedReadout V c L (R/8) hQ guard := by
  obtain ⟨K,hK,hbody⟩ := FilledDiskExterior.exists_one_sided_occupied_filling A ha F hin hadj
  dsimp only
  rw [←hbody] at hB hC ⊢
  obtain ⟨U,hUface,hU⟩ := readout_of_material B hb hib htb K hB (hK.trans hob)
  obtain ⟨V,hVface,hV⟩ := readout_of_material C hc hic htc K hC (hK.trans hoc)
  have hQ : 0<R/8 := by linarith [htb.1]
  have hQR : R/8<R := by linarith [htb.1]
  refine ⟨U,V,hQ,hUface,hVface,fun c => ?_⟩
  obtain ⟨LU,hLU,hu⟩ := guarded_of_paths U c hQ (hU c _ hQ hQR)
  obtain ⟨LV,_,hv⟩ := guarded_of_paths V c hQ (hV c _ hQ hQR)
  obtain ⟨B₀,_,_,he⟩ := FilledDiskExterior.exists_round_enclosure K c zero_lt_one hQ.le
  let L₀ := max (max LU LV) (max B₀ 1+R/8+1)
  have hLU₀ : LU≤L₀ := (le_max_left LU LV).trans (le_max_left ..)
  have hLV₀ : LV≤L₀ := (le_max_right LU LV).trans (le_max_left ..)
  refine ⟨L₀,hLU.trans_le hLU₀,fun L hL => ?_⟩
  obtain ⟨E,hE⟩ := he L (by linarith [show max B₀ 1+R/8+1≤L₀ from le_max_right ..])
  obtain ⟨u,hu⟩ := hu L (hLU₀.trans hL)
  obtain ⟨v,hv⟩ := hv L (hLV₀.trans hL)
  exact ⟨E,hE.trans hK,max u v,hu _ (le_max_left ..),hv _ (le_max_right ..)⟩

theorem exists_common_guarded_readouts (F : SmoothDiskEmbedding d)
    (A B C : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map))
    (hb : B.boundary=RoundAnnulus.boundary d) (hc : C.boundary=RoundAnnulus.boundary d)
    (hib : Function.Injective B.map) (hic : Function.Injective C.map)
    {R : ℝ} (htb : B.IsTame R) (htc : C.IsTame R)
    (hB : range B.map⊆F.image ∪ range A.map) (hC : range C.map⊆F.image ∪ range A.map)
    (hob : range (fun n => A.map (n,1))=range (fun n => B.map (n,1)))
    (hoc : range (fun n => A.map (n,1))=range (fun n => C.map (n,1))) :
    let body := F.image ∪ range A.map
    ∃ (U : ReadoutHole body (range B.map)) (V : ReadoutHole body (range C.map)) (hQ : 0<R/8),
      ∀c : Ambient d, ∃L₀ : ℝ, 0<L₀ ∧ ∀L, L₀≤L →
        ∃ E : FilledDiskExterior.ExteriorAnnulus body (interior body) c L (R/8),
          range (E.map ∘ RoundAnnulus.innerInclusion d)=range (fun n => A.map (n,1)) ∧
          ∃guard : ℝ, GuardedReadout U c L (R/8) hQ guard ∧ GuardedReadout V c L (R/8) hQ guard := by
  obtain ⟨U,V,hQ,_,_,hout⟩ := exists_common_guarded_readouts_with_faces F A B C ha hin hadj
    hb hc hib hic htb htc hB hC hob hoc
  exact ⟨U,V,hQ,hout⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_common_guarded_readouts do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
