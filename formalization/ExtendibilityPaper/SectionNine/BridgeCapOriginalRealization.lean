import ExtendibilityPaper.SectionNine.BridgeCapOriginalRealizationGlue

/-! The standard bridge on an actual source.

A source `M` is placed on the body of a localized rim rounding by an
injective immersion `k` and an ambient diffeomorphism `Z`, with image
exactly the body. For the round two-hole source this placement is the
one of `StandardAttachment.identify_rounded_source`. The physical map is
the glued map of the two annuli and of the tube, read through the
placement. It is a smooth immersion of `M` with the boundary of `k`.

The material sheets of this immersion are the preimages of the cap pieces
and of the handle chart. Their occupied set is the body and their capped
set is the rounded disk, so the puncture identity, the inclusion of the
labeled holes and the disk chart hold by construction. On the shells the
immersion is the identity onto the physical shells, and on the handle it
is the given tube map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

/-- A placement of the source on the body of a rim rounding. -/
structure BodyPlacement (R : RimRounding S) (k : ImmersedRegion (m+1) M N) where
  place : (ℝ × Ambient m) ≃ₘ[ℝ] Ambient (m+1)
  injective : Injective k.map
  range_eq : range k.map=place '' R.body

namespace BodyPlacement
variable {R : RimRounding S} {k : ImmersedRegion (m+1) M N} (Y : BodyPlacement R k)

/-- The material position of a source point. -/
def position (x : M) : ℝ × Ambient m := Y.place.symm (k.map x)

theorem position_mem (x : M) : Y.position x∈R.body := by
  obtain ⟨y,hy,eq⟩ := Y.range_eq ▸ mem_range_self (f:=k.map) x
  change Y.place.symm (k.map x)∈R.body
  rw [←eq,Y.place.symm_apply_apply]
  exact hy

theorem position_surjOn {y : ℝ × Ambient m} (hy : y∈R.body) : ∃ x, Y.position x=y := by
  obtain ⟨x,eq⟩ := Y.range_eq.symm ▸ mem_image_of_mem Y.place hy
  exact ⟨x,by change Y.place.symm (k.map x)=y; rw [eq,Y.place.symm_apply_apply]⟩

theorem position_injective : Injective Y.position :=
  Y.place.symm.injective.comp Y.injective

theorem contMDiff_position :
    ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ Y.position :=
  Y.place.symm.contMDiff.comp k.map.contMDiff

theorem continuous_position : Continuous Y.position := Y.contMDiff_position.continuous

theorem regular_position (x : M) :
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) Y.position x) :=
  regular_after_map (e:=Y.place.symm) (g:=k.map)
    (Y.place.symm.contDiff.contDiffAt.differentiableAt (by simp))
    (chart_fderiv_injective Y.place.symm.toHomeomorph.toOpenPartialHomeomorph
      Y.place.symm.contDiff.contDiffOn Y.place.contDiff.contDiffOn (mem_univ _))
    (k.map.contMDiff.mdifferentiableAt (by simp)) (k.differential_injective x)

variable (round : S.Round) (T : PhysicalTube S)

/-- The physical immersion of the source: the glued map of the two annuli
and of the tube at the material position. -/
def region : ImmersedRegion (m+1) M N where
  boundary := k.boundary
  map := ⟨fun x => T.glue (Y.position x),by
    intro x
    obtain ⟨W,Ψ,oW,hW,sΨ,eqs⟩ := R.local_piece round T (Y.position_mem x)
    have near : (fun x => T.glue (Y.position x)) =ᶠ[𝓝 x] Ψ ∘ Y.position :=
      mem_of_superset ((oW.preimage Y.continuous_position).mem_nhds hW)
        fun x' hx' => (eqs _ ⟨hx',Y.position_mem x'⟩).1
    exact (((sΨ.contDiffAt (oW.mem_nhds hW)).contMDiffAt).comp x
      (Y.contMDiff_position x)).congr_of_eventuallyEq near⟩
  differential_injective := by
    intro x
    obtain ⟨W,Ψ,oW,hW,sΨ,eqs⟩ := R.local_piece round T (Y.position_mem x)
    have near : (fun x => T.glue (Y.position x)) =ᶠ[𝓝 x] Ψ ∘ Y.position :=
      mem_of_superset ((oW.preimage Y.continuous_position).mem_nhds hW)
        fun x' hx' => (eqs _ ⟨hx',Y.position_mem x'⟩).1
    change Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (fun x => T.glue (Y.position x)) x)
    rw [near.mfderiv_eq]
    exact regular_after_map ((sΨ.contDiffAt (oW.mem_nhds hW)).differentiableAt (by simp))
      (eqs _ ⟨hW,Y.position_mem x⟩).2
      ((Y.contMDiff_position x).mdifferentiableAt (by simp)) (Y.regular_position x)

theorem region_map (x : M) : (Y.region round T).map x=T.glue (Y.position x) := rfl

theorem region_boundary : (Y.region round T).boundary=k.boundary := rfl

/-- On a cap piece the annular coordinate of the physical position is the
material position. -/
theorem annulus_region (i : Bool) {x : M} (hx : Y.position x∈S.capPiece i) :
    (Y.region round T).map x∈(S.annulus i).source ∧
      S.annulus i ((Y.region round T).map x)=Y.position x := by
  rw [region_map,T.glue_cap i hx]
  exact ⟨(S.annulus i).map_target hx.2,(S.annulus i).right_inv hx.2⟩

/-- The material sheets of the physical immersion. -/
def sheets : MaterialSheets S (Y.region round T) where
  cap := fun i => Y.position ⁻¹' S.capPiece i
  tube := Y.position ⁻¹' S.tubeOpen
  open_cap := fun i => (S.isOpen_capPiece i).preimage Y.continuous_position
  open_tube := S.open_tube.preimage Y.continuous_position
  disjoint := S.disjoint_capPiece.preimage _
  cover := fun x => by
    rcases R.body_cases round (Y.position_mem x) with ⟨i,hi⟩|⟨_,_,_,q,hq,eq⟩
    · exact Or.inl ⟨i,hi⟩
    · exact Or.inr (show Y.position x∈S.tubeOpen from eq ▸ round.handle_inside ⟨q,hq,rfl⟩)
  coord := fun x => S.tubeChart.symm (Y.position x)
  cap_source := fun i _ hx => (Y.annulus_region round T i hx).1
  cap_domain := fun i x hx => by
    change S.annulus i ((Y.region round T).map x)∈S.capOpen i
    rw [(Y.annulus_region round T i hx).2]
    exact hx.1
  tube_domain := fun x hx => ⟨S.tubeChart.map_target (S.tube_target hx),by
    rw [mem_preimage,S.tubeChart.right_inv (S.tube_target hx)]; exact hx⟩
  cap_injective := fun i a ha b hb eq => Y.position_injective (by
    rw [←(Y.annulus_region round T i ha).2,←(Y.annulus_region round T i hb).2,eq])
  tube_injective := fun a ha b hb eq => Y.position_injective (by
    rw [←S.tubeChart.right_inv (S.tube_target ha),←S.tubeChart.right_inv (S.tube_target hb)]
    exact congrArg S.tubeChart eq)
  smooth_coord := fun x hx =>
    (((S.smooth_tube_inverse.contDiffAt (S.tubeChart.open_target.mem_nhds
      (S.tube_target hx))).contMDiffAt).comp x (Y.contMDiff_position x)).contMDiffWithinAt
  regular_coord := fun x hx =>
    regular_after_chart S.tubeChart.symm S.smooth_tube_inverse (by simpa using S.smooth_tube)
      (S.tube_target hx) ((Y.contMDiff_position x).mdifferentiableAt (by simp))
      (Y.regular_position x)
  seam := by
    intro i x hx y hy
    constructor
    · rintro rfl
      obtain ⟨p,hp,left,right⟩ := S.overlap i (Y.position x) ⟨hx.1,hy⟩
      exact ⟨p,hp,by rw [(Y.annulus_region round T i hx).2]; exact left,right⟩
    · rintro ⟨p,hp,left,right⟩
      have first := congrArg (S.placement i) left
      rw [(S.placement i).apply_symm_apply,S.seam_placement i p hp,
        (Y.annulus_region round T i hx).2] at first
      have source : S.tubeChart.symm (Y.position y)∈S.tubeChart.source :=
        S.tubeChart.map_target (S.tube_target hy)
      have second : Y.position y=physicalHandle (portSign i*(1+p.1),p.2) := by
        rw [←S.tubeChart.right_inv (S.tube_target hy),S.handle_map source]
        exact congrArg physicalHandle right
      exact Y.position_injective (first.trans second.symm)

theorem sheets_cap (i : Bool) : (Y.sheets round T).cap i=Y.position ⁻¹' S.capPiece i := rfl

/-- The sheets occupy exactly the body. -/
theorem occupied_eq : (Y.sheets round T).occupied=R.body := by
  ext z
  constructor
  · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · change S.annulus false ((Y.region round T).map x)∈R.body
      rw [(Y.annulus_region round T false hx).2]; exact Y.position_mem x
    · change S.annulus true ((Y.region round T).map x)∈R.body
      rw [(Y.annulus_region round T true hx).2]; exact Y.position_mem x
    · change S.tubeChart (S.tubeChart.symm (Y.position x))∈R.body
      rw [S.tubeChart.right_inv (S.tube_target hx)]; exact Y.position_mem x
  · intro hz
    obtain ⟨x,rfl⟩ := Y.position_surjOn hz
    rcases (Y.sheets round T).cover x with ⟨i,hi⟩|ht
    · cases i
      · exact Or.inl (Or.inl ⟨x,hi,(Y.annulus_region round T false hi).2⟩)
      · exact Or.inl (Or.inr ⟨x,hi,(Y.annulus_region round T true hi).2⟩)
    · exact Or.inr ⟨x,ht,S.tubeChart.right_inv (S.tube_target ht)⟩

/-- The capped set of the sheets is the rounded disk. -/
theorem capped_eq : (Y.sheets round T).capped=R.capped := by
  change (Y.sheets round T).occupied ∪ (S.hole false ∪ S.hole true)=R.capped
  rw [Y.occupied_eq round T]
  apply Subset.antisymm
  · rintro z (hz|hz|hz)
    · exact hz.1
    · exact interior_subset (R.inside false hz)
    · exact interior_subset (R.inside true hz)
  · intro z hz
    by_cases h₀ : z∈interior (S.hole false)
    · exact Or.inr (Or.inl (interior_subset h₀))
    · by_cases h₁ : z∈interior (S.hole true)
      · exact Or.inr (Or.inr (interior_subset h₁))
      · exact Or.inl ⟨hz,fun h => h.elim h₀ h₁⟩

/-- Removing the two open holes from the capped set gives the occupied
set. -/
theorem puncture : (Y.sheets round T).capped \
    (interior (S.hole false) ∪ interior (S.hole true))=(Y.sheets round T).occupied := by
  rw [Y.capped_eq round T,Y.occupied_eq round T]
  rfl

theorem holes_inside (i : Bool) : S.hole i ⊆ interior (Y.sheets round T).capped := by
  rw [Y.capped_eq round T]; exact R.inside i

/-- The capped set is the image of the closed unit ball under an ambient
diffeomorphism. -/
theorem capped_disk : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m),
    D '' closedBall 0 1=(Y.sheets round T).capped :=
  ⟨R.disk,(Y.capped_eq round T).symm⟩

/-- A source point over a material shell point is sent to the physical
shell. -/
theorem region_shell (i : Bool) {x : M}
    (hx : Y.position x∈S.placement i '' closedBall 0 1 \ interior (S.hole i)) :
    (Y.region round T).map x∈(F i).image \ interior (G i).image := by
  have im : Y.position x∈S.annulus i '' ((F i).image \ interior (G i).image) := by
    rw [S.shell_image]; exact hx
  obtain ⟨z,hz,eq⟩ := im
  have piece := S.shell_piece i hx
  rw [region_map,T.glue_cap i piece,←eq,(S.annulus i).left_inv (S.shell_source i hz)]
  exact hz

/-- Every point of a physical shell whose material position lies in the
body is the image of a source point of the cap sheet. In particular this
holds for all shell points with material position outside the rounding
zone. -/
theorem shell_attained (i : Bool) {z : Ambient (m+1)}
    (hz : z∈(F i).image \ interior (G i).image) (hb : S.annulus i z∈R.body) :
    ∃ x∈(Y.sheets round T).cap i, (Y.region round T).map x=z ∧ Y.position x=S.annulus i z := by
  obtain ⟨x,eq⟩ := Y.position_surjOn hb
  have shell : S.annulus i z∈S.placement i '' closedBall 0 1 \ interior (S.hole i) := by
    have h := mem_image_of_mem (S.annulus i) hz
    rwa [S.shell_image] at h
  have piece : Y.position x∈S.capPiece i := eq ▸ S.shell_piece i shell
  refine ⟨x,piece,?_,eq⟩
  rw [region_map,eq]
  exact T.glue_annulus i (S.shell_source i hz) (S.shell_piece i shell)

/-- On the handle the physical immersion is the given tube map. -/
theorem region_handle {q : ℝ × Ambient m} (hq : q∈handleCylinder m) {x : M}
    (hx : Y.position x=physicalHandle q) : (Y.region round T).map x=T.map q := by
  rw [region_map,hx,T.glue_handle round hq]

/-- Every handle point of the body is attained, with the tube map as
physical position. -/
theorem handle_attained {q : ℝ × Ambient m} (hq : q∈handleCylinder m)
    (hb : physicalHandle q∈R.body) :
    ∃ x, Y.position x=physicalHandle q ∧ (Y.region round T).map x=T.map q := by
  obtain ⟨x,eq⟩ := Y.position_surjOn hb
  exact ⟨x,eq,Y.region_handle round T hq eq⟩

end BodyPlacement
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.region,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.occupied_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.capped_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.puncture,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.capped_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.region_shell,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.shell_attained,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BodyPlacement.handle_attained] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
