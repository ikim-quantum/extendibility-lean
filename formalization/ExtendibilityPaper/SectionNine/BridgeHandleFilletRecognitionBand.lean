import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognitionRim
import ExtendibilityPaper.SectionNine.BridgeCapOriginalSqueezeSheets

/-! The band fillet of the original bridge, and smooth minimum profiles.

A `BandFillet` is the original bridge with an added fillet of fixed size
in a product band of each rim. After the squeeze toward the rims it is a
`FilletAttachment` with the same pieces. Here the squeeze factor is also
chosen so that both fillet images lie in a prescribed open neighborhood of
the two rims in the handle chart. With full standard annuli the capped
set, the puncture identity and the position of the holes follow, and off
that neighborhood the capped body differs from the cap-and-handle union
only where the tube does not fill its cylinder.

A smooth minimum `(a + b) / 2 - h (a - b)` of the two corner coordinates,
with `|h'| ≤ 1/2`, has nonnegative partial derivatives of sum one. It is
therefore a profile for `FilletAttachment.exists_corner_rounding_window`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

/-- The smooth minimum of two coordinates with correction `h`. -/
def smoothMinProfile (h : ℝ → ℝ) (w : ℝ × ℝ) : ℝ := 1/2*(w.1+w.2)-h (w.1-w.2)

theorem contDiff_smoothMinProfile {h : ℝ → ℝ} (sh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (smoothMinProfile h) :=
  (contDiff_const.mul (contDiff_fst.add contDiff_snd)).sub (sh.comp (contDiff_fst.sub contDiff_snd))

/-- A smooth minimum with correction of slope at most one half is monotone
in both coordinates, with partial derivatives of sum one. -/
theorem smoothMinProfile_monotone {h : ℝ → ℝ} (sh : ContDiff ℝ ∞ h) (slope : ∀ s, |deriv h s|≤1/2)
    (w : ℝ × ℝ) : 0≤fderiv ℝ (smoothMinProfile h) w (1,0) ∧ 0≤fderiv ℝ (smoothMinProfile h) w (0,1) ∧
      0<fderiv ℝ (smoothMinProfile h) w (1,0)+fderiv ℝ (smoothMinProfile h) w (0,1) := by
  have A : HasFDerivAt (fun w : ℝ × ℝ => w.1+w.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ+ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have Bd : HasFDerivAt (fun w : ℝ × ℝ => w.1-w.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hh : HasDerivAt h (deriv h (w.1-w.2)) (w.1-w.2) :=
    (sh.differentiable (by simp) _).hasDerivAt
  have C := hh.comp_hasFDerivAt w Bd
  have D : HasFDerivAt (smoothMinProfile h)
      ((1/2:ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ+ContinuousLinearMap.snd ℝ ℝ ℝ)-
        deriv h (w.1-w.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ-ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
    (A.const_mul (1/2)).sub C
  have e1 : fderiv ℝ (smoothMinProfile h) w (1,0)=1/2-deriv h (w.1-w.2) := by
    rw [D.fderiv]
    simp
  have e2 : fderiv ℝ (smoothMinProfile h) w (0,1)=1/2+deriv h (w.1-w.2) := by
    rw [D.fderiv]
    simp
  have b := abs_le.mp (slope (w.1-w.2))
  rw [e1,e2]
  refine ⟨by linarith,by linarith,by linarith⟩

/-- The open band of half-width `δ` about the two rim heights contains
both rims. It is an admissible neighborhood for the squeeze of a band
fillet, and then bounds the height of the added material. -/
theorem attachingRims_subset_heightBand {δ : ℝ} (hδ : 0<δ) :
    attachingRims m ⊆ {p : ℝ × Ambient m | abs (|p.1|-3)<δ} := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  change abs (|t|-3)<δ
  rcases ht with h|h
  · change t= -3 at h
    rw [h,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),sub_self,abs_zero]
    exact hδ
  · change t=3 at h
    rw [h,abs_of_pos (by norm_num : (0:ℝ)<3),sub_self,abs_zero]
    exact hδ

theorem isOpen_heightBand (δ : ℝ) : IsOpen {p : ℝ × Ambient m | abs (|p.1|-3)<δ} :=
  isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

namespace BandFillet
variable {f : ImmersedRegion (m+1) M N} (Q : BandFillet F G c f)
  (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
  (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)

/-- The fillet attachment of a band fillet after a squeeze so strong that
both fillet images lie in a prescribed open neighborhood of the two rims
of the handle chart. The pieces are those of the band fillet. -/
theorem exists_localized_attachment (S : StandardAttachment F G c) (round : S.Round)
    (U : Set (ℝ × Ambient m)) (op : IsOpen U) (rims : attachingRims m ⊆ U) :
    ∃ (k : ℝ) (hk : 0<k) (hk1 : k≤1) (A : FilletAttachment (Q.attachment sc sic hk hk1 S) f),
      (Q.attachment sc sic hk hk1 S).Round ∧ A.ann=Q.ann ∧ A.fil=Q.fil ∧ A.tube=Q.tube ∧
      ∀ i, A.filletImage i ⊆ U := by
  obtain ⟨ε₁,pos₁,_,seam⟩ := S.exists_seam_depth
  have etaPos : 0<Q.collarDepth := by linarith [Q.band_small,Q.band_pos]
  have depthPos : 0 < min ε₁ Q.collarDepth := lt_min pos₁ etaPos
  have thin (i : Bool) : ∃ r, 0<r ∧ c i '' rimBand m r ⊆
      S.rimZone (min ε₁ Q.collarDepth) i ∩ ((S.annulus i).source ∩ S.annulus i ⁻¹' U) := by
    obtain ⟨r,pos,sub⟩ := exists_rimBand_subset
      ((c i).isOpen_inter_preimage ((S.isOpen_rimZone (min ε₁ Q.collarDepth) i).inter
        ((S.annulus i).isOpen_inter_preimage op))) (by
        intro p hp
        have rim := rimBand_zero_subset hp
        have ball := sphere_subset_closedBall rim.2
        have zone := round.face_rimZone depthPos i ⟨p,⟨rim.1,ball⟩,rfl⟩
        refine ⟨Q.band_source i (rimBand_mono (by linarith [Q.band_pos]) hp),zone,zone.1,?_⟩
        have z : p.1=0 := rim.1
        have norm : ‖p.2‖=1 := mem_sphere_zero_iff_norm.mp rim.2
        have val := (S.material_end i p (S.closed_face i ⟨rim.1,ball⟩) ball).2
        have port : physicalHandle (portSign i*(1+p.1),p.2)=(3*portSign i,p.2) := by
          change (portSign i*(1+p.1)*(4-2/(1+‖p.2‖^2)),
            (2/(1+‖p.2‖^2)+(1-(portSign i*(1+p.1))^2)) • p.2)=(3*portSign i,p.2)
          rw [z,norm]
          cases i <;> norm_num [portSign]
        change S.annulus i (c i p)∈U
        rw [val,port]
        apply rims
        refine ⟨?_,rim.2⟩
        cases i
        · exact Or.inl (by norm_num [portSign])
        · exact Or.inr (by norm_num [portSign]))
    exact ⟨r,pos,by rintro _ ⟨p,hp,rfl⟩; exact (sub hp).2⟩
  choose r rpos rsub using thin
  let ρ := min (min (r false) (r true)) (min (ε₁/2) Q.band)
  have ρpos : 0<ρ := lt_min (lt_min (rpos false) (rpos true)) (lt_min (by linarith) Q.band_pos)
  have ρle (i : Bool) : ρ≤r i := by
    cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have ρband : ρ≤Q.band := (min_le_right _ _).trans (min_le_right _ _)
  have ρseam : ρ<ε₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hk : 0<ρ/Q.band := div_pos ρpos Q.band_pos
  have hk1 : ρ/Q.band≤1 := (div_le_one Q.band_pos).mpr ρband
  have scale : ρ/Q.band*Q.band=ρ := div_mul_cancel₀ ρ Q.band_pos.ne'
  obtain ⟨A,ea,ef,et⟩ := Q.exists_attachment sc sic hk hk1 S pos₁ seam (by rw [scale]; exact ρseam)
    (fun i => by
      rw [scale]
      exact fun _ h => ((rsub i) (image_mono (rimBand_mono (ρle i)) h)).1)
  have roundS : (Q.attachment sc sic hk hk1 S).Round :=
    S.pull_round (Q.ambient sc sic hk hk1) (Q.ambient_outer sc sic hk hk1)
      (Q.ambient_inner sc sic hk hk1) _ round
  refine ⟨ρ/Q.band,hk,hk1,A,roundS,ea,ef,et,?_⟩
  rintro i _ ⟨x,hx,rfl⟩
  rw [ef] at hx
  obtain ⟨p,hp,eq⟩ := Q.fil_band i ⟨x,hx,rfl⟩
  change S.annulus i (Q.ambient sc sic hk hk1 i (f.map x))∈U
  rw [←eq]
  have core := rimAmbient_core (c i) (sc i) (sic i) Q.band_pos Q.band_lt hk hk1
    (Q.band_source i) hp
  rw [scale] at core
  exact ((rsub i) (image_mono (rimBand_mono (ρle i)) core)).2.2

/-- The capped set of a band fillet with full standard annuli. There are
new collar charts, a standard attachment in round normal form, a fillet
attachment with the pieces of the band fillet, and material sheets on the
given source whose capped set is the capped body of that attachment. The
two labeled holes lie in its interior, removing their interiors gives the
material image, both fillet images lie in the prescribed neighborhood of
the rims, and off that neighborhood the capped set differs from the
cap-and-handle union only on the image of the unfilled part of the
cylinder. -/
theorem exists_full_sheets [NeZero m] [T2Space M] [CompactSpace M]
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' Q.ann i)
    (S : StandardAttachment F G c) (round : S.Round)
    (U : Set (ℝ × Ambient m)) (op : IsOpen U) (rims : attachingRims m ⊆ U) :
    ∃ (k : ℝ) (hk : 0<k) (hk1 : k≤1) (A : FilletAttachment (Q.attachment sc sic hk hk1 S) f)
      (L : MaterialSheets (Q.attachment sc sic hk hk1 S) f),
      (Q.attachment sc sic hk hk1 S).Round ∧ A.ann=Q.ann ∧ A.fil=Q.fil ∧ A.tube=Q.tube ∧
      (∀ i, A.filletImage i ⊆ U) ∧ L.capped=A.cappedBody ∧
      L.capped \ (interior ((Q.attachment sc sic hk hk1 S).hole false) ∪
        interior ((Q.attachment sc sic hk hk1 S).hole true))=L.occupied ∧
      (∀ i, (Q.attachment sc sic hk hk1 S).hole i ⊆ interior L.capped) ∧
      ∀ p, p∉U → p∉A.missingImage → (p∈L.capped ↔ p∈handleBody m) := by
  obtain ⟨k,hk,hk1,A,roundS,ea,ef,et,inU⟩ :=
    Q.exists_localized_attachment sc sic S round U op rims
  have full' : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' A.ann i := by
    intro i
    rw [ea]
    exact full i
  obtain ⟨L,capped,punct,inside,_⟩ := A.exists_full_sheets roundS full'
  refine ⟨k,hk,hk1,A,L,roundS,ea,ef,et,inU,capped,punct,inside,?_⟩
  intro p out filled
  rw [capped]
  exact A.cappedBody_agree (fun h => h.elim (fun a => out (inU false a)) (fun a => out (inU true a)))
    filled

end BandFillet
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.smoothMinProfile_monotone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.exists_localized_attachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.exists_full_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.BandFillet.exists_full_sheets
