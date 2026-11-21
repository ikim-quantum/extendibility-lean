import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.RoundTerminalPath
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter
import ExtendibilityPaper.Geometry.RoundHoledBallReparametrization
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelCurvature

/-! Fixed-outer-boundary tame paths for the exterior of a smooth filled
disk. An admissible positive scale is obtained from its geometry.
At a specified scale the relevant hypotheses are stated on the actual
inner boundary of the exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

/-- Every actual filled disk has an exterior shell in all sufficiently
large round balls about *any* chosen center. Its inner marking is the
original unparametrized sphere. -/
theorem exists_round_enclosure (F : SmoothDiskEmbedding d) (c : Ambient d)
    {r depth : ℝ} (hr : 0<r) (hd : 0≤depth) :
    ∃ B : ℝ, 0<B ∧ F.image⊆ball c B ∧ ∀ L, max B r + depth < L →
      ∃ A : ExteriorAnnulus F.image (interior F.image) c L depth,
        range (A.map ∘ RoundAnnulus.innerInclusion d) = range F.boundaryMap := by
  obtain ⟨B,hB,hcov,_,_,_,_,_,_,_,hall⟩ :=
    exists_exterior_of_roundifiable ((roundifiable F).change_center c) hr hd
  refine ⟨B,hB,hcov,fun L hL => ?_⟩
  obtain ⟨A,_⟩ := hall L hL
  refine ⟨A,?_⟩
  rw [A.inner_eq,F.boundaryMap_range_eq_frontier,frontier,F.isClosed_image.closure_eq]

/-- Transport the ordinary squared-radius defining function back along the
time-one ambient diffeomorphism. -/
theorem exists_regular_defining_function (F : SmoothDiskEmbedding d) :
    ∃ (g : Ambient d → ℝ), ContDiff ℝ ∞ g ∧
      {z | g z≤1}=F.image ∧ {z | g z<1}=interior F.image ∧
      ∀ z, g z=1 → 0<‖fderiv ℝ g z‖ := by
  let c := F.ambientMap 0
  obtain ⟨_,_,_,H,_,_,_,_,hclosed,hopen⟩ := (roundifiable F).exists_prescribed_radius zero_lt_one
  let I : ℝ → Ambient d ≃ₘ[ℝ] Ambient d := fun _ => (H 1).symm
  let f := RoundHoledBallReparametrization.holeFunction c
  let g := SmoothDiffeomorphTransportedLevel.function I f 0
  have hf : ContDiff ℝ ∞ f := RoundHoledBallReparametrization.contDiff_holeFunction c
  have hreg (x : Ambient d) (hx : f x=1) : 0<‖fderiv ℝ f x‖ :=
    RoundHoledBallReparametrization.hole_regular c zero_lt_one
      ⟨x,by change f x = (1:ℝ)^2; simpa only [one_pow] using hx⟩
  have hin : Function.Injective (H 1 : Ambient d → Ambient d) := (H 1).injective
  refine ⟨g,SmoothDiffeomorphTransportedLevel.contDiff_function I f hf 0,?_,?_,
    SmoothDiffeomorphTransportedLevel.regular_level I f hf hreg 0⟩
  · ext x
    rw [←hin.mem_set_image (s:=F.image),hclosed]
    change ‖H 1 x-c‖^2≤1 ↔ dist (H 1 x) c≤1
    rw [dist_eq_norm]
    constructor <;> intro h <;> nlinarith [norm_nonneg (H 1 x-c)]
  · ext x
    rw [←hin.mem_set_image (s:=interior F.image),hopen]
    change ‖H 1 x-c‖^2<1 ↔ dist (H 1 x) c<1
    rw [dist_eq_norm]
    constructor <;> intro h <;> nlinarith [norm_nonneg (H 1 x-c)]

/-- At a prescribed physical scale, the tube and shape bounds on the
actual hole suffice for the fixed-outer-collar tame path. -/
theorem prescribed_relative_paths (F : SmoothDiskEmbedding d) (c : Ambient d)
    {g : Ambient d → ℝ} (hg : ContDiff ℝ ∞ g) {a Q : ℝ}
    (hS : {z | g z≤a}=F.image) (hreg : ∀ z, g z=a → 0<‖fderiv ℝ g z‖)
    (hQ : 0<Q)
    (htube : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z : Ambient d // g z=a} => SmoothLevel.normal g z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape : ∀ z : Ambient d, g z=a → ∀ v : Ambient d,
      fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖) :
    SmoothRoundIsotopy.HasPrescribedRelativePaths g hg a Q c hreg := by
  apply SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer g hg hreg hQ htube hshape
  rw [←SmoothLevel.interior_closedSublevel hg.continuous
    (fun z hz => norm_pos_iff.mp (hreg z hz)),hS]
  exact (roundifiable F).change_center c

/-- There is one regular defining function and one positive initial
scale bound for every center and every smaller positive tame scale.
The outer ball is chosen after that scale. -/
theorem exists_tame_exterior_paths (F : SmoothDiskEmbedding d) :
    ∃ (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g)
      (hreg : ∀ z, g z=1 → 0<‖fderiv ℝ g z‖),
      {z | g z≤1}=F.image ∧ {z | g z<1}=interior F.image ∧
      ∃ R : ℝ, 0<R ∧ ∀ Q, 0<Q → Q≤R → ∀ c : Ambient d,
        SmoothRoundIsotopy.HasPrescribedRelativePaths g hg 1 Q c hreg := by
  obtain ⟨g,hg,hS,hO,hreg⟩ := exists_regular_defining_function F
  have hlev : IsCompact {x | g x=1} :=
    F.isCompact_image.of_isClosed_subset (isClosed_eq hg.continuous continuous_const)
      (fun x hx => hS ▸ (show g x≤1 from (show g x=1 from hx).le))
  let I : ℝ → Ambient d ≃ₘ[ℝ] Ambient d := fun _ => Diffeomorph.refl ..
  have hI : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => I p.1 p.2) := contDiff_snd
  have h0 : (0:ℝ)∈({0}:Set ℝ) := mem_singleton _
  obtain ⟨b,hb,_,htube⟩ := SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap_le
    I g 1 hI hg (isCompact_singleton (x:=0)) hlev hreg zero_lt_one
  obtain ⟨R,hR,hRb,hcurv⟩ := SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius_le
    I g hI hg (isCompact_singleton (x:=0)) hlev hreg hb
  refine ⟨g,hg,hreg,hS,hO,R,hR,fun Q hQ hQR c =>
    prescribed_relative_paths F c hg hS hreg hQ ((htube 0 h0).mono ?_) ?_⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,lt_of_le_of_lt (neg_le_neg (hQR.trans hRb)) ht.1,ht.2.trans_le (hQR.trans hRb)⟩
  · intro z hz v _
    have hD : R*‖fderiv ℝ (SmoothLevel.normal g) z‖≤1 := hcurv 0 h0 z hz
    calc Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖
          ≤ Q*(‖fderiv ℝ (SmoothLevel.normal g) z‖*‖v‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm v) hQ.le
         _ ≤ ‖v‖ := by
            rw [←mul_assoc]
            exact mul_le_of_le_one_left (norm_nonneg v)
              ((mul_le_mul_of_nonneg_right hQR (norm_nonneg _)).trans hD)

open TameParameterSpace TameRelative

/-- A path ending at the actual outer collar of width twice the tame
scale, as needed by fixed-collar uniqueness. -/
def HasTerminalPaths (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g)
    (a Q : ℝ) (c : Ambient d) (hQ : 0<Q) (hreg : ∀ z, g z=a → 0<‖fderiv ℝ g z‖) : Prop :=
  ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L, L₀≤L → ∃ (hL : 0<L) (hscale : 4*Q≤L)
    (hhole : {z | g z≤a} ⊆ ball c L),
    let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∃ ref : Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary Q
        (SmoothHoledBall.outerBoundary g a c L),
      (∀ x, ref.base.f.map x=x.val) ∧ Nonempty (RoundTerminalPath ref c L hQ hscale)

theorem terminal_paths_of_prescribed_paths {g : Ambient d → ℝ} {hg : ContDiff ℝ ∞ g}
    {a Q : ℝ} {c : Ambient d} (hQ : 0<Q) {hreg : ∀ z, g z=a → 0<‖fderiv ℝ g z‖}
    (h : SmoothRoundIsotopy.HasPrescribedRelativePaths g hg a Q c hreg) :
    HasTerminalPaths g hg a Q c hQ hreg := by
  obtain ⟨H,_,_,_,hclosed,_,L₀,hL₀,hall⟩ := h
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hL,hfix,hQL,hhole,ref,hbase,_,q,γ,hq,_⟩ := hall L hLL
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  obtain ⟨e,he,p,hp,⟨κ⟩,_⟩ := SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint
    H g hg hQ hL hQL.le hhole hreg hfix hclosed ref q hq γ
  exact ⟨hL,hQL.le,hhole,ref,hbase,⟨⟨e,he,p,hp,κ⟩⟩⟩

theorem exists_tame_terminal_paths (F : SmoothDiskEmbedding d) :
    ∃ (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g)
      (hreg : ∀ z, g z=1 → 0<‖fderiv ℝ g z‖),
      {z | g z≤1}=F.image ∧ {z | g z<1}=interior F.image ∧
      ∃ R : ℝ, 0<R ∧ ∀ Q (hQ : 0<Q), Q≤R → ∀ c : Ambient d,
        HasTerminalPaths g hg 1 Q c hQ hreg := by
  obtain ⟨g,hg,hreg,hS,hO,R,hR,hall⟩ := exists_tame_exterior_paths F
  exact ⟨g,hg,hreg,hS,hO,R,hR,fun Q hQ hQR c =>
    terminal_paths_of_prescribed_paths hQ (hall Q hQ hQR c)⟩

end ExtendibilityPaper.SectionNine.FilledDiskExterior

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_round_enclosure,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_regular_defining_function,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.prescribed_relative_paths,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_tame_exterior_paths,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.terminal_paths_of_prescribed_paths,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_tame_terminal_paths] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
