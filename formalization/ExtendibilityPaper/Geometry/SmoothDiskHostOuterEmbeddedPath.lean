import ExtendibilityPaper.Geometry.TameOuterEnlargementFixed
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotionTameFamily
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostConfinedPlacement

/-! The supplied actual native ambient motions yield a fixed-scale relative
path for the actual enlarged compatible host. The base enclosure and core
are fixed before the family's radius is derived; every later sufficiently
large amplification uses these same motions and this same derived family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "ref" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

variable (p q : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
  (hp : ∀ t x, x∉F.image → p t x=x)
  (hq : ∀ t x, x∉F.image → q t x=x)
  (hps : ContDiff ℝ ∞ (fun z : ℝ×Ambient d => p z.1 z.2))
  (hqs : ContDiff ℝ ∞ (fun z : ℝ×Ambient d => q z.1 z.2))
local notation "g" => F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL
  hcover hmargin hb p q hp hq hps hqs

/-- The complete actual relative path for the given native motions. No
uniform radius in the future outer enclosure, new ambient motion, or tame
middle path at scale Q is assumed. -/
theorem exists_regularCompatibleHostMotion_outerEmbeddedPath
    (hzero : ∀ x, p 0 x=x ∧ q 0 x=x)
    (hend : IsClosedEmbedding (F.regularCompatibleHostMotion i ha
      (closedBall F.outerBallCenter (L+b)) p q 1))
    {A : ℝ} (hA : 0<A) (hcore : L-depth+Q<A) (hgap : 2*A<L+b-Q)
    (η : ℝ) (hη : 0<η) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
    ∃ hplace : (pt).ConfinedCollarPlacement
      (F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb)ᶜ
      F.outerBallCenter A 1,
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
      ε≤η ∧ ∃ family : unitInterval → Point (I).boundary ε,
        Continuous family ∧ (∀t, (family t).f=g t.val) ∧
        family 0=(pt).restrictScale hε hεQ ∧
        IsClosedEmbedding ((family 1).completedMap (ε/(2:ℝ))) ∧
        (∀t, EqOn (family t).f.map (I).map (ref).collar.region) ∧
        ∀ s : ℝ, ∀ hs : 1≤s, ∀ hQε : Q≤s*ε,
          let JF := (ref).outerEnlargementFixed F.outerBallCenter hA hs hplace
          ∃ q₁ : Region JF, ∃ γ : Path (Region.basePoint JF) q₁,
            q₁.val=(family 1).centeredAmplifyAt F.outerBallCenter hs (pt).positive hQε ∧
            (∀x, q₁.val.f.map x=F.outerBallCenter+s •
              (F.regularCompatibleHostMotion i ha (closedBall F.outerBallCenter (L+b)) p q 1 x-F.outerBallCenter)) ∧
            (∀t : unitInterval, EqOn (γ t).val.f.map JF.base.f.map JF.collar.region) ∧
            IsClosedEmbedding (q₁.val.completedMap (Q/(2:ℝ))) ∧
            ∃ G > 0, ∀t : unitInterval, Point.HasDataBuffer (b:=(I).boundary) (γ t).val (closedBall 0 G) (Q/(2:ℝ)) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  dsimp only
  let hplace := F.regularCompatibleHostPoint_confinedCollarPlacement i htame hΓ ha haR hL
    hcover hmargin hb (s:=1) hcore (by simpa only [one_mul] using hgap)
  refine ⟨hplace, ?_⟩
  obtain ⟨ε,hε,hεQ,hεη,family,hfamily,hf,hf0,_,hcompleted,hfixed⟩ :=
    F.exists_regularCompatibleHostMotionTameFamily i htame hΓ ha haR hL hcover hmargin hb
      p q hp hq hps hqs hzero hend η hη
  refine ⟨ε,hε,hεQ,hεη,family,hfamily,hf,hf0,hcompleted,hfixed,?_⟩
  intro s hs hQε
  obtain ⟨q₁,γ,hq₁,hmap,hstationary,hemb,G,hG,hbuffer⟩ :=
    (ref).exists_outerEnlargementFixed_embedded_path F.outerBallCenter hA hs hplace
      hε hεQ hQε family hfamily hf0 hfixed hcompleted
      (a:=Q/(2:ℝ)) (half_pos (regularCompatibleTameRadius_pos d ha)).le (by linarith)
  refine ⟨q₁,γ,hq₁,?_,hstationary,hemb,G,hG,hbuffer⟩
  intro x
  rw [hmap,hf 1]
  rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostMotion_outerEmbeddedPath
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
