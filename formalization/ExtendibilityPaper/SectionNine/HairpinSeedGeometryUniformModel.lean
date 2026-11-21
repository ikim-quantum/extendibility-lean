import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformChain
import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCap

/-! One choice of physical width and arm separation works simultaneously
for the uniformly tame seed and every gate of the shortening schedule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin TameParameterSpace WorkingCollar MovingAnnuli
open GeometricCircuitRecovery FiniteSystem
universe u

structure PhysicalModel (d : ℕ) where
  R : ℝ
  ε : ℝ
  K : ℝ
  W : ℝ
  rad : ℝ
  p : ℕ
  epsilon_pos : 0<ε
  positive : 0<W
  wide : 80≤W
  bound : 1≤K
  templateBound : ∀ x,‖(template d).map x‖≤K
  separated : (4*W)*(K+2)<rad
  macroScale : 1≤(MainScales.constants (d+2)).macroscopic*((4*W)*R)
  depthBound : 65536≤advance d*W
  strideBound : 10≤stride d W
  steps : 256≤(p:ℝ)*advance d
  stepWidth : 64*(p:ℝ)≤W
  shortening : ∀ micro, 0<micro → micro≤1/(294912*((2*depth d : ℕ):ℝ)^2) →
    Retraction.UnitShortening d rad W p micro
  paths : ∀ m : ℕ,∃ F : ChainFinger d R ε positive bound m,
    ∀ (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)),∃ B : ℝ,0<B ∧
    ∃ guard : ∀ t,(F.pairHost (by positivity : 0<4*W) K rad t).HasDataBuffer (closedBall 0 B) (8*1),
      Nonempty (UniformReadouts F (by positivity) K rad one_pos
        (MainScales.constants_working_width_lt one_pos macroScale) H B guard)

/-- First fix the normalized shape of the annuli and bend. It can then
be realized at arbitrarily large physical scale, for every chain length. -/
theorem exists_physical_model_fixed_shape_interval (d : ℕ) :
    ∃ K q : ℝ, 1≤K ∧ K+2<q ∧ ∀ Wmin : ℝ, ∃ M : PhysicalModel.{u} d,
      Wmin≤M.W ∧ M.K=K ∧ M.rad=(4*M.W)*q ∧ (M.p:ℝ)*advance d≤512 := by
  obtain ⟨R,hR,ε,hε,_,K,hK,hbound,hSeed⟩ := exists_uniform_pair_readouts.{u} d
  obtain ⟨D,p,hD,_,hp,hp',hstep⟩ := Retraction.exists_unit_shortening_above_manuscript d (4*(K+2)+1)
  refine ⟨K,D/4,hK,by linarith,fun Wmin => ?_⟩
  let A := (MainScales.constants (d+2)).macroscopic
  have hA : 0<A := (MainScales.constants (d+2)).macroscopic_pos
  have hc := (advance_bounds d).1
  have hε' : 0<min ε 1 := lt_min hε one_pos
  let V := max (max Wmin 80) (max (65536/advance d) (40960/(advance d)^2))
  let W₀ := max V (max (8/(4*min ε 1)) (1/(4*A*R)))
  obtain ⟨W,hW,hpw,hS⟩ := hstep W₀
  have hV : V≤W := (le_max_left _ _).trans hW
  have h80 : 80≤W := (le_max_right _ _).trans ((le_max_left _ _).trans hV)
  have hw : 0<W := by linarith
  have dep := (div_le_iff₀ hc).mp ((le_max_left _ _ : 65536/advance d≤_).trans ((le_max_right _ _).trans hV))
  have st := (div_le_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _ : 40960/(advance d)^2≤_).trans ((le_max_right _ _).trans hV))
  have hsize := (div_le_iff₀ (by positivity : 0<4*min ε 1)).mp
    ((le_max_left _ _ : 8/(4*min ε 1)≤_).trans ((le_max_right _ _).trans hW))
  have hscale' := (div_le_iff₀ (by positivity : 0<4*A*R)).mp
    ((le_max_right _ _ : 1/(4*A*R)≤_).trans ((le_max_right _ _).trans hW))
  have hscale : 1≤(MainScales.constants (d+2)).macroscopic*((4*W)*R) := by change 1≤A*_; linarith only [hscale']
  have hsep : (4*W)*(K+2)<D*W := by nlinarith [mul_le_mul_of_nonneg_right hD hw.le]
  let M : PhysicalModel d := {
    R:=R, ε:=ε, K:=K, W:=W, rad:=D*W, p:=p,epsilon_pos:=hε,positive:=hw,wide:=h80,bound:=hK,templateBound:=hbound,separated:=hsep,
    macroScale:=hscale,depthBound:=by linarith only [dep],strideBound:=by unfold stride; linarith only [st],
    steps:=hp,stepWidth:=hpw,shortening:=hS,paths:=by
      intro m
      obtain ⟨F,hF⟩ := hSeed (4*W) (by positivity) (D*W) hsep (((m:ℝ)+2)*W) (by positivity)
      exact ⟨F,fun H => hF 1 one_pos (by linarith only [hsize]) _ H⟩ }
  exact ⟨M,(le_max_left _ _).trans ((le_max_left _ _).trans hV),rfl,(by change D*W=(4*W)*(D/4); ring),hp'⟩

/-- Fixed shape at arbitrarily large scale, with its separation and width. -/
theorem exists_physical_model_fixed_shape (d : ℕ) :
    ∃ K q : ℝ, 1≤K ∧ K+2<q ∧ ∀ Wmin : ℝ, ∃ M : PhysicalModel.{u} d,
      Wmin≤M.W ∧ M.K=K ∧ M.rad=(4*M.W)*q := by
  obtain ⟨K,q,hK,sep,large⟩ := exists_physical_model_fixed_shape_interval.{u} d
  refine ⟨K,q,hK,sep,fun Wmin => ?_⟩
  obtain ⟨M,size,shape,radius,_⟩ := large Wmin
  exact ⟨M,size,shape,radius⟩

/-- The cap step divisor, physical width and separation are independent of
the length, weak-link choice and spin system. The physical width may be
prescribed arbitrarily large. -/
theorem exists_physical_model (d : ℕ) (Wmin : ℝ) :
    ∃ M : PhysicalModel.{u} d,Wmin≤M.W := by
  obtain ⟨_,_,_,_,large⟩ := exists_physical_model_fixed_shape.{u} d
  obtain ⟨M,hM,_,_⟩ := large Wmin
  exact ⟨M,hM⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_physical_model,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_unit_shortening_above] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
