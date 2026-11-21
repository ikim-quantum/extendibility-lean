import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformPair

/-! A fixed open material attachment of the marked annulus and marked arm
in the length-independent shoulder model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace MovingAnnuli
variable {d : ℕ}

/-- The open attachment is on the proximal side of the fixed cylindrical
neck. The two occurrence maps identify exactly the same material labels. -/
theorem exists_attachment (d : ℕ) :
    ∃ U : Set (Hairpin.Ambient d),IsOpen U ∧ U.Nonempty ∧
      ∀ q∈U,∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
        ringOccurrence d x=coreOccurrence d y ∧ (markedRing d).map x=q ∧
        ∀ L (hL : 0≤L), (core d hL).map y=q := by
  let e := templateChart d
  let distOld := fun q : Hairpin.Ambient d => dist (e.symm q) (shellCenter d)
  let U : Set (Hairpin.Ambient d) := {q | -(10:ℝ)<q 0} ∩ {q | q 0< -9} ∩
    {q | ‖transverse d q‖<1/8} ∩ {q | 13/2<distOld q} ∩ {q | distOld q<9}
  have h₀ : Continuous (fun q : Hairpin.Ambient d => q 0) := by fun_prop
  have ht : Continuous (fun q : Hairpin.Ambient d => ‖transverse d q‖) := by unfold transverse plane; fun_prop
  have hd : Continuous distOld := e.symm.continuous.dist continuous_const
  refine ⟨U,((((isOpen_lt continuous_const h₀).inter (isOpen_lt h₀ continuous_const)).inter
    (isOpen_lt ht continuous_const)).inter (isOpen_lt continuous_const hd)).inter (isOpen_lt hd continuous_const),?_,?_⟩
  · let z := plane d (-(3/2)) 0
    have hz : z 0= -(3/2) := by simp [z]
    have hT : transverse d z=0 := by simp [z,transverse]
    have ha : e z 0= -(19/2) := by
      rw [template_axial,hz,shift_neg (by norm_num : -(3/2:ℝ)≤ -1/4)]
      norm_num
    have hT' : transverse d (e z)=0 := by rw [template_transverse,hT,smul_zero]
    have hD : distOld (e z)=(15/2:ℝ) := by
      change dist (e.symm (e z)) (shellCenter d)=_
      rw [e.symm_apply_apply]
      have h := norm_sub_axis_sq d z 6
      rw [hz,hT,norm_zero] at h
      rw [dist_eq_norm]
      change ‖z-plane d 6 0‖=15/2
      nlinarith [norm_nonneg (z-plane d 6 0)]
    refine ⟨e z,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩⟩
    all_goals simp only [Set.mem_ofPred_eq,ha,hT',hD,norm_zero]; norm_num
  · rintro q ⟨⟨⟨⟨ha,hb⟩,htq⟩,hc⟩,hdq⟩
    simp only [Set.mem_ofPred_eq] at ha hb htq hc hdq
    have hr : e.symm q∈Set.range (ring d).map := by
      change _∈Set.range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 9 (5/2))
      rw [RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
      exact ⟨by change 9-5/2≤distOld q; linarith,hdq.le⟩
    obtain ⟨x,hx⟩ := hr
    have hx' : (markedRing d).map x=q := (congrArg e hx).trans (e.apply_symm_apply q)
    obtain ⟨y,hy⟩ := (core_cylinder (by norm_num : 0≤(0:ℝ)) q ha.le (by linarith)).mpr htq.le
    have eq : ringOccurrence d x=coreOccurrence d y := by
      apply initial_injective
      rw [inserted_core,inserted_ring,hy,hx']
    refine ⟨x,y,eq,hx',?_⟩
    intro L hL
    rw [←inserted_core hL,←eq,inserted_ring,hx']

/-- The common open attachment persists on both actual placed components at
every time along the buffered host path. -/
theorem UniformFinger.attachments {R ε ell s : ℝ} {he : 0≤ell} (F : UniformFinger d R ε ell he)
    (hs : 0<s) (K r : ℝ) (i : Bool) :
    ∃ U : Set (Hairpin.Ambient d), IsOpen U ∧ U.Nonempty ∧
      ∀ q∈U,∃ x : RoundAnnulus.Source (d+2),∃ y : RoundBall.Source (d+2),
        ringOccurrence d x=coreOccurrence d y ∧ (F.pairRing hs K r).f.map (MaterialSum.tag i x)=q ∧
        ∀ t,(F.pairArm hs K r t).f.map (MaterialSum.tag i y)=q := by
  obtain ⟨U,hU,⟨z,hz⟩,h⟩ := exists_attachment d
  let e := ambientSimilarity (plane d (-s*(K+1)) (ordinate r i)) s hs (LinearIsometryEquiv.refl ℝ _)
  refine ⟨e '' U,e.toHomeomorph.isOpenMap _ hU,⟨e z,z,hz,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨x,y,eq,hx,hy⟩ := h q hq
  refine ⟨x,y,eq,?_,?_⟩
  · rw [pairRing,pairPoint_map,F.ring_phys,hx]; rfl
  · intro t
    rw [pairArm,pairPoint_map,F.arm_phys]
    exact congrArg e (hy _ _)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_attachment,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.attachments] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
