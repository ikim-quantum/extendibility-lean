import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformPair
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryReadouts

/-! The two marked annuli and the two marked arms have joint Section 7
readouts at the same physical scale for every terminal hairpin length. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace WorkingCollar MovingAnnuli TameSelectedQuantumChart
open FiniteSystem Geometry.MicroRecipe TameStateFamily TameSelectedTransportReadoutPath TameSelectedEmbeddedReferencePath
universe u
variable {d : ℕ} {R ε ell s K r a B : ℝ} {he : 0≤ell}

def terminalLength (s K len : ℝ) := len/s+K+3
theorem terminalLength_nonneg {len : ℝ} (hs : 0<s) (hK : 1≤K) (hl : 0≤len) :
    0≤terminalLength s K len := by unfold terminalLength; linarith [div_nonneg hl hs.le]

variable (F : UniformFinger d R ε ell he) (hs : 0<s) (K r : ℝ)
variable (ha : 0<a) (hw : 8*a<s*R) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d))
variable (B : ℝ) (guard : ∀ t,(F.pairHost hs K r t).HasDataBuffer (closedBall 0 B) (8*a))

structure UniformReadouts where
  initial : EmbeddedIn (H:=H) (X₀:=closedBall 0 B) ∅ ha hw (F.pairHost hs K r 0)
  rings : Family (b:=MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (H:=H)
    (X₀:=closedBall 0 B) (hr:=ha) (hw:=hw) (materialHost (F.pairHost hs K r) 0 guard) ∅
  arms : Family (b:=MaterialSum.boundary (RoundBall.boundary (d+2))) (H:=H)
    (X₀:=closedBall 0 B) (hr:=ha) (hw:=hw) (materialHost (F.pairHost hs K r) 0 guard) ∅
  ring_point : rings.point=fun _ => F.pairRing hs K r
  arm_point : arms.point=F.pairArm hs K r
  ring_occurrence : rings.occurrence=pairOccurrence (ringOccurrence d)
  arm_occurrence : arms.occurrence=pairOccurrence (coreOccurrence d)

/-- The geometry constants, positive tame radius, and positive readout width
all precede the separation, physical dilation and unbounded target length.
The data window may increase with length. -/
theorem exists_uniform_pair_readouts (d : ℕ) :
    ∃ R : ℝ,0<R ∧ ∃ ε : ℝ,0<ε ∧ ε<R ∧ ∃ K : ℝ,∃ hK : 1≤K,
      (∀ x : RoundAnnulus.Source (d+2),‖(template d).map x‖≤K) ∧
      ∀ s (hs : 0<s) r (_ : s*(K+2)<r) len (hl : 0≤len),
        ∃ F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl),
          ∀ a (ha : 0<a) (_ : 8*a≤s*min ε 1) (hw : 8*a<s*R) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)),
            ∃ B : ℝ,0<B ∧ ∃ guard : ∀ t,(F.pairHost hs K r t).HasDataBuffer (closedBall 0 B) (8*a),
              Nonempty (UniformReadouts F hs K r ha hw H B guard) := by
  obtain ⟨R,hR,ε,hε,hεR,hF⟩ := exists_uniform_finger d
  obtain ⟨K,hK,hbound⟩ := exists_template_bound d
  refine ⟨R,hR,ε,hε,hεR,K,hK,hbound,?_⟩
  intro s hs r hsep len hl
  obtain ⟨F⟩ := hF _ (terminalLength_nonneg hs hK hl)
  refine ⟨F,?_⟩
  intro a ha hsize hw H
  have hdiv : 8*a/s≤min ε 1 := (div_le_iff₀ hs).mpr (by linarith only [hsize,mul_comm s (min ε 1)])
  have he : s*(8*a/s)=8*a := by field_simp
  obtain ⟨hi,hr,hy⟩ := F.pair_embedded hs K r hbound hsep (div_nonneg (by positivity) hs.le)
    (hdiv.trans (min_le_left _ _)) (hdiv.trans (min_le_right _ _))
  rw [he] at hi hr hy
  obtain ⟨B,hB,G⟩ := Point.exists_uniform_dataGuard _ (F.pairHost_cont hs K r) (by positivity : 0≤8*a)
  obtain ⟨rings,hp,ho⟩ := material_readout_at_scale (fun _ => F.pairRing hs K r) (F.pairHost hs K r)
    continuous_const (F.pairHost_cont hs K r) (pairOccurrence (ringOccurrence d)) (F.pair_ring_occurrence hs K r)
    ha hw (fun _ => hr) 0 (closedBall 0 B) G H
  obtain ⟨arms,hq,ho'⟩ := material_readout_at_scale (F.pairArm hs K r) (F.pairHost hs K r)
    (F.pairArm_cont hs K r) (F.pairHost_cont hs K r) (pairOccurrence (coreOccurrence d)) (F.pair_arm_occurrence hs K r)
    ha hw hy 0 (closedBall 0 B) G H
  refine ⟨B,hB,G,⟨⟨⟨hi.injOn,?_⟩,rings,arms,hp,hq,ho,ho'⟩⟩⟩
  rintro _ ⟨z,_,rfl⟩; exact (G 0).range_subset ⟨z,rfl⟩

/-- The full straight arm is available from one normalized unit behind the
annular port up to one quarter scale beyond the terminal cut. -/
theorem terminal_coverage_from_port {s K len : ℝ} (hs : 0<s) (hK : 1≤K) (hl : 0≤len)
    (F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl))
    (r : ℝ) (i : Bool) (x : Hairpin.Ambient d) (hx : -s*(K+11)≤x 0) (hxl : x 0≤len+s/4)
    (ht : ‖x-plane d (x 0) (ordinate r i)‖≤s/8) :
    ∃ y : RoundBall.Source (d+2), (F.pairArm hs K r 1).f.map (MaterialSum.tag i y)=x := by
  let c := plane d (-s*(K+1)) (ordinate r i)
  let y := s⁻¹ • (x-c)
  have hy : c+s • y=x := by simp [y,smul_smul,hs.ne']
  have hy₀ : y 0=x 0/s+(K+1) := by
    simp [y,c,div_eq_inv_mul]; field_simp
  have hper : transverse d y=s⁻¹ • (x-plane d (x 0) (ordinate r i)) := by
    ext j
    simp only [transverse,y,PiLp.sub_apply,PiLp.smul_apply,c,plane,PiLp.add_apply,
      smul_eq_mul,zero_mul,add_zero]
    have e0 : (EuclideanSpace.single (0:Fin (d+2)) (1:ℝ)) 0=1 := by simp
    have e1 : (EuclideanSpace.single (1:Fin (d+2)) (1:ℝ)) 0=0 := by simp
    rw [e0,e1]; ring
  have hc : y∈(core d (mul_nonneg (terminalLength_nonneg hs hK hl) (Real.smoothTransition.nonneg (1:ℝ)))).image := by
    apply (core_cylinder _ y _ _).mpr
    · rw [hper,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
      calc
        _ ≤ s⁻¹*(s/8) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hs.le)
        _ = _ := by field_simp
    · rw [hy₀]
      have hh : -(K+11)≤x 0/s := (le_div_iff₀ hs).mpr (by linarith only [hx, mul_comm s (K+11)])
      linarith
    · rw [hy₀]; simp only [Real.smoothTransition.one_of_one_le le_rfl,mul_one,terminalLength]
      have hh := div_le_div_of_nonneg_right hxl hs.le
      have heq : (s/4)/s=(1/4:ℝ) := by field_simp
      rw [add_div,heq] at hh
      linarith
  obtain ⟨z,hz⟩ := hc
  refine ⟨z,?_⟩
  rw [UniformFinger.pairArm,pairPoint_map,F.arm_phys]
  change c+s • (core d _).map z=x
  rw [hz,hy]

/-- Physical width is s/4. The exact straight cylinder for each arm extends
one full physical width beyond the cut, at the true axis of the placed pair. -/
theorem terminal_coverage {s K len : ℝ} (hs : 0<s) (hK : 1≤K) (hl : 0≤len)
    (F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl))
    (r : ℝ) (i : Bool) (x : Hairpin.Ambient d) (hx : 0≤x 0) (hxl : x 0≤len+s/4)
    (ht : ‖x-plane d (x 0) (ordinate r i)‖≤s/8) :
    ∃ y : RoundBall.Source (d+2), (F.pairArm hs K r 1).f.map (MaterialSum.tag i y)=x :=
  terminal_coverage_from_port hs hK hl F r i x
    (by nlinarith [mul_pos hs (by linarith : 0<K+11)]) hxl ht

namespace UniformReadouts
variable {micro : ℝ} (hscale : a ≤ (MainScales.constants (d+2)).macroscopic*(s*R))
variable (S : UniformReadouts F hs K r ha (MainScales.constants_working_width_lt ha hscale) H B guard)
variable (σ : H.RegionState (closedBall 0 B) (isBounded_closedBall))
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants (d+2)).microscopic*a)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=s*R) isBounded_closedBall σ)
      (standardScheduledConfigurations (d+2) micro a))

private def timePath : Path (0:unitInterval) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩

include S hmicro hsmall hdata in
/-- A single terminal Section 7 density has the genuine joint arm and joint
annular references, including all correlations within each pair. -/
theorem terminal_joint_references :
    let h := materialHost (F.pairHost hs K r) 0 guard
    let src := workingSource H ((F.pairHost hs K r) 1) (8*a) (by positivity) (MainScales.constants_working_width_lt ha hscale)
    ∃ ρ : QState (OriginalBasis (H:=H) ((F.pairHost hs K r) 1)),
      ρ∈TameSelectedNearbyChannel.states (BallDataOn.ofFiniteState (R:=s*R) isBounded_closedBall σ)
        ∅ ha (MainScales.constants_working_width_lt ha hscale) (MainScales.constants_reference_le_data ha hscale) (h 1).val ∧
      let ρ' := (fromOriginal (H:=H) (8*a) (by positivity) (MainScales.constants_working_width_lt ha hscale)
        ((F.pairHost hs K r) 1)).mapState ρ
      (src.restriction (S.rings.large_visible 1)).mapState ρ' =
        (FiniteEmbeddedWitness.toSource src (S.rings.visibleImage_embedded 1) isBounded_closedBall (S.rings.visibleImage_enclosed 1)).mapState σ ∧
      (src.restriction (S.arms.large_visible 1)).mapState ρ' =
        (FiniteEmbeddedWitness.toSource src (S.arms.visibleImage_embedded 1) isBounded_closedBall (S.arms.visibleImage_enclosed 1)).mapState σ := by
  let hh := continuous_materialHost (F.pairHost_cont hs K r) 0 guard
  refine ⟨TransportedSeed.transported hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata timePath S.initial,
    TransportedSeed.transported_mem hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata timePath S.initial,?_,?_⟩
  · exact TransportedSeed.transported_occurrences hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata
      (fun _ : Unit => isClopen_empty) (fun _ => isBounded_closedBall) (fun _ => Subset.rfl) (fun _ => S.rings)
      timePath S.initial ()
  · exact TransportedSeed.transported_occurrences hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata
      (fun _ : Unit => isClopen_empty) (fun _ => isBounded_closedBall) (fun _ => Subset.rfl) (fun _ => S.arms)
      timePath S.initial ()

end UniformReadouts

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_uniform_pair_readouts,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.terminal_coverage,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformReadouts.terminal_joint_references] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
