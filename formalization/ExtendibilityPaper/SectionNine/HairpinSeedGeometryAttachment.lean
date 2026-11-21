import ExtendibilityPaper.SectionNine.HairpinSeedGeometryPlacement

/-! The stationary ring and moving capped finger share a genuine open piece
of the same material sheet, including after the finger crosses the ring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin
variable {d : ℕ}

private def patch (d : ℕ) : Set (Hairpin.Ambient d) :=
  {x | -(1/2)<x 0} ∩ {x | x 0 < -(1/4)} ∩ {x | ‖transverse d x‖<1/2} ∩
    {x | 13/2 < dist x (shellCenter d)} ∩ {x | dist x (shellCenter d)<9}

private theorem patch_open : IsOpen (patch d) := by
  have h : Continuous (fun x : Hairpin.Ambient d => x 0) := by fun_prop
  have ht : Continuous (fun x : Hairpin.Ambient d => ‖transverse d x‖) := by unfold transverse plane; fun_prop
  exact ((((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)).inter
    (isOpen_lt ht continuous_const)).inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

private theorem patch_nonempty : (patch d).Nonempty := by
  let q := plane d (-49/100) (49/100)
  have hq : q 0= -49/100 := by simp [q]
  have ht : ‖transverse d q‖=49/100 := by
    simp [transverse,q,plane,add_sub_cancel_left,norm_smul]
  have hd : dist q (shellCenter d)^2=(q 0-6)^2+‖transverse d q‖^2 := by
    rw [dist_eq_norm]; exact norm_sub_axis_sq d q 6
  rw [hq,ht] at hd
  refine ⟨q,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩⟩
  · simp only [Set.mem_ofPred_eq]; rw [hq]; norm_num
  · simp only [Set.mem_ofPred_eq]; rw [hq]; norm_num
  · simp only [Set.mem_ofPred_eq]; rw [ht]; norm_num
  · simp only [Set.mem_ofPred_eq]; nlinarith [dist_nonneg (x:=q) (y:=shellCenter d)]
  · simp only [Set.mem_ofPred_eq]; nlinarith [dist_nonneg (x:=q) (y:=shellCenter d)]

/-- A fixed nonempty open patch is jointly occupied by the arm and ring.
Each physical point in this patch has a common material label in the
original host, which is stationary at every elongation length. -/
theorem exists_shared_attachment (d : ℕ) :
    ∃ U : Set (Hairpin.Ambient d), IsOpen U ∧ U.Nonempty ∧
      ∀ q∈U, ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
        ringOccurrence d x=armOccurrence d y ∧ (ring d).map x=q ∧
        ∀ L (hL : 0≤L), (finger d hL).map y=q := by
  refine ⟨patch d,patch_open,patch_nonempty,?_⟩
  rintro q ⟨⟨⟨⟨ha,hb⟩,ht⟩,hc⟩,hd⟩
  simp only [Set.mem_ofPred_eq] at ha hb ht hc hd
  have hr : q ∈ Set.range (ring d).map := by
    change q∈Set.range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 9 (5/2))
    rw [RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
    exact ⟨by linarith,hd.le⟩
  obtain ⟨x,hx⟩ := hr
  have hf := (finger_cylinder (d:=d) (by norm_num : 0≤(0:ℝ)) q ha.le (by linarith)).mpr ht.le
  obtain ⟨y,hy⟩ := hf
  have he : ringOccurrence d x=armOccurrence d y := by
    apply initial_host_injective
    rw [host_ring,host_arm,hx,hy]
  refine ⟨x,y,he,hx,?_⟩
  intro L hL
  rw [←host_arm hL,←he,host_ring,hx]

/-- The material attachment persists under physical dilation and placement
of either finger and has positive ambient thickness. -/
theorem exists_physical_attachment (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) :
    ∃ U : Set (Hairpin.Ambient d), IsOpen U ∧ U.Nonempty ∧
      ∀ q∈U, ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
        ringOccurrence d x=armOccurrence d y ∧ (physicalRing d W r hW i).map x=q ∧
        ∀ t, (physicalArm d r hW hl i t).map y=q := by
  obtain ⟨U,hU,⟨z,hz⟩,h⟩ := exists_shared_attachment d
  let e := ambientSimilarity (plane d (-16*W) (ordinate r i)) W hW (LinearIsometryEquiv.refl ℝ _)
  refine ⟨e '' U,e.toHomeomorph.isOpenMap _ hU,⟨e z,⟨z,hz,rfl⟩⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨x,y,hxy,hr,hf⟩ := h q hq
  refine ⟨x,y,hxy,congrArg e hr,?_⟩
  intro t
  exact congrArg e (hf _ (extension_pos hW hl t))

/-- Once the tip reaches the opposite wall, a point of the moving finger
and a different material point of the stationary ring have exactly the same
ambient image. The initial host still distinguishes these two labels. -/
theorem exists_distinct_labels_crossing (d : ℕ) :
    ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
      ringOccurrence d x ≠ armOccurrence d y ∧
      (host d (by norm_num : 0≤(27/2:ℝ))).map (ringOccurrence d x)=
        (host d (by norm_num : 0≤(27/2:ℝ))).map (armOccurrence d y) := by
  let p := plane d (1/2) 0
  let q := plane d 14 0
  have ht : ‖transverse d p‖≤1/2 := by simp [transverse,p]
  have hf := (finger_cylinder (d:=d) (by norm_num : 0≤(0:ℝ)) p
    (by norm_num [p]) (by norm_num [p])).mpr ht
  obtain ⟨y,hy⟩ := hf
  have hy' : (short d).map y=p := by simpa [finger_map,shift] using hy
  have hq : dist q (shellCenter d)=8 := by
    norm_num [dist_eq_norm,q,shellCenter,plane,←sub_smul,norm_smul]
  have hr : q∈Set.range (ring d).map := by
    change q∈Set.range (RoundAnnulus.physicalMap (d+2) (shellCenter d) 9 (5/2))
    rw [RoundAnnulus.physicalMap_range _ _ _ _ (by norm_num) (by norm_num)]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨x,hx⟩ := hr
  refine ⟨x,y,?_,?_⟩
  · intro h
    have he := congrArg (host d (by norm_num : 0≤(0:ℝ))).map h
    rw [host_ring,host_arm,hx,hy] at he
    have ha := congrArg (fun z : Hairpin.Ambient d => z 0) he
    norm_num [q,p] at ha
  · rw [host_ring,host_arm,hx,finger_map,hy',shift_pos (by norm_num [p])]
    norm_num [q,p,plane,axis,←add_smul]

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_distinct_labels_crossing,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_shared_attachment,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_physical_attachment] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
