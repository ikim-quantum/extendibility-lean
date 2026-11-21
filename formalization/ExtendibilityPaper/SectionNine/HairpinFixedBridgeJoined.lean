import ExtendibilityPaper.SectionNine.HairpinFixedBridgeMaterial

/-! The fixed bridge material embeds in the joined long-arm and shortening
source, at every physical scale and every arm length. The embedding is a
single continuous injective map of the whole glued material. It dilates the
normalized physical map, sends each annulus to its own retained occurrence
labels and the handle to the marked arms and the shortened tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli SectionEight
open ImmersedConstraints Set Metric Topology Real
variable {d : ℕ} (S : BridgeShape d) {R ε s K len r c : ℝ}
variable (hs : 0<s) (hK : 1≤K) (hl : 0≤len)
variable (F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl))
variable (H : AmbientSpinSystem (Hairpin.Ambient d))
variable (hb : ∀ x : RoundAnnulus.Source (d+2), ‖(template d).map x‖≤K)
variable (hsep : s*(K+2)<r) (hε : 0≤ε)
local notation "Src" => retainedSource hs hK hl F (r:=r) H
local notation "Arms" => retainedArms hs hK hl F (r:=r)
local notation "Tube" => Retraction.finalTube d r (s/4) c
local notation "injQ" => retained_injOn hs hK hl F H hb hsep hε
local notation "lft" => toProximal Src Arms Tube (s/16) (3*s/16)
local notation "rgt" => toDistal Src Arms Tube (s/16) (3*s/16) injQ
local notation "phys" => Glued.physicalMap lft rgt (Source.map Src ∘ Subtype.val) Subtype.val (fun _ => rfl)

theorem pairOccurrence_tag {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X,Y))
    (t : unitInterval) (i : Bool) (x : X) :
    pairOccurrence j (t,MaterialSum.tag i x)=MaterialSum.tag i (j x) := by cases i <;> rfl

theorem tag_injective {X : Type*} {i j : Bool} {x y : X}
    (h : MaterialSum.tag i x=MaterialSum.tag j y) : i=j ∧ x=y := by
  cases i <;> cases j <;> simp [MaterialSum.tag] at h <;> exact ⟨rfl,h⟩

theorem continuous_tag {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : Bool × X => MaterialSum.tag p.1 p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  cases i
  · exact continuous_inl
  · exact continuous_inr

omit hb hsep hε in
/-- Each annulus keeps its position on its own retained occurrence. -/
theorem ring_host_position (i : Bool) (y : RoundAnnulus.Source (d+2)) :
    (F.pairHost hs K r 1).f.map (pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y))=
      placedMap d s K r i ((markedRing d).map y) := by
  rw [F.pair_ring_occurrence hs K r 1,UniformFinger.pairRing,pairPoint_map,F.ring_phys]

/-- Every point of the deep wide handle, dilated, lies on one marked arm
of the protected parent or in the shortened tube. -/
theorem handle_point_cover (hc : 0≤c) (hsize : 16*c≤s) (hKS : K=S.K) (hrS : r=s*S.q)
    {x : Hairpin.Ambient d} (hx : x∈bridgeDomain d S.K S.q S.w S.e) :
    s • handleChart d (3/4) S.q x∈
      phys '' armWindow Src (T:=Tube) (a:=s/16) (b:=3*s/16) injQ := by
  have hq := S.q_pos
  have hr₀ : 0<r := by rw [hrS]; exact mul_pos hs hq
  have hsepS := S.separated
  have hKb := S.bound
  have hthin : (s/4)/2-c<r := by rw [hrS]; nlinarith [mul_pos hs (show 0<S.q-1 by linarith)]
  let t := x 0
  let y := s • handleChart d (3/4) S.q x
  have hcore : Hairpin.core d (3*(s/4)) r t=s • Hairpin.core d (3/4) S.q t := by
    rw [hrS]; unfold Hairpin.core plane
    simp only [smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hdist : dist y (Hairpin.core d (3*(s/4)) r t)≤s/128 := by
    rw [hcore,dist_smul₀,Real.norm_eq_abs,abs_of_pos hs]
    nlinarith [S.near x hx]
  have hax := abs_le.mp ((coordinate_clearance d y (Hairpin.core d (3*(s/4)) r t) 0).trans hdist)
  by_cases hcut : y 0≤s/8
  · have ht : 1≤|t| := by
      by_contra! ht
      have htsq := (sq_lt_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤1)).mpr ht
      rw [sq_abs] at htsq
      have h1 := hax.1
      simp only [Hairpin.core,plane_zero] at h1
      nlinarith [mul_pos hr₀ (show 0<1-t^2 by linarith)]
    obtain ⟨i,hi⟩ : ∃ i, r*height t=ordinate r i := by
      rcases le_abs.mp ht with h|h
      · exact ⟨false, by simp [height_upper h,ordinate]⟩
      · exact ⟨true, by simp [height_lower (by linarith : t≤ -1),ordinate]⟩
    have hlow : -(S.K+10)-S.e≤(Hairpin.core d (3/4) S.q t) 0 := by
      let V := 2+((3/4:ℝ)+S.K+10-(-S.e))/S.q
      have hp : 0≤V := by
        dsimp [V]
        linarith [div_nonneg (by linarith [S.depth_pos] : (0:ℝ)≤3/4+S.K+10-(-S.e)) hq.le]
      have h₁ := hx.1.1
      have h₂ := hx.1.2
      rw [portParameter_true] at h₁
      rw [portParameter_false] at h₂
      have hbd : |t|≤√V := abs_le.mpr ⟨h₁,h₂⟩
      have hh := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hbd
      rw [sq_abs,sq_sqrt hp] at hh
      have he : (3/4:ℝ)+S.q*(2-V)= -(S.K+10)-S.e := by dsimp [V]; field_simp; ring
      rw [←he,Hairpin.core,plane_zero]
      linarith [mul_le_mul_of_nonneg_left hh hq.le]
    have hc0 : (Hairpin.core d (3*(s/4)) r t) 0=s*(Hairpin.core d (3/4) S.q t) 0 := by
      rw [hcore]; rfl
    have hyl : -s*(K+11)≤y 0 := by
      have h1 := hax.1
      rw [hc0] at h1
      rw [hKS]
      nlinarith [mul_le_mul_of_nonneg_left hlow hs.le,S.depth_le]
    have hyper := radial_le_plane_dist y (3*(s/4)+r*(2-t^2)) (r*height t)
    change _≤dist y (Hairpin.core d (3*(s/4)) r t) at hyper
    rw [hi] at hyper
    obtain ⟨z,hz⟩ := terminal_coverage_from_port hs hK hl F r i y hyl (by linarith)
      (hyper.trans (hdist.trans (by linarith)))
    let q' := pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i z)
    have hq' : (F.pairHost hs K r 1).f.map q'=y :=
      (F.pair_arm_occurrence hs K r 1 (MaterialSum.tag i z)).trans hz
    have hm : q'∈armMarks d := ⟨MaterialSum.tag i z,rfl⟩
    let p : retained hs hK hl F r :=
      ⟨q',Or.inr ⟨hm,by change (F.pairHost hs K r 1).f.map q' 0≤s/4; rw [hq']; linarith⟩⟩
    have hpy : (Src).map p=y := hq'
    have hp : p∈proximal Src Arms Tube (3*s/16) := by
      by_cases hleft : y 0≤0
      · apply Or.inl
        change (Src).map p 0≤0
        rwa [hpy]
      · apply Or.inr
        refine ⟨⟨hm,?_⟩,?_⟩
        · change (Src).map p∈Tube
          rw [hpy]
          exact finalTube_of_core_distance hr₀ hc hthin (le_of_not_ge hleft)
            (hdist.trans (by linarith))
        · change (Src).map p 0≤3*s/16
          rw [hpy]; linarith
    exact ⟨Glued.left lft rgt ⟨p,hp⟩,Or.inl ⟨⟨p,hp⟩,hm,rfl⟩,hpy⟩
  · have hmem := closedBall_subset_distal (d:=d) (a:=s/16) (ρ:=0) hr₀ hc hthin (by positivity)
      (by linarith : s/16+0≤y 0) hdist (by linarith) (mem_closedBall_self le_rfl)
    exact ⟨Glued.right lft rgt ⟨y,hmem⟩,Or.inr ⟨_,rfl⟩,rfl⟩

/-- A realization of the fixed bridge material in one joined source. -/
structure BridgeRealization (hc : 0≤c) where
  map : S.Material → Glued lft rgt
  continuous : Continuous map
  injective : Function.Injective map
  physical : ∀ b, (terminalJoinedSource hs hK hl F H hb hsep hε hc).map (map b)=s • S.shapeMap b
  handle : ∀ x, map (S.handlePoint x)∈armWindow Src (T:=Tube) (a:=s/16) (b:=3*s/16) injQ
  ring : ∀ i y, ∃ p : proximal Src Arms Tube (3*s/16),
    map (S.ringPoint (i,y))=Glued.left lft rgt p ∧
      p.val.val=pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y)

/-- One continuous injective map of the whole glued material. Its
construction uses the scale only through the dilation. -/
theorem exists_bridgeRealization (hc : 0≤c) (hsize : 16*c≤s) (hKS : K=S.K) (hrS : r=s*S.q) :
    Nonempty (BridgeRealization S hs hK hl F H hb hsep hε hc) := by
  let : CompactSpace (retained hs hK hl F r) := isCompact_iff_compactSpace.mp (retained_compact hs hK hl F)
  have hQ := retainedArms_closed hs hK hl F (r:=r)
  have hT := finalTube_compact (d:=d) r (s/4) c hc
  let PH : Set (Hairpin.Ambient d) := range (fun x : S.Handle => s • S.handleMap x)
  have cover : PH⊆phys '' armWindow Src (T:=Tube) (a:=s/16) (b:=3*s/16) injQ := by
    rintro _ ⟨x,rfl⟩
    exact handle_point_cover S hs hK hl F H hb hsep hε hc hsize hKS hrS x.property
  obtain ⟨j,hj⟩ := exists_armWindow_lift Src injQ hQ hT (by positivity : (0:ℝ)≤3*s/16) cover
  let Jh : S.Handle → Glued lft rgt := fun x => j ⟨s • S.handleMap x,x,rfl⟩
  have hJh : Continuous Jh := j.continuous.comp ((S.continuous_handleMap.const_smul s).subtype_mk _)
  have physH (x : S.Handle) : phys (Jh x)=s • S.handleMap x := (hj _).1
  have ringAx (p : Rings d) : (F.pairHost hs K r 1).f.map
      (pairOccurrence (ringOccurrence d) (1,MaterialSum.tag p.1 p.2)) 0≤0 := by
    rw [ring_host_position hs hK hl F]
    have hn := (PiLp.norm_apply_le ((markedRing d).map p.2) (0 : Fin (d+2))).trans
      ((markedRing_template p.2).symm ▸ hb _)
    rw [Real.norm_eq_abs] at hn
    simp only [placedMap,PiLp.add_apply,plane_zero,PiLp.smul_apply,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hs.le]
  let ringPt : Rings d → proximal Src Arms Tube (3*s/16) := fun p =>
    ⟨⟨pairOccurrence (ringOccurrence d) (1,MaterialSum.tag p.1 p.2),Or.inl ⟨MaterialSum.tag p.1 p.2,rfl⟩⟩,
      Or.inl (ringAx p)⟩
  have hringPt : Continuous ringPt :=
    (((pairOccurrence (ringOccurrence d)).continuous.comp
      (continuous_const.prodMk continuous_tag)).subtype_mk _).subtype_mk _
  let Jr : Rings d → Glued lft rgt := fun p => Glued.left lft rgt (ringPt p)
  have hJr : Continuous Jr := (continuous_quot_mk.comp continuous_inl).comp hringPt
  have physR (p : Rings d) : phys (Jr p)=s • S.ringMap p := by
    change (F.pairHost hs K r 1).f.map (pairOccurrence (ringOccurrence d) (1,MaterialSum.tag p.1 p.2))=_
    rw [ring_host_position hs hK hl F,hKS,hrS,placedMap_scale]
    rfl
  have compat (z : ↥S.seam) : Jh (S.toHandle z)=Jr (S.toRings z) := by
    obtain ⟨⟨x,⟨i,y⟩⟩,heq,z₀,hz₀⟩ := z
    have eq := ring_eq_core hz₀
    symm
    apply (hj ⟨s • S.handleMap x,x,rfl⟩).2.2 (Jr (i,y))
    · refine Or.inl ⟨ringPt (i,y),⟨MaterialSum.tag i z₀,?_⟩,rfl⟩
      change pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i z₀)=
        pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y)
      rw [pairOccurrence_tag,pairOccurrence_tag,eq]
    · rw [physR]
      exact congrArg (fun u => s • u) heq.symm
  have mixed (x : S.Handle) (p : Rings d) (h : Jh x=Jr p) : (x,p)∈S.seam := by
    obtain ⟨i,y⟩ := p
    have hphys : S.handleMap x=S.ringMap (i,y) :=
      smul_right_injective _ hs.ne' ((physH x).symm.trans ((congrArg phys h).trans (physR (i,y))))
    have harm : pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y)∈armMarks d := by
      rcases (hj ⟨s • S.handleMap x,x,rfl⟩).2.1 with ⟨p',hp',e⟩|⟨t',e⟩
      · have he := Glued.left_injective lft rgt (e.trans h)
        have hv : p'.val.val=pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y) :=
          congrArg (fun u : proximal Src Arms Tube (3*s/16) => u.val.val) he
        rw [←hv]; exact hp'
      · obtain ⟨n,hn,_⟩ := (Glued.left_eq_right_iff lft rgt).mp (h.symm.trans e.symm)
        have hv : n.val.val=pairOccurrence (ringOccurrence d) (1,MaterialSum.tag i y) :=
          congrArg (fun u : proximal Src Arms Tube (3*s/16) => u.val.val) hn
        rw [←hv]; exact n.property.1.1
    obtain ⟨a,ha⟩ := harm
    obtain ⟨i',z,rfl⟩ := MaterialSum.tag_surj a
    change pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i' z)=_ at ha
    rw [pairOccurrence_tag,pairOccurrence_tag] at ha
    have hcz := (tag_injective ha).2
    refine ⟨hphys,z,?_⟩
    change (Shoulder.core d (le_refl (0:ℝ))).map z=(markedRing d).map y
    rw [core_template,markedRing_template,hcz]
  let J : S.Material → Glued lft rgt := Quotient.lift (Sum.elim Jh Jr) (by
    rintro (a|a) (b|b) h
    · exact congrArg Jh h
    · obtain ⟨z,rfl,rfl⟩ := h; exact compat z
    · obtain ⟨z,rfl,rfl⟩ := h; exact (compat z).symm
    · exact congrArg Jr h)
  have hJ : Continuous J := continuous_quot_lift _ (hJh.sumElim hJr)
  have physJ (b : S.Material) : phys (J b)=s • S.shapeMap b := by
    induction b using Quotient.inductionOn with
    | _ z => cases z with
             | inl x => exact physH x
             | inr p => exact physR p
  have injJ : Function.Injective J := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
    rcases a with x|p <;> rcases b with x'|p'
    · change Jh x=Jh x' at hab
      have h := (physH x).symm.trans ((congrArg phys hab).trans (physH x'))
      exact congrArg S.handlePoint (S.handleMap_injective (smul_right_injective _ hs.ne' h))
    · exact S.handlePoint_eq_ringPoint.mpr (mixed x p' hab)
    · exact (S.handlePoint_eq_ringPoint.mpr (mixed x' p hab.symm)).symm
    · change Glued.left lft rgt (ringPt p)=Glued.left lft rgt (ringPt p') at hab
      have hv : pairOccurrence (ringOccurrence d) (1,MaterialSum.tag p.1 p.2)=
          pairOccurrence (ringOccurrence d) (1,MaterialSum.tag p'.1 p'.2) :=
        congrArg (fun u : proximal Src Arms Tube (3*s/16) => u.val.val) (Glued.left_injective lft rgt hab)
      rw [pairOccurrence_tag,pairOccurrence_tag] at hv
      obtain ⟨h₁,h₂⟩ := tag_injective hv
      exact congrArg S.ringPoint (Prod.ext h₁ (ringOccurrence_injective d h₂))
  exact ⟨⟨J,hJ,injJ,physJ,fun x => (hj ⟨s • S.handleMap x,x,rfl⟩).2.1,
    fun i y => ⟨ringPt (i,y),rfl,rfl⟩⟩⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
