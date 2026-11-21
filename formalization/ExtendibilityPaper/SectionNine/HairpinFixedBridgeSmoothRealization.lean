import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothImmersion

/-! A smooth immersed realization of the round two-holed ball by the fixed
bridge shape.

The rounded cap and handle body of the fixed shape, with the two caps
removed, is carried by one global coordinate change onto the round source
with two holes. Composing with the physical immersion of the model atlas
gives a map on that round source which agrees near each point with a
smooth map of injective differential. Outside two prescribed physical
neighborhoods of the attaching rims its image is exactly the two annuli
and the handle of the fixed shape, and all of the rounding lies inside
those neighborhoods. The two hole spheres are carried onto the two
physical outer spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle
variable {d : ℕ}
local notation "P" => ℝ × Geometry.Ambient (d+1)
local notation "V" => Geometry.Ambient (d+1+1)

theorem diffeo_fderiv_injective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Z : X ≃ₘ[ℝ] Y) (x : X) :
    Function.Injective (fderiv ℝ Z x) := by
  have dz : DifferentiableAt ℝ Z x := Z.contDiff.differentiable (by simp) x
  have di : DifferentiableAt ℝ Z.symm (Z x) := Z.symm.contDiff.differentiable (by simp) _
  have der := (di.hasFDerivAt.comp x dz.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => Z.symm_apply_apply y)))
  intro a b eq
  have undo (z : X) := congrArg (fun D : X →L[ℝ] X => D z) der
  exact (undo a).symm.trans ((congrArg (fderiv ℝ Z.symm (Z x)) eq).trans (undo b))

theorem physicalHandle_fst (p : ℝ × Geometry.Ambient (d+1)) :
    (physicalHandle p).1=p.1*(4-2/(1+‖p.2‖^2)) := rfl

theorem physicalHandle_snd (p : ℝ × Geometry.Ambient (d+1)) :
    (physicalHandle p).2=(2/(1+‖p.2‖^2)+(1-p.1^2)) • p.2 := rfl

/-- The model rims are the two rims of the model cylinder. -/
theorem rim_eq_handle {p : ℝ × Geometry.Ambient (d+1)} (hp : p∈attachingRims (d+1)) :
    ∃ i : Bool, p=physicalHandle (portSign i,p.2) ∧ ‖p.2‖=1 ∧ p∈capBall d i := by
  obtain ⟨ht,hx⟩ := hp
  have hn : ‖p.2‖=1 := mem_sphere_zero_iff_norm.mp hx
  have key (i : Bool) (h1 : p.1=3*portSign i) :
      p=physicalHandle (portSign i,p.2) ∧ ‖p.2‖=1 ∧ p∈capBall d i := by
    refine ⟨?_,hn,?_⟩
    · apply Prod.ext
      · rw [physicalHandle_fst,hn,h1]; ring
      · rw [physicalHandle_snd,hn]
        have e : (2/(1+(1:ℝ)^2)+(1-portSign i^2))=1 := by cases i <;> norm_num [portSign]
        rw [e,one_smul]
    · change (p.1-3*portSign i)^2+‖p.2‖^2≤1
      rw [h1,hn]; norm_num
  rcases ht with h|h
  · exact ⟨false,key false (by rw [h]; norm_num [portSign])⟩
  · have h' : p.1=3 := h
    exact ⟨true,key true (by rw [h']; norm_num [portSign])⟩

theorem attachingRims_compact : IsCompact (attachingRims (d+1)) :=
  (Set.toFinite ({-3,3} : Set ℝ)).isCompact.prod (isCompact_sphere _ _)

/-- **Smooth immersed realization of the two-holed ball.** -/
theorem BridgeShape.exists_round_realization (S : BridgeShape d) (hw : S.w≤1)
    (W : Bool → Set V) (oW : ∀ i, IsOpen (W i))
    (rimW : ∀ i, ∀ x : Geometry.Ambient (d+1), ‖x‖=1 → S.collarGerm i (0,x)∈W i)
    (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ ψ : V → V,
      (∀ z∈roundSource u v r, ∃ O : Set V, IsOpen O ∧ z∈O ∧ ∃ Ψ : V → V, ContDiffOn ℝ ∞ Ψ O ∧
        (∀ z'∈O, Function.Injective (fderiv ℝ Ψ z')) ∧ ∀ z'∈O ∩ roundSource u v r, ψ z'=Ψ z') ∧
      (∀ z∈roundSource u v r, (∃ i, ψ z∈((S.outerDisk i).image \ interior (S.holeDisk i).image) ∪ W i) ∨
        ψ z∈S.tubeMap '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)) ∧
      (∀ i, ∀ w∈(S.outerDisk i).image \ interior (S.holeDisk i).image, w∉W i →
        ∃ z∈roundSource u v r, ψ z=w) ∧
      (∀ p∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1, S.tubeMap p∉W false ∪ W true →
        ∃ z∈roundSource u v r, ψ z=S.tubeMap p) ∧
      ∀ i, Disjoint (W i) (frontier (S.outerDisk i).image) →
        ψ '' sphere (if i then v else u) r=frontier (S.outerDisk i).image ∧
          InjOn ψ (sphere (if i then v else u) r) := by
  obtain ⟨A,round⟩ := S.exists_standardAttachment hw
  obtain ⟨Nb,Φ,oN,disN,subT,onN,capN,onShell,onHandle,smooth⟩ := S.exists_physical_immersion A round
  let cyl : Set P := Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1
  let hole (i : Bool) : Set P := A.placement i '' closedBall 0 (1/2)
  -- model rims
  have rimFacts {p : P} (hp : p∈attachingRims (d+1)) : ∃ i : Bool, p∈Nb i ∧ (A.annulus i).symm p∈W i := by
    obtain ⟨i,eq,hn,hb⟩ := rim_eq_handle hp
    have notHole : p∉interior (hole i) := by
      intro h
      have far := (A.holes_away i (interior_subset h)).1
      rw [eq,physicalHandle_fst] at far
      change 3+1/4 < abs (portSign i*(4-2/(1+‖p.2‖^2))) at far
      rw [hn] at far
      cases i <;> norm_num [portSign] at far
    have hN := capN i p hb notHole
    refine ⟨i,hN,?_⟩
    have hcyl : ((portSign i,p.2) : P)∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1 :=
      ⟨by cases i <;> norm_num [portSign],mem_closedBall_zero_iff.mpr hn.le⟩
    have g := S.collarGerm_apply i (0,p.2)
    rw [add_zero,mul_one] at g
    have val : Φ p=S.collarGerm i (0,p.2) := by
      rw [g,←onHandle (portSign i,p.2) hcyl,←eq]
    rw [←onN i p hN,val]
    exact rimW i p.2 hn
  let U₀ (i : Bool) : Set P := Nb i ∩ ((A.annulus i).symm.source ∩ (A.annulus i).symm ⁻¹' W i)
  have oU₀ (i : Bool) : IsOpen (U₀ i) := (oN i).inter ((A.annulus i).symm.isOpen_inter_preimage (oW i))
  have rimU₀ : attachingRims (d+1) ⊆ U₀ false ∪ U₀ true := by
    intro p hp
    obtain ⟨i,hN,hWp⟩ := rimFacts hp
    cases i
    · exact Or.inl ⟨hN,subT false hN,hWp⟩
    · exact Or.inr ⟨hN,subT true hN,hWp⟩
  obtain ⟨ε,hε,thick⟩ := (attachingRims_compact (d:=d)).exists_cthickening_subset_open
    ((oU₀ false).union (oU₀ true)) rimU₀
  let U : Set P := thickening ε (attachingRims (d+1))
  have oU : IsOpen U := isOpen_thickening
  have rimU : attachingRims (d+1) ⊆ U := self_subset_thickening hε _
  have clU : closure U ⊆ U₀ false ∪ U₀ true :=
    (closure_thickening_subset_cthickening ε _).trans thick
  have clN : closure U ⊆ Nb false ∪ Nb true := clU.trans (union_subset_union (fun _ h => h.1) (fun _ h => h.1))
  have inW {y : P} (hy : y∈U) : ∃ i, Φ y∈W i := by
    rcases clU (subset_closure hy) with h|h
    · exact ⟨false,by rw [onN false y h.1]; exact h.2.2⟩
    · exact ⟨true,by rw [onN true y h.1]; exact h.2.2⟩
  obtain ⟨Ω,Z,_,agreeΩ,cut,labels⟩ := A.localized_round_source U oU rimU u v hu hv sep hr small
  let Ω' : Set P := Ω \ (interior (hole false) ∪ interior (hole true))
  have cut' : Z '' Ω'=roundSource u v r := cut
  have back {z : V} (hz : z∈roundSource u v r) : Z.symm z∈Ω' := by
    rw [←cut'] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [Z.symm_apply_apply]; exact hy
  -- model points of the two pieces
  have holeCap (i : Bool) : interior (hole i) ⊆ A.capOpen i := fun y hy => by
    obtain ⟨z,hz,rfl⟩ := interior_subset hy
    exact A.filled_cap_inside i ⟨z,closedBall_subset_closedBall (by norm_num) hz,rfl⟩
  have shellΩ (i : Bool) {w : V} (hw' : w∈(S.outerDisk i).image \ interior (S.holeDisk i).image)
      (out : w∉W i) : A.annulus i w∈Ω' := by
    obtain ⟨hN,val⟩ := onShell i w hw'
    have hy : A.annulus i w∈A.annulus i '' ((S.outerDisk i).image \ interior (S.holeDisk i).image) :=
      mem_image_of_mem _ hw'
    rw [A.shell_image] at hy
    have notU : A.annulus i w∉U := by
      intro h
      rcases clU (subset_closure h) with k|k
      · cases i
        · apply out; have e := k.2.2; change (A.annulus false).symm _∈W false at e
          rwa [←onN false _ hN,val] at e
        · exact disjoint_left.mp disN k.1 hN
      · cases i
        · exact disjoint_left.mp disN hN k.1
        · apply out; have e := k.2.2; change (A.annulus true).symm _∈W true at e
          rwa [←onN true _ hN,val] at e
    have inBody : A.annulus i w∈handleBody (d+1) := by
      apply Or.inr
      obtain ⟨z,hz,eq⟩ := hy.1
      have cap := (round.round_cap i z).mpr hz
      rw [eq] at cap
      change (|(A.annulus i w).1|-3)^2+‖(A.annulus i w).2‖^2≤1
      cases i
      · have e : (A.annulus false w).1-3*portSign false=(A.annulus false w).1+3 := by norm_num [portSign]
        rw [e] at cap
        have neg : (A.annulus false w).1≤0 := by nlinarith [sq_nonneg ‖(A.annulus false w).2‖]
        rw [abs_of_nonpos neg]
        nlinarith
      · have e : (A.annulus true w).1-3*portSign true=(A.annulus true w).1-3 := by norm_num [portSign]
        rw [e] at cap
        have pos : 0≤(A.annulus true w).1 := by nlinarith [sq_nonneg ‖(A.annulus true w).2‖]
        rw [abs_of_nonneg pos]
        exact cap
    refine ⟨(agreeΩ _ notU).mpr inBody,?_⟩
    have inCap : A.annulus i w∈A.capOpen i := A.filled_cap_inside i hy.1
    rintro (h|h)
    · cases i
      · exact hy.2 h
      · exact disjoint_left.mp A.cap_disjoint (holeCap false h) inCap
    · cases i
      · exact disjoint_left.mp A.cap_disjoint inCap (holeCap true h)
      · exact hy.2 h
  have handleΩ {p : P} (hp : p∈cyl) (out : S.tubeMap p∉W false ∪ W true) : physicalHandle p∈Ω' := by
    have notU : physicalHandle p∉U := by
      intro h
      obtain ⟨i,hi⟩ := inW h
      rw [onHandle p hp] at hi
      cases i
      · exact out (Or.inl hi)
      · exact out (Or.inr hi)
    refine ⟨(agreeΩ _ notU).mpr (Or.inl ⟨p,hp,rfl⟩),?_⟩
    have bound : |(physicalHandle p).1|≤3 := by
      rw [physicalHandle_fst,abs_mul]
      have hx : ‖p.2‖^2≤1 := by
        have := mem_closedBall_zero_iff.mp hp.2
        nlinarith [norm_nonneg p.2]
      have den : (0:ℝ)<1+‖p.2‖^2 := by positivity
      have lo : (1:ℝ)≤2/(1+‖p.2‖^2) := (le_div_iff₀ den).mpr (by linarith)
      have hi' : (2:ℝ)/(1+‖p.2‖^2)≤2 := (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg ‖p.2‖])
      rw [abs_of_nonneg (show (0:ℝ)≤4-2/(1+‖p.2‖^2) by linarith)]
      have hu' := abs_le.mpr hp.1
      nlinarith [abs_nonneg p.1]
    rintro (h|h)
    · have far := (A.holes_away false (interior_subset h)).1
      linarith
    · have far := (A.holes_away true (interior_subset h)).1
      linarith
  refine ⟨fun z => Φ (Z.symm z),?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨O,oO,hO,Ψ,sΨ,rΨ,eqΨ⟩ := smooth Ω U clN agreeΩ (Z.symm z) (back hz)
    refine ⟨Z.symm ⁻¹' O,oO.preimage Z.symm.continuous,hO,fun z' => Ψ (Z.symm z'),?_,?_,?_⟩
    · exact sΨ.comp Z.symm.contDiff.contDiffOn (fun _ h => h)
    · intro z' hz'
      have dΨ : DifferentiableAt ℝ Ψ (Z.symm z') :=
        (sΨ.contDiffAt (oO.mem_nhds hz')).differentiableAt (by simp)
      have dZ : DifferentiableAt ℝ Z.symm z' := Z.symm.contDiff.differentiable (by simp) z'
      change Function.Injective (fderiv ℝ (Ψ ∘ Z.symm) z')
      rw [fderiv_comp z' dΨ dZ]
      exact (rΨ _ hz').comp (diffeo_fderiv_injective Z.symm z')
    · rintro z' ⟨hz',hr'⟩
      exact eqΨ _ ⟨hz',back hr'⟩
  · intro z hz
    have hy := back hz
    change (∃ i, Φ (Z.symm z)∈_) ∨ Φ (Z.symm z)∈_
    by_cases hU : Z.symm z∈U
    · obtain ⟨i,hi⟩ := inW hU
      exact Or.inl ⟨i,Or.inr hi⟩
    · rcases handleBody_subset ((agreeΩ _ hU).mp hy.1) with (⟨p,hp,eq⟩|hb)|hb
      · exact Or.inr ⟨p,hp,by rw [←eq,onHandle p hp]⟩
      · have hN := capN false _ hb (fun h => hy.2 (Or.inl h))
        have im : Z.symm z∈A.annulus false '' ((S.outerDisk false).image \ interior (S.holeDisk false).image) := by
          rw [A.shell_image]
          refine ⟨?_,fun h => hy.2 (Or.inl h)⟩
          exact ⟨(A.placement false).symm (Z.symm z),(round.round_cap false _).mp (by
            rw [(A.placement false).apply_symm_apply]; exact hb),(A.placement false).apply_symm_apply _⟩
        obtain ⟨w,hw',eq⟩ := im
        exact Or.inl ⟨false,Or.inl (by rw [←eq,(onShell false w hw').2]; exact hw')⟩
      · have im : Z.symm z∈A.annulus true '' ((S.outerDisk true).image \ interior (S.holeDisk true).image) := by
          rw [A.shell_image]
          refine ⟨?_,fun h => hy.2 (Or.inr h)⟩
          exact ⟨(A.placement true).symm (Z.symm z),(round.round_cap true _).mp (by
            rw [(A.placement true).apply_symm_apply]; exact hb),(A.placement true).apply_symm_apply _⟩
        obtain ⟨w,hw',eq⟩ := im
        exact Or.inl ⟨true,Or.inl (by rw [←eq,(onShell true w hw').2]; exact hw')⟩
  · intro i w hw' out
    refine ⟨Z (A.annulus i w),?_,?_⟩
    · rw [←cut']; exact mem_image_of_mem _ (shellΩ i hw' out)
    · change Φ (Z.symm (Z (A.annulus i w)))=w
      rw [Z.symm_apply_apply]; exact (onShell i w hw').2
  · intro p hp out
    refine ⟨Z (physicalHandle p),?_,?_⟩
    · rw [←cut']; exact mem_image_of_mem _ (handleΩ hp out)
    · change Φ (Z.symm (Z (physicalHandle p)))=S.tubeMap p
      rw [Z.symm_apply_apply]; exact onHandle p hp
  · intro i dis
    have frontShell : frontier (S.outerDisk i).image ⊆
        (S.outerDisk i).image \ interior (S.holeDisk i).image := by
      intro w hw'
      have closed : IsClosed (S.outerDisk i).image := (S.outerDisk i).isClosed_image
      refine ⟨closed.frontier_subset hw',fun h => ?_⟩
      exact hw'.2 (interior_mono interior_subset (by
        rw [interior_interior]; exact interior_mono (S.disks_nested i) |>.trans (by rw [interior_interior]) h))
    have lab := labels i
    have val {w : V} (hw' : w∈frontier (S.outerDisk i).image) : Φ (Z.symm (Z (A.annulus i w)))=w := by
      rw [Z.symm_apply_apply]; exact (onShell i w (frontShell hw')).2
    constructor
    · rw [←lab]
      ext w
      constructor
      · rintro ⟨_,⟨w',hw',rfl⟩,rfl⟩
        change Φ (Z.symm (Z (A.annulus i w')))∈_
        rw [val hw']; exact hw'
      · intro hw'
        exact ⟨Z (A.annulus i w),⟨w,hw',rfl⟩,val hw'⟩
    · rw [←lab]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
      change Φ (Z.symm (Z (A.annulus i a)))=Φ (Z.symm (Z (A.annulus i b))) at eq
      rw [val ha,val hb] at eq
      rw [eq]

end ExtendibilityPaper.SectionNine.HairpinJoin
