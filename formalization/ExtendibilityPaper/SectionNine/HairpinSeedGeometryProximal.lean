import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformReadout

/-! The proximal material of the stationary annulus and capped arm is
canonically the same for all sufficiently long cylinders. At a physical
self-crossing the two material sheets retain separate labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L J b : ℝ}

/-- The full proximal capped image is independent of the length, including
the portion below the coordinate range of the straight cylinder. -/
theorem core_proximal_iff (hL : 0≤L) (hJ : 0≤J) {x : Hairpin.Ambient d}
    (hx : x 0≤min L J+1) : x∈(core d hL).image ↔ x∈(core d hJ).image := by
  by_cases h : -10≤x 0
  · rw [core_cylinder hL x h (by linarith [min_le_left L J]),core_cylinder hJ x h (by linarith [min_le_right L J])]
  have hfix (j : ℝ) (hj : 0≤j) : stretch d hj x=x := by
    rw [stretch_apply,shift_neg (by linarith : x 0≤ -1/4),zero_smul,add_zero]
  have heq (j : ℝ) (hj : 0≤j) : x∈(core d hj).image ↔ x∈(coreDisk d).image := by
    change x∈((coreDisk d).postcompose (stretch d hj)).image ↔ _
    rw [SmoothDiskEmbedding.postcompose_image]
    constructor
    · rintro ⟨v,hv,he⟩
      exact (stretch d hj).injective (he.trans (hfix j hj).symm) ▸ hv
    · exact fun hv => ⟨x,hv,hfix j hj⟩
  rw [heq L hL,heq J hJ]

def proximal (d : ℕ) (hL : 0≤L) (b : ℝ) : Set (RoundAnnulus.Source (d+2)) :=
  range (ringOccurrence d) ∪ coreOccurrence d '' {y | (core d hL).map y 0≤b}

private theorem closed_band (hL : 0≤L) (b : ℝ) : IsClosed {y | (core d hL).map y 0≤b} :=
  isClosed_le ((by fun_prop : Continuous (fun p : Hairpin.Ambient d => p 0)).comp (core d hL).map.contMDiff.continuous) continuous_const

theorem compact_proximal (hL : 0≤L) (b : ℝ) : IsCompact (proximal d hL b) :=
  (isCompact_range (ringOccurrence d).continuous).union ((closed_band hL b).isCompact.image (coreOccurrence d).continuous)

private def rel (d : ℕ) (hL : 0≤L) (hJ : 0≤J) (b : ℝ) :
    Set (RoundAnnulus.Source (d+2) × RoundAnnulus.Source (d+2)) :=
  range (fun x => (ringOccurrence d x,ringOccurrence d x)) ∪
    (fun p : RoundBall.Source (d+2) × RoundBall.Source (d+2) => (coreOccurrence d p.1,coreOccurrence d p.2)) ''
      {p | (core d hL).map p.1=(core d hJ).map p.2 ∧ (core d hL).map p.1 0≤b}

private theorem compact_rel (hL : 0≤L) (hJ : 0≤J) (b : ℝ) : IsCompact (rel d hL hJ b) := by
  let cL := (core d hL).map.contMDiff.continuous
  let cJ := (core d hJ).map.contMDiff.continuous
  apply (isCompact_range ((ringOccurrence d).continuous.prodMk (ringOccurrence d).continuous)).union
  apply IsCompact.image _ (((coreOccurrence d).continuous.comp continuous_fst).prodMk ((coreOccurrence d).continuous.comp continuous_snd))
  exact ((isClosed_eq (cL.comp continuous_fst) (cJ.comp continuous_snd)).inter
    ((closed_band hL b).preimage continuous_fst)).isCompact

private theorem rel_symm (hL : 0≤L) (hJ : 0≤J) {x y : RoundAnnulus.Source (d+2)}
    (h : (x,y)∈rel d hL hJ b) : (y,x)∈rel d hJ hL b := by
  rcases h with ⟨z,h⟩|⟨⟨u,v⟩,⟨he,hb⟩,h⟩
  · cases h; exact Or.inl ⟨z,rfl⟩
  · cases h; exact Or.inr ⟨(v,u),⟨he.symm,he ▸ hb⟩,rfl⟩

private theorem rel_proj (hL : 0≤L) (hJ : 0≤J) {x y : RoundAnnulus.Source (d+2)}
    (h : (x,y)∈rel d hL hJ b) : (inserted d hL).map x=(inserted d hJ).map y := by
  rcases h with ⟨z,h⟩|⟨⟨u,v⟩,⟨he,_⟩,h⟩
  · cases h; rw [inserted_ring,inserted_ring]
  · cases h; rw [inserted_core,inserted_core,he]

private theorem rel_fst_mem (hL : 0≤L) (hJ : 0≤J) {x y : RoundAnnulus.Source (d+2)}
    (h : (x,y)∈rel d hL hJ b) : x∈proximal d hL b := by
  rcases h with ⟨z,h⟩|⟨⟨u,v⟩,⟨_,hb⟩,h⟩
  · cases h; exact Or.inl ⟨z,rfl⟩
  · cases h; exact Or.inr ⟨u,hb,rfl⟩

private theorem rel_total (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) {x : RoundAnnulus.Source (d+2)}
    (h : x∈proximal d hL b) : ∃ y,(x,y)∈rel d hL hJ b := by
  rcases h with ⟨u,rfl⟩|⟨u,hu,rfl⟩
  · exact ⟨_,Or.inl ⟨u,rfl⟩⟩
  · obtain ⟨v,hv⟩ := (core_proximal_iff hL hJ (hu.trans hb)).mp (mem_range_self u)
    exact ⟨_,Or.inr ⟨(u,v),⟨hv.symm,hu⟩,rfl⟩⟩

private theorem core_eq_of_common (hL : 0≤L) (hJ : 0≤J) {u v : RoundBall.Source (d+2)}
    {x : RoundAnnulus.Source (d+2)} (h : ringOccurrence d x=coreOccurrence d u)
    (hv : (core d hL).map u=(core d hJ).map v) : u=v := by
  apply (core d hJ).injective
  calc
    _ = (inserted d hJ).map (coreOccurrence d u) := (inserted_core hJ _).symm
    _ = (markedRing d).map x := by rw [←h,inserted_ring]
    _ = (inserted d hL).map (coreOccurrence d u) := by rw [←h,inserted_ring]
    _ = _ := (inserted_core hL u).trans hv

private theorem rel_unique (hL : 0≤L) (hJ : 0≤J) {x y z : RoundAnnulus.Source (d+2)}
    (hy : (x,y)∈rel d hL hJ b) (hz : (x,z)∈rel d hL hJ b) : y=z := by
  have hmap := (rel_proj hL hJ hy).symm.trans (rel_proj hL hJ hz)
  rcases hy with ⟨i,hi⟩|⟨⟨u,v⟩,⟨he,_⟩,hu⟩ <;> rcases hz with ⟨j,hj⟩|⟨⟨a,c⟩,⟨hf,_⟩,ha⟩
  · exact (congrArg Prod.snd hi).symm.trans ((congrArg Prod.fst hi).trans
      ((congrArg Prod.fst hj).symm.trans (congrArg Prod.snd hj)))
  · cases hi
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg Prod.snd ha
    exact h₁.symm.trans ((congrArg (coreOccurrence d) (core_eq_of_common hL hJ h₁.symm hf)).trans h₂)
  · cases hj
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    exact (h₁.symm.trans ((congrArg (coreOccurrence d) (core_eq_of_common hL hJ h₁.symm he)).trans h₂)).symm
  · have hh : (core d hJ).map v=(core d hJ).map c := by
      rw [←inserted_core hJ,←inserted_core hJ]
      exact (congrArg (inserted d hJ).map (congrArg Prod.snd hu)).trans
        (hmap.trans (congrArg (inserted d hJ).map (congrArg Prod.snd ha)).symm)
    exact (congrArg Prod.snd hu).symm.trans ((congrArg (coreOccurrence d) ((core d hJ).injective hh)).trans (congrArg Prod.snd ha))

private def fstChart (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) :
    rel d hL hJ b ≃ₜ proximal d hL b := by
  letI : CompactSpace (rel d hL hJ b) := isCompact_iff_compactSpace.mp (compact_rel hL hJ b)
  let f := fun p : rel d hL hJ b => (⟨p.val.1,rel_fst_mem hL hJ p.property⟩ : proximal d hL b)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ eq
      have e : x=x' := congrArg Subtype.val eq
      subst x'
      exact Subtype.ext (Prod.ext rfl (rel_unique hL hJ h h'))
    · rintro ⟨x,hx⟩
      obtain ⟨y,h⟩ := rel_total hL hJ hb hx
      exact ⟨⟨(x,y),h⟩,rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f bij)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)

private def flip (hL : 0≤L) (hJ : 0≤J) (b : ℝ) : rel d hL hJ b ≃ₜ rel d hJ hL b where
  toFun p := ⟨p.val.swap,rel_symm hL hJ p.property⟩
  invFun p := ⟨p.val.swap,rel_symm hJ hL p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

def proximalHomeomorph (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) :
    proximal d hL b ≃ₜ proximal d hJ b :=
  ((fstChart hL hJ hb).symm.trans (flip hL hJ b)).trans (fstChart hJ hL (min_comm L J ▸ hb))

private theorem homeo_rel (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) (x : proximal d hL b) :
    (x.val,(proximalHomeomorph hL hJ hb x).val)∈rel d hL hJ b := by
  let p := (fstChart hL hJ hb).symm x
  have hh : p.val.1=x.val := congrArg Subtype.val ((fstChart hL hJ hb).apply_symm_apply x)
  change (x.val,p.val.2)∈_
  rw [←hh]; exact p.property

theorem proximalHomeomorph_project (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) (x : proximal d hL b) :
    (inserted d hJ).map (proximalHomeomorph hL hJ hb x).val=(inserted d hL).map x.val :=
  (rel_proj hL hJ (homeo_rel hL hJ hb x)).symm

theorem proximalHomeomorph_ring (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) (x : RoundAnnulus.Source (d+2)) :
    (proximalHomeomorph hL hJ hb ⟨ringOccurrence d x,Or.inl ⟨x,rfl⟩⟩).val=ringOccurrence d x :=
  rel_unique hL hJ (homeo_rel hL hJ hb _) (Or.inl ⟨x,rfl⟩)

theorem proximalHomeomorph_core (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1)
    (x y : RoundBall.Source (d+2)) (hx : (core d hL).map x 0≤b)
    (he : (core d hL).map x=(core d hJ).map y) :
    (proximalHomeomorph hL hJ hb ⟨coreOccurrence d x,Or.inr ⟨x,hx,rfl⟩⟩).val=coreOccurrence d y :=
  rel_unique hL hJ (homeo_rel hL hJ hb _) (Or.inr ⟨(x,y),⟨he,hx⟩,rfl⟩)

/-- The homeomorphism preserves the marked arm as a material subset, even
where it has the same physical image as a separate annular sheet. -/
theorem proximalHomeomorph_core_iff (hL : 0≤L) (hJ : 0≤J) (hb : b≤min L J+1) (x : proximal d hL b) :
    (proximalHomeomorph hL hJ hb x).val∈range (coreOccurrence d) ↔ x.val∈range (coreOccurrence d) := by
  rcases homeo_rel hL hJ hb x with ⟨q,e⟩|⟨⟨u,v⟩,_,e⟩
  · have eq : x.val=(proximalHomeomorph hL hJ hb x).val := (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
    exact congrArg (fun y => y∈range (coreOccurrence d)) eq.symm |>.to_iff
  · exact iff_of_true ⟨v,congrArg Prod.snd e⟩ ⟨u,congrArg Prod.fst e⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.proximalHomeomorph_project,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.proximalHomeomorph_ring,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.proximalHomeomorph_core,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.proximalHomeomorph_core_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
