import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeExit
import ExtendibilityPaper.SectionNine.BridgeCapRoundingComparison

/-! Change of rounding in a common transverse flow box.

A flow box is a smooth chart `κ` on a product `Y × ℝ`, used on a box over
an open base. A closed body is transverse to the box when, at each of its
frontier points in the box, it has a local defining function whose
derivative along the fibre direction of `κ` is positive, and every fibre
meets the body and its complement. No other direction is tested, and the
fibre direction need not be radial in any chart.

Two bodies transverse to the same box which agree off the image of a
compact part of the box are exchanged by a diffeomorphism of the ambient
space which is the identity off a compact subset of the box. The exit
times of the two bodies are interpolated fibre by fibre in the product,
and the result is transplanted through `κ` and extended by the identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

section Transplant
variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

open Classical in
/-- The map `D` of the chart domain, read through the chart on the image of
`K` and extended by the identity. -/
def transplant (κ : OpenPartialHomeomorph X P) (K : Set X) (D : X → X) (p : P) : P :=
  if p∈κ '' K then κ (D (κ.symm p)) else p

theorem transplant_image (κ : OpenPartialHomeomorph X P) {K : Set X} (hK : K⊆κ.source)
    (D : X → X) {z : X} (hz : z∈K) : transplant κ K D (κ z)=κ (D z) := by
  have mem : κ z∈κ '' K := ⟨z,hz,rfl⟩
  simp only [transplant,mem,↓reduceIte,κ.left_inv (hK hz)]

theorem transplant_off (κ : OpenPartialHomeomorph X P) {K : Set X} (D : X → X) {p : P}
    (hp : p∉κ '' K) : transplant κ K D p=p := by
  simp only [transplant,hp,↓reduceIte]

variable {EX EP : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HX HP : Type*} [TopologicalSpace HX] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ EX HX} {J : ModelWithCorners ℝ EP HP}
  [ChartedSpace HX X] [ChartedSpace HP P] [T2Space P]

/-- The transplanted map is smooth when the chart is smooth in both
directions, `K` is a compact subset of the chart domain, and `D` is smooth,
fixes every point off `K` and maps `K` into itself. -/
theorem contMDiff_transplant (κ : OpenPartialHomeomorph X P)
    (sκ : ContMDiffOn I J ∞ κ κ.source) (sκ' : ContMDiffOn J I ∞ κ.symm κ.target)
    {K : Set X} (compact : IsCompact K) (hK : K⊆κ.source) {D : X → X} (sD : ContMDiff I I ∞ D)
    (fix : ∀ z, z∉K → D z=z) (maps : MapsTo D K K) : ContMDiff J J ∞ (transplant κ K D) := by
  intro p
  by_cases hp : p∈κ.target
  · have eqOn : ∀ q∈κ.target, transplant κ K D q=κ (D (κ.symm q)) := by
      intro q hq
      by_cases hq' : q∈κ '' K
      · simp only [transplant,hq',↓reduceIte]
      · rw [transplant_off κ D hq']
        have away : κ.symm q∉K := fun h => hq' ⟨κ.symm q,h,κ.right_inv hq⟩
        rw [fix _ away,κ.right_inv hq]
    have src : D (κ.symm p)∈κ.source := by
      by_cases h : κ.symm p∈K
      · exact hK (maps h)
      · rw [fix _ h]
        exact κ.map_target hp
    have inner : ContMDiffAt J I ∞ (fun q => D (κ.symm q)) p :=
      (sD _).comp p (sκ'.contMDiffAt (κ.open_target.mem_nhds hp))
    have outer : ContMDiffAt J J ∞ (fun q => κ (D (κ.symm q))) p :=
      (sκ.contMDiffAt (κ.open_source.mem_nhds src)).comp p inner
    exact outer.congr_of_eventuallyEq (eventually_of_mem (κ.open_target.mem_nhds hp) eqOn)
  · have closedImage : IsClosed (κ '' K) :=
      (compact.image_of_continuousOn (κ.continuousOn.mono hK)).isClosed
    have off : p∉κ '' K := by
      rintro ⟨z,hz,rfl⟩
      exact hp (κ.map_source (hK hz))
    exact contMDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem (closedImage.isOpen_compl.mem_nhds off) fun q hq => transplant_off κ D hq)

/-- A diffeomorphism of the chart domain which fixes every point off a
compact subset `K` of the domain transplants to a diffeomorphism of the
ambient space. It is the chart conjugate on the whole chart image and the
identity off the image of `K`. -/
theorem exists_transplant_manifold_diffeomorph (κ : OpenPartialHomeomorph X P)
    (sκ : ContMDiffOn I J ∞ κ κ.source) (sκ' : ContMDiffOn J I ∞ κ.symm κ.target)
    {K : Set X} (compact : IsCompact K) (hK : K⊆κ.source) (D : Diffeomorph I I X X ∞)
    (fix : ∀ z, z∉K → D z=z) :
    ∃ H : Diffeomorph J J P P ∞, (∀ z∈κ.source, H (κ z)=κ (D z)) ∧ ∀ p, p∉κ '' K → H p=p := by
  have maps : MapsTo D K K := by
    intro z hz
    by_contra out
    have same : D z=z := D.injective (fix _ out)
    exact out (by rw [same]; exact hz)
  have fix' : ∀ z, z∉K → D.symm z=z := by
    intro z hz
    have h := congrArg D.symm (fix z hz)
    rw [D.symm_apply_apply] at h
    exact h.symm
  have maps' : MapsTo D.symm K K := by
    intro z hz
    by_contra out
    have same : D.symm z=z := D.symm.injective (fix' _ out)
    exact out (by rw [same]; exact hz)
  have cancel (A B : X → X) (mA : MapsTo A K K) (inv : ∀ z, B (A z)=z) (p : P) :
      transplant κ K B (transplant κ K A p)=p := by
    by_cases hp : p∈κ '' K
    · obtain ⟨z,hz,rfl⟩ := hp
      rw [transplant_image κ hK A hz,transplant_image κ hK B (mA hz),inv]
    · rw [transplant_off κ A hp,transplant_off κ B hp]
  let H : Diffeomorph J J P P ∞ :=
    { toFun := transplant κ K D
      invFun := transplant κ K D.symm
      left_inv := cancel D D.symm maps D.symm_apply_apply
      right_inv := cancel D.symm D maps' D.apply_symm_apply
      contMDiff_toFun := contMDiff_transplant κ sκ sκ' compact hK D.contMDiff fix maps
      contMDiff_invFun := contMDiff_transplant κ sκ sκ' compact hK D.symm.contMDiff fix' maps' }
  refine ⟨H,fun z hz => ?_,fun p hp => transplant_off κ D hp⟩
  change transplant κ K D (κ z)=κ (D z)
  by_cases hzK : z∈K
  · exact transplant_image κ hK D hzK
  · have off : κ z∉κ '' K := by
      rintro ⟨z',hz',eq⟩
      exact hzK ((κ.injOn (hK hz') hz eq) ▸ hz')
    rw [transplant_off κ D off,fix z hzK]

end Transplant

section LinearTransplant
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiff_transplant (κ : OpenPartialHomeomorph X P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {K : Set X} (compact : IsCompact K) (hK : K⊆κ.source) {D : X → X}
    (sD : ContDiff ℝ ∞ D) (fix : ∀ z, z∉K → D z=z) (maps : MapsTo D K K) :
    ContDiff ℝ ∞ (transplant κ K D) :=
  (contMDiff_transplant κ sκ.contMDiffOn sκ'.contMDiffOn compact hK sD.contMDiff fix maps).contDiff

theorem exists_transplant_diffeomorph (κ : OpenPartialHomeomorph X P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {K : Set X} (compact : IsCompact K) (hK : K⊆κ.source) (D : X ≃ₘ[ℝ] X)
    (fix : ∀ z, z∉K → D z=z) :
    ∃ H : P ≃ₘ[ℝ] P, (∀ z∈κ.source, H (κ z)=κ (D z)) ∧ ∀ p, p∉κ '' K → H p=p :=
  exists_transplant_manifold_diffeomorph κ sκ.contMDiffOn sκ'.contMDiffOn compact hK D fix

end LinearTransplant


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A closed body transverse to the fibres of a flow box. At each frontier
point of the body in the box there is a local defining function whose
derivative along the fibre direction of the chart is positive, and every
fibre of the box meets the body and its complement. -/
structure TransverseBody (κ : OpenPartialHomeomorph (Y × ℝ) P) (Γ : Set Y) (lo hi : ℝ)
    (Ω : Set P) : Prop where
  closed : IsClosed Ω
  sign : ∀ y∈Γ, ∀ τ∈Ioo lo hi, κ (y,τ)∈frontier Ω → ∃ φ : P → ℝ,
    ContDiffAt ℝ ∞ φ (κ (y,τ)) ∧ (∀ᶠ q in 𝓝 (κ (y,τ)), (q∈Ω ↔ φ q≤0)) ∧
      0<fderiv ℝ φ (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1))
  inside : ∀ y∈Γ, ∃ τ∈Ioo lo hi, κ (y,τ)∈Ω
  outside : ∀ y∈Γ, ∃ τ∈Ioo lo hi, κ (y,τ)∉Ω

/-- The exit time of a transverse body. It is smooth on the base, lies in
the fibre interval, and cuts each fibre of the box into the part in the
body and the part outside. -/
theorem TransverseBody.exit {κ : OpenPartialHomeomorph (Y × ℝ) P}
    (sκ : ContDiffOn ℝ ∞ κ κ.source) {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ}
    (box : Γ ×ˢ Ioo lo hi⊆κ.source) {Ω : Set P} (B : TransverseBody κ Γ lo hi Ω) :
    ∃ a : Y → ℝ, (∀ y∈Γ, a y∈Ioo lo hi) ∧ (∀ y∈Γ, ContDiffAt ℝ ∞ a y) ∧
      ∀ y∈Γ, ∀ τ∈Ioo lo hi, (κ (y,τ)∈Ω ↔ τ≤a y) := by
  let A : Set (Y × ℝ) := κ.source ∩ κ ⁻¹' Ω
  have src {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) : ((y,τ) : Y × ℝ)∈κ.source :=
    box ⟨hy,hτ⟩
  have memA {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) : ((y,τ) : Y × ℝ)∈A ↔ κ (y,τ)∈Ω :=
    ⟨fun h => h.2,fun h => ⟨src hy hτ,h⟩⟩
  have closedA : ∀ y∈Γ, ∀ τ∈Ioo lo hi, ((y,τ) : Y × ℝ)∈closure A → ((y,τ) : Y × ℝ)∈A := by
    intro y hy τ hτ hcl
    refine (memA hy hτ).mpr ?_
    have h := mem_closure_image (κ.continuousAt (src hy hτ)) hcl
    have sub : κ '' A⊆Ω := by
      rintro _ ⟨z,hz,rfl⟩
      exact hz.2
    exact B.closed.closure_subset_iff.mpr sub h
  obtain ⟨a,range,smooth,cut,-⟩ := fibre_exit openΓ (A:=A) closedA (by
    intro y hy τ hτ fr
    have hz := src hy hτ
    have inΩ : κ (y,τ)∈Ω := (memA hy hτ).mp (closedA y hy τ hτ fr.1)
    have frΩ : κ (y,τ)∈frontier Ω := by
      refine ⟨subset_closure inΩ,fun inner => fr.2 ?_⟩
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [(κ.continuousAt hz).preimage_mem_nhds (isOpen_interior.mem_nhds inner),
        κ.open_source.mem_nhds hz] with w hw hs
      have hw' : κ w∈interior Ω := hw
      exact ⟨hs,(interior_subset hw' : κ w∈Ω)⟩
    obtain ⟨φ,sφ,loc,up⟩ := B.sign y hy τ hτ frΩ
    have sκz : ContDiffAt ℝ ∞ κ (y,τ) := sκ.contDiffAt (κ.open_source.mem_nhds hz)
    refine ⟨φ ∘ κ,sφ.comp (y,τ) sκz,?_,?_⟩
    · filter_upwards [(κ.continuousAt hz).eventually loc,κ.open_source.mem_nhds hz] with w hw hs
      exact ⟨fun h => hw.mp h.2,fun h => ⟨hs,hw.mpr h⟩⟩
    · rw [fderiv_comp (y,τ) (sφ.differentiableAt (by simp)) (sκz.differentiableAt (by simp))]
      exact up)
    (fun y hy => by
      obtain ⟨τ,hτ,mem⟩ := B.inside y hy
      exact ⟨τ,hτ,(memA hy hτ).mpr mem⟩)
    (fun y hy => by
      obtain ⟨τ,hτ,out⟩ := B.outside y hy
      exact ⟨τ,hτ,fun h => out ((memA hy hτ).mp h)⟩)
  exact ⟨a,range,smooth,fun y hy τ hτ => (memA hy hτ).symm.trans (cut y hy τ hτ)⟩

/-- Change of rounding in a common transverse flow box. Two bodies are
transverse to the same box and agree off the image of the compact part
`C × [lo',hi']` of the box. Then a diffeomorphism of the ambient space maps
the first body onto the second and is the identity off a compact subset of
the box. Neither body is assumed transverse to any other direction. -/
theorem exists_flow_box_change (κ : OpenPartialHomeomorph (Y × ℝ) P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ} (box : Γ ×ˢ Ioo lo hi⊆κ.source)
    {Ω Ω' : Set P} (B : TransverseBody κ Γ lo hi Ω) (B' : TransverseBody κ Γ lo hi Ω')
    {C : Set Y} (compactC : IsCompact C) (subC : C⊆Γ) {lo' hi' : ℝ} (hlo : lo<lo')
    (hhi : hi'<hi) (agree : ∀ p, p∉κ '' (C ×ˢ Icc lo' hi') → (p∈Ω ↔ p∈Ω')) :
    ∃ (H : P ≃ₘ[ℝ] P) (K : Set P), IsCompact K ∧ K⊆κ '' (Γ ×ˢ Ioo lo hi) ∧
      (∀ p, p∉K → H p=p) ∧ (∀ p, H p∈Ω' ↔ p∈Ω) ∧ H '' Ω=Ω' := by
  obtain ⟨a,ra,sa,cut⟩ := B.exit sκ openΓ box
  obtain ⟨a',ra',sa',cut'⟩ := B'.exit sκ openΓ box
  let w : ℝ := min (lo'-lo) (hi-hi')/2
  have hw : 0<w := by
    have : 0 < min (lo'-lo) (hi-hi') := lt_min (by linarith) (by linarith)
    positivity
  have wlo : w<lo'-lo := lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith)))
    (min_le_left _ _)
  have whi : w<hi-hi' := lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith)))
    (min_le_right _ _)
  -- points of the box off the compact part
  have coreSrc : C ×ˢ Icc lo' hi'⊆κ.source := fun z hz =>
    box ⟨subC hz.1,lt_of_lt_of_le hlo hz.2.1,lt_of_le_of_lt hz.2.2 hhi⟩
  have same {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi)
      (off : ¬ (y∈C ∧ τ∈Icc lo' hi')) : (τ≤a y ↔ τ≤a' y) := by
    have out : κ (y,τ)∉κ '' (C ×ˢ Icc lo' hi') := by
      rintro ⟨z,hz,eq⟩
      have e := κ.injOn (coreSrc hz) (box ⟨hy,hτ⟩) eq
      rw [e] at hz
      exact off hz
    exact (cut y hy τ hτ).symm.trans ((agree _ out).trans (cut' y hy τ hτ))
  have offC {y : Y} (hy : y∈Γ) (hC : y∉C) : a y=a' y :=
    le_antisymm ((same hy (ra y hy) fun h => hC h.1).mp le_rfl)
      ((same hy (ra' y hy) fun h => hC h.1).mpr le_rfl)
  have order {y : Y} (hy : y∈Γ) {u v : ℝ} (hu : u∈Ioo lo hi) (hv : v∈Ioo lo hi) (lt : u<v)
      (differ : ∀ τ∈Ioo lo hi, u<τ → τ≤v → ¬ (τ≤a y ↔ τ≤a' y)) : lo'≤u ∧ v≤hi' := by
    have inCore : ∀ τ∈Ioo lo hi, u<τ → τ≤v → τ∈Icc lo' hi' := by
      intro τ hτ h1 h2
      by_contra out
      exact differ τ hτ h1 h2 (same hy hτ fun h => out h.2)
    refine ⟨?_,(inCore v hv lt le_rfl).2⟩
    by_contra below
    have below' : u<lo' := not_le.mp below
    have mid := inCore (min ((u+lo')/2) v)
      ⟨lt_min (by linarith [hu.1]) hv.1,lt_of_le_of_lt (min_le_right _ _) hv.2⟩
      (lt_min (by linarith) lt) (min_le_right _ _)
    have := mid.1.trans (min_le_left _ _)
    linarith
  have onC {y : Y} (hy : y∈Γ) (ne : a y≠a' y) :
      lo' ≤ min (a y) (a' y) ∧ max (a y) (a' y)≤hi' := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := order hy (ra y hy) (ra' y hy) lt
        (fun τ _ h1 h2 iff => (not_le.mpr h1) (iff.mpr h2))
      rwa [min_eq_left lt.le,max_eq_right lt.le]
    · have h := order hy (ra' y hy) (ra y hy) gt
        (fun τ _ h1 h2 iff => (not_le.mpr h1) (iff.mp h2))
      rwa [min_eq_right gt.le,max_eq_left gt.le]
  -- cutoff and global profiles
  obtain ⟨V,openV,CV,VΓ⟩ := normal_exists_closure_subset compactC.isClosed openΓ subC
  obtain ⟨χ,χ0,χ1,χrange⟩ := exists_contMDiffMap_zero_one_of_isClosed (I:=𝓘(ℝ,Y)) (n:=⊤)
    openV.isClosed_compl compactC.isClosed (disjoint_compl_left_iff_subset.mpr CV)
  have sχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have χoff {y : Y} (hy : y∉V) : χ y=0 := χ0 hy
  have χon {y : Y} (hy : y∈C) : χ y=1 := χ1 hy
  have profile (b : Y → ℝ) (sb : ∀ y∈Γ, ContDiffAt ℝ ∞ b y) :
      ContDiff ℝ ∞ (fun y => χ y*b y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y∈Γ
    · exact sχ.contDiffAt.mul (sb y hy)
    · have away : y∈(closure V)ᶜ := fun h => hy (VΓ h)
      refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds away) fun q hq => ?_)
      change χ q*b q=0
      rw [χoff fun h => hq (subset_closure h),zero_mul]
  let f (y : Y) := χ y*a y
  let g (y : Y) := χ y*a' y
  have sf : ContDiff ℝ ∞ f := profile a sa
  have sg : ContDiff ℝ ∞ g := profile a' sa'
  have shape (y : Y) : f y=g y ∨ (y∈C ∧ f y=a y ∧ g y=a' y ∧ a y≠a' y) := by
    by_cases hC : y∈C
    · have fy : f y=a y := by change χ y*a y=a y; rw [χon hC,one_mul]
      have gy : g y=a' y := by change χ y*a' y=a' y; rw [χon hC,one_mul]
      by_cases eq : a y=a' y
      · exact Or.inl (by rw [fy,gy,eq])
      · exact Or.inr ⟨hC,fy,gy,eq⟩
    · left
      by_cases hy : y∈Γ
      · change χ y*a y=χ y*a' y
        rw [offC hy hC]
      · have zero : χ y=0 := χoff fun h => hy (VΓ (subset_closure h))
        change χ y*a y=χ y*a' y
        rw [zero,zero_mul,zero_mul]
  have bounded (y : Y) : |g y-f y|≤|hi-lo| := by
    rcases shape y with eq|⟨hC,fy,gy,-⟩
    · rw [eq,sub_self,abs_zero]
      exact abs_nonneg _
    · rw [fy,gy]
      have h1 := ra y (subC hC)
      have h2 := ra' y (subC hC)
      refine (abs_le.mpr ⟨?_,?_⟩).trans (le_abs_self _) <;> linarith [h1.1,h1.2,h2.1,h2.2]
  obtain ⟨D,dfst,-,dcut,dfix⟩ := compare_seam_graphs f g sf sg |hi-lo| bounded hw
  let K₀ : Set (Y × ℝ) := C ×ˢ Icc (lo'-w) (hi'+w)
  have compactK : IsCompact K₀ := compactC.prod isCompact_Icc
  have K₀box : K₀⊆Γ ×ˢ Ioo lo hi := fun z hz =>
    ⟨subC hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have K₀src : K₀⊆κ.source := K₀box.trans box
  have fix : ∀ z, z∉K₀ → D z=z := by
    rintro ⟨y,t⟩ hz
    apply dfix
    rcases shape y with eq|⟨hC,fy,gy,ne⟩
    · exact Or.inl eq
    · right
      obtain ⟨low,high⟩ := onC (subC hC) ne
      rw [fy,gy]
      by_cases ht : lo'-w≤t
      · right
        by_contra h
        exact hz ⟨hC,ht,by linarith [not_le.mp h]⟩
      · left
        linarith [not_le.mp ht]
  have maps : MapsTo D K₀ K₀ := by
    intro z hz
    by_contra out
    have again : D z=z := D.injective (fix _ out)
    exact out (by rw [again]; exact hz)
  obtain ⟨H,conj,off⟩ := exists_transplant_diffeomorph κ sκ sκ' compactK K₀src D fix
  have member : ∀ p, H p∈Ω' ↔ p∈Ω := by
    intro p
    by_cases hp : p∈κ '' K₀
    · obtain ⟨⟨y,τ⟩,hz,rfl⟩ := hp
      have hy : y∈Γ := subC hz.1
      have hτ : τ∈Ioo lo hi := (K₀box hz).2
      have image := maps hz
      have first : (D (y,τ)).1=y := dfst y τ
      have eq : D (y,τ)=(y,(D (y,τ)).2) := Prod.ext first rfl
      have hτ' : (D (y,τ)).2∈Ioo lo hi := (K₀box image).2
      rw [conj _ (K₀src hz),eq,cut' y hy _ hτ',cut y hy τ hτ]
      have fy : f y=a y := by change χ y*a y=a y; rw [χon hz.1,one_mul]
      have gy : g y=a' y := by change χ y*a' y=a' y; rw [χon hz.1,one_mul]
      rw [←fy,←gy]
      exact (dcut y τ).1
    · rw [off p hp]
      have out : p∉κ '' (C ×ˢ Icc lo' hi') := fun h => hp
        (image_mono (prod_mono_right (Icc_subset_Icc (by linarith) (by linarith))) h)
      exact (agree p out).symm
  refine ⟨H,κ '' K₀,compactK.image_of_continuousOn (κ.continuousOn.mono K₀src),
    image_mono K₀box,off,member,?_⟩
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (member p).mpr hp
  · intro hq
    exact ⟨H.symm q,(member _).mp (by rw [H.apply_symm_apply]; exact hq),H.apply_symm_apply q⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_transplant_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.TransverseBody.exit,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_flow_box_change] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_flow_box_change
