import ExtendibilityPaper.SectionNine.MergingCutWallCoordinates

/-! A smooth cutoff selects only the two cap sides for lowering the top
of the middle piece. All changes of the cutoff across a latitude rim occur
in material already removed by the trench, throughout the cutting strip. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

omit [NeZero d] in
theorem exists_cut_separator {K L : Set (Ambient d)} (hK : IsCompact K)
    (hL : IsClosed L) (disj : Disjoint K L) :
    ∃ χ : Ambient d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x∈Icc 0 1) ∧
      (∀ x∈K, ∀ᶠ y in 𝓝 x, χ y=1) ∧ (∀ x∈L, ∀ᶠ y in 𝓝 x, χ y=0) := by
  obtain ⟨δ,hδ,sep⟩ := hK.exists_cthickening_subset_open hL.isOpen_compl
    (show K⊆Lᶜ from fun _ hx => disjoint_left.mp disj hx)
  obtain ⟨χ,sc,bound,supp,onK⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (s:=thickening (δ/2) K) (t:=cthickening (δ/4) K) isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' (by positivity) (by linarith) _)
  refine ⟨χ,sc,fun x => bound (mem_range_self x),?_,?_⟩
  · intro x hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (by positivity : 0<δ/4) K hx)] with y hy
    exact (onK y).mp (thickening_subset_cthickening _ _ hy)
  · intro x hx
    have away : x∉cthickening δ K := fun h => sep h hx
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds away] with y hy
    by_contra ne
    have hit : y∈thickening (δ/2) K := supp ▸ mem_support.mpr ne
    exact hy (cthickening_mono (by linarith : δ/2≤δ) _ (thickening_subset_cthickening _ _ hit))

/-- The cutoff is constant on neighborhoods, including the top and the
cutting height. Its values are prescribed on the enlarged wall strip of
both sides before any deformation is chosen. -/
theorem exists_cut_cap_selector {b : ℝ} (hb : 0<b) (bs : b≤s/4) :
    ∃ χ : Ambient d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x,χ x∈Icc 0 1) ∧
      ∀ (p : Boundary d) (n : ℝ), |n-b/2|≤b/12 →
      (∀ j,seamWall F outN outTube (F.boundaryMap '' rim i j) b (ray (p,n)) ≤ b/32) →
      ((∃ j,p∈cap i j) → ∀ᶠ y in 𝓝 (ray (p,n)), χ y=1) ∧
      (p∈band i → ∀ᶠ y in 𝓝 (ray (p,n)), χ y=0) := by
  let phys := ray
  let wall (j : Bool) (z : Boundary d × ℝ) :=
    (b^2/16-infDist (phys z) (F.boundaryMap '' rim i j)^2+b*z.2-b^2/4)/b
  have cont : Continuous phys := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have cw (j) : Continuous (wall j) := by dsimp [wall]; fun_prop
  let S := (univ : Set (Boundary d)) ×ˢ Icc (5*b/12) (7*b/12) ∩ ⋂ j,{z | wall j z≤b/32}
  have compact : IsCompact S := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_iInter fun j => isClosed_le (cw j) continuous_const)
  let A := cap i false ∪ cap i true
  let B := (fun p : Boundary d => p.val i) ⁻¹' Icc (-(1:ℝ)/2) (1/2)
  let K := phys '' (S ∩ Prod.fst ⁻¹' A)
  let L := phys '' (S ∩ Prod.fst ⁻¹' B)
  have ca (j) : IsClosed (cap i j) := by
    cases j
    · exact isClosed_le (continuous_boundary_coordinate i) continuous_const
    · exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  have ck : IsCompact K := (compact.inter_right (((ca false).union (ca true)).preimage continuous_fst)).image cont
  have cl : IsCompact L := (compact.inter_right ((isClosed_Icc.preimage (continuous_boundary_coordinate i)).preimage continuous_fst)).image cont
  have strip {n : ℝ} (hn : n∈Icc (5*b/12) (7*b/12)) : |n|<s := by
    rw [abs_of_pos (by linarith [hn.1])]; linarith [hn.2]
  have dis : Disjoint K L := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨p,n⟩,⟨hS,capSide⟩,rfl⟩ ⟨⟨q,t⟩,⟨hS',bandSide⟩,eq⟩
    have same : (q,t)=(p,n) := outTube ⟨trivial,abs_lt.mp (strip hS'.1.2)⟩ ⟨trivial,abs_lt.mp (strip hS.1.2)⟩ eq
    have qp : q=p := congrArg Prod.fst same
    subst q
    have rimq : ∃ j,p∈rim i j := by
      rcases capSide with lower|upper
      · exact ⟨false,le_antisymm lower bandSide.1⟩
      · exact ⟨true,le_antisymm bandSide.2 upper⟩
    obtain ⟨j,hj⟩ := rimq
    have nonneg : 0≤n := by linarith [hS.1.2.1]
    have near : dist (phys (p,n)) (F.boundaryMap p)=n := (F.toImmersedRegion.normalTube_dist outN p n).trans (abs_of_nonneg nonneg)
    have sq := mul_self_le_mul_self infDist_nonneg ((infDist_le_dist_of_mem
      (mem_image_of_mem F.boundaryMap hj)).trans_eq near)
    have hw := mem_iInter.mp hS.2 j
    change (_/b : ℝ)≤b/32 at hw
    rw [div_le_iff₀ hb] at hw
    have h := mul_nonneg (sub_nonneg.mpr hS.1.2.1) (sub_nonneg.mpr hS.1.2.2)
    change 0≤(n-5*b/12)*(7*b/12-n) at h
    change b^2/16-infDist (phys (p,n)) (F.boundaryMap '' rim i j)^2+b*n-b^2/4 ≤ _ at hw
    nlinarith [sq_pos_of_pos hb]
  obtain ⟨χ,sc,bound,one,zero⟩ := exists_cut_separator ck cl.isClosed dis
  refine ⟨χ,sc,bound,?_⟩
  intro p n height walls
  have hn : n∈Icc (5*b/12) (7*b/12) := by obtain ⟨lo,hi⟩ := abs_le.mp height; constructor <;> linarith
  have sMem : (p,n)∈S := by
    refine ⟨⟨trivial,hn⟩,mem_iInter.mpr (fun j => ?_)⟩
    have hw := walls j
    rw [seamWall,trenchFunction,F.signedNormalHeight_normalTube outN outTube p n (strip hn)] at hw
    change (_/b : ℝ)≤b/32
    dsimp only [wall,phys,Prod.snd]
    rw [div_le_iff₀ hb] at hw ⊢
    linarith only [hw]
  constructor
  · rintro ⟨j,hj⟩
    apply one _ (mem_image_of_mem phys (show (p,n)∈S ∩ Prod.fst ⁻¹' A from ⟨sMem,?_⟩))
    cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · intro bandSide
    apply zero _ (mem_image_of_mem phys (show (p,n)∈S ∩ Prod.fst ⁻¹' B from ⟨sMem,?_⟩))
    exact ⟨(lt_of_not_ge (fun h => bandSide (Or.inl h))).le,(lt_of_not_ge (fun h => bandSide (Or.inr h))).le⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cut_cap_selector
