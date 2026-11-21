import ExtendibilityPaper.SectionNine.ReversePhysicalTrimSource
import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-! Embed the complete Section 8 working source of a trimmed bridge back
in the old working source. At the cut component the added strip lies
in the original material, and at other components it is the old strip. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar normal R) (Z : Set N) (hz : IsClopen Z)
 {δ a : ℝ} (ha : 0≤a) (haδ : a<δ) (hδR : δ<R)

local notation "b" => f.boundary
local notation "W" => Completion b a
local notation "O" => original b a
local notation "E" => outer b a
local notation "strip" => N×Icc (-a) 0

private def branch (p : strip) : W := by
  classical
  exact if p.1∈Z then O (u.chart (p.1,inwardHalf (δ+p.2.val))) else E p

include haδ hδR hz in
private theorem branch_cont : Continuous (branch u Z (a:=a) (δ:=δ)) := by
  classical
  have maps (p : strip) : (p.1,inwardHalf (δ+p.2.val))∈u.chart.source := by
    rw [u.source_eq]
    change max 0 (δ+p.2.val)<R
    rw [max_eq_right (by linarith [p.2.property.1])]
    linarith [p.2.property.2]
  have cf : Continuous (fun p : strip => (p.1,inwardHalf (δ+p.2.val))) :=
    continuous_fst.prodMk (continuous_inwardHalf.comp
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)))
  have cm := (continuous_original b a).comp (u.chart.continuousOn.comp_continuous cf maps)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1∈Z
  · apply cm.continuousAt.congr_of_eventuallyEq
    filter_upwards [(hz.isOpen.preimage continuous_fst).mem_nhds hp] with q hq
    simp [branch,show q.1∈Z from hq,Function.comp_def]
  · apply (continuous_outer b a).continuousAt.congr_of_eventuallyEq
    filter_upwards [(hz.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hp] with q hq
    simp [branch,show q.1∉Z from hq]

private def joint (F : M→M) (z : W) : W := by
  classical
  exact if h : z.val.2=0 then O (F z.val.1)
    else branch u Z (δ:=δ) (Classical.choose (z.property.resolve_left h).1,
      ⟨z.val.2,(z.property.resolve_left h).2⟩)

private theorem joint_original (F : M→M) (x : M) : joint u Z (δ:=δ) F (O x)=O (F x) := by
  classical
  simp [joint,original]

variable (F : M→M) (emb : IsClosedEmbedding F) (im : range F=selectedDeepOriginal u Zᶜ δ)
  (boundary : ∀n∈Z, F (f.boundary.inclusion n)=u.chart (n,inwardHalf δ))
  (keep : ∀n∉Z, F (f.boundary.inclusion n)=f.boundary.inclusion n)

include boundary keep in
private theorem joint_outer (p : strip) : joint u Z (δ:=δ) F (E p)=branch u Z (δ:=δ) p := by
  classical
  by_cases h : p.2.val=0
  · have h₀ : (E p).val.2=0 := h
    simp only [joint,dif_pos h₀,outer_val]
    by_cases hZ : p.1∈Z
    · simp [branch,h,hZ,boundary _ hZ]
    · rw [show F ((f.boundary.inclusion) p.1)=_ from keep _ hZ]
      symm
      simpa [branch,hZ,h] using ((original_eq_outer_iff b a (f.boundary.inclusion p.1) p).mpr ⟨rfl,h⟩).symm
  · have h₀ : (E p).val.2≠0 := h
    simp only [joint,dif_neg h₀]
    congr 1
    apply Prod.ext
    · exact f.boundary.embedding.injective (Classical.choose_spec (((E p).property.resolve_left h₀).1))
    · rfl

include haδ hδR emb im boundary keep hz ha in
theorem exists_trim_completion_embedding :
    ∃ i : W→W, IsClosedEmbedding i ∧ (∀x, i (O x)=O (F x)) ∧
      (∀p : strip, p.1∈Z → i (E p)=O (u.chart (p.1,inwardHalf (δ+p.2.val)))) ∧
      (∀p : strip, p.1∉Z → i (E p)=E p) ∧
      ∀ r, 0<r → MapsTo i (witnessRegion b a r) (witnessRegion b a r) := by
  classical
  let i := joint u Z (δ:=δ) (a:=a) F
  have io (x : M) : i (O x)=O (F x) := joint_original u Z F x
  have ie (p : strip) : i (E p)=branch u Z (δ:=δ) p := joint_outer u Z F boundary keep p
  have iz (p : strip) (hp : p.1∈Z) : i (E p)=O (u.chart (p.1,inwardHalf (δ+p.2.val))) := by
    simp [ie,branch,hp]
  have ik (p : strip) (hp : p.1∉Z) : i (E p)=E p := by simp [ie,branch,hp]
  have ci : Continuous i := (continuous_iff_on_pieces b a i).mpr ⟨
    (show i ∘ O=O ∘ F from funext io).symm ▸ (continuous_original b a).comp emb.continuous,
    (show i ∘ E=branch u Z (δ:=δ) from funext ie).symm ▸ branch_cont u Z hz haδ hδR⟩
  have pos (p : strip) : 0≤δ+p.2.val := by linarith [p.2.property.1]
  have chartS (p : strip) : (p.1,inwardHalf (δ+p.2.val))∈u.chart.source := by
    rw [u.source_eq]
    change max 0 (δ+p.2.val)<R
    rw [max_eq_right (pos p)]
    linarith [p.2.property.2]
  have source_cases (x : W) : (∃y, x=O y) ∨ (∃ p : strip,x=E p ∧ p.2.val≠0) := by
    by_cases ht : x.val.2=0
    · exact Or.inl ⟨x.val.1,Subtype.ext (Prod.ext rfl ht)⟩
    · obtain ⟨⟨n,hn⟩,ht'⟩ := x.property.resolve_left ht
      exact Or.inr ⟨(n,⟨x.val.2,ht'⟩),Subtype.ext (Prod.ext hn.symm rfl),ht⟩
  have cross (x : M) (p : strip) (hp : p.2.val≠0) : i (O x) ≠ i (E p) := by
    intro he
    rw [io] at he
    by_cases hz : p.1∈Z
    · rw [iz p hz] at he
      have ht := (original_injective b a he)
      have inside : F x∈selectedDeepOriginal u Zᶜ δ := im ▸ mem_range_self x
      apply inside
      refine ⟨(p.1,inwardHalf (δ+p.2.val)),⟨not_not.mpr hz,?_⟩,ht.symm⟩
      change max 0 (δ+p.2.val)<δ
      rw [max_eq_right (pos p)]
      linarith [lt_of_le_of_ne p.2.property.2 hp]
    · rw [ik p hz] at he
      exact hp ((original_eq_outer_iff b a _ p).mp he).2
  have inj : Injective i := by
    intro x y he
    rcases source_cases x with ⟨x,rfl⟩|⟨p,rfl,hp⟩ <;>
      rcases source_cases y with ⟨y,rfl⟩|⟨q,rfl,hq⟩
    · exact congrArg O (emb.injective (original_injective b a ((io x).symm.trans (he.trans (io y)))))
    · exact (cross x q hq he).elim
    · exact (cross y p hp he.symm).elim
    · by_cases zp : p.1∈Z <;> by_cases zq : q.1∈Z
      · rw [iz p zp,iz q zq] at he
        have eq := u.chart.injOn (chartS p) (chartS q) (original_injective b a he)
        apply congrArg E
        have angles := congrArg (fun t : N×EuclideanHalfSpace 1 => t.1) eq
        apply Prod.ext (show p.1=q.1 from angles)
        apply Subtype.ext
        have ed := congrArg ImmersedRegion.collarParameter eq
        change max 0 (δ+p.2.val)=max 0 (δ+q.2.val) at ed
        rw [max_eq_right (pos p),max_eq_right (pos q)] at ed
        linarith
      · rw [iz p zp,ik q zq] at he
        exact (hq ((original_eq_outer_iff b a _ q).mp he).2).elim
      · rw [ik p zp,iz q zq] at he
        exact (hp ((original_eq_outer_iff b a _ p).mp he.symm).2).elim
      · rwa [ik p zp,ik q zq] at he
  refine ⟨i,ci.isClosedEmbedding inj,io,iz,ik,?_⟩
  intro r hr x hx
  rcases source_cases x with ⟨x,rfl⟩|⟨p,rfl,_⟩
  · rw [io]; exact neg_lt_zero.mpr hr
  · by_cases hz : p.1∈Z
    · rw [iz p hz]; exact neg_lt_zero.mpr hr
    · rwa [ik p hz]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_trim_completion_embedding do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
