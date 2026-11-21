import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic

/-! Cutting a material bridge again near a tangential contact.

In the normal coordinates `(v,z)` of the boundary of the whole bridge at a
point where it meets the inner sphere of an annulus, the material is
`z ≤ 0`, the inner sphere is the graph of a smooth height `h ≤ 0`, the
annulus is `z ≤ h v` and the tube is `h v ≤ z ≤ 0`. Where `h` vanishes the
free boundary `z = 0` and the attaching face `z = h v` are tangent, and
nothing is known about the zero set of `h`.

A cut function `k` gives two other pieces of the same material: the end
`z ≤ min 0 (k v)` and the tube `k v ≤ z ≤ 0`, separated by the part of the
graph of `k` in the material. If `h ≤ k` the new end contains the annulus
and the new tube lies in the old one, so the outer part of the annulus is
untouched.

`exists_wedge_chart`: at a zero of `k` with nonzero differential there is a
local diffeomorphism of the coordinates which fixes `z` and makes `k`
linear. It maps the material, the new end and the new tube onto a closed
half space and its two closed wedges on either side of a transverse
hyperplane. So the new free boundary and the new attaching face meet
transversely there, whatever the contact of the old ones was.

`exists_regular_tilted_level`: for a height of class `C²` on an open set of
a finite dimensional space, the tilted parallel cuts `k = h + c + ⟪a,·⟫`
all of whose zeros have nonzero differential are those with `(a,c)` off the
image of a set of measure zero under a differentiable map. They exist in
every open set of parameters. No condition on the zero set of `h` is used,
and no theorem of Sard beyond the equidimensional statement on sets of
measure zero.

`exists_transverse_recut`: near a contact there are such cuts arbitrarily
close to the height, strictly above it on a given ball. -/

noncomputable section
open Set Metric Filter Function Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

/-! ### The pieces in normal coordinates -/

section Pieces
variable {H : Type*}

/-- The material: nonpositive depth. -/
def material : Set (H × ℝ) := {z | z.2 ≤ 0}

/-- The annulus below its inner sphere, the graph of the height `h`. -/
def oldEnd (h : H → ℝ) : Set (H × ℝ) := {z | z.2 ≤ h z.1}

/-- The tube between the inner sphere and the free boundary. -/
def oldTube (h : H → ℝ) : Set (H × ℝ) := {z | h z.1 ≤ z.2 ∧ z.2 ≤ 0}

/-- The end piece of the cut `k`. -/
def recutEnd (k : H → ℝ) : Set (H × ℝ) := {z | z.2 ≤ 0 ∧ z.2 ≤ k z.1}

/-- The tube piece of the cut `k`. -/
def recutTube (k : H → ℝ) : Set (H × ℝ) := {z | k z.1 ≤ z.2 ∧ z.2 ≤ 0}

/-- The attaching face of the cut `k`. -/
def recutFace (k : H → ℝ) : Set (H × ℝ) := {z | z.2 = k z.1 ∧ z.2 ≤ 0}

theorem recutEnd_union_recutTube (k : H → ℝ) :
    recutEnd k ∪ recutTube k = (material : Set (H × ℝ)) := by
  ext z
  constructor
  · rintro (⟨hz,-⟩ | ⟨-,hz⟩)
    · exact hz
    · exact hz
  · intro hz
    rcases le_total z.2 (k z.1) with le | ge
    · exact Or.inl ⟨hz,le⟩
    · exact Or.inr ⟨ge,hz⟩

theorem recutEnd_inter_recutTube (k : H → ℝ) : recutEnd k ∩ recutTube k = recutFace k := by
  ext z
  constructor
  · rintro ⟨⟨-,le⟩,⟨ge,hz⟩⟩
    exact ⟨le_antisymm le ge,hz⟩
  · rintro ⟨eq,hz⟩
    exact ⟨⟨hz,eq.le⟩,⟨eq.ge,hz⟩⟩

/-- The old pieces are the pieces of the cut along the inner sphere. -/
theorem oldEnd_eq_recutEnd {h : H → ℝ} (nonpos : ∀ v, h v ≤ 0) : oldEnd h = recutEnd h := by
  ext z
  exact ⟨fun hz => ⟨le_trans hz (nonpos z.1),hz⟩,fun hz => hz.2⟩

/-- An advanced cut keeps the whole annulus in the end piece. -/
theorem oldEnd_subset_recutEnd {h k : H → ℝ} {z : H × ℝ} (nonpos : h z.1 ≤ 0)
    (advance : h z.1 ≤ k z.1) (hz : z ∈ oldEnd h) : z ∈ recutEnd k :=
  ⟨le_trans hz nonpos,le_trans hz advance⟩

/-- The tube piece of an advanced cut lies in the old tube. -/
theorem recutTube_subset_oldTube {h k : H → ℝ} {z : H × ℝ} (advance : h z.1 ≤ k z.1)
    (hz : z ∈ recutTube k) : z ∈ oldTube h :=
  ⟨le_trans advance hz.1,hz.2⟩

/-- Strictly above the height, the new face does not meet the inner sphere. -/
theorem recutFace_not_mem_oldEnd {h k : H → ℝ} {z : H × ℝ} (advance : h z.1 < k z.1)
    (hz : z ∈ recutFace k) : z ∉ oldEnd h := fun old =>
  absurd (hz.1 ▸ old : k z.1 ≤ h z.1) (not_le.mpr advance)

end Pieces

/-! ### The wedge chart at a regular zero of the cut -/

section Wedge
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- At a zero of the cut function with nonzero differential `ℓ`, a local
diffeomorphism fixes the depth and makes the cut function the linear
function `ℓ (· - v₁)`. The material, the end piece and the tube piece are
mapped onto the half space `z ≤ 0` and its two wedges `z ≤ ℓ (w - v₁)` and
`ℓ (w - v₁) ≤ z`. -/
theorem exists_wedge_chart {k : H → ℝ} {v₁ : H} (smooth : ContDiffAt ℝ ∞ k v₁)
    (zero : k v₁ = 0) (regular : fderiv ℝ k v₁ ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (H × ℝ) (H × ℝ),
      (v₁,(0:ℝ)) ∈ Ψ.source ∧ Ψ (v₁,0) = (v₁,0) ∧
      ContDiffAt ℝ ∞ Ψ (v₁,0) ∧ ContDiffAt ℝ ∞ Ψ.symm (v₁,0) ∧
      (∀ z, (Ψ z).2 = z.2) ∧ (∀ z, fderiv ℝ k v₁ ((Ψ z).1 - v₁) = k z.1) ∧
      (∀ z, z ∈ (material : Set (H × ℝ)) ↔ Ψ z ∈ (material : Set (H × ℝ))) ∧
      (∀ z, z ∈ recutEnd k ↔ Ψ z ∈ recutEnd fun w => fderiv ℝ k v₁ (w - v₁)) ∧
      (∀ z, z ∈ recutTube k ↔ Ψ z ∈ recutTube fun w => fderiv ℝ k v₁ (w - v₁)) ∧
      (∀ z, z ∈ recutFace k ↔ Ψ z ∈ recutFace fun w => fderiv ℝ k v₁ (w - v₁)) := by
  obtain ⟨e₀,he₀⟩ : ∃ e₀, fderiv ℝ k v₁ e₀ ≠ 0 := by
    by_contra no
    apply regular
    ext x
    by_contra hx
    exact no ⟨x,hx⟩
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ : H →L[ℝ] ℝ, ℓ = fderiv ℝ k v₁ := ⟨_,rfl⟩
  rw [←hℓ] at he₀
  simp only [←hℓ]
  obtain ⟨e,he⟩ : ∃ e : H, ℓ e = 1 :=
    ⟨(ℓ e₀)⁻¹ • e₀,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he₀]⟩
  let σ : H → H := fun v => v + (k v - ℓ (v - v₁)) • e
  have linear (v : H) : ℓ (σ v - v₁) = k v := by
    have split : σ v - v₁ = (v - v₁) + (k v - ℓ (v - v₁)) • e := by
      change v + (k v - ℓ (v - v₁)) • e - v₁ = _
      abel
    rw [split,map_add,map_smul,he,smul_eq_mul,mul_one]
    ring
  have base : σ v₁ = v₁ := by
    change v₁ + (k v₁ - ℓ (v₁ - v₁)) • e = v₁
    rw [zero,sub_self,map_zero,sub_zero,zero_smul,add_zero]
  have diff : HasFDerivAt k ℓ v₁ := hℓ ▸ (smooth.differentiableAt (by simp)).hasFDerivAt
  have lin : HasFDerivAt (fun v : H => ℓ (v - v₁)) ℓ v₁ :=
    ℓ.hasFDerivAt.comp v₁ ((hasFDerivAt_id v₁).sub_const v₁)
  have dσ : HasFDerivAt σ ((ContinuousLinearEquiv.refl ℝ H : H ≃L[ℝ] H) : H →L[ℝ] H) v₁ := by
    have total : HasFDerivAt σ (ContinuousLinearMap.id ℝ H + (ℓ - ℓ).smulRight e) v₁ :=
      (hasFDerivAt_id v₁).add ((diff.sub lin).smul_const e)
    have eq : ContinuousLinearMap.id ℝ H + (ℓ - ℓ).smulRight e =
        ((ContinuousLinearEquiv.refl ℝ H : H ≃L[ℝ] H) : H →L[ℝ] H) := by
      ext w
      simp
    rw [←eq]
    exact total
  have sσ : ContDiffAt ℝ ∞ σ v₁ :=
    contDiffAt_id.add ((smooth.sub (ℓ.contDiff.contDiffAt.comp v₁
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  let σ₀ : OpenPartialHomeomorph H H := sσ.toOpenPartialHomeomorph σ dσ (by simp)
  have coe : (σ₀ : H → H) = σ := rfl
  have src : v₁ ∈ σ₀.source := sσ.mem_toOpenPartialHomeomorph_source dσ (by simp)
  have tgt : v₁ ∈ σ₀.target := by
    have img := sσ.image_mem_toOpenPartialHomeomorph_target dσ (by simp)
    rwa [base] at img
  have back : σ₀.symm v₁ = v₁ := by
    have inv := σ₀.left_inv src
    rwa [coe,base] at inv
  have sInv : ContDiffAt ℝ ∞ σ₀.symm v₁ :=
    σ₀.contDiffAt_symm tgt (back.symm ▸ dσ) (back.symm ▸ sσ)
  let Ψ : OpenPartialHomeomorph (H × ℝ) (H × ℝ) := σ₀.prod (OpenPartialHomeomorph.refl ℝ)
  have val (z : H × ℝ) : Ψ z = (σ z.1,z.2) := rfl
  have sΨ : ContDiffAt ℝ ∞ (fun z : H × ℝ => (σ z.1,z.2)) (v₁,0) :=
    (sσ.comp (v₁,(0:ℝ)) contDiffAt_fst).prodMk contDiffAt_snd
  have sΨinv : ContDiffAt ℝ ∞ (fun z : H × ℝ => (σ₀.symm z.1,z.2)) (v₁,0) :=
    (sInv.comp (v₁,(0:ℝ)) contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨Ψ,⟨src,mem_univ _⟩,?_,sΨ,sΨinv,fun z => rfl,fun z => linear z.1,fun z => Iff.rfl,
    fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [val,base]
  · change (z.2 ≤ 0 ∧ z.2 ≤ k z.1) ↔ (z.2 ≤ 0 ∧ z.2 ≤ ℓ (σ z.1 - v₁))
    rw [linear]
  · change (k z.1 ≤ z.2 ∧ z.2 ≤ 0) ↔ (ℓ (σ z.1 - v₁) ≤ z.2 ∧ z.2 ≤ 0)
    rw [linear]
  · change (z.2 = k z.1 ∧ z.2 ≤ 0) ↔ (z.2 = ℓ (σ z.1 - v₁) ∧ z.2 ≤ 0)
    rw [linear]

end Wedge

/-! ### Tilted parallel cuts with regular zeros -/

section Regular
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- The differential of a tilted parallel cut. -/
theorem fderiv_tilted {h : H → ℝ} {v : H} (dh : DifferentiableAt ℝ h v) (a : H) (c : ℝ) :
    fderiv ℝ (fun y => h y + c + ⟪a,y⟫_ℝ) v = fderiv ℝ h v + innerSL ℝ a := by
  have lin : HasFDerivAt (fun y : H => ⟪a,y⟫_ℝ) (innerSL ℝ a) v := (innerSL ℝ a).hasFDerivAt
  exact ((dh.hasFDerivAt.add_const c).add lin).fderiv

/-- In every nonempty open set of parameters `(a,c)` there is one for which
every zero of `h + c + ⟪a,·⟫` in `U` has nonzero differential. -/
theorem exists_regular_tilted_level {h : H → ℝ} {U : Set H} (hU : IsOpen U)
    (smooth : ContDiffOn ℝ 2 h U) {O : Set (H × ℝ)} (hO : IsOpen O) (ne : O.Nonempty) :
    ∃ q ∈ O, ∀ v ∈ U, h v + q.2 + ⟪q.1,v⟫_ℝ = 0 →
      fderiv ℝ (fun y => h y + q.2 + ⟪q.1,y⟫_ℝ) v ≠ 0 := by
  classical
  borelize H
  let b := stdOrthonormalBasis ℝ H
  let G : H → H := fun v => ∑ i, (fderiv ℝ h v (b i)) • b i
  have hG (v w : H) : ⟪G v,w⟫_ℝ = fderiv ℝ h v w := by
    have expand : fderiv ℝ h v w = ∑ i, ⟪b i,w⟫_ℝ * fderiv ℝ h v (b i) := by
      conv_lhs => rw [←b.sum_repr' w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]
    rw [expand]
    change ⟪∑ i, (fderiv ℝ h v (b i)) • b i,w⟫_ℝ = _
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left,mul_comm]
  have dh (v : H) (hv : v ∈ U) : DifferentiableAt ℝ h v :=
    (smooth.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
  have diffG (v : H) (hv : v ∈ U) : DifferentiableAt ℝ G v := by
    have c2 : ContDiffAt ℝ ((1:WithTop ℕ∞)+1) h v := by
      rw [one_add_one_eq_two]
      exact smooth.contDiffAt (hU.mem_nhds hv)
    have d1 : DifferentiableAt ℝ (fderiv ℝ h) v := c2.fderiv_right_succ.differentiableAt (by simp)
    exact DifferentiableAt.fun_sum fun i _ =>
      (d1.clm_apply (differentiableAt_const (b i))).smul_const (b i)
  let Φ : H × ℝ → H × ℝ := fun x => (-(G x.1),⟪G x.1,x.1⟫_ℝ - h x.1)
  have diffΦ : DifferentiableOn ℝ Φ (U ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨v,t⟩ ⟨hv,-⟩
    have g : DifferentiableAt ℝ (fun x : H × ℝ => G x.1) (v,t) :=
      DifferentiableAt.comp (g := G) (f := Prod.fst) (v,t) (diffG v hv) differentiableAt_fst
    have hh : DifferentiableAt ℝ (fun x : H × ℝ => h x.1) (v,t) :=
      DifferentiableAt.comp (g := h) (f := Prod.fst) (v,t) (dh v hv) differentiableAt_fst
    exact (g.neg.prodMk ((g.inner ℝ differentiableAt_fst).sub hh)).differentiableWithinAt
  have null : ((Measure.addHaar : Measure H).prod (volume : Measure ℝ))
      (U ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod,Real.volume_singleton,mul_zero]
  have key := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    ((Measure.addHaar : Measure H).prod (volume : Measure ℝ)) diffΦ null
  have posO : 0 < ((Measure.addHaar : Measure H).prod (volume : Measure ℝ)) O :=
    hO.measure_pos _ ne
  obtain ⟨q,hqO,hq⟩ : ∃ q ∈ O, q ∉ Φ '' (U ×ˢ ({0} : Set ℝ)) := by
    by_contra no
    have sub : O ⊆ Φ '' (U ×ˢ ({0} : Set ℝ)) := fun q hq => by
      by_contra out
      exact no ⟨q,hq,out⟩
    exact posO.ne' (measure_mono_null sub key)
  refine ⟨q,hqO,fun v hv zero deg => hq ⟨(v,0),⟨hv,rfl⟩,?_⟩⟩
  rw [fderiv_tilted (dh v hv)] at deg
  have grad : G v = -q.1 := by
    have orth (w : H) : ⟪G v + q.1,w⟫_ℝ = 0 := by
      rw [inner_add_left,hG]
      exact DFunLike.congr_fun deg w
    exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp (orth (G v + q.1)))
  refine Prod.ext ?_ ?_
  · change -(G v) = q.1
    rw [grad,neg_neg]
  · change ⟪G v,v⟫_ℝ - h v = q.2
    rw [grad,inner_neg_left]
    linarith

/-- Near a point there are cuts `k = h + c + ⟪a,· - v₀⟫`, with `c` and `a`
arbitrarily small, all of whose zeros in `U` have nonzero differential and
which lie strictly above the height on the closed ball of radius `r`, by
between `c/2` and `3c/2`. -/
theorem exists_transverse_recut {h : H → ℝ} {U : Set H} (hU : IsOpen U)
    (smooth : ContDiffOn ℝ 2 h U) (v₀ : H) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : H) (c : ℝ), 0 < c ∧ c < ε ∧ ‖a‖ * r < c/2 ∧
      (∀ v ∈ U, h v + c + ⟪a,v - v₀⟫_ℝ = 0 →
        fderiv ℝ (fun y => h y + c + ⟪a,y - v₀⟫_ℝ) v ≠ 0) ∧
      ∀ v, ‖v - v₀‖ ≤ r → h v + c/2 < h v + c + ⟪a,v - v₀⟫_ℝ ∧
        h v + c + ⟪a,v - v₀⟫_ℝ < h v + 3*c/2 := by
  let O : Set (H × ℝ) := {q | 0 < q.2 + ⟪q.1,v₀⟫_ℝ ∧ q.2 + ⟪q.1,v₀⟫_ℝ < ε ∧
    ‖q.1‖ * r < (q.2 + ⟪q.1,v₀⟫_ℝ)/2}
  have level : Continuous fun q : H × ℝ => q.2 + ⟪q.1,v₀⟫_ℝ :=
    continuous_snd.add (continuous_fst.inner continuous_const)
  have hO : IsOpen O :=
    (isOpen_lt continuous_const level).inter ((isOpen_lt level continuous_const).inter
      (isOpen_lt (continuous_fst.norm.mul continuous_const) (level.div_const 2)))
  have ne : O.Nonempty := by
    refine ⟨((0:H),ε/2),?_,?_,?_⟩
    · change 0 < ε/2 + ⟪(0:H),v₀⟫_ℝ
      rw [inner_zero_left]
      linarith
    · change ε/2 + ⟪(0:H),v₀⟫_ℝ < ε
      rw [inner_zero_left]
      linarith
    · change ‖(0:H)‖ * r < (ε/2 + ⟪(0:H),v₀⟫_ℝ)/2
      rw [inner_zero_left,norm_zero,zero_mul]
      linarith
  obtain ⟨q,⟨pos,small,tilt⟩,reg⟩ := exists_regular_tilted_level hU smooth hO ne
  have same : (fun y : H => h y + (q.2 + ⟪q.1,v₀⟫_ℝ) + ⟪q.1,y - v₀⟫_ℝ) =
      fun y => h y + q.2 + ⟪q.1,y⟫_ℝ := by
    funext y
    rw [inner_sub_right]
    ring
  refine ⟨q.1,q.2 + ⟪q.1,v₀⟫_ℝ,pos,small,tilt,fun v hv zero => ?_,fun v hv => ?_⟩
  · rw [same]
    exact reg v hv (by rw [←congrFun same v]; exact zero)
  · have bound : |⟪q.1,v - v₀⟫_ℝ| ≤ ‖q.1‖ * r :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have both := abs_le.mp bound
    constructor <;> linarith

end Regular

end ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.recutEnd_union_recutTube,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.recutEnd_inter_recutTube,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_wedge_chart,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_regular_tilted_level,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_transverse_recut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_wedge_chart
#print axioms ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_transverse_recut
