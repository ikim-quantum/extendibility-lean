import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! The side of an arc is determined away from it.

Two bodies agree off a compact set. Inside an open window containing that
set the frontier of each body lies on its own curve, and each curve lies in
its body. A homeomorphism which is the identity off a compact subset of the
window carries the first curve onto the second. If every point off the first
curve lies in an unbounded preconnected set missing that curve, then the
homeomorphism carries the first body onto the second.

No side of either curve is designated and no derivative is used. Membership
in the image of the first body and in the second body can only change
across the second curve or inside the compact sets, so the set where they
differ contains with each of its points a whole unbounded preconnected set,
which is impossible.

For a curve in the plane on which the first coordinate is injective, every
point off the curve lies on a vertical ray missing it. -/
noncomputable section
open Set Metric Function Filter Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc

/-- Off its frontier a set is locally full or locally empty. -/
theorem eventually_mem_or_notMem {Q : Type*} [TopologicalSpace Q] {A : Set Q} {x : Q}
    (hx : x∉frontier A) : (∀ᶠ y in 𝓝 x, y∈A) ∨ ∀ᶠ y in 𝓝 x, y∉A := by
  by_cases inner : x∈interior A
  · exact Or.inl (mem_interior_iff_mem_nhds.mp inner)
  · have outer : x∉closure A := fun h => hx ⟨h,inner⟩
    exact Or.inr (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds outer)
      fun y hy h => hy (subset_closure h))

/-- A supported homeomorphism matching two curves matches the bodies they
bound, when the first curve does not enclose anything. -/
theorem body_matching {Q : Type*} [MetricSpace Q] (D : Q ≃ₜ Q) {K F N Γ₀ Γ₁ A₀ A₁ : Set Q}
    (compactK : IsCompact K) (compactF : IsCompact F) (KN : K⊆N) (FN : F⊆N)
    (off : ∀ x, x∉K → D x=x) (agree : ∀ x, x∉F → (x∈A₁ ↔ x∈A₀)) (carry : D '' Γ₀=Γ₁)
    (front₀ : ∀ x∈N, x∈frontier A₀ → x∈Γ₀) (front₁ : ∀ x∈N, x∈frontier A₁ → x∈Γ₁)
    (in₀ : Γ₀⊆A₀) (in₁ : Γ₁⊆A₁)
    (escape : ∀ x, x∉Γ₀ → ∃ R : Set Q, IsPreconnected R ∧ x∈R ∧ Disjoint R Γ₀ ∧
      ¬ Bornology.IsBounded R) :
    D '' A₀=A₁ := by
  have symmOff (x : Q) (hx : x∉K) : D.symm x=x := by
    have h := D.symm_apply_apply x
    rwa [off x hx] at h
  have memA (x : Q) : x∈D '' A₀ ↔ D.symm x∈A₀ := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [D.symm_apply_apply]
    · intro h
      exact ⟨_,h,D.apply_symm_apply x⟩
  have good (x : Q) (hx : x∉F ∪ K) : (x∈D '' A₀ ↔ x∈A₁) := by
    rw [memA,symmOff x fun h => hx (Or.inr h),agree x fun h => hx (Or.inl h)]
  have onΓ (x : Q) (hx : x∈Γ₁) : (x∈D '' A₀ ↔ x∈A₁) := by
    have hx' := hx
    rw [←carry] at hx'
    obtain ⟨y,hy,rfl⟩ := hx'
    exact iff_of_true ⟨y,in₀ hy,rfl⟩ (in₁ hx)
  have closedFK : IsClosed (F ∪ K) := compactF.isClosed.union compactK.isClosed
  have presN (y : Q) (hy : D y∈N) : y∈N := by
    by_cases h : y∈K
    · exact KN h
    · rwa [off y h] at hy
  have locally (x : Q) (hx : x∉Γ₁) :
      (∀ᶠ y in 𝓝 x, (y∈D '' A₀ ↔ y∈A₁)) ∨ ∀ᶠ y in 𝓝 x, ¬(y∈D '' A₀ ↔ y∈A₁) := by
    by_cases hN : x∈N
    · have nb : x∉frontier A₁ := fun h => hx (front₁ x hN h)
      have na : x∉frontier (D '' A₀) := by
        rw [←D.image_frontier]
        rintro ⟨y,hy,rfl⟩
        exact hx (carry ▸ mem_image_of_mem D (front₀ y (presN y hN) hy))
      rcases eventually_mem_or_notMem na with a|a <;> rcases eventually_mem_or_notMem nb with b|b
      · left
        filter_upwards [a,b] with y ha hb using iff_of_true ha hb
      · right
        filter_upwards [a,b] with y ha hb h using hb (h.mp ha)
      · right
        filter_upwards [a,b] with y ha hb h using ha (h.mpr hb)
      · left
        filter_upwards [a,b] with y ha hb using iff_of_false ha hb
    · left
      have out : x∉F ∪ K := fun h => hN (h.elim (fun h => FN h) (fun h => KN h))
      filter_upwards [closedFK.isOpen_compl.mem_nhds out] with y hy using good y hy
  ext x
  by_contra bad
  have hxΓ : x∉Γ₁ := fun h => bad (onΓ x h)
  have hy : D.symm x∉Γ₀ := fun h => hxΓ (carry ▸ ⟨_,h,D.apply_symm_apply x⟩)
  obtain ⟨R,preR,xR,disjoint,unbounded⟩ := escape _ hy
  have preR' : IsPreconnected (D '' R) := preR.image D D.continuous.continuousOn
  have xR' : x∈D '' R := ⟨_,xR,D.apply_symm_apply x⟩
  have offΓ : ∀ z∈D '' R, z∉Γ₁ := by
    rintro _ ⟨y,hy,rfl⟩ h
    rw [←carry] at h
    obtain ⟨y',hy',e⟩ := h
    exact disjoint_left.mp disjoint hy (D.injective e ▸ hy')
  let V : Set Q := {z | ∀ᶠ y in 𝓝 z, ¬(y∈D '' A₀ ↔ y∈A₁)}
  let V' : Set Q := {z | ∀ᶠ y in 𝓝 z, (y∈D '' A₀ ↔ y∈A₁)}
  have openV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have openV' : IsOpen V' := isOpen_setOfPred_eventually_nhds
  have apart : Disjoint V V' := disjoint_left.mpr fun z hz hz' => by
    have no : ¬(z∈D '' A₀ ↔ z∈A₁) :=
      mem_of_mem_nhds (show {y : Q | ¬(y∈D '' A₀ ↔ y∈A₁)}∈𝓝 z from hz)
    have yes := mem_of_mem_nhds (show {y : Q | (y∈D '' A₀ ↔ y∈A₁)}∈𝓝 z from hz')
    exact no yes
  have cover : D '' R⊆V ∪ V' := fun z hz => (locally z (offΓ z hz)).symm
  have xV : x∈V := by
    rcases locally x hxΓ with h|h
    · have yes := mem_of_mem_nhds (show {y : Q | (y∈D '' A₀ ↔ y∈A₁)}∈𝓝 x from h)
      exact absurd yes bad
    · exact h
  have sub : D '' R⊆V := preR'.subset_left_of_subset_union openV openV' apart cover ⟨x,xR',xV⟩
  have bounded' : Bornology.IsBounded (D '' R) :=
    (compactF.union compactK).isBounded.subset fun z hz => by
      by_contra out
      have no : ¬(z∈D '' A₀ ↔ z∈A₁) :=
        mem_of_mem_nhds (show {y : Q | ¬(y∈D '' A₀ ↔ y∈A₁)}∈𝓝 z from sub hz)
      exact no (good z out)
  apply unbounded
  exact (bounded'.union compactK.isBounded).subset fun y hy => by
    by_cases h : y∈K
    · exact Or.inr h
    · exact Or.inl ⟨y,hy,off y h⟩

/-- A curve in the plane on which the first coordinate is injective misses
a vertical ray through every point off it. -/
theorem escape_of_injOn_fst {Γ : Set (ℝ × ℝ)} (inj : InjOn Prod.fst Γ) (x : ℝ × ℝ) (hx : x∉Γ) :
    ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ x∈R ∧ Disjoint R Γ ∧ ¬ Bornology.IsBounded R := by
  obtain ⟨a,b⟩ := x
  have column : Continuous (fun r : ℝ => ((a,r) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  have upper : ¬ Bornology.IsBounded ((fun r : ℝ => ((a,r) : ℝ × ℝ)) '' Ici b) := by
    intro bounded
    obtain ⟨c,hc⟩ := isBounded_iff_forall_norm_le.mp bounded
    have h := hc (a,max b (c+1)) ⟨max b (c+1),(le_max_left b (c+1) : b≤max b (c+1)),rfl⟩
    have second : |max b (c+1)|≤‖((a,max b (c+1)) : ℝ × ℝ)‖ :=
      norm_snd_le ((a,max b (c+1)) : ℝ × ℝ)
    linarith [le_abs_self (max b (c+1)),le_max_right b (c+1)]
  have lower : ¬ Bornology.IsBounded ((fun r : ℝ => ((a,r) : ℝ × ℝ)) '' Iic b) := by
    intro bounded
    obtain ⟨c,hc⟩ := isBounded_iff_forall_norm_le.mp bounded
    have h := hc (a,min b (-(c+1))) ⟨min b (-(c+1)),(min_le_left b (-(c+1)) : min b (-(c+1))≤b),rfl⟩
    have second : |min b (-(c+1))|≤‖((a,min b (-(c+1))) : ℝ × ℝ)‖ :=
      norm_snd_le ((a,min b (-(c+1))) : ℝ × ℝ)
    linarith [neg_le_abs (min b (-(c+1))),min_le_right b (-(c+1))]
  by_cases meets : ∃ c : ℝ, ((a,c) : ℝ × ℝ)∈Γ
  · obtain ⟨c,hc⟩ := meets
    have only (r : ℝ) (hr : ((a,r) : ℝ × ℝ)∈Γ) : r=c := congrArg Prod.snd (inj hr hc rfl)
    have ne : b≠c := fun h => hx (h ▸ hc)
    rcases lt_or_gt_of_ne ne with below|above
    · refine ⟨_,isPreconnected_Iic.image _ column.continuousOn,⟨b,le_rfl,rfl⟩,?_,lower⟩
      rw [disjoint_left]
      rintro _ ⟨r,hr,rfl⟩ mem
      have h : r≤b := hr
      linarith [only r mem]
    · refine ⟨_,isPreconnected_Ici.image _ column.continuousOn,⟨b,le_rfl,rfl⟩,?_,upper⟩
      rw [disjoint_left]
      rintro _ ⟨r,hr,rfl⟩ mem
      have h : b≤r := hr
      linarith [only r mem]
  · refine ⟨_,isPreconnected_Ici.image _ column.continuousOn,⟨b,le_rfl,rfl⟩,?_,upper⟩
    rw [disjoint_left]
    rintro _ ⟨r,hr,rfl⟩ mem
    exact meets ⟨r,mem⟩

/-- An arc whose axial coordinate is injective encloses nothing. -/
theorem escape_of_axial {c : ℝ → ℝ × ℝ} {I : Set ℝ} (inj : InjOn (fun s => (c s).1) I)
    (q : ℝ × ℝ) (hq : q∉c '' I) :
    ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧ Disjoint R (c '' I) ∧ ¬ Bornology.IsBounded R := by
  apply escape_of_injOn_fst _ q hq
  rintro _ ⟨s,hs,rfl⟩ _ ⟨s',hs',rfl⟩ eq
  rw [inj hs hs' eq]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
