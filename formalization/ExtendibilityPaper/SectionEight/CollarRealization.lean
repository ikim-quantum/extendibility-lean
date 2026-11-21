import ExtendibilityPaper.SectionEight.GluedTopology
import ExtendibilityPaper.SectionEight.SeamChart
import Mathlib.Topology.Algebra.Module.Basic

/-! The signed collar as an actual embedding in the glued region.
The physical map on it has one normal formula across height zero. -/

noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology
variable {N M M' E : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [TopologicalSpace M] [TopologicalSpace M'] [T2Space M] [T2Space M']
variable {r : ℝ} (l : N ↪ M) (k : N ↪ M')

/-- Images of the two half collars, parameterized by the *same* oriented
normal coordinate, with the ordinary boundary conditions at zero. -/
structure Collars where
  low : lower N r → M
  high : upper N r → M'
  low_continuous : Continuous low
  high_continuous : Continuous high
  low_injective : Function.Injective low
  high_injective : Function.Injective high
  low_edge : ∀ p, p.val.2.val = 0 → low p = l p.val.1
  high_edge : ∀ p, p.val.2.val = 0 → high p = k p.val.1
  low_on_boundary : ∀ p z, low p = l z → p.val.1 = z ∧ p.val.2.val = 0
  high_on_boundary : ∀ p z, high p = k z → p.val.1 = z ∧ p.val.2.val = 0

namespace Collars
variable {l k} (c : Collars (r := r) l k)

private abbrev iL := includeSet (inter_subset_left : lower N r ∩ upper N r ⊆ lower N r)
private abbrev iR := includeSet (inter_subset_right : lower N r ∩ upper N r ⊆ upper N r)

private theorem edge_agree (p : ↥(lower N r ∩ upper N r)) :
    Glued.left l k (c.low (iL p)) = Glued.right l k (c.high (iR p)) := by
  have hz : p.val.2.val = 0 := le_antisymm p.property.1 p.property.2
  exact (Glued.left_eq_right_iff _ _).mpr ⟨p.val.1, (c.low_edge (iL p) hz).symm,
    (c.high_edge (iR p) hz).symm⟩

/-- The chart from the whole signed slab into the actual boundary quotient. -/
def chart : Slab N r → Glued l k :=
  Glued.physicalMap iL iR (fun x => Glued.left l k (c.low x))
    (fun y => Glued.right l k (c.high y)) c.edge_agree ∘ (normalCollarChart N r).symm

theorem chart_lower (p : lower N r) : c.chart p.val = Glued.left l k (c.low p) := by
  have h : normalCollarChart N r (Glued.left iL iR p) = p.val := rfl
  unfold chart
  simp only [Function.comp_apply]
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

theorem chart_upper (p : upper N r) : c.chart p.val = Glued.right l k (c.high p) := by
  have h : normalCollarChart N r (Glued.right iL iR p) = p.val := rfl
  unfold chart
  simp only [Function.comp_apply]
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

theorem closedEmbedding (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k) :
    IsClosedEmbedding c.chart := by
  letI := Glued.hausdorff l k hl hk
  have hcont : Continuous c.chart :=
    (Glued.continuous_physicalMap _ _ _ _ _
      ((Glued.closedEmbedding_left l k hl.continuous hk).continuous.comp c.low_continuous)
      ((Glued.closedEmbedding_right l k hl hk.continuous).continuous.comp c.high_continuous)).comp
        (normalCollarChart N r).symm.continuous
  apply hcont.isClosedEmbedding
  have mixed (p : lower N r) (q : upper N r) (h : c.chart p.val = c.chart q.val) : p.val = q.val := by
    rw [c.chart_lower, c.chart_upper] at h
    obtain ⟨z, hp, hq⟩ := (Glued.left_eq_right_iff _ _).mp h
    obtain ⟨hp₁,hp₂⟩ := c.low_on_boundary p z hp.symm
    obtain ⟨hq₁,hq₂⟩ := c.high_on_boundary q z hq.symm
    exact Prod.ext (hp₁.trans hq₁.symm) (Subtype.ext (hp₂.trans hq₂.symm))
  intro p q he
  rcases le_total p.2.val 0 with hp | hp <;> rcases le_total q.2.val 0 with hq | hq
  · let u : lower N r := ⟨p,hp⟩
    let v : lower N r := ⟨q,hq⟩
    exact congrArg Subtype.val (c.low_injective (Glued.left_injective l k
      ((c.chart_lower u).symm.trans (he.trans (c.chart_lower v)))))
  · exact mixed ⟨p,hp⟩ ⟨q,hq⟩ he
  · exact (mixed ⟨q,hq⟩ ⟨p,hp⟩ he.symm).symm
  · let u : upper N r := ⟨p,hp⟩
    let v : upper N r := ⟨q,hq⟩
    exact congrArg Subtype.val (c.high_injective (Glued.right_injective l k
      ((c.chart_upper u).symm.trans (he.trans (c.chart_upper v)))))

/-- Opposite outward normals and the matching boundary positions give a
single physical formula, at every height of the signed slab. -/
theorem physical_normal [AddCommGroup E] [Module ℝ E]
    (f : M → E) (g : M' → E) (agree : ∀ z, f (l z) = g (k z))
    (n n' : N → E) (opposite : ∀ z, n' z = -n z)
    (left_formula : ∀ p, f (c.low p) = f (l p.val.1) + p.val.2.val • n p.val.1)
    (right_formula : ∀ p, g (c.high p) = g (k p.val.1) + (-p.val.2.val) • n' p.val.1)
    (p : Slab N r) :
    Glued.physicalMap l k f g agree (c.chart p) = f (l p.1) + p.2.val • n p.1 := by
  rcases le_total p.2.val 0 with h | h
  · rw [c.chart_lower (⟨p,h⟩ : lower N r)]
    exact left_formula _
  · rw [c.chart_upper (⟨p,h⟩ : upper N r), Glued.physicalMap_right, right_formula, opposite, ← agree]
    simp

end Collars
end ExtendibilityPaper.SectionEight
