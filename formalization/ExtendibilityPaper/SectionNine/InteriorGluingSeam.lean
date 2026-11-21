import ExtendibilityPaper.Geometry.NormalOffsetCurvature
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Connected

/-! The gluing sphere in Proposition 9.12 can avoid the spin sites with
both normal strips inside the given inward collar. Depth is measured inward
from the outer face. -/
namespace ExtendibilityPaper.SectionNine
open Set Metric
variable {S X : Type*}

/-- An arbitrarily small displacement from one quarter of the original width
avoids every site. The entire closed translated strip, including both extreme
faces, remains strictly inside the original collar and is embedded whenever
the given collar is. -/
theorem exists_interior_gluing_seam {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (f : S × ℝ → X) (A sites : Set X) (hsites : sites.Countable)
    (hemb : InjOn f (univ ×ˢ Ioo 0 r)) (hin : MapsTo f (univ ×ˢ Ioo 0 r) A) :
    ∃ s ∈ Ioo (3*r/16) (5*r/16), |s-r/4| < ε ∧
      Disjoint (range (fun n : S => f (n,s))) sites ∧
      (∀ u ∈ Icc (-(r/8)) (r/8), s+u ∈ Ioo 0 r) ∧
      MapsTo (fun p : S × ℝ => f (p.1,s+p.2)) (univ ×ˢ Icc (-(r/8)) (r/8)) A ∧
      InjOn (fun p : S × ℝ => f (p.1,s+p.2)) (univ ×ˢ Icc (-(r/8)) (r/8)) := by
  let B := (univ ×ˢ Ioo 0 r) ∩ f ⁻¹' sites
  have hB : B.Countable := (show MapsTo f B sites from fun _ h => h.2).countable_of_injOn
    (hemb.mono inter_subset_left) hsites
  let w := min (r/16) ε
  have hw : 0 < w := lt_min (by positivity) hε
  let U := Ioo (r/4-w) (r/4+w)
  have hu : U.Nonempty := ⟨r/4,by constructor <;> linarith⟩
  obtain ⟨s,hs,hgood⟩ := ((hB.image Prod.snd).dense_compl ℝ).inter_open_nonempty U isOpen_Ioo hu
  have hwl : w ≤ r/16 := min_le_left _ _
  have hwe : w ≤ ε := min_le_right _ _
  change r/4-w < s ∧ s < r/4+w at hs
  have hl : 3*r/16 < s := by linarith [hs.1]
  have hh : s < 5*r/16 := by linarith [hs.2]
  have hstrip (u : ℝ) (hu : u ∈ Icc (-(r/8)) (r/8)) : s+u ∈ Ioo 0 r := by
    constructor <;> linarith [hu.1,hu.2]
  refine ⟨s,⟨hl,hh⟩,abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩,?_,hstrip,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨n,rfl⟩ hn
    exact hgood ⟨(n,s),⟨⟨trivial,by constructor <;> linarith⟩,hn⟩,rfl⟩
  · exact fun p hp => hin ⟨trivial,hstrip _ hp.2⟩
  · intro p hp q hq he
    have e : (p.1,s+p.2) = (q.1,s+q.2) :=
      hemb ⟨trivial,hstrip _ hp.2⟩ ⟨trivial,hstrip _ hq.2⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext h₁ (add_left_cancel h₂)

open Geometry
open scoped Manifold
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- For the actual inward unit normal, the chosen spin-free parallel face
is regular and has curvature radius at least eleven sixteenths of the
starting radius. Only the selected material face participates. -/
theorem exists_regular_interior_gluing_seam (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (face : Set N) (A sites : Set (Ambient d)) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hc : f.CurvatureBound normal r) (hsites : sites.Countable)
    (hemb : InjOn (fun p : face × ℝ => f.normalOffset normal p.2 p.1)
      (univ ×ˢ Ioo 0 r))
    (hin : MapsTo (fun p : face × ℝ => f.normalOffset normal p.2 p.1)
      (univ ×ˢ Ioo 0 r) A) :
    ∃ s ∈ Ioo (3*r/16) (5*r/16), |s-r/4| < ε ∧
      Disjoint (range (fun n : face => f.normalOffset normal s n)) sites ∧
      (∀ x : N, Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (f.normalOffset normal s) x)) ∧
      (∀ x : N, ∀ v : TangentSpace (𝓡 (d-1)) x, (11*r/16) * ‖normal.derivative x v‖ ≤
        ‖f.normalOffsetDerivative normal s x v‖) ∧
      MapsTo (fun p : face × ℝ => f.normalOffset normal (s+p.2) p.1)
        (univ ×ˢ Icc (-(r/8)) (r/8)) A ∧
      InjOn (fun p : face × ℝ => f.normalOffset normal (s+p.2) p.1)
        (univ ×ˢ Icc (-(r/8)) (r/8)) := by
  obtain ⟨s,hs,he,hfree,_,hinj,hstrip⟩ := exists_interior_gluing_seam hr hε _ A sites hsites hemb hin
  have ha : |s| = s := abs_of_pos (by linarith [hs.1])
  refine ⟨s,hs,he,hfree,hc.normalOffset_differential_injective (by rw [ha]; linarith [hs.2]),?_,hinj,hstrip⟩
  intro x v
  apply le_trans _ (hc.normalOffset_curvature_estimate s x v)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [ha]
  linarith [hs.2]

end ExtendibilityPaper.SectionNine
