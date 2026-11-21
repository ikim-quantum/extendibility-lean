import ExtendibilityPaper.SectionNine.BridgeShellRimIsotopy
import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth

/-! # An inward motion on the whole material bridge

A smooth isotopy of the signed normal cylinder whose support is strictly
inside the collar and which moves the zero section inward extends over the
whole source. The negative-depth part embeds back into the original
material. Points outside the moving band are fixed. -/
noncomputable section
set_option quotPrecheck false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
local notation "Cyl" => (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)
local notation "Half" => (𝓡 (d-1)).prod (𝓡∂ 1)
variable {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- Signed collar motions used on the source. Negative signed depth is
inward. A diffeomorphism on the entire cylinder allows local regularity
to be tested even at a material boundary point. -/
structure InwardCollarMotion (N : Type*) [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] (a : ℝ) where
  map : ℝ → Diffeomorph Cyl Cyl (N×ℝ) (N×ℝ) ∞
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => map z.1 z.2)
  inward : ∀ t z, (map t z).2 ≤ z.2
  fixed : ∀ t (z : N×ℝ), a≤|z.2| → map t z=z

namespace InwardCollarMotion
variable {a : ℝ} (T : InwardCollarMotion (d:=d) N a)

def signed (q : N×EuclideanHalfSpace 1) : N×ℝ := (q.1,-ImmersedRegion.collarParameter q)

theorem smooth_signed : ContMDiff Half Cyl ∞ (signed (N:=N)) := by
  have h : ContMDiff Half 𝓘(ℝ,ℝ) ∞ (ImmersedRegion.collarParameter (N:=N)) :=
    ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp (𝓡∂ 1).contMDiff).comp contMDiff_snd
  exact contMDiff_fst.prodMk h.neg

def param (t : ℝ) (q : N×EuclideanHalfSpace 1) : N×EuclideanHalfSpace 1 :=
  ((T.map t (signed q)).1,inwardHalf (-(T.map t (signed q)).2))

theorem param_depth (t : ℝ) (q : N×EuclideanHalfSpace 1) :
    ImmersedRegion.collarParameter (T.param t q) = -(T.map t (signed q)).2 := by
  change max 0 _=_
  apply max_eq_right
  exact neg_nonneg.mpr ((T.inward t _).trans (neg_nonpos.mpr (ImmersedRegion.collarParameter_nonneg q)))

theorem signed_param (t : ℝ) (q : N×EuclideanHalfSpace 1) :
    signed (T.param t q) = T.map t (signed q) := by
  exact Prod.ext rfl (by change -ImmersedRegion.collarParameter _=_; rw [T.param_depth,neg_neg])

theorem signed_injective : Injective (signed (N:=N)) := by
  intro x y eq
  refine Prod.ext (show x.1=y.1 from congrArg (Prod.fst : N × ℝ → N) eq) ?_
  have he : -ImmersedRegion.collarParameter x = -ImmersedRegion.collarParameter y := congrArg Prod.snd eq
  calc x.2 = inwardHalf (ImmersedRegion.collarParameter x) := (inwardHalf_of_half _).symm
       _ = inwardHalf (ImmersedRegion.collarParameter y) := congrArg _ (neg_inj.mp he)
       _ = y.2 := inwardHalf_of_half _

theorem param_injective (t : ℝ) : Injective (T.param t) :=
  fun x y eq => signed_injective ((T.map t).injective ((T.signed_param t x).symm.trans
    ((congrArg signed eq).trans (T.signed_param t y))))

theorem smooth_param :
    ContMDiff (𝓘(ℝ,ℝ).prod Half) Half ∞ (fun z : ℝ × (N×EuclideanHalfSpace 1) => T.param z.1 z.2) := by
  have pair : ContMDiff (𝓘(ℝ,ℝ).prod Half) (𝓘(ℝ,ℝ).prod Cyl) ∞
      (fun z : ℝ × (N×EuclideanHalfSpace 1) => (z.1,signed z.2)) :=
    contMDiff_fst.prodMk (smooth_signed.comp contMDiff_snd)
  have action := T.smooth.comp pair
  apply (contMDiff_fst.comp action).prodMk
  apply contMDiffOn_univ.mp
  apply InwardSmooth.contMDiffOn_inwardHalf.comp ((contMDiff_snd.comp action).neg.contMDiffOn)
  exact fun z _ => neg_nonneg.mpr ((T.inward z.1 _).trans (neg_nonpos.mpr (ImmersedRegion.collarParameter_nonneg z.2)))

theorem param_fixed (t : ℝ) {q : N×EuclideanHalfSpace 1} (h : a≤ImmersedRegion.collarParameter q) :
    T.param t q=q := by
  apply signed_injective
  rw [T.signed_param]
  exact T.fixed t _ (by simpa only [signed,abs_neg,abs_of_nonneg (ImmersedRegion.collarParameter_nonneg q)] using h)

theorem param_mem_source (haR : a<R) (t : ℝ) {q : N×EuclideanHalfSpace 1}
    (hq : q∈p.collar.chart.source) : T.param t q ∈ p.collar.chart.source := by
  rw [p.collar.source_eq] at hq ⊢
  change ImmersedRegion.collarParameter q<R at hq
  change ImmersedRegion.collarParameter (T.param t q)<R
  by_contra h
  have deep : a≤ImmersedRegion.collarParameter (T.param t q) := haR.le.trans (not_lt.mp h)
  have eq := T.param_injective t (T.param_fixed t deep)
  rw [eq] at h
  exact h hq

open Classical in
/-- Extend by the identity beyond the actual material collar chart. -/
def push (t : ℝ) (x : M) : M :=
  if x∈p.collar.chart.target then p.collar.chart (T.param t (p.collar.chart.symm x)) else x

theorem push_at_chart (t : ℝ) {q : N×EuclideanHalfSpace 1} (hq : q∈p.collar.chart.source) :
    T.push p t (p.collar.chart q)=p.collar.chart (T.param t q) := by
  simp only [push,if_pos (p.collar.chart.map_source hq),p.collar.chart.left_inv hq]

theorem push_off (t : ℝ) {x : M} (hx : x∉p.collar.chart.target) : T.push p t x=x := by
  simp only [push,if_neg hx]

theorem push_mem_iff (haR : a<R) (t : ℝ) (x : M) :
    T.push p t x∈p.collar.chart.target ↔ x∈p.collar.chart.target := by
  by_cases hx : x∈p.collar.chart.target
  · rw [push,if_pos hx]
    exact iff_of_true (p.collar.chart.map_source (T.param_mem_source p haR t (p.collar.chart.map_target hx))) hx
  · rw [T.push_off p t hx]

theorem push_injective (haR : a<R) (t : ℝ) : Injective (T.push p t) := by
  intro x y eq
  by_cases hx : x∈p.collar.chart.target
  · have hy := (T.push_mem_iff p haR t y).mp (eq ▸ (T.push_mem_iff p haR t x).mpr hx)
    have h := congrArg p.collar.chart.symm eq
    simp only [push,if_pos hx,if_pos hy,p.collar.chart.left_inv
      (T.param_mem_source p haR t (p.collar.chart.map_target hx)),p.collar.chart.left_inv
      (T.param_mem_source p haR t (p.collar.chart.map_target hy))] at h
    exact p.collar.chart.symm.injOn hx hy (T.param_injective t h)
  · have hy : y∉p.collar.chart.target := fun hy => hx ((T.push_mem_iff p haR t x).mp
        (eq.symm ▸ (T.push_mem_iff p haR t y).mpr hy))
    rwa [T.push_off p t hx,T.push_off p t hy] at eq

end InwardCollarMotion
end ExtendibilityPaper.SectionNine.BridgeSpine
