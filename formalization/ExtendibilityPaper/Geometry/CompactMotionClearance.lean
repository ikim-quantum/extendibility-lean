import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# A common clearance for a compact family of ambient motions

Two disjoint compact source sets remain separated by one positive physical
distance throughout a compact, jointly continuous family of injective maps.
In particular their closed metric buffers remain disjoint.  No bound on the
derivatives or inverses of the motions, and no proposed buffer certificate,
is an input.  Empty parameter and source sets are included.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.CompactMotion

variable {P E F : Type*} [TopologicalSpace P] [TopologicalSpace E]
  [MetricSpace F] {T : Set P} {K H : Set E}

/-- Compactness upgrades pointwise separation under the actual motions to
one strict physical distance, uniformly in both source points and time. -/
theorem exists_uniform_distance (hT : IsCompact T) (hK : IsCompact K)
    (hH : IsCompact H) (hKH : Disjoint K H) (f : P → E → F)
    (hf : Continuous (fun p : P × E => f p.1 p.2))
    (hinj : ∀ p ∈ T, Function.Injective (f p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T, ∀ x ∈ K, ∀ y ∈ H,
      δ < dist (f p x) (f p y) := by
  let V : Set ((P × E × E) × ℝ) :=
    {z | z.2 < dist (f z.1.1 z.1.2.1) (f z.1.1 z.1.2.2)}
  have hV : IsOpen V := isOpen_lt continuous_snd
    ((hf.comp (continuous_fst.fst.prodMk continuous_fst.snd.fst)).dist
      (hf.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd)))
  have hzero : (T ×ˢ K ×ˢ H) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨⟨p,x,y⟩,t⟩ ⟨⟨hp,hx,hy⟩,ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    apply dist_pos.mpr
    intro he
    exact disjoint_left.mp hKH hx ((hinj p hp he) ▸ hy)
  obtain ⟨U,W,_,hW,hU,hzeroW,hUW⟩ :=
    generalized_tube_lemma (hT.prod (hK.prod hH)) isCompact_singleton hV hzero
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (hzeroW (mem_singleton 0)))
  refine ⟨r/2,by positivity,?_⟩
  intro p hp x hx y hy
  apply hUW (a := ((p,x,y),r/2))
  refine ⟨hU ⟨hp,hx,hy⟩,hrW ?_⟩
  simp only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<r/2)]
  linarith

/-- Both moving compact sets have disjoint closed buffers of one common
positive radius. This is stronger than avoidance of the moving hole alone. -/
theorem exists_uniform_disjoint_cthickenings (hT : IsCompact T) (hK : IsCompact K)
    (hH : IsCompact H) (hKH : Disjoint K H) (f : P → E → F)
    (hf : Continuous (fun p : P × E => f p.1 p.2))
    (hinj : ∀ p ∈ T, Function.Injective (f p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T,
      Disjoint (cthickening δ (f p '' K)) (cthickening δ (f p '' H)) := by
  obtain ⟨r,hr,hsep⟩ := exists_uniform_distance hT hK hH hKH f hf hinj
  refine ⟨r/3,by positivity,?_⟩
  intro p hp
  have hcont : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  rw [(hK.image hcont).cthickening_eq_biUnion_closedBall (by positivity),
    (hH.image hcont).cthickening_eq_biUnion_closedBall (by positivity)]
  apply disjoint_left.mpr
  intro z hzK hzH
  obtain ⟨_,⟨x,hx,rfl⟩,hzx⟩ := mem_iUnion₂.mp hzK
  obtain ⟨_,⟨y,hy,rfl⟩,hzy⟩ := mem_iUnion₂.mp hzH
  have hdist := dist_triangle (f p x) z (f p y)
  rw [dist_comm (f p x) z] at hdist
  have hxy := hsep p hp x hx y hy
  have hxz := mem_closedBall.mp hzx
  have hyz := mem_closedBall.mp hzy
  linarith

/-- A normal vector need not depend continuously on time or position for
the already uniform physical clearance to protect every short offset. -/
theorem exists_uniform_offset_avoidance
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : IsCompact T) (hK : IsCompact K) (hH : IsCompact H)
    (hKH : Disjoint K H) (f : P → E → F)
    (hf : Continuous (fun p : P × E => f p.1 p.2))
    (hinj : ∀ p ∈ T, Function.Injective (f p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T, ∀ x ∈ K, ∀ v : F, ‖v‖ ≤ 1 →
      ∀ t : ℝ, |t| ≤ δ → f p x + t • v ∉ f p '' H := by
  obtain ⟨δ,hδ,hdis⟩ := exists_uniform_disjoint_cthickenings hT hK hH hKH f hf hinj
  refine ⟨δ,hδ,?_⟩
  intro p hp x hx v hv t ht hm
  apply disjoint_left.mp (hdis p hp) _ (self_subset_cthickening _ hm)
  apply mem_cthickening_of_dist_le (f p x + t • v) (f p x) δ (f p '' K) ⟨x,hx,rfl⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg t) hv).trans ht

open Lean Elab Command in
run_cmd do
  for decl in #[``exists_uniform_distance, ``exists_uniform_disjoint_cthickenings,
      ``exists_uniform_offset_avoidance] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.CompactMotion
