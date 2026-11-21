import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith

/-!
# The actual smooth vertical shear of a scalar graph

A scalar graph is flattened by subtracting its height in each vertical fiber.
The maps below are explicit global inverses, and their exact halfspace images
retain both the strict and the closed side conventions.
-/

noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothGraphShear

variable {E : Type*} [NormedAddCommGroup E]
variable (g : E → ℝ)

/-- Vertical translation by the actual graph height in each horizontal fiber. -/
def map (p : E × ℝ) : E × ℝ := (p.1,p.2+g p.1)

/-- The literal inverse subtracts the same graph height. -/
def inverse (p : E × ℝ) : E × ℝ := (p.1,p.2-g p.1)

omit [NormedAddCommGroup E] in
@[simp] theorem inverse_map (p : E × ℝ) : inverse g (map g p) = p := by
  simp [map,inverse]

omit [NormedAddCommGroup E] in
@[simp] theorem map_inverse (p : E × ℝ) : map g (inverse g p) = p := by
  simp [map,inverse]

theorem continuous_map (hg : Continuous g) : Continuous (map g) :=
  continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

theorem continuous_inverse (hg : Continuous g) : Continuous (inverse g) :=
  continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

/-- The vertical shear is an actual global homeomorphism. -/
def homeomorph (hg : Continuous g) : (E × ℝ) ≃ₜ (E × ℝ) where
  toFun := map g
  invFun := inverse g
  left_inv := inverse_map g
  right_inv := map_inverse g
  continuous_toFun := continuous_map g hg
  continuous_invFun := continuous_inverse g hg

@[simp] theorem homeomorph_apply (hg : Continuous g) (p : E × ℝ) :
    homeomorph g hg p = (p.1,p.2+g p.1) := rfl

@[simp] theorem homeomorph_symm_apply (hg : Continuous g) (p : E × ℝ) :
    (homeomorph g hg).symm p = (p.1,p.2-g p.1) := rfl

theorem contDiff_map [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (map g) :=
  contDiff_fst.prodMk (contDiff_snd.add (hg.comp contDiff_fst))

theorem contDiff_inverse [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (inverse g) :=
  contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))

/-- A genuine global C∞ diffeomorphism; no derivative-invertibility premise is needed. -/
def diffeomorph [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) :
    Diffeomorph 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × ℝ) (E × ℝ) (E × ℝ) ∞ where
  toEquiv := (homeomorph g hg.continuous).toEquiv
  contMDiff_toFun := (contDiff_map g hg).contMDiff
  contMDiff_invFun := (contDiff_inverse g hg).contMDiff

@[simp] theorem diffeomorph_apply [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) (p : E × ℝ) :
    diffeomorph g hg p = (p.1,p.2+g p.1) := rfl

@[simp] theorem diffeomorph_symm_apply [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) (p : E × ℝ) :
    (diffeomorph g hg).symm p = (p.1,p.2-g p.1) := rfl

theorem homeomorph_image_closed_upper (hg : Continuous g) :
    homeomorph g hg '' {p : E × ℝ | 0 ≤ p.2} = {p | g p.1 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change g q.1 ≤ q.2+g q.1
    exact le_add_of_nonneg_left hq
  · intro hp
    refine ⟨inverse g p,?_,map_inverse g p⟩
    change 0 ≤ p.2-g p.1
    exact sub_nonneg.mpr (show g p.1 ≤ p.2 from hp)

theorem homeomorph_image_open_upper (hg : Continuous g) :
    homeomorph g hg '' {p : E × ℝ | 0 < p.2} = {p | g p.1 < p.2} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change g q.1 < q.2+g q.1
    exact lt_add_of_pos_left _ hq
  · intro hp
    refine ⟨inverse g p,?_,map_inverse g p⟩
    change 0 < p.2-g p.1
    exact sub_pos.mpr (show g p.1 < p.2 from hp)

theorem homeomorph_image_closed_lower (hg : Continuous g) :
    homeomorph g hg '' {p : E × ℝ | p.2 ≤ 0} = {p | p.2 ≤ g p.1} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change q.2+g q.1 ≤ g q.1
    exact add_le_of_nonpos_left hq
  · intro hp
    refine ⟨inverse g p,?_,map_inverse g p⟩
    change p.2-g p.1 ≤ 0
    exact sub_nonpos.mpr (show p.2 ≤ g p.1 from hp)

theorem homeomorph_image_open_lower (hg : Continuous g) :
    homeomorph g hg '' {p : E × ℝ | p.2 < 0} = {p | p.2 < g p.1} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change q.2+g q.1 < g q.1
    have hh : q.2 < 0 := hq
    linarith
  · intro hp
    refine ⟨inverse g p,?_,map_inverse g p⟩
    change p.2-g p.1 < 0
    exact sub_neg.mpr (show p.2 < g p.1 from hp)

theorem homeomorph_image_boundary (hg : Continuous g) :
    homeomorph g hg '' {p : E × ℝ | p.2 = 0} = {p | p.2 = g p.1} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change q.2+g q.1 = g q.1
    rw [hq,zero_add]
  · intro hp
    refine ⟨inverse g p,?_,map_inverse g p⟩
    exact sub_eq_zero.mpr hp

/-- The boundary graph retains its literal horizontal parametrization. -/
def graphHomeomorph (hg : Continuous g) : E ≃ₜ {p : E × ℝ | p.2 = g p.1} where
  toFun x := ⟨(x,g x),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.property.symm
  continuous_toFun := (continuous_id.prodMk hg).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

@[simp] theorem graphHomeomorph_apply (hg : Continuous g) (x : E) :
    (graphHomeomorph g hg x).val = (x,g x) := rfl

theorem contDiff_graph [NormedSpace ℝ E] (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => (x,g x)) := contDiff_id.prodMk hg

theorem isClosedEmbedding_graph (hg : Continuous g) :
    Topology.IsClosedEmbedding (fun x => (x,g x)) := by
  refine ⟨_root_.isEmbedding_graph hg,?_⟩
  have he : range (fun x => (x,g x)) = {p : E × ℝ | p.2 = g p.1} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro hp
      exact ⟨p.1,Prod.ext rfl hp.symm⟩
  rw [he]
  exact isClosed_eq continuous_snd (hg.comp continuous_fst)


/-- Exact closed-halfspace parametrization of the literal epigraph. -/
def closedUpperHomeomorph (hg : Continuous g) :
    {p : E × ℝ | 0 ≤ p.2} ≃ₜ {p : E × ℝ | g p.1 ≤ p.2} :=
  ((homeomorph g hg).image {p : E × ℝ | 0 ≤ p.2}).trans
    (Homeomorph.setCongr (homeomorph_image_closed_upper g hg))

@[simp] theorem closedUpperHomeomorph_apply (hg : Continuous g) (p : {p : E × ℝ | 0 ≤ p.2}) :
    (closedUpperHomeomorph g hg p).val = (p.val.1,p.val.2+g p.val.1) := rfl

private theorem interior_standard_upper :
    interior {p : E × ℝ | 0 ≤ p.2} = {p | 0 < p.2} := by
  have he : {p : E × ℝ | 0 ≤ p.2} = (univ : Set E) ×ˢ Ici (0 : ℝ) := by ext; simp
  rw [he,interior_prod_eq,interior_univ,interior_Ici]
  ext
  simp

private theorem closure_standard_open_upper :
    closure {p : E × ℝ | 0 < p.2} = {p | 0 ≤ p.2} := by
  have he : {p : E × ℝ | 0 < p.2} = (univ : Set E) ×ˢ Ioi (0 : ℝ) := by ext; simp
  rw [he,closure_prod_eq,closure_univ,closure_Ioi]
  ext
  simp

private theorem frontier_standard_upper :
    frontier {p : E × ℝ | 0 ≤ p.2} = {p | p.2 = 0} := by
  rw [frontier,(isClosed_le continuous_const continuous_snd).closure_eq,interior_standard_upper]
  ext p
  simp only [mem_sdiff,mem_ofPred_eq,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.symm.le,h.le⟩⟩

/-- The interior of the closed epigraph is exactly its strict upper side. -/
theorem interior_closed_upper (hg : Continuous g) :
    interior {p : E × ℝ | g p.1 ≤ p.2} = {p | g p.1 < p.2} := by
  rw [← homeomorph_image_closed_upper g hg,← (homeomorph g hg).image_interior,
    interior_standard_upper,homeomorph_image_open_upper]

/-- The strict upper side is dense in the literal closed epigraph. -/
theorem closure_open_upper (hg : Continuous g) :
    closure {p : E × ℝ | g p.1 < p.2} = {p | g p.1 ≤ p.2} := by
  rw [← homeomorph_image_open_upper g hg,← (homeomorph g hg).image_closure,
    closure_standard_open_upper,homeomorph_image_closed_upper]

/-- The physical frontier is precisely the actual graph, without an assumed boundary certificate. -/
theorem frontier_closed_upper (hg : Continuous g) :
    frontier {p : E × ℝ | g p.1 ≤ p.2} = {p | p.2 = g p.1} := by
  rw [← homeomorph_image_closed_upper g hg,← (homeomorph g hg).image_frontier,
    frontier_standard_upper,homeomorph_image_boundary]

end ExtendibilityPaper.Geometry.SmoothGraphShear

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.contDiff_map,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.contDiff_inverse,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph_image_closed_upper,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph_image_open_upper,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph_image_closed_lower,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph_image_open_lower,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.homeomorph_image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.graphHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.contDiff_graph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.isClosedEmbedding_graph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.closedUpperHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.interior_closed_upper,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.closure_open_upper,
      ``ExtendibilityPaper.Geometry.SmoothGraphShear.frontier_closed_upper] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
