import ExtendibilityPaper.Geometry.SmoothedRoundedLensComparison
import ExtendibilityPaper.Geometry.GraphLensBoundedComponent

/-! # The literal raw graph interior, closure and sheet frontier

An explicit horizontal coordinate change and vertical rescaling reduce the
actual raw heights to the already proved graph-lens topology. No degree or
separation theorem is assumed, and zero horizontal dimension is retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped NNReal
namespace ExtendibilityPaper.Geometry
open MicroRecipe
variable {d : ℕ} {f g : Ambient d → Ambient d × ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- Strict inequalities over the literal original open base body. -/
def rawGraphInterior : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | p.fst∈diskSheetBase f '' ball (0:Ambient d) 1 ∧
    diskSheetGraphHeight f hf p.fst<p.snd ∧ p.snd<diskSheetGraphHeight g hg p.fst}

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)

private theorem scaledHeight_lipschitz (h : Ambient d → ℝ) (hh : LipschitzWith 1 h) :
    LipschitzWith (1/2) (fun x => h (diskSheetBaseHomeomorph f hf x)/4) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hbase := ((diskSheetBase_lipschitz_deviation hf).add LipschitzWith.id).dist_le_mul x y
  change dist ((diskSheetBase f x-x)+x) ((diskSheetBase f y-y)+y) ≤ _ at hbase
  simp only [sub_add_cancel] at hbase
  have hheight := hh.dist_le_mul (diskSheetBaseHomeomorph f hf x) (diskSheetBaseHomeomorph f hf y)
  change dist (diskSheetBase f x) (diskSheetBase f y) ≤ _ at hbase
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat] at hbase hheight ⊢
  rw [Real.dist_eq, ← sub_div, abs_div]
  rw [Real.dist_eq] at hheight
  norm_num at hheight ⊢
  linarith [dist_nonneg (x:=x) (y:=y)]

/-- Auxiliary literal graph coordinates, with vertical scaling only to use
the existing half-Lipschitz graph-lens API. -/
def rawCoordinateLens : GraphLens (Ambient d) where
  lower x := diskSheetGraphHeight f hf (diskSheetBaseHomeomorph f hf x)/4
  upper x := diskSheetGraphHeight g hg (diskSheetBaseHomeomorph f hf x)/4
  lower_lipschitz := scaledHeight_lipschitz hf _ (diskSheetGraphHeight_lipschitz f hf)
  upper_lipschitz := scaledHeight_lipschitz hf _ (diskSheetGraphHeight_lipschitz g hg)
  boundary_eq x hx := by
    congr 1
    apply diskSheetGraphHeight_eq_outside hf hg hfg
    rintro ⟨y,hy,he⟩
    have he' := (diskSheetBaseHomeomorph f hf).injective he
    subst y
    simp only [mem_ball,dist_zero_right,hx,lt_self_iff_false] at hy
  interior_lt x hx := div_lt_div_of_pos_right
    (horder _ ⟨x,mem_ball_zero_iff.mpr hx,rfl⟩) (by norm_num)

def rawCoordinateHomeomorph : (Ambient d × ℝ) ≃ₜ WithLp 2 (Ambient d × ℝ) :=
  ((diskSheetBaseHomeomorph f hf).prodCongr
    (Homeomorph.mulLeft₀ (4:ℝ) (by norm_num))).trans
      (WithLp.homeomorphProd 2 (Ambient d) ℝ).symm

@[simp] theorem rawCoordinateHomeomorph_apply (p : Ambient d × ℝ) :
    rawCoordinateHomeomorph hf p = WithLp.toLp 2 (diskSheetBase f p.1,4*p.2) := rfl

theorem rawCoordinateHomeomorph_interior :
    rawCoordinateHomeomorph hf '' (rawCoordinateLens hf hg hfg horder).interior =
      rawGraphInterior hf hg := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hl,hu⟩,rfl⟩
    refine ⟨⟨x,mem_ball_zero_iff.mpr hx,rfl⟩,?_,?_⟩
    · change diskSheetGraphHeight f hf (diskSheetBase f x)<4*y
      change diskSheetGraphHeight f hf (diskSheetBase f x)/4<y at hl
      linarith
    · change 4*y<diskSheetGraphHeight g hg (diskSheetBase f x)
      change y<diskSheetGraphHeight g hg (diskSheetBase f x)/4 at hu
      linarith
  · rintro ⟨⟨x,hx,hxp⟩,hl,hu⟩
    refine ⟨(x,p.snd/4),⟨mem_ball_zero_iff.mp hx,?_,?_⟩,?_⟩
    · change diskSheetGraphHeight f hf (diskSheetBase f x)/4<p.snd/4
      rw [hxp]
      linarith
    · change p.snd/4<diskSheetGraphHeight g hg (diskSheetBase f x)/4
      rw [hxp]
      linarith
    · apply WithLp.ofLp_injective
      change (diskSheetBase f x,4*(p.snd/4))=(p.fst,p.snd)
      rw [hxp]
      congr 1; ring

theorem rawCoordinateHomeomorph_closedLens :
    rawCoordinateHomeomorph hf '' (rawCoordinateLens hf hg hfg horder).closedLens =
      rawGraphLens hf hg := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hl,hu⟩,rfl⟩
    refine ⟨⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩,?_,?_⟩
    · change diskSheetGraphHeight f hf (diskSheetBase f x)≤4*y
      change diskSheetGraphHeight f hf (diskSheetBase f x)/4≤y at hl
      linarith
    · change 4*y≤diskSheetGraphHeight g hg (diskSheetBase f x)
      change y≤diskSheetGraphHeight g hg (diskSheetBase f x)/4 at hu
      linarith
  · rintro ⟨⟨x,hx,hxp⟩,hl,hu⟩
    refine ⟨(x,p.snd/4),⟨mem_closedBall_zero_iff.mp hx,?_,?_⟩,?_⟩
    · change diskSheetGraphHeight f hf (diskSheetBase f x)/4≤p.snd/4
      rw [hxp]
      linarith
    · change p.snd/4≤diskSheetGraphHeight g hg (diskSheetBase f x)/4
      rw [hxp]
      linarith
    · apply WithLp.ofLp_injective
      change (diskSheetBase f x,4*(p.snd/4))=(p.fst,p.snd)
      rw [hxp]
      congr 1; ring

theorem rawCoordinateHomeomorph_sheets :
    rawCoordinateHomeomorph hf '' ((rawCoordinateLens hf hg hfg horder).lowerSheet ∪
      (rawCoordinateLens hf hg hfg horder).upperSheet) =
      WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1) := by
  rw [diskSheet_image_eq_graph f hf,diskSheet_image_eq_graph g hg,
    ← diskSheetBaseHomeomorph_image_closedBall_eq hf hg hfg]
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,(⟨hx,hy⟩|⟨hx,hy⟩),rfl⟩
    · refine ⟨(diskSheetBase f x,4*y),Or.inl ⟨⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩,?_⟩,rfl⟩
      change y=diskSheetGraphHeight f hf (diskSheetBase f x)/4 at hy
      linarith
    · refine ⟨(diskSheetBase f x,4*y),Or.inr ⟨⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩,?_⟩,rfl⟩
      change y=diskSheetGraphHeight g hg (diskSheetBase f x)/4 at hy
      linarith
  · rintro ⟨⟨z,y⟩,(⟨⟨x,hx,hxz⟩,hy⟩|⟨⟨x,hx,hxz⟩,hy⟩),rfl⟩
    · refine ⟨(x,y/4),Or.inl ⟨mem_closedBall_zero_iff.mp hx,?_⟩,?_⟩
      · change y/4=diskSheetGraphHeight f hf (diskSheetBase f x)/4
        rw [show diskSheetBase f x=z from hxz, ← hy]
      · change WithLp.toLp 2 (diskSheetBase f x,4*(y/4))=WithLp.toLp 2 (z,y)
        rw [show diskSheetBase f x=z from hxz]
        congr 2; ring
    · refine ⟨(x,y/4),Or.inr ⟨mem_closedBall_zero_iff.mp hx,?_⟩,?_⟩
      · change y/4=diskSheetGraphHeight g hg (diskSheetBase f x)/4
        rw [show diskSheetBase f x=z from hxz, ← hy]
      · change WithLp.toLp 2 (diskSheetBase f x,4*(y/4))=WithLp.toLp 2 (z,y)
        rw [show diskSheetBase f x=z from hxz]
        congr 2; ring

theorem rawGraphInterior_isOpen : IsOpen (rawGraphInterior hf hg) :=
  (((diskSheetBaseHomeomorph f hf).isOpenMap _ isOpen_ball).preimage (by fun_prop)).inter
    ((isOpen_lt ((diskSheetGraphHeight_lipschitz f hf).continuous.comp (by fun_prop))
      (by fun_prop)).inter
      (isOpen_lt (by fun_prop) ((diskSheetGraphHeight_lipschitz g hg).continuous.comp (by fun_prop))))

include hfg horder

theorem rawGraphInterior_closure : closure (rawGraphInterior hf hg)=rawGraphLens hf hg := by
  rw [← rawCoordinateHomeomorph_interior hf hg hfg horder,
    ← Homeomorph.image_closure, GraphLens.closure_interior,
    rawCoordinateHomeomorph_closedLens]

theorem rawGraphInterior_frontier : frontier (rawGraphInterior hf hg)=
    WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1) := by
  rw [← rawCoordinateHomeomorph_interior hf hg hfg horder,
    ← Homeomorph.image_frontier, GraphLens.frontier_interior, rawCoordinateHomeomorph_sheets]

theorem rawGraphLens_isCompact : IsCompact (rawGraphLens hf hg) := by
  rw [← rawCoordinateHomeomorph_closedLens hf hg hfg horder]
  exact (rawCoordinateLens hf hg hfg horder).isCompact_closedLens.image
    (rawCoordinateHomeomorph hf).continuous

/-- The filled raw set has exactly the strict raw interior. In particular,
neither sheet nor the collapsed rim gains an ambient interior point. -/
theorem rawGraphLens_interior : interior (rawGraphLens hf hg)=rawGraphInterior hf hg := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hlow : WithLp.toLp 2 (p.fst,p.snd-ε/2) ∈ rawGraphLens hf hg := by
      apply hball
      change dist (WithLp.toLp 2 (p.fst,p.snd-ε/2)) (WithLp.toLp 2 (p.fst,p.snd))<ε
      rw [dist_eq_norm,← WithLp.toLp_sub,Prod.mk_sub_mk,sub_self,WithLp.norm_toLp_snd,Real.norm_eq_abs]
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hupp : WithLp.toLp 2 (p.fst,p.snd+ε/2) ∈ rawGraphLens hf hg := by
      apply hball
      change dist (WithLp.toLp 2 (p.fst,p.snd+ε/2)) (WithLp.toLp 2 (p.fst,p.snd))<ε
      rw [dist_eq_norm,← WithLp.toLp_sub,Prod.mk_sub_mk,sub_self,WithLp.norm_toLp_snd,Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hl : diskSheetGraphHeight f hf p.fst<p.snd := by
      have hh := hlow.2.1
      change diskSheetGraphHeight f hf p.fst≤p.snd-ε/2 at hh
      linarith
    have hu : p.snd<diskSheetGraphHeight g hg p.fst := by
      have hh := hupp.2.2
      change p.snd+ε/2≤diskSheetGraphHeight g hg p.fst at hh
      linarith
    refine ⟨?_,hl,hu⟩
    by_contra hn
    have he := diskSheetGraphHeight_eq_outside hf hg hfg hn
    linarith
  · rw [← rawGraphInterior_closure hf hg hfg horder]
    exact interior_maximal subset_closure (rawGraphInterior_isOpen hf hg)

theorem rawGraphLens_frontier : frontier (rawGraphLens hf hg)=
    WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1) := by
  rw [← rawGraphInterior_frontier hf hg hfg horder]
  rw [frontier,frontier,(rawGraphLens_isCompact hf hg hfg horder).isClosed.closure_eq,
    rawGraphLens_interior hf hg hfg horder,rawGraphInterior_closure hf hg hfg horder,
    (rawGraphInterior_isOpen hf hg).interior_eq]

/-- An exact bounded-component description, derived from the explicit graph
coordinates. It carries no integer degree or linking-number assertion. -/
theorem rawGraphInterior_eq_bounded_component_locus : rawGraphInterior hf hg =
    {p | p∉WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1) ∧
      Bornology.IsBounded (connectedComponentIn
        (WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1))ᶜ p)} := by
  have hs : rawCoordinateHomeomorph hf '' range
      (graphSphereMap (rawCoordinateLens hf hg hfg horder).lower
        (rawCoordinateLens hf hg hfg horder).upper) =
      WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1) := by
    rw [range_graphSphereMap (rawCoordinateLens hf hg hfg horder).boundary_eq]
    exact rawCoordinateHomeomorph_sheets hf hg hfg horder
  rw [← rawCoordinateHomeomorph_interior hf hg hfg horder,
    GraphLens.image_interior_eq_bounded_component_locus,hs]

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.rawGraphInterior,
      ``ExtendibilityPaper.Geometry.rawCoordinateLens,
      ``ExtendibilityPaper.Geometry.rawCoordinateHomeomorph,
      ``ExtendibilityPaper.Geometry.rawCoordinateHomeomorph_interior,
      ``ExtendibilityPaper.Geometry.rawCoordinateHomeomorph_closedLens,
      ``ExtendibilityPaper.Geometry.rawCoordinateHomeomorph_sheets,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_isOpen,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_closure,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_frontier,
      ``ExtendibilityPaper.Geometry.rawGraphLens_isCompact,
      ``ExtendibilityPaper.Geometry.rawGraphLens_interior,
      ``ExtendibilityPaper.Geometry.rawGraphLens_frontier,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_eq_bounded_component_locus] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
