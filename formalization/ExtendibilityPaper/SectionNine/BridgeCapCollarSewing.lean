import ExtendibilityPaper.SectionNine.BridgeCapPrescribedCollarChart
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

/-! Transplant a change of collar coordinates back to the filled cap. A
compactly supported change fixing the zero section preserves the material
ball. This gives a single ambient map on the cap, also on the prescribed
collar where it joins the handle. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)

private theorem positive_side (D : P ≃ₘ[ℝ] P) {K : Set P} (ck : IsCompact K)
    (outside : ∀ p∉K, D p=p) (plane : ∀ x, D (0,x)=(0,x))
    (p : P) (hp : 0<p.1) : 0<(D p).1 := by
  obtain ⟨M,bound⟩ := ck.bddAbove_image continuous_fst.continuousOn
  let T := max p.1 M + 1
  have ltT : p.1<T := by dsimp [T]; linarith [le_max_left p.1 M]
  have fixed : D (T,p.2)=(T,p.2) := outside _ (fun h => by
    have b := bound (mem_image_of_mem Prod.fst h)
    change T ≤ M at b
    dsimp [T] at b; linarith [le_max_right p.1 M])
  by_contra! neg
  let F (t : ℝ) := (D (t,p.2)).1
  have cF : Continuous F := (D.continuous.comp (continuous_id.prodMk continuous_const)).fst
  obtain ⟨u,hu,hit⟩ := intermediate_value_Icc ltT.le cF.continuousOn
    (show (0:ℝ)∈Icc (F p.1) (F T) from ⟨neg,by dsimp [F]; rw [fixed]; exact (hp.trans ltT).le⟩)
  have same : D (u,p.2)=D (0,(D (u,p.2)).2) := by rw [plane]; exact Prod.ext hit rfl
  have zero : u=0 := congrArg Prod.fst (D.injective same)
  linarith [hu.1]

/-- Extending a coordinate correction in the chart of the second collar
leaves the whole unit disk invariant and agrees with the required correction
on the given neighborhood. -/
theorem sew_supported_collar_germ (a b : OpenPartialHomeomorph P V)
    (sb : ContDiffOn ℝ ∞ b b.source) (sib : ContDiffOn ℝ ∞ b.symm b.target)
    (side : ∀ p∈b.source, ‖b p‖<1 ↔ 0<p.1)
    (D : P ≃ₘ[ℝ] P) {K : Set P} (ck : IsCompact K) (inside : K⊆b.source)
    (outside : ∀ p∉K, D p=p) (plane : ∀ x, D (0,x)=(0,x))
    {U : Set P} (useB : U⊆b.source) (same : ∀ p∈U, b (D p)=a p) :
    ∃ F : V ≃ₘ[ℝ] V, F '' closedBall 0 1=closedBall 0 1 ∧
      (∀ z∉b '' K, F z=z) ∧ ∀ p∈U, F (a p)=b p := by
  have fixInv (p : P) (hp : p∉K) : D.symm p=p := by
    apply D.injective
    change D (D.symm p)=D p
    rw [D.apply_symm_apply,outside p hp]
  have planeInv (x : E) : D.symm (0,x)=(0,x) := by
    apply D.injective
    change D (D.symm (0,x))=D (0,x)
    rw [D.apply_symm_apply,plane]
  have iffSide (p : P) : 0<(D.symm p).1 ↔ 0<p.1 := by
    constructor
    · intro pos
      simpa only [D.apply_symm_apply] using positive_side D ck outside plane (D.symm p) pos
    exact positive_side D.symm ck fixInv planeInv p
  let F := SmoothChartSupportedMotion.ambientDiffeomorph b D.symm ck inside fixInv sb sib
  have fixed (y : V) (hy : y∉b '' K) : F y=y :=
    SmoothChartSupportedMotion.ambientDiffeomorph_fixed b D.symm ck inside fixInv sb sib hy
  have onChart {q : P} (hq : q∈b.source) : F (b q)=b (D.symm q) :=
    SmoothChartSupportedMotion.ambientDiffeomorph_apply b D.symm ck inside fixInv sb sib hq
  have openBall (z : V) : F z ∈ ball 0 1 ↔ z∈ball 0 1 := by
    by_cases here : z∈b.target
    · let q := b.symm z
      have hq : q∈b.source := b.map_target here
      have invq : D.symm q∈b.source := (SmoothChartSupportedMotion.source_mem_iff b D.symm inside fixInv q).mpr hq
      have back : b q=z := b.right_inv here
      rw [←back,onChart hq,mem_ball_zero_iff,mem_ball_zero_iff,side _ invq,side _ hq,iffSide]
    · rw [fixed z (fun ⟨x,hx,h⟩ => here (h ▸ b.map_source (inside hx)))]
  have move : F '' ball 0 1=ball 0 1 := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact (openBall z).mpr hz
    · intro hy
      exact ⟨F.symm y,(openBall _).mp ((F.apply_symm_apply y).symm ▸ hy),F.apply_symm_apply _⟩
  refine ⟨F,?_,fixed,?_⟩
  · rw [←closure_ball (0:V) one_ne_zero]
    change F.toHomeomorph '' closure _=_
    rw [F.toHomeomorph.image_closure]
    exact congrArg closure move
  · intro p hp
    rw [←same p hp,onChart ((SmoothChartSupportedMotion.source_mem_iff b D inside outside p).mpr (useB hp)),
      D.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
