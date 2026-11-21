import ExtendibilityPaper.SectionNine.BridgeCapBoundaryExtension
import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic
import ExtendibilityPaper.Geometry.SmoothDiskEmbedding

/-! An attaching disk on the sphere always fits in a single stereographic
chart. Its omission of a pole follows from Brouwer's fixed-point theorem. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- An embedded closed disk omits a point of the sphere. -/
theorem attaching_disk_omits_point (f : RoundBall.Source m → RoundBall.Boundary (m+1))
    (hf : Continuous f) (inj : Injective f) : ∃ p, p ∉ range f := by
  classical
  by_contra! onto
  let D := RoundBall.Source m
  let B := RoundBall.Boundary (m+1)
  let H : D ≃ₜ B := (Equiv.ofBijective f ⟨inj,onto⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  let g (x : D) := H.symm (-(H x))
  have cg : Continuous g := H.symm.continuous.comp H.continuous.neg
  let k (x : Ambient m) : Ambient m := if h : x ∈ closedBall 0 1 then (g ⟨x,h⟩).val else 0
  have agree (x : D) : k x=(g x).val := by
    dsimp only [k]; rw [dite_eq_left (show (x:Ambient m) ∈ closedBall 0 1 from x.property)]
  have ck : ContinuousOn k (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp cg).congr (fun x => (agree x).symm)
  obtain ⟨x,hx,eq⟩ := MicroRecipe.brouwer_closedBall ck (fun x hx => by
    rw [agree ⟨x,hx⟩]; exact (g ⟨x,hx⟩).property)
  let z : D := ⟨x,hx⟩
  have fixed : g z=z := Subtype.ext ((agree z).symm.trans eq)
  have neg : -(H z) = H z := (H.apply_symm_apply _).symm.trans (congrArg H fixed)
  have hn := mem_sphere_zero_iff_norm.mp (H z).property
  have hv : -(H z).val = (H z).val := congrArg Subtype.val neg
  have zero : (H z).val = 0 := by
    have h : (2:ℝ) • (H z).val=0 := by rw [two_smul]; exact (congrArg (fun w => w+(H z).val) hv).symm.trans (neg_add_cancel _)
    simpa using h
  simp [zero] at hn

/-- The disk and its parameterization lift to a smooth filled disk in
Euclidean coordinates for one chart of the boundary sphere. -/
theorem attaching_disk_chart
    (f : RoundBall.Source m → RoundBall.Boundary (m+1))
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ (e : OpenPartialHomeomorph (RoundBall.Boundary (m+1)) (Ambient m)) (D : SmoothDiskEmbedding m),
      (∃ n, e=chartAt (Ambient m) n) ∧ e.target=univ ∧ range f ⊆ e.source ∧ ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target ∧ ∀ x, D.map x=e (f x) := by
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  obtain ⟨p,missing⟩ := attaching_disk_omits_point f smooth.continuous inj
  let e := chartAt (Ambient m) (-p)
  have src : e.source={p}ᶜ := by
    change (stereographic' m (- -p)).source=_
    rw [neg_neg,stereographic'_source]
  have tgt : e.target=univ := stereographic'_target _
  have inside : range f ⊆ e.source := by
    rw [src]; rintro _ ⟨x,rfl⟩ h; exact missing ⟨x,(mem_singleton_iff.mp h)⟩
  have se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source := contMDiffOn_chart
  have si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target := contMDiffOn_chart_symm
  have h (x) : f x ∈ e.source := inside ⟨x,rfl⟩
  have sm := se.comp_contMDiff smooth h
  let D : SmoothDiskEmbedding m := {
    map := ⟨e ∘ f,sm⟩
    injective := fun x y eq => inj (e.injOn (h x) (h y) eq)
    differential_injective := by
      intro x
      have eq : e.symm ∘ (e ∘ f)=f := funext (fun y => e.left_inv (h y))
      have reg := regular x
      rw [←eq,mfderiv_comp x ((si.contMDiffAt (e.open_target.mem_nhds (e.map_source (h x)))).mdifferentiableAt (by simp))
        (sm.mdifferentiableAt (by simp))] at reg
      exact fun v w hv => reg (congrArg (mfderiv (𝓡 m) (𝓡 m) e.symm _) hv) }
  exact ⟨e,D,⟨-p,rfl⟩,tgt,inside,se,si,fun _ => rfl⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
