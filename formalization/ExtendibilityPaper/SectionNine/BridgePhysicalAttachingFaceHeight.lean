import ExtendibilityPaper.SectionNine.BridgeAttachingFaceRadialLevels
import ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient
import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramPrinted

/-! The signed radial coordinate for a smooth attaching disk on a physical
inner sphere. It extends smoothly to the entire ambient space, including
the center of the filling. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- Lift an independently parametrized smooth physical disk in the inner
sphere to its intrinsic sphere coordinates, without matching any tube
parameters. -/
theorem physical_face_sphere_parameters (G : SmoothDiskEmbedding (m+1)) {u : RoundBall.Source m → V}
    (sm : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ u) (inj : Injective u)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) u x))
    (onFace : range u ⊆ frontier G.image) :
    ∃ f : RoundBall.Source m → S, G.boundaryMap ∘ f = u ∧
      ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧ Injective f ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x) := by
  obtain ⟨L,agree,-,sphere,_⟩ := BridgeMarkedDiskAmbient.exists_ambient_chart G
  have onSphere (x : RoundBall.Source m) : L.symm (u x) ∈ Metric.sphere (0:V) 1 := by
    have hx := onFace (mem_range_self x)
    rw [←G.boundaryMap_range_eq_frontier,←sphere] at hx
    obtain ⟨y,hy,eq⟩ := hx
    rwa [←eq,L.symm_apply_apply]
  let f (x : RoundBall.Source m) : S := ⟨L.symm (u x),onSphere x⟩
  have pos (x : RoundBall.Source m) : G.boundaryMap (f x) = u x := by
    have eq : L (f x).val = G.boundaryMap (f x) :=
      (agree (sphere_subset_closedBall (f x).property)).trans
        (G.ambientMap_coe (RoundBall.boundaryInclusion _ (f x)))
    exact eq.symm.trans (L.apply_symm_apply _)
  obtain ⟨sf,rf⟩ := closed_face_of_ambient_port (k:=f) (T:=L.symm) sm reg
    (fun _ => L.symm.contMDiff.contDiff.contDiffAt)
    (fun x => OpenPartialHomeomorph.fderiv_injective_of_contDiffOn
      L.symm.toHomeomorph.toOpenPartialHomeomorph L.symm.contMDiff.contDiff.contDiffOn
      L.contMDiff.contDiff.contDiffOn (mem_univ (u x)))
    (fun _ => rfl)
  exact ⟨f,funext pos,sf,fun x y h => inj ((pos x).symm.trans ((congrArg G.boundaryMap h).trans (pos y))),rf⟩

/-- One smooth ambient function defines the physical attaching disk, its
relative interior and its rim, and parametrizes every intermediate inset
disk in one set of spherical coordinates. Its restriction to the sphere
is a submersion through the whole open band. -/
theorem physical_attaching_face_height (G : SmoothDiskEmbedding (m+1)) (f : RoundBall.Source m → S)
    (sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ (h : V → ℝ) (e : OpenPartialHomeomorph S E), ContDiff ℝ ∞ h ∧ e.target = univ ∧
      range f = (h ∘ G.boundaryMap) ⁻¹' Ici 0 ∧
      interior (range f) = (h ∘ G.boundaryMap) ⁻¹' Ioi 0 ∧
      frontier (range f) = (h ∘ G.boundaryMap) ⁻¹' {0} ∧
      (∀ r ∈ Ioo (-1:ℝ) 1, (G.boundaryMap ∘ e.symm) '' closedBall 0 (capRadius r) =
        frontier G.image ∩ h ⁻¹' Ici r) ∧
      ∀ n : S, h (G.boundaryMap n) ∈ Ioo (-1:ℝ) 1 →
        Surjective (mfderiv (𝓡 m) 𝓘(ℝ,ℝ) (h ∘ G.boundaryMap) n) := by
  obtain ⟨ρ,e,sρ,all,⟨A,q,angular⟩,face,caps,sections⟩ :=
    exists_attaching_face_height f sm inj reg
  obtain ⟨L,agree⟩ := BridgeMarkedDiskAmbient.exists_ambient_extension G
  let h : V → ℝ := (innerSL ℝ q.val) ∘ A ∘ L.symm
  have readback : h ∘ G.boundaryMap = ρ := by
    funext n
    have eq : L n.val = G.boundaryMap n :=
      (agree (sphere_subset_closedBall n.property)).trans (G.ambientMap_coe (RoundBall.boundaryInclusion _ n))
    change ⟪q.val,A (L.symm (G.boundaryMap n))⟫_ℝ = ρ n
    rw [←eq,L.symm_apply_apply,angular]
  have sh : ContDiff ℝ ∞ h :=
    (innerSL ℝ q.val).contDiff.comp (A.contMDiff.contDiff.comp L.symm.contMDiff.contDiff)
  obtain ⟨_,inside,rim⟩ := face_height_levels sρ sections (r:=0) (by constructor <;> norm_num)
  refine ⟨h,e,sh,all,?_,?_,?_,?_,?_⟩
  · rw [readback,face]
  · rw [readback,face,inside]
  · rw [readback,face,rim]
  · intro r hr
    rw [image_comp,caps r hr,←readback,←G.boundaryMap_range_eq_frontier]
    ext x
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨mem_range_self n,hn⟩
    · rintro ⟨⟨n,rfl⟩,hn⟩
      exact ⟨n,hn,rfl⟩
  · intro n hn
    change (h ∘ G.boundaryMap) n ∈ Ioo (-1:ℝ) 1 at hn
    rw [readback] at hn ⊢
    exact (face_height_levels sρ sections hn).1 n rfl

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.physical_attaching_face_height do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {ax}"
