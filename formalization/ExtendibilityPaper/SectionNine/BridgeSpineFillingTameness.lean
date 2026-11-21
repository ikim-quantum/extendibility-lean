import ExtendibilityPaper.SectionNine.RoundShellStraightening
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! The endpoint tameness of a physical disk boundary is independent of its
sphere parametrization, including parametrizations in different isotopy classes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry ImmersedRegion
variable {d : ℕ} [NeZero d]

theorem tame_boundary_of_same_range (F D : SmoothDiskEmbedding d)
    (same : range D.boundaryMap=range F.boundaryMap) {R : ℝ} (tame : F.IsTameBoundary R) :
    D.IsTameBoundary R := by
  have pre (x : RoundBall.Boundary d) : ∃ y, F.boundaryMap y=D.boundaryMap x :=
    same.subset (mem_range_self x)
  choose k hk using pre
  have inj : Injective k := fun x y h => D.boundaryMap_injective
    ((hk x).symm.trans ((congrArg F.boundaryMap h).trans (hk y)))
  have material (x : RoundBall.Boundary d) : (k x : Ambient d)=F.ambientInverse (D.boundaryMap x) := by
    rw [← hk,SmoothDiskEmbedding.boundaryMap_apply,F.ambientInverse_map]
    rfl
  have smooth := F.contDiffOn_ambientInverse.contMDiffOn.comp_contMDiff D.boundaryMap.contMDiff
    (fun x => by rw [← hk]; exact mem_range_self _)
  have sk : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ k := by
    have h : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun x => (k x : Ambient d)) := by
      simp only [material]
      exact smooth
    exact h.codRestrict_sphere (fun x => (k x).property)
  have eq : (D.boundaryMap : RoundBall.Boundary d → Ambient d)=F.boundaryMap ∘ k := funext (fun x => (hk x).symm)
  have foot (x : RoundBall.Boundary d) : D.toImmersedRegion.boundaryDerivative x =
      F.toImmersedRegion.boundaryDerivative (k x) ∘L mfderiv (𝓡 (d-1)) (𝓡 (d-1)) k x := by
    change mfderiv _ _ D.boundaryMap x=_
    rw [eq]
    exact mfderiv_comp x (F.boundaryMap.contMDiff.mdifferentiableAt (by simp)) (sk.mdifferentiableAt (by simp))
  obtain ⟨hR,n,curv,tube⟩ := tame
  let v : D.toImmersedRegion.UnitNormal := {
    map := ⟨n.map ∘ k,n.map.contMDiff.comp sk⟩
    norm_one := fun x => n.norm_one (k x)
    orthogonal := fun x w => by rw [foot]; exact n.orthogonal (k x) _ }
  have dn (x : RoundBall.Boundary d) : v.derivative x =
      n.derivative (k x) ∘L mfderiv (𝓡 (d-1)) (𝓡 (d-1)) k x :=
    mfderiv_comp x (n.map.contMDiff.mdifferentiableAt (by simp)) (sk.mdifferentiableAt (by simp))
  refine ⟨hR,v,fun x w => ?_,?_⟩
  · rw [dn,foot]
    exact curv _ _
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
    change D.boundaryMap x+s • n.map (k x)=D.boundaryMap y+t • n.map (k y) at he
    rw [←hk,←hk] at he
    have h := tube (x₁ := (k x,s)) (x₂ := (k y,t)) ⟨trivial,hx.2⟩ ⟨trivial,hy.2⟩ he
    obtain ⟨xy,st⟩ := Prod.mk.inj h
    exact Prod.ext (inj xy) st
end ExtendibilityPaper.SectionNine.BridgeSpine
