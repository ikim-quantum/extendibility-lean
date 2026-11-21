import ExtendibilityPaper.SectionNine.ShorteningReadouts

/-! Identify the full raw density on which the arm chain bounds the CMI
with the physical input used to construct the shortening readouts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Hairpin Set MarkovTensor FiniteSystem ExistenceSmallCMI GeometricCircuitRecovery
open DoubledReadoutRecovery
universe u
variable {d : ℕ} {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))}
variable {W rad : ℝ} (hw : 0≤W) (obs : ℕ → Finset H.Site)
variable (behind : ∀ i x, x∈obs i → H.position x 0 ≤ firstCenter W i-W/2) (i k : ℕ)

include hw behind in
private theorem bend_disjoint : Disjoint (prefixSites (obs i) (linkSites H W rad i) k) (outputSites H W rad i k) :=
  (physical_prefix_disjoint_host (r := rad) hw (passes d W i) (obs i) (behind i) k).mono_right
    (sites_subset _ (place d (centerAt W i k) (elongatedPair d W (remaining W i k) rad)))

def chainLabels : Basis H.siteBasis (prefixSites (obs i) (linkSites H W rad i) k ∪ outputSites H W rad i k) ≃
    Basis H.siteBasis (outputSites H W rad i k) × Prefix (fun j => Basis H.siteBasis (linkSites H W rad i j)) k × Basis H.siteBasis (obs i) :=
  let e := prefixCoordinates (H := H.siteBasis) (obs i) (linkSites H W rad i) (linkPrefix_disjoint hw obs behind i) k
  (unionSplit (bend_disjoint hw obs behind i k)).trans
    ((e.prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans (reverseEndpoints _ _ _)))

/-- The equality of the raw physical states follows from ordinary site
and coordinate equality, with no homogeneity or symmetry of the global
state required. In particular this resolves the input marginal of the
readout constructor using the same chain as the small-CMI theorem. -/
theorem physicalElongated_raw {I J : Finset H.Site} (hj : Disjoint I J)
    {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (cut : Basis H.siteBasis (outputSites H W rad i k) ≃ D × E)
    (u : Basis H.siteBasis I ≃ D)
    (v : Basis H.siteBasis J ≃ E × Prefix (fun j => Basis H.siteBasis (linkSites H W rad i j)) k × Basis H.siteBasis (obs i))
    (sites_eq : I ∪ J = prefixSites (obs i) (linkSites H W rad i) k ∪ outputSites H W rad i k)
    (labels : rawLabels cut hj u v = (basisCast sites_eq).trans (chainLabels hw obs behind i k))
    (g : GlobalState H.siteBasis) :
    relabel (rawLabels cut hj u v) (g.state (I ∪ J)) = physicalElongated (r := rad) g hw obs behind i k := by
  rw [labels]
  have he {Q P : Finset H.Site} (h : Q=P) : relabel (basisCast h) (g.state Q)=g.state P := by
    subst P; rfl
  change relabel (chainLabels hw obs behind i k) (relabel (basisCast sites_eq) (g.state (I ∪ J))) = _
  rw [he]
  rfl
end ExtendibilityPaper.SectionNine.Retraction
