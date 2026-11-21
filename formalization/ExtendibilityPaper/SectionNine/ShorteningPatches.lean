import ExtendibilityPaper.SectionNine.ShorteningChannel
import ExtendibilityPaper.Quantum.ImmersedConstraints

/-! Small patches of an immersed bridge meet the tube/annulus attachment
on their actual source sheet. Physically overlapping remote sheets do not
affect the patch classification. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Hairpin ImmersedConstraints

variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
variable {U : Set (Hairpin.Ambient d)} {W Z T : Set P} {R r : ℝ}

/-- The connected lift of a Euclidean ball cannot meet both sides of a
source seam if its diameter is smaller than the physical distance from
the seam to every unprotected tube point. -/
theorem query_dichotomy (q : ReferenceQuery s U W R r) (cover : W ⊆ Z ∪ T)
    (gap : ∀ a∈W, a∉Z → ∀ b∈frontier T, b∈W → 2*r ≤ dist (s.map a) (s.map b)) :
    q.branch.patch ⊆ Z ∨ q.branch.patch ⊆ T := by
  by_cases hZ : q.branch.patch ⊆ Z
  · exact Or.inl hZ
  right
  obtain ⟨a,ha,haZ⟩ := not_subset.mp hZ
  have haT := (cover (q.patch_subset ha)).resolve_left haZ
  have hn (x) (hx : x∈q.branch.patch) : x ∉ frontier T := by
    intro hfr
    have hlow := gap a (q.patch_subset ha) haZ x hfr (q.patch_subset hx)
    have h₁ : dist (s.map a) q.center < r := q.branch.map_mem_ball ha
    have h₂ : dist (s.map x) q.center < r := q.branch.map_mem_ball hx
    rw [dist_comm] at h₂
    linarith [dist_triangle (s.map a) q.center (s.map x)]
  have hparts : q.branch.patch ⊆ interior T ∪ interior Tᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx => hn x hx
  letI : PreconnectedSpace (ball q.center r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball q.center r).isPreconnected
  have hconn : IsPreconnected q.branch.patch := isPreconnected_range q.branch.continuous_section
  intro x hx
  by_contra hxt
  have hai : a ∈ interior T := (hparts ha).resolve_right (fun h => (interior_subset h) haT)
  have hxi : x ∈ interior Tᶜ := (hparts hx).resolve_left (fun h => hxt (interior_subset h))
  obtain ⟨y,_,h₁,h₂⟩ := hconn _ _ isOpen_interior isOpen_interior hparts ⟨a,ha,hai⟩ ⟨x,hx,hxi⟩
  exact (interior_subset h₂) (interior_subset h₁)

/-- A proximal seam bound and a protected tube length suffice for the
dichotomy. They concern the attachment in W, independently of the
membership equality between the two bare physical tubes. -/
theorem query_dichotomy_of_collar (q : ReferenceQuery s U W R r) (cover : W ⊆ Z ∪ T)
    {a b : ℝ} (hwidth : 2*r ≤ b-a)
    (seam : ∀ x∈frontier T, x∈W → s.map x 0 ≤ a)
    (hprotected : ∀ x∈T, x∈W → s.map x 0 < b → x∈Z) :
    q.branch.patch ⊆ Z ∨ q.branch.patch ⊆ T := by
  apply query_dichotomy s q cover
  intro x hx hnot y hy hyW
  have hxT := (cover hx).resolve_left hnot
  have hxb : b ≤ s.map x 0 := le_of_not_gt (fun h => hnot (hprotected x hxT hx h))
  have hya := seam y hy hyW
  have hw := (abs_le.mp (coordinate_clearance d (s.map x) (s.map y) 0)).2
  linarith

end ExtendibilityPaper.SectionNine.Retraction
