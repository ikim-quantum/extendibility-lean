import ExtendibilityPaper.SectionNine.BridgeCapTwoRimsRounding
import ExtendibilityPaper.SectionNine.BridgeCapMaterialEndpoint

/-! The two marked endpoints from boundary traces at the two rims.

For a material bridge with its two labeled outer faces, the capped body is
described only by its boundary traces at the two rims, as in
`TwoRims.TwoRimRounding`. `TwoRims.two_rim_disk` then supplies the disk of
`DiskMaterialEndpoint`, and the whole-bridge deformation follows with the
tame radius and the clearance of `disk_material_bridge_deformation`. The
outer faces are not moved, since the correction is the identity away from
the two rim heights.

The raw capped handle off a compact subset of the windows can be given in
the form already used for endpoints: equality with the capped handle
outside two narrower bands, together with a solid core and an outer bound
across those bands. The reference rounding of `rounded_handle_disk`
satisfies the schema, with its own radial graph as both traces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "T" => Ambient m × ℝ × ℝ

namespace TwoRims
open RimArc

/-- Near a rim height the capped handle contains the solid core of radius
one half. -/
theorem handle_inner {a : ℝ} (near : abs (|a|-3)≤1/4) {y : E} (hy : ‖y‖<1/2) :
    (a,y)∈handleBody m := by
  rw [handleBody_slice]
  obtain ⟨l,u⟩ := abs_le.mp near
  split_ifs with h
  · obtain ⟨l',u'⟩ := abs_le.mp h
    nlinarith
  · nlinarith [norm_nonneg y]

/-- Near a rim height the capped handle lies inside radius two. -/
theorem handle_outer {a : ℝ} {y : E} (hy : 2<‖y‖) : (a,y)∉handleBody m := by
  rw [handleBody_slice]
  split_ifs with h
  · intro k
    nlinarith [sq_nonneg (a/3)]
  · intro k
    nlinarith [sq_nonneg (|a|-3)]

/-- The boundary traces of a body from data across two narrower bands. The
body is the capped handle outside the bands of half-width `2 v`, contains
the solid core of radius one half and lies inside radius two across them.
The windows have half-width `2 w` with `v < w`. -/
def TwoRimRounding.ofBand {Ω : Set P} {w v : ℝ} (hv : 0<v) (hvw : v<w) (small : w≤1/8)
    (profile : ∀ i, RimProfile Ω w i)
    (outside : ∀ (t : ℝ) (x : E), 2*v≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (inner : ∀ (t : ℝ) (x : E), abs (|t|-3)<2*v → ‖x‖<1/2 → (t,x)∈Ω)
    (outer : ∀ (t : ℝ) (x : E), abs (|t|-3)<2*v → 2<‖x‖ → (t,x)∉Ω) : TwoRimRounding Ω w where
  profile := profile
  core := sphere (0:E) 1 ×ˢ (Icc (3*rimSign false-2*v) (3*rimSign false+2*v) ×ˢ Icc (1/2:ℝ) 2) ∪
    sphere (0:E) 1 ×ˢ (Icc (3*rimSign true-2*v) (3*rimSign true+2*v) ×ˢ Icc (1/2:ℝ) 2)
  compact := ((isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc)).union
    ((isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc))
  inWindow := by
    rintro ⟨θ,a,ρ⟩ (⟨-,⟨la,ua⟩,⟨lρ,uρ⟩⟩|⟨-,⟨la,ua⟩,⟨lρ,uρ⟩⟩)
    · have la' : 3*rimSign false-2*v≤a := la
      have ua' : a≤3*rimSign false+2*v := ua
      have lρ' : (1/2:ℝ)≤ρ := lρ
      have uρ' : ρ≤2 := uρ
      exact Or.inl ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · have la' : 3*rimSign true-2*v≤a := la
      have ua' : a≤3*rimSign true+2*v := ua
      have lρ' : (1/2:ℝ)≤ρ := lρ
      have uρ' : ρ≤2 := uρ
      exact Or.inr ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  raw := by
    intro θ hθ q hq out
    by_cases far : 2*v≤abs (|q.1|-3)
    · exact outside _ _ far
    have near : abs (|q.1|-3)<2*v := not_le.mp far
    have norm : ‖q.2 • θ‖=q.2 := by rw [norm_smul,hθ,mul_one,Real.norm_of_nonneg hq]
    obtain ⟨l,u⟩ := abs_lt.mp near
    have radial : q.2<1/2 ∨ 2<q.2 := by
      by_contra mid
      have lρ : (1/2:ℝ)≤q.2 := not_lt.mp fun h => mid (Or.inl h)
      have uρ : q.2≤2 := not_lt.mp fun h => mid (Or.inr h)
      rcases le_or_gt 0 q.1 with nonneg|neg
      · rw [abs_of_nonneg nonneg] at l u
        refine out (Or.inr ⟨mem_sphere_zero_iff_norm.mpr hθ,⟨?_,?_⟩,⟨lρ,uρ⟩⟩)
        · change 3*rimSign true-2*v≤q.1
          rw [rimSign_true]
          linarith
        · change q.1≤3*rimSign true+2*v
          rw [rimSign_true]
          linarith
      · rw [abs_of_neg neg] at l u
        refine out (Or.inl ⟨mem_sphere_zero_iff_norm.mpr hθ,⟨?_,?_⟩,⟨lρ,uρ⟩⟩)
        · change 3*rimSign false-2*v≤q.1
          rw [rimSign_false]
          linarith
        · change q.1≤3*rimSign false+2*v
          rw [rimSign_false]
          linarith
    rcases radial with small'|large
    · exact iff_of_true (inner _ _ near (by rw [norm]; exact small'))
        (handle_inner (abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [norm]; exact small'))
    · exact iff_of_false (outer _ _ near (by rw [norm]; exact large))
        (handle_outer (by rw [norm]; exact large))

/-- The reference rounding of `rounded_handle_disk` has boundary traces at
the two rims: its own radial graph, with no isotopy. The schema is
therefore satisfied by the canonical rounding. -/
def Reference.twoRimRounding [NeZero m] {w : ℝ} (hw : 0<w) (small : w≤1/8)
    (A : Reference m w) : TwoRimRounding A.body w where
  profile := fun i => RimProfile.ofGraph (refArc A.g w i) (A.smooth_refArc hw small i)
    (fun θ _ s hs => by
      rw [A.refArc_speed hw small i θ hs]
      exact hw)
    (fun θ _ s hs far => A.refArc_collar hw small
      (by simp : ‖(EuclideanSpace.single (0 : Fin m) (1:ℝ) : E)‖=1) i θ hs far.le)
    (fun θ _ s hs => A.refArc_box hw small i θ hs)
    (fun θ hθ q hq fr => A.coverage hw hθ i hq fr)
    (fun θ hθ s _ => A.refArc_mem hw small hθ i s)
  core := core₀ w false ∪ core₀ w true
  compact := (isCompact_core₀ w false).union (isCompact_core₀ w true)
  inWindow := union_subset ((core₀_subset hw false).trans subset_union_left)
    ((core₀_subset hw true).trans subset_union_right)
  raw := fun θ hθ q hq out => A.body_raw hw small hθ q hq fun i hi => out (by
    cases i
    · exact Or.inl hi
    · exact Or.inr hi)

end TwoRims

variable [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}

/-- The endpoint data of a connected material bridge from its two labeled
outer faces and the boundary traces of its capped body at the two rims.
The disk is derived by `TwoRims.two_rim_disk`. -/
def DiskMaterialEndpoint.ofTwoRims [PreconnectedSpace M] {L : MaterialSheets S p.f}
    (labels : MaterialBoundaryLabels L) {w : ℝ} (hw : 0<w) (small : w≤1/8)
    (traces : TwoRims.TwoRimRounding L.capped w) : DiskMaterialEndpoint L :=
  DiskMaterialEndpoint.ofConnected labels
    (MaterialSheets.holes_inside_of_outside fun t x far =>
      traces.outside small t x (by linarith))
    (by
      obtain ⟨D,Θ,body,-⟩ := TwoRims.two_rim_disk hw small traces
      exact ⟨D.trans Θ,body⟩)

/-- The same endpoint data without connectedness of the source, when the
source is covered by the two physical shells and the tube. -/
def DiskMaterialEndpoint.ofTwoRimsPieces {L : MaterialSheets S p.f}
    (labels : MaterialBoundaryLabels L)
    (pieces : ∀ x, (∃ i, x∈L.cap i ∧ p.f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube)
    {w : ℝ} (hw : 0<w) (small : w≤1/8) (traces : TwoRims.TwoRimRounding L.capped w) :
    DiskMaterialEndpoint L where
  toMaterialBoundaryLabels := labels
  puncture := L.puncture_capped (fun i => b.inclusion ∘ labels.label i) labels.on_cap
    labels.face_map pieces
  inside := MaterialSheets.holes_inside_of_outside fun t x far =>
    traces.outside small t x (by linarith)
  disk := by
    obtain ⟨D,Θ,body,-⟩ := TwoRims.two_rim_disk hw small traces
    exact ⟨D.trans Θ,body⟩

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N']
  [IsManifold (𝓡∂ (m+1)) ∞ M'] [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b' : SmoothBoundary (m+1) M' N'} {q : Point b' R}
  {F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S' : StandardAttachment F' G' c'}

/-- The whole-bridge deformation for two connected material attachments
given by their labeled outer faces and by the boundary traces of their
capped bodies at the two rims. Neither capped body is assumed to be a
disk, and the two rim widths are independent. The tame radius and the
clearance of the outer balls are those of
`disk_material_bridge_deformation`, including zero clearance. -/
theorem two_rims_bridge_deformation [PreconnectedSpace M] [PreconnectedSpace M']
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (labels : MaterialBoundaryLabels L) (labels' : MaterialBoundaryLabels J)
    {w w' : ℝ} (hw : 0<w) (small : w≤1/8) (hw' : 0<w') (small' : w'≤1/8)
    (traces : TwoRims.TwoRimRounding L.capped w) (traces' : TwoRims.TwoRimRounding J.capped w')
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (labels.label i)=range (labels'.label i)) ∧
      StandardConnection labels.label δ p (e.point q) :=
  disk_material_bridge_deformation (DiskMaterialEndpoint.ofTwoRims labels hw small traces)
    (DiskMaterialEndpoint.ofTwoRims labels' hw' small' traces') ft gt hδ gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
