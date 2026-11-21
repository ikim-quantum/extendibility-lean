import ExtendibilityPaper.SectionNine.BridgeFramePlacement
import ExtendibilityPaper.SectionNine.RoundShellStraighteningConfined
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-! Physical placement of independently specified pairs of filled bridge ends. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private theorem confine_filling (F : SmoothDiskEmbedding d) :
    ∃ (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (e : RoundMarkedEnd d),
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t, H t '' F.image ⊆ F.image) ∧ H 1 '' F.image=e.filled := by
  obtain ⟨x,hx⟩ := F.interior_image_nonempty
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  let G := SmoothDiskEmbedding.round x s hs
  have hG : G.image ⊆ interior F.image := by simpa [G] using hsub
  obtain ⟨H,c,r,hr,hH,_,h₀,hconf,hF,_,_⟩ :=
    RoundShellStraightening.exists_confined_annulus_motion F G hG
  obtain ⟨n,hn⟩ : (sphere c (r/2)).Nonempty := NormedSpace.sphere_nonempty.mpr (half_pos hr).le
  exact ⟨H,⟨c,r,hr,n,hn⟩,hH,h₀,hconf,hF⟩

private theorem roundify_fillings (F G : SmoothDiskEmbedding d) {δ : ℝ} (hδ : 0<δ)
    (sep : ∀ x∈F.image, ∀ y∈G.image, δ≤dist x y) :
    ∃ (a b : MaterialEndProfile d) (e v : RoundMarkedEnd d),
      a.filling=F.image ∧ b.filling=G.image ∧ Nonempty (AmbientPairPlacement a b e.profile v.profile δ) := by
  obtain ⟨H,e,sH,H₀,hF,h₁⟩ := confine_filling F
  obtain ⟨J,v,sJ,J₀,hG,j₁⟩ := confine_filling G
  have dis : Disjoint F.image G.image := disjoint_left.mpr (fun x hx hy =>
    (not_le_of_gt hδ) (by simpa using sep x hx x hy))
  obtain ⟨A,sA,A₀,track⟩ := simultaneous_tracking H J
    (isCompact_range F.map.contMDiff.continuous) (isCompact_range G.map.contMDiff.continuous)
    sH sJ (fun t _ => dis.mono (hF t) (hG t))
  have first (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : A t '' F.image=H t '' F.image :=
    EqOn.image_eq (fun x hx => by simpa only [H₀] using (track t ht).1 x hx)
  have last (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : A t '' G.image=J t '' G.image :=
    EqOn.image_eq (fun x hx => by simpa only [J₀] using (track t ht).2 x hx)
  let source (S : Set (Ambient d)) (w : RoundMarkedEnd d) : MaterialEndProfile d :=
    ⟨S,(A 1) ⁻¹' w.shell,(A 1).symm w.mark⟩
  have matchEnd (S : Set (Ambient d)) (w : RoundMarkedEnd d) (eq : A 1 '' S=w.filled) :
      EndProfileMatch (A 1) (source S w) w.profile :=
    ⟨eq,(A 1).surjective.image_preimage _,(A 1).apply_symm_apply _⟩
  have ht : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨source F.image e,source G.image v,e,v,rfl,rfl,⟨⟨A,sA,A₀,
    matchEnd _ _ ((first 1 ht).trans h₁),matchEnd _ _ ((last 1 ht).trans j₁),?_⟩⟩⟩
  intro t ht
  change ∀ x∈A t '' F.image, ∀ y∈A t '' G.image, _
  rw [first t ht,last t ht]
  exact fun x hx y hy => sep _ (hF t hx) _ (hG t hy)

/-- A single ambient motion carries both ordered physical fillings to a prescribed
pair of round balls and preserves their clearance at every time in the unit interval. -/
def PlacesFillings (F G : SmoothDiskEmbedding d) (e v : RoundMarkedEnd d) (δ : ℝ) : Prop :=
  ∃ A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d, ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2) ∧
    (∀ x, A 0 x=x) ∧ A 1 '' F.image=e.filled ∧ A 1 '' G.image=v.filled ∧
    ∀ t∈Icc (0:ℝ) 1, ∀ x∈A t '' F.image, ∀ y∈A t '' G.image, δ≤dist x y

/-- Both endpoint bridges can place their physical fillings at the same round targets.
The inputs are just four smooth disks and the two original positive clearance bounds. -/
theorem common_round_fillings (hd : 2≤d) (F G F' G' : SmoothDiskEmbedding d)
    {δ : ℝ} (hδ : 0<δ) (sep : ∀ x∈F.image, ∀ y∈G.image, δ≤dist x y)
    (sep' : ∀ x∈F'.image, ∀ y∈G'.image, δ≤dist x y) :
    ∃ e v : RoundMarkedEnd d, PlacesFillings F G e v δ ∧ PlacesFillings F' G' e v δ := by
  obtain ⟨a,b,e,v,ha,hb,⟨P⟩⟩ := roundify_fillings F G hδ sep
  obtain ⟨a',b',e',v',ha',hb',⟨Q⟩⟩ := roundify_fillings F' G' hδ sep'
  have gap {i j : MaterialEndProfile d} {u w : RoundMarkedEnd d}
      (T : AmbientPairPlacement i j u.profile w.profile δ) :
      ∀ x∈u.filled, ∀ y∈w.filled, δ≤dist x y := by
    change ∀ x∈u.profile.filling, ∀ y∈w.profile.filling, _
    rw [← T.first.filling,← T.last.filling]
    exact T.clearance 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨J⟩ := round_pair_placement hd e' v' e v hδ (gap Q) (gap P)
  have place {i j : MaterialEndProfile d} {U V : SmoothDiskEmbedding d}
      (h : i.filling=U.image) (k : j.filling=V.image) (T : AmbientPairPlacement i j e.profile v.profile δ) :
      PlacesFillings U V e v δ := by
    exact ⟨T.motion,T.smooth,T.start,h ▸ T.first.filling,k ▸ T.last.filling,h ▸ k ▸ T.clearance⟩
  exact ⟨e,v,place ha hb P,place ha' hb' (Q.trans J)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
