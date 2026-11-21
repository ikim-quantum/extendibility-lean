import ExtendibilityPaper.SectionNine.BridgeFrameAssembly
import ExtendibilityPaper.SectionNine.RoundShellStraighteningConfined
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval

/-! Simultaneous roundification of both caps of an arbitrary material bridge.
The initial compact annuli and neck cover the source. Open material charts
and compact separated tracking sets are derived from the condition that
the neck meets either cap strictly inside its outer filled ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {X : Type*} [TopologicalSpace X]

private theorem expand_pair [NormalSpace X] {A B O : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hO : IsOpen O) (hab : A∩B⊆O) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A⊆U ∧ B⊆V ∧ closure U∩closure V⊆O := by
  obtain ⟨U,hU,ha,hu⟩ := normal_exists_closure_subset hA (hB.sdiff hO).isOpen_compl
    (show A⊆(B\O)ᶜ from fun x hx h => h.2 (hab ⟨hx,h.1⟩))
  obtain ⟨V,hV,hb,hv⟩ := normal_exists_closure_subset hB (isClosed_closure.sdiff hO).isOpen_compl
    (show B⊆(closure U\O)ᶜ from fun x hx h => hu h.1 ⟨hx,h.2⟩)
  exact ⟨U,V,hU,hV,ha,hb,fun x h => by by_contra hn; exact hv h.2 ⟨h.1,hn⟩⟩

/-- The material decomposition need only be a closed cover. Its overlap
control on open neighborhoods follows from normality. -/
theorem open_material_cover [NormalSpace X] {C D T O P : Set X}
    (hC : IsClosed C) (hD : IsClosed D) (hT : IsClosed T) (hCD : Disjoint C D)
    (hO : IsOpen O) (hP : IsOpen P) (hCO : C∩T⊆O) (hDP : D∩T⊆P) :
    ∃ U V W : Set X, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ C⊆U ∧ D⊆V ∧ T⊆W ∧
      Disjoint U V ∧ closure U ∩ closure W ⊆ O ∧ closure V ∩ closure W ⊆ P := by
  obtain ⟨U₀,V₀,h₀,h₁,hCu,hDv,hdis⟩ := expand_pair hC hD isOpen_empty
    (show C∩D⊆∅ from (disjoint_iff_inter_eq_empty.mp hCD).le)
  obtain ⟨U,W,hU,hW,hCU,hTW,hWU⟩ := expand_pair hC hT hO hCO
  obtain ⟨V,Y,hV,hY,hDV,hTY,hYV⟩ := expand_pair hD hT hP hDP
  refine ⟨U₀∩U,V₀∩V,W∩Y,h₀.inter hU,h₁.inter hV,hW.inter hY,
    subset_inter hCu hCU,subset_inter hDv hDV,subset_inter hTW hTY,?_,?_,?_⟩
  · exact disjoint_left.mpr (fun x hx hy => hdis ⟨subset_closure hx.1,subset_closure hy.1⟩)
  · exact (inter_subset_inter (closure_mono inter_subset_right) (closure_mono inter_subset_left)).trans hWU
  · exact (inter_subset_inter (closure_mono inter_subset_right) (closure_mono inter_subset_right)).trans hYV

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N)

omit [NeZero d] in
private theorem interior_confinement {B : Set (Ambient d)} (H : Ambient d ≃ₘ[ℝ] Ambient d)
    (h : H '' B⊆B) : H '' interior B⊆interior B := by
  change H.toHomeomorph '' interior B⊆_
  rw [H.toHomeomorph.image_interior]
  exact interior_mono h

/-- Both ends become round through actual immersions of the full original
material bridge. Each filled outer ball stays inside its own original ball,
so the prescribed clearance survives even if their frontiers initially touch. -/
theorem simultaneous_cap_roundification (F G F' G' : SmoothDiskEmbedding d)
    (hGF : G.image⊆interior F.image) (hGF' : G'.image⊆interior F'.image)
    (hdis : Disjoint (interior F.image) (interior F'.image))
    {C D T : Set M} (hC : IsClosed C) (hD : IsClosed D) (hT : IsClosed T)
    (hCD : Disjoint C D) (cover : ∀ x, x∈C ∨ x∈D ∨ x∈T)
    (hCO : MapsTo f.map (C∩T) (interior F.image)) (hDO : MapsTo f.map (D∩T) (interior F'.image)) :
    ∃ (q : ℝ → ImmersedRegion d M N) (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
      (c c' : Ambient d) (r r' : ℝ), 0<r ∧ 0<r' ∧
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧
      (∀ t x, x∈C → (q t).map x=H t (f.map x)) ∧
      (∀ t x, x∈D → (q t).map x=J t (f.map x)) ∧
      (∀ t, H t '' F.image⊆F.image ∧ J t '' F'.image⊆F'.image) ∧
      H 1 '' F.image=closedBall c r ∧ H 1 '' G.image=closedBall c (r/2) ∧
      J 1 '' F'.image=closedBall c' r' ∧ J 1 '' G'.image=closedBall c' (r'/2) := by
  obtain ⟨H,c,r,hr,hH,_,h₀,hF,hFc,hGc,_⟩ :=
    RoundShellStraightening.exists_confined_annulus_motion F G hGF
  obtain ⟨J,c',r',hr',hJ,_,h₀',hF',hFc',hGc',_⟩ :=
    RoundShellStraightening.exists_confined_annulus_motion F' G' hGF'
  obtain ⟨U,V,W,hU,hV,hW,hCU,hDV,hTW,hd,hUW,hVW⟩ :=
    open_material_cover hC hD hT hCD (isOpen_interior.preimage f.map.contMDiff.continuous)
      (isOpen_interior.preimage f.map.contMDiff.continuous) hCO hDO
  let K := f.map '' (closure U∩closure W)
  let L := f.map '' (closure V∩closure W)
  have hK : IsCompact K := (isClosed_closure.inter isClosed_closure).isCompact.image f.map.contMDiff.continuous
  have hL : IsCompact L := (isClosed_closure.inter isClosed_closure).isCompact.image f.map.contMDiff.continuous
  have hin (t : ℝ) : Disjoint (H t '' K) (J t '' L) :=
    hdis.mono ((image_mono (image_subset_iff.mpr hUW)).trans (interior_confinement _ (hF t)))
      ((image_mono (image_subset_iff.mpr hVW)).trans (interior_confinement _ (hF' t)))
  obtain ⟨_,q,hb,hs,hq,hq',_,hq₀⟩ := carry_two_caps f U V W hU hV hW hd
    (fun x => (cover x).imp (fun h => hCU h) (Or.imp (fun h => hDV h) (fun h => hTW h)))
    H J hH hJ h₀ h₀' hK hL
    (fun x h => ⟨x,⟨subset_closure h.1,subset_closure h.2⟩,rfl⟩)
    (fun x h => ⟨x,⟨subset_closure h.1,subset_closure h.2⟩,rfl⟩) (fun t _ => hin t)
  exact ⟨q,(fun t => H (Real.smoothTransition t)),(fun t => J (Real.smoothTransition t)),c,c',r,r',hr,hr',hb,hs,hq₀,fun t x hx => hq t x (hCU hx),
    fun t x hx => hq' t x (hDV hx),fun t => ⟨hF _,hF' _⟩,by simpa using hFc,
    by simpa using hGc,by simpa using hFc',by simpa using hGc'⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
