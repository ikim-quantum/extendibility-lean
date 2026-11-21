import ExtendibilityPaper.SectionNine.BridgeFrameCommonRound

/-! From two arbitrary separated, marked material annulus pairs and their
raw two-sided tube germs to common affine ports on common occupied shells.
All preparatory motions act on the whole original ambient space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

structure MaterialTubeGerms (g : ℝ × V → Ambient d) (a b : MaterialEndProfile d) : Prop where
  smooth : ContDiff ℝ ∞ g
  regular : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible
  left_mark : g 0=a.mark
  right_mark : g (1,0)=b.mark
  left_side : ∀ᶠ z in 𝓝 (0:ℝ × V), g z∈a.shell ↔ z.1≤0
  right_side : ∀ᶠ z in 𝓝 ((1,0):ℝ × V), g z∈b.shell ↔ 1≤z.1

omit [FiniteDimensional ℝ V] [Nontrivial V] in
theorem MaterialTubeGerms.transport {g : ℝ × V → Ambient d} {a b c e : MaterialEndProfile d}
    (G : MaterialTubeGerms g a b) (A : Ambient d ≃ₘ[ℝ] Ambient d) (hl : EndProfileMatch A a c)
    (hr : EndProfileMatch A b e) : MaterialTubeGerms (A ∘ g) c e where
  smooth := A.contDiff.comp G.smooth
  regular s hs := regular_frame_postcompose _ G.smooth _ (G.regular _ hs)
  left_mark := (congrArg A G.left_mark).trans hl.mark
  right_mark := (congrArg A G.right_mark).trans hr.mark
  left_side := by
    have hi : Injective (A : Ambient d → Ambient d) := A.injective
    rw [←hl.shell]
    filter_upwards [G.left_side] with z hz using hi.mem_set_image.trans hz
  right_side := by
    have hi : Injective (A : Ambient d → Ambient d) := A.injective
    rw [←hr.shell]
    filter_upwards [G.right_side] with z hz using hi.mem_set_image.trans hz

def MaterialEndProfile.image (a : MaterialEndProfile d) (A : Ambient d ≃ₘ[ℝ] Ambient d) :
    MaterialEndProfile d := ⟨A '' a.filling,A '' a.shell,A a.mark⟩

@[simp] theorem AmbientPairPlacement.trans_one {a b c e u v : MaterialEndProfile d} {δ : ℝ}
    (P : AmbientPairPlacement a b c e δ) (Q : AmbientPairPlacement c e u v δ) (x : Ambient d) :
    (P.trans Q).motion 1 x=Q.motion 1 (P.motion 1 x) := by
  change Q.motion (frameClock 1) (P.motion (leadClock 1) x)=_
  rw [frameClock_one,leadClock_one]

private def changePortMap {g h : ℝ × V → Ambient d} (P : AffinePorts h) (he : g=h) : AffinePorts g where
  radius := P.radius
  positive := P.positive
  first := P.first
  last := P.last
  left := he ▸ P.left
  right := he ▸ P.right

/-- Both initial ambient motions and the matched affine data at their
endpoints. Its common round fillings retain the prescribed gap. -/
structure PreparedPortPair (g h : ℝ × V → Ambient d) (a b c e : MaterialEndProfile d) (δ : ℝ) where
  first : MaterialEndProfile d
  last : MaterialEndProfile d
  near : RoundMarkedEnd d
  far : RoundMarkedEnd d
  first_filled : first.filling=near.filled
  last_filled : last.filling=far.filled
  gap : ∀ x∈near.filled, ∀ y∈far.filled, δ≤dist x y
  source : AmbientPairPlacement a b first last δ
  target : AmbientPairPlacement c e first last δ
  transverse : V ≃ₗᵢ[ℝ] V
  source_ports : AffinePorts (source.motion 1 ∘ g ∘ transverseCoordinates transverse)
  target_ports : AffinePorts (target.motion 1 ∘ h)
  radius : source_ports.radius=target_ports.radius
  left_frame : source_ports.first=target_ports.first
  right_frame : source_ports.last=target_ports.last

theorem prepare_common_round_ports {g h : ℝ × V → Ambient d} {a b c e : MaterialEndProfile d}
    (G : MaterialTubeGerms g a b) (H : MaterialTubeGerms h c e) (u v : RoundMarkedEnd d)
    {δ : ℝ} (hδ : 0<δ) (gap : ∀ x∈u.filled, ∀ y∈v.filled, δ≤dist x y)
    (P : AmbientPairPlacement a b u.profile v.profile δ) (Q : AmbientPairPlacement c e u.profile v.profile δ) :
    Nonempty (PreparedPortPair g h a b c e δ) := by
  let k := P.motion 1 ∘ g
  let l := Q.motion 1 ∘ h
  have K : MaterialTubeGerms k u.profile v.profile := G.transport _ P.first P.last
  have L : MaterialTubeGerms l u.profile v.profile := H.transport _ Q.first Q.last
  have dis : Disjoint u.filled v.filled := disjoint_left.mpr (fun x hx hy => (not_le_of_gt hδ) (by simpa using gap x hx x hy))
  have mark (b : RoundMarkedEnd d) : b.mark∈interior b.filled := by
    rw [RoundMarkedEnd.filled,interior_closedBall _ b.positive.ne']
    change dist b.mark b.center<b.radius
    rw [b.at_inner]; linarith [b.positive]
  have left : l 0∈interior u.filled := L.left_mark ▸ mark u
  have right : l (1,0)∈interior v.filled := L.right_mark ▸ mark v
  obtain ⟨R,A,hA,hA₀,hfix,h₀,h₁⟩ := align_both_curved_ports K.smooth L.smooth K.regular L.regular
    (K.left_mark.trans L.left_mark.symm) (K.right_mark.trans L.right_mark.symm)
    u.shell u.filled v.shell v.filled sdiff_subset sdiff_subset dis left right K.left_side L.left_side K.right_side L.right_side
  let T := transverseCoordinates R
  let z := A 1 ∘ k ∘ T
  have hz₀ : z=ᶠ[𝓝 0] l := h₀
  have hz₁ : z=ᶠ[𝓝 ((1,0):ℝ × V)] l := h₁
  have oneI : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hmark : A 1 u.mark=u.mark := by
    have hm : A 1 (k 0)=l 0 := by simpa [z] using hz₀.eq_of_nhds
    simpa [K.left_mark,L.left_mark,RoundMarkedEnd.profile] using hm
  have hmark' : A 1 v.mark=v.mark := by
    have hm : A 1 (k (1,0))=l (1,0) := by simpa [z,T,transverseCoordinates] using hz₁.eq_of_nhds
    simpa [K.right_mark,L.right_mark,RoundMarkedEnd.profile] using hm
  let C : AmbientPairPlacement u.profile v.profile u.profile v.profile δ :=
    ⟨A,hA,hA₀,⟨(hfix _ oneI).2.1,(hfix _ oneI).1,hmark⟩,
      ⟨(hfix _ oneI).2.2.2,(hfix _ oneI).2.2.1,hmark'⟩,fun t ht => by
        change ∀ x∈A t '' u.filled, ∀ y∈A t '' v.filled, _
        rw [(hfix t ht).2.1,(hfix t ht).2.2.2]; exact gap⟩
  obtain ⟨J,hJ,hJ₀,hJF,S,S',hR,hL,hB⟩ := make_common_ports L.smooth
    (L.regular 0 ⟨le_rfl,zero_le_one⟩) (L.regular 1 oneI) hz₀ hz₁ dis left right
  let D : AmbientPairPlacement u.profile v.profile (u.profile.image (J 1)) (v.profile.image (J 1)) δ :=
    ⟨J,hJ,hJ₀,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,fun t _ => by
      change ∀ x∈J t '' u.filled, ∀ y∈J t '' v.filled, _
      rw [(hJF t).1,(hJF t).2]; exact gap⟩
  let p := (P.trans C).trans D
  let q := Q.trans D
  have heq : (p.motion 1 ∘ g ∘ T)=(J 1 ∘ z) := by funext x; simp [p,C,D,z,k]
  have heq' : (q.motion 1 ∘ h)=(J 1 ∘ l) := by funext x; simp [q,D,l]
  exact ⟨⟨_,_,u,v,(hJF 1).1,(hJF 1).2,gap,p,q,R,changePortMap S heq,changePortMap S' heq',hR,hL,hB⟩⟩

variable [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'}

/-- Starting from four original material annuli, the two smooth material
tube maps, and their geometric inner-side conditions, the whole ambient
preparations have matching affine attachment data and round filled ends. -/
theorem prepare_material_port_pair (hd : 2≤d) (a b : MarkedAnnularEnd f) (a' b' : MarkedAnnularEnd f')
    (n m n' m' : RoundBall.Boundary d) {g h : ℝ × V → Ambient d}
    (G : MaterialTubeGerms g (a.profile n) (b.profile m))
    (H : MaterialTubeGerms h (a'.profile n') (b'.profile m')) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈a'.outer.image, ∀ y∈b'.outer.image, δ≤dist x y) :
    Nonempty (PreparedPortPair g h (a.profile n) (b.profile m) (a'.profile n') (b'.profile m') δ) := by
  obtain ⟨u,v,⟨P⟩,⟨Q⟩,gap⟩ := common_round_material_profiles hd a b a' b' n m n' m' hδ hsep hsep'
  exact prepare_common_round_ports G H u v hδ gap P Q

end ExtendibilityPaper.SectionNine.BridgeFrame
