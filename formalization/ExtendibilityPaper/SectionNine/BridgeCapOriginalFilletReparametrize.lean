import ExtendibilityPaper.SectionNine.BridgeCapOriginalFilletNeighborhood

/-! Reparametrization of the physical space at the rims.

A standard attachment is pulled back along an ambient diffeomorphism
`ψ i` at each end which preserves the two physical disks. Only the annular
chart changes, to the annular chart after `ψ i`. The collar chart may be
replaced by any chart `c'` with `ψ i ∘ c' i = c i` on the seam over the
closed unit cylinder. Seams, caps, handle chart and the round normal form
are unchanged, and the rim zone of the pulled back attachment is the
preimage of the rim zone.

Consequently the size condition on a fixed added fillet is reduced to the
existence of ambient diffeomorphisms: the source neighborhoods and the
depth are chosen before `ψ`, and the fillet is admitted as soon as `ψ i`
carries its physical image into the rim zone. The construction of such
diffeomorphisms from local reparametrizations is not part of this file. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

private theorem image_shell (ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) {A B : Set (Ambient (m+1))}
    (hA : ψ '' A=A) (hB : ψ '' B=B) : ψ '' (A \ interior B)=A \ interior B := by
  have h := ψ.toHomeomorph.image_interior B
  change ψ '' interior B=interior (ψ '' B) at h
  exact (image_sdiff (f:=⇑ψ) ψ.injective A (interior B)).trans (by rw [hA,h,hB])

private theorem image_edge (ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) {A : Set (Ambient (m+1))}
    (hA : ψ '' A=A) : ψ '' frontier A=frontier A := by
  have h := ψ.toHomeomorph.image_frontier A
  change ψ '' frontier A=frontier (ψ '' A) at h
  rw [h,hA]

/-- The standard attachment pulled back along ambient diffeomorphisms
preserving the two physical disks at each end. -/
def StandardAttachment.pull (S : StandardAttachment F G c)
    (ψ : Bool → Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (outer : ∀ i, ψ i '' (F i).image=(F i).image) (inner : ∀ i, ψ i '' (G i).image=(G i).image)
    (c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (hc : ∀ i p, p∈S.seam i → p.2∈closedBall (0:Ambient m) 1 → ψ i (c' i p)=c i p) :
    StandardAttachment F G c' where
  annulus := fun i => (ψ i).toHomeomorph.transOpenPartialHomeomorph (S.annulus i)
  placement := S.placement
  collar := S.collar
  seam := S.seam
  capOpen := S.capOpen
  tubeOpen := S.tubeOpen
  tubeChart := S.tubeChart
  chart := S.chart
  chart_cap := S.chart_cap
  chart_tube := S.chart_tube
  open_cap := S.open_cap
  filled_cap_inside := S.filled_cap_inside
  tube_band := S.tube_band
  cap_disjoint := S.cap_disjoint
  overlap := S.overlap
  seam_placement := S.seam_placement
  open_tube := S.open_tube
  covers := S.covers
  smooth_annulus := fun i => (S.smooth_annulus i).comp (ψ i).contDiff.contDiffOn fun _ h => h
  smooth_annulus_inverse := fun i =>
    (ψ i).symm.contDiff.comp_contDiffOn (S.smooth_annulus_inverse i)
  shell_source := fun i x hx => S.shell_source i (by
    rw [←image_shell (ψ i) (outer i) (inner i)]
    exact mem_image_of_mem _ hx)
  shell_image := fun i => by
    change (S.annulus i ∘ ψ i) '' _=_
    rw [image_comp,image_shell (ψ i) (outer i) (inner i)]
    exact S.shell_image i
  outer_label := fun i => by
    change (S.annulus i ∘ ψ i) '' _=_
    rw [image_comp,image_edge (ψ i) (outer i)]
    exact S.outer_label i
  inner_label := fun i => by
    change (S.annulus i ∘ ψ i) '' _=_
    rw [image_comp,image_edge (ψ i) (inner i)]
    exact S.inner_label i
  open_seam := S.open_seam
  closed_face := S.closed_face
  material_end := fun i p hp hx => by
    have h := S.material_end i p hp hx
    rw [←hc i p hp hx] at h
    exact h
  tube_target := S.tube_target
  smooth_tube := S.smooth_tube
  smooth_tube_inverse := S.smooth_tube_inverse
  handle_map := S.handle_map
  holes_away := S.holes_away

section Pull
variable (S : StandardAttachment F G c) (ψ : Bool → Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
  (outer : ∀ i, ψ i '' (F i).image=(F i).image) (inner : ∀ i, ψ i '' (G i).image=(G i).image)
  (hc : ∀ i p, p∈S.seam i → p.2∈closedBall (0:Ambient m) 1 → ψ i (c' i p)=c i p)

theorem StandardAttachment.pull_round (round : S.Round) : (S.pull ψ outer inner c' hc).Round :=
  ⟨round.handle_inside,round.round_cap⟩

theorem StandardAttachment.pull_seam (i : Bool) : (S.pull ψ outer inner c' hc).seam i=S.seam i :=
  rfl

theorem StandardAttachment.pull_annulus (i : Bool) (v : Ambient (m+1)) :
    (S.pull ψ outer inner c' hc).annulus i v=S.annulus i (ψ i v) := rfl

/-- The rim zone of the pulled back attachment is the preimage of the rim
zone. -/
theorem StandardAttachment.pull_rimZone (ε : ℝ) (i : Bool) :
    (S.pull ψ outer inner c' hc).rimZone ε i=ψ i ⁻¹' S.rimZone ε i := rfl

end Pull

/-- Fillet sheets after an ambient reparametrization. The base pieces are
given for the actual collar charts `c'`. The source neighborhoods `U i`
and the depth `ε` are chosen from the base pieces and the seam of `S`
before the diffeomorphisms `ψ i`. Any compact added piece inside `U i`
whose physical image is carried by `ψ i` into the rim zone of `S` gives
material sheets for the pulled back attachment. -/
theorem FilletBase.exists_reparametrized_sheets [T2Space M] [CompactSpace M]
    {f : ImmersedRegion (m+1) M N} (B : FilletBase F G c' f) (S : StandardAttachment F G c)
    (round : S.Round) :
    ∃ (U : Bool → Set M) (ε : ℝ), (∀ i, IsOpen (U i)) ∧ (∀ i, B.ann i ⊆ U i) ∧
      Disjoint (U false) (U true) ∧ (∀ i, InjOn f.map (U i)) ∧ 0<ε ∧
      (∀ i, c i '' ({0} ×ˢ closedBall (0:Ambient m) 1) ⊆ S.rimZone ε i) ∧
      ∀ (ψ : Bool → Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
        (outer : ∀ i, ψ i '' (F i).image=(F i).image)
        (inner : ∀ i, ψ i '' (G i).image=(G i).image)
        (hc : ∀ i p, p∈S.seam i → p.2∈closedBall (0:Ambient m) 1 → ψ i (c' i p)=c i p)
        (fil : Bool → Set M), (∀ i, IsCompact (fil i)) → (∀ i, fil i ⊆ U i) →
        (∀ i, MapsTo (fun x => ψ i (f.map x)) (fil i) (S.rimZone ε i)) →
        (∀ x, (∃ i, x∈B.ann i ∪ fil i) ∨ x∈B.tube) →
        ∃ L : MaterialSheets (S.pull ψ outer inner c' hc) f,
          (∀ i, B.ann i ∪ fil i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧ (∀ i, fil i ⊆ L.tube) ∧
          (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
          (∀ i, ∀ y∈L.cap i, y∈L.tube →
            S.tubeChart (L.coord y)=S.annulus i (ψ i (f.map y))) ∧
          (∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) ∧
          L.occupied=B.materialImage (S.pull ψ outer inner c' hc) fil := by
  obtain ⟨ε₁,pos₁,le₁,seam⟩ := S.exists_seam_depth
  obtain ⟨U,ε,oU,annU,disU,injU,pos,le,inU,collar⟩ := B.exists_source_neighborhoods pos₁ le₁
  refine ⟨U,ε,oU,annU,disU,injU,pos,round.face_rimZone pos,?_⟩
  intro ψ outer inner hc fil compact filU zone cover
  obtain ⟨A,ea,ef,et,ec⟩ := B.exists_attachment (S.pull ψ outer inner c' hc) seam le oU annU disU
    injU inU collar fil compact filU zone cover
  have h := A.exists_sheets (S.pull_round ψ outer inner hc round)
  rw [FilletAttachment.materialImage,ea,ef,et,ec] at h
  exact h

private theorem axial_regular {θ : ℝ → ℝ} (smooth : ContDiff ℝ ∞ θ) (q : ℝ × Ambient m)
    (regular : deriv θ q.1≠0) :
    Injective (fderiv ℝ (fun p : ℝ × Ambient m => (θ p.1,p.2)) q) := by
  have first : HasFDerivAt (fun p : ℝ × Ambient m => θ p.1)
      (deriv θ q.1 • ContinuousLinearMap.fst ℝ ℝ (Ambient m)) q :=
    ((smooth.differentiable (by simp)).differentiableAt.hasDerivAt (x:=q.1)).comp_hasFDerivAt q
      hasFDerivAt_fst
  have both := first.prodMk (hasFDerivAt_snd (p:=q))
  have key (w : ℝ × Ambient m) :
      fderiv ℝ (fun p : ℝ × Ambient m => (θ p.1,p.2)) q w=(deriv θ q.1*w.1,w.2) :=
    congrArg (fun D : (ℝ × Ambient m) →L[ℝ] (ℝ × Ambient m) => D w) both.fderiv
  intro w₁ w₂ h
  have eq : (deriv θ q.1*w₁.1,w₁.2)=(deriv θ q.1*w₂.1,w₂.2) := (key w₁).symm.trans (h.trans (key w₂))
  exact Prod.ext (mul_left_cancel₀ regular (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

/-- Axial reparametrization of the tube coordinate of the base pieces.
The new collar charts `c''` agree with the given ones after the change
of depth, on the closed unit cylinder near each end. The annular pieces
and the tube are unchanged. A fillet meeting the tube wall at a large
depth in the given coordinate meets it at a small depth in the new one. -/
def FilletBase.axial {f : ImmersedRegion (m+1) M N} (B : FilletBase F G c f) (θ : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ θ) (regular : ∀ u, deriv θ u≠0) (inj : Injective θ)
    (interval : MapsTo θ (Ioo (-1:ℝ) 1) (Ioo (-1:ℝ) 1)) (fixed : ∀ i, θ (portSign i)=portSign i)
    (c'' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) {η : ℝ} (hη : 0<η)
    (chart : ∀ i (u : ℝ) (x : Ambient m), u∈Ioo (-1:ℝ) 1 → 1-η<portSign i*u →
      x∈closedBall (0:Ambient m) 1 → c'' i (portSign i*θ u-1,x)=c i (portSign i*u-1,x)) :
    FilletBase F G c'' f where
  ann := B.ann
  compact_ann := B.compact_ann
  ann_disjoint := B.ann_disjoint
  ann_injective := B.ann_injective
  ann_shell := B.ann_shell
  tube := B.tube
  open_tube := B.open_tube
  coord := fun y => (θ (B.coord y).1,(B.coord y).2)
  smooth_coord :=
    ((smooth.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp_contMDiffOn B.smooth_coord
  regular_coord := fun x hx =>
    regular_after_map (e:=fun p : ℝ × Ambient m => (θ p.1,p.2)) (g:=B.coord)
      ((((smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).differentiableAt (by simp))
      (axial_regular smooth (B.coord x) (regular _))
      ((B.smooth_coord.contMDiffAt (B.open_tube.mem_nhds hx)).mdifferentiableAt (by simp))
      (B.regular_coord x hx)
  coord_injective := fun a ha b hb eq => by
    have both : (θ (B.coord a).1,(B.coord a).2)=(θ (B.coord b).1,(B.coord b).2) := eq
    exact B.coord_injective ha hb (Prod.ext (inj (Prod.mk.inj both).1) (Prod.mk.inj both).2)
  cylinder := fun y hy => ⟨interval (B.cylinder hy).1,(B.cylinder hy).2⟩
  ends := fun i x hx => by
    have h := (smooth.continuous.tendsto (portSign i)).comp (B.ends i x hx)
    rwa [fixed] at h
  attach := fun i x hx => by
    have t1 : Tendsto (fun y => portSign i*(B.coord y).1) (𝓝[B.tube] x) (𝓝 1) := by
      have h := (tendsto_const_nhds (x:=portSign i)).mul (B.ends i x hx)
      rwa [portSign_mul_self] at h
    filter_upwards [t1.eventually (lt_mem_nhds (by linarith : 1-η<1)),self_mem_nhdsWithin,
      B.attach i x hx] with y sh inT att
    rw [att]
    exact (chart i _ _ (B.cylinder inT).1 sh (B.cylinder inT).2).symm

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.pull,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.pull_round,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.pull_rimZone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.exists_reparametrized_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.axial] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
