import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramNeighborhood

/-! Existence of open face charts, and matching past the rims for arbitrary
closed attaching disks.

A smooth injective immersion of the closed unit disk into the sphere omits a
point, so it lies in one stereographic chart. There it is a smooth disk
embedding in Euclidean coordinates, which extends to a diffeomorphism between
open sets around the closed disk. Composing the extension with the inverse of
the stereographic chart gives an open face chart which restricts to the given
attaching map on the whole closed disk.

Hence four families of closed attaching disks have open face charts extending
them, and for every such choice the matching maps of
`match_open_attachment_diagrams` preserve the labels of the chosen charts on an
open neighborhood of each closed disk. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- Every closed attaching disk on the sphere is the restriction of an open
face chart. -/
theorem exists_open_face_chart (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ (F : E → S) (U : Set E), OpenFaceChartOn F U ∧ ∀ x : RoundBall.Source m, F x.val = f x := by
  obtain ⟨e,D,-,all,inside,se,si,coord⟩ := attaching_disk_chart f smooth inj regular
  obtain ⟨u,Bu,su,sv,agrees⟩ := chart_of_disk_embedding D
  have tgt (y : E) : y ∈ e.target := all ▸ mem_univ y
  have sF : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e.symm ∘ u) u.source :=
    si.comp su.contMDiffOn (fun y _ => tgt (u y))
  refine ⟨e.symm ∘ u,u.source,⟨u.open_source,Bu,sF,?_,?_⟩,?_⟩
  · intro x hx y hy eq
    have eq' : e (e.symm (u x)) = e (e.symm (u y)) := congrArg e eq
    rw [e.right_inv (tgt _),e.right_inv (tgt _)] at eq'
    exact u.injOn hx hy eq'
  · intro x hx
    have hF : MDifferentiableAt (𝓡 m) (𝓡 m) (e.symm ∘ u) x :=
      (sF.contMDiffAt (u.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have he : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e ((e.symm ∘ u) x) :=
      se.contMDiffAt (e.open_source.mem_nhds (e.map_target (tgt (u x))))
    have hu : ContMDiffAt (𝓡 m) (𝓡 m) ∞ u.symm (e ((e.symm ∘ u) x)) := by
      change ContMDiffAt (𝓡 m) (𝓡 m) ∞ u.symm (e (e.symm (u x)))
      rw [e.right_inv (tgt (u x))]
      exact sv.contMDiffOn.contMDiffAt (u.open_target.mem_nhds (u.map_source hx))
    have hG : MDifferentiableAt (𝓡 m) (𝓡 m) (u.symm ∘ e) ((e.symm ∘ u) x) :=
      (hu.comp _ he).mdifferentiableAt (by simp)
    have comp := mfderiv_comp x hG hF
    have ev : (u.symm ∘ e) ∘ (e.symm ∘ u) =ᶠ[𝓝 x] id := by
      filter_upwards [u.open_source.mem_nhds hx] with y hy
      change u.symm (e (e.symm (u y))) = y
      rw [e.right_inv (tgt (u y)),u.left_inv hy]
    rw [ev.mfderiv_eq,mfderiv_id] at comp
    have left : LeftInverse (mfderiv (𝓡 m) (𝓡 m) (u.symm ∘ e) ((e.symm ∘ u) x))
        (mfderiv (𝓡 m) (𝓡 m) (e.symm ∘ u) x) :=
      fun v => (DFunLike.congr_fun comp v).symm
    exact left.injective
  · intro x
    change e.symm (u x.val) = f x
    rw [agrees x.property,D.ambientMap_coe,coord,e.left_inv (inside ⟨x,rfl⟩)]

/-- Four families of arbitrary closed attaching disks. Open face charts
extending them exist, and the matching maps preserve the labels of these
charts on the closed ball of radius `1 + ε`, at every radial level of the outer
collars. No germ of the attaching maps past the rims is prescribed: the
extensions are produced here. -/
theorem match_attachment_diagrams_past_rims
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ (F G H K : Bool → E → S) (ε : ℝ) (A : V ≃ₘ[ℝ] V) (B : Bool → V ≃ₘ[ℝ] V)
      (O : Bool → E ≃ₗᵢ[ℝ] E),
      0 < ε ∧
      (∀ i (x : RoundBall.Source m), F i x.val = f i x ∧ G i x.val = g i x ∧
        H i x.val = h i x ∧ K i x.val = k i x) ∧
      (∀ u ∈ [F,G,H,K], ∀ i, ∃ U, OpenFaceChartOn (u i) U) ∧
      (∀ x, ‖A x‖ = ‖x‖) ∧ (∀ i x, ‖B i x‖ = ‖x‖) ∧
      (∀ u ∈ [F,G,H,K], ∀ i, InjOn (u i) (closedBall (0:E) (1+ε)) ∧
        ∀ x ∈ closedBall (0:E) (1+ε), ContMDiffAt (𝓡 m) (𝓡 m) ∞ (u i) x ∧
          Injective (mfderiv (𝓡 m) (𝓡 m) (u i) x)) ∧
      Disjoint (F false '' closedBall (0:E) (1+ε)) (F true '' closedBall (0:E) (1+ε)) ∧
      Disjoint (G false '' closedBall (0:E) (1+ε)) (G true '' closedBall (0:E) (1+ε)) ∧
      ∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 3/4 ≤ r →
        A (r • (F i x).val) = r • (G i (O i x)).val ∧
        B i (r • (H i x).val) = r • (K i (O i x)).val := by
  choose F UF cF extF using fun i =>
    exists_open_face_chart (f i) (smooth f (by simp) i) (inj f (by simp) i) (reg f (by simp) i)
  choose G UG cG extG using fun i =>
    exists_open_face_chart (g i) (smooth g (by simp) i) (inj g (by simp) i) (reg g (by simp) i)
  choose H UH cH extH using fun i =>
    exists_open_face_chart (h i) (smooth h (by simp) i) (inj h (by simp) i) (reg h (by simp) i)
  choose K UK cK extK using fun i =>
    exists_open_face_chart (k i) (smooth k (by simp) i) (inj k (by simp) i) (reg k (by simp) i)
  have image {u : RoundBall.Source m → S} {W : E → S} (ext : ∀ x : RoundBall.Source m, W x.val = u x) :
      W '' closedBall (0:E) 1 ⊆ range u := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(ext ⟨x,hx⟩).symm⟩
  have charts : ∀ u ∈ [F,G,H,K], ∀ i, ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_,cF i⟩
    · exact ⟨_,cG i⟩
    · exact ⟨_,cH i⟩
    · exact ⟨_,cK i⟩
  obtain ⟨ε,A,B,O,hε,normA,normB,emb,disjF,disjG,place⟩ :=
    match_open_attachment_diagrams F G H K charts
      (apartf.mono (image (extF false)) (image (extF true)))
      (apartg.mono (image (extG false)) (image (extG true)))
  exact ⟨F,G,H,K,ε,A,B,O,hε,fun i x => ⟨extF i x,extG i x,extH i x,extK i x⟩,charts,
    normA,normB,emb,disjF,disjG,place⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_open_face_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_attachment_diagrams_past_rims] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_attachment_diagrams_past_rims
