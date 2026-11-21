import ExtendibilityPaper.SectionNine.BridgeFrameOuterFamilies
import ExtendibilityPaper.Geometry.SmoothDiskLinking

/-! For the positive-clearance part of Lemma 9.4 it suffices to avoid
crossings of the two outer spheres along the raw deformation. -/
noncomputable section
open Set Metric Function
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

/-- A marking of the boundary sphere detects the same interior as the
parametrization induced by the filling. The change of coordinates need
only exist in this one slice. -/
private theorem marked_interior (D : SmoothDiskEmbedding d)
    (f : C(RoundBall.Boundary d, Ambient d)) (inj : Injective f)
    (face : range f = range D.boundaryContinuous) :
    interior D.image = MicroRecipe.homotopyInterior f := by
  let i := (f.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let j := (D.boundaryContinuous.continuous.isClosedEmbedding D.boundaryMap_injective).isEmbedding.toHomeomorph
  let e := (i.trans (Homeomorph.setCongr face)).trans j.symm
  have he : D.boundaryContinuous.comp e.toContinuousMap = f := by
    apply ContinuousMap.ext
    intro n
    exact congrArg Subtype.val (j.apply_symm_apply _)
  rw [D.interior_image_eq_homotopyInterior, ←he, MicroRecipe.homotopyInterior_comp_homeo]

/-- A moving marked sphere cannot cross a moving point without meeting it. -/
private theorem outside_of_avoiding_path (F : unitInterval → SmoothDiskEmbedding d)
    (f : unitInterval → C(RoundBall.Boundary d, Ambient d))
    (hf : Continuous (fun z : unitInterval × RoundBall.Boundary d => f z.1 z.2))
    (inj : ∀ s, Injective (f s)) (face : ∀ s, range (f s) = range (F s).boundaryContinuous)
    (x : C(unitInterval, Ambient d)) (avoid : ∀ s u, f s u ≠ x s)
    (start : x 0 ∉ (F 0).image) (t : unitInterval) : x t ∉ (F t).image := by
  let clock (z : unitInterval × RoundBall.Boundary d) := z.1 * t
  have hc : Continuous clock := continuous_fst.mul continuous_const
  let disp : C(unitInterval × RoundBall.Boundary d, Ambient d) :=
    ⟨fun z => f (clock z) z.2 - x (clock z),
     (hf.comp (hc.prodMk continuous_snd)).sub (x.continuous.comp hc)⟩
  have path := SmoothDiskGauss.gaussMap_homotopic disp (fun z => sub_ne_zero.mpr (avoid _ _))
    (f 0) (f t) (x 0) (x t) (fun p => by simp [disp,clock]) (fun p => by simp [disp,clock])
    (avoid 0) (avoid t)
  intro h
  have avoids : x t ∉ range (F t).boundaryContinuous := by
    rw [←face t]
    exact fun ⟨u,hu⟩ => avoid t u hu
  have ht := (F t).image_diff_boundary_subset_interior ⟨h,avoids⟩
  rw [marked_interior _ _ (inj t) (face t)] at ht
  apply start
  apply interior_subset
  rw [marked_interior _ _ (inj 0) (face 0)]
  exact ⟨avoid 0,fun null => ht.2 ((MicroRecipe.nullhomotopic_iff_of_homotopic path).mp null)⟩

/-- Initially disjoint disks stay disjoint if their marked outer spheres move
continuously without crossing. Each slice may use its own unrelated disk
parametrization. -/
theorem filled_disjoint_of_marked_noncrossing (F G : unitInterval → SmoothDiskEmbedding d)
    (f g : unitInterval → C(RoundBall.Boundary d, Ambient d))
    (hf : Continuous (fun z : unitInterval × RoundBall.Boundary d => f z.1 z.2))
    (hg : Continuous (fun z : unitInterval × RoundBall.Boundary d => g z.1 z.2))
    (fi : ∀ t, Injective (f t)) (gi : ∀ t, Injective (g t))
    (fr : ∀ t, range (f t) = range (F t).boundaryContinuous)
    (gr : ∀ t, range (g t) = range (G t).boundaryContinuous)
    (initial : Disjoint (F 0).image (G 0).image)
    (avoid : ∀ t x y, f t x ≠ g t y) (t : unitInterval) :
    Disjoint (F t).image (G t).image := by
  have exterior (H J : unitInterval → SmoothDiskEmbedding d)
      (h j : unitInterval → C(RoundBall.Boundary d, Ambient d))
      (hh : Continuous (fun z : unitInterval × RoundBall.Boundary d => h z.1 z.2))
      (hj : Continuous (fun z : unitInterval × RoundBall.Boundary d => j z.1 z.2))
      (ji : ∀ s, Injective (j s))
      (hr : ∀ s, range (h s) = range (H s).boundaryContinuous)
      (jr : ∀ s, range (j s) = range (J s).boundaryContinuous)
      (init : Disjoint (H 0).image (J 0).image) (apart : ∀ s u v, h s u ≠ j s v)
      (n : RoundBall.Boundary d) : (H t).boundaryMap n ∉ (J t).image := by
    obtain ⟨u,hu⟩ := (hr t).symm ▸ (mem_range_self (f := (H t).boundaryContinuous) n)
    rw [show (H t).boundaryMap n = h t u from hu.symm]
    apply outside_of_avoiding_path J j hj ji jr
      ⟨_,hh.comp (continuous_id.prodMk (continuous_const (y:=u)))⟩ (fun s v => (apart s u v).symm)
    obtain ⟨w,hw⟩ := hr 0 ▸ (mem_range_self (f := h 0) u)
    exact fun bad => disjoint_left.mp init (hw ▸ (H 0).boundary_subset_image (mem_range_self w)) bad
  have left := exterior F G f g hf hg gi fr gr initial avoid
  have right := exterior G F g f hg hf fi gr fr initial.symm (fun s u v => (avoid s v u).symm)
  have cover : (F t).image ⊆ interior (G t).image ∪ (G t).imageᶜ := by
    intro x hx
    by_cases inside : x ∈ (G t).image
    · exact Or.inl ((G t).image_diff_boundary_subset_interior ⟨inside, fun ⟨y,hy⟩ => right y (hy ▸ hx)⟩)
    · exact Or.inr inside
  have conn : IsPreconnected (F t).image := by
    let : PreconnectedSpace (RoundBall.Source d) := isPreconnected_iff_preconnectedSpace.mp
      (convex_closedBall (0 : Ambient d) 1).isPreconnected
    exact isPreconnected_range (F t).map.contMDiff.continuous
  obtain inside | outside := conn.subset_or_subset isOpen_interior (G t).isClosed_image.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover
  · let x := RoundBall.boundaryBasepoint d
    exact (left x (interior_subset (inside (mem_range_self (RoundBall.boundaryInclusion d x))))).elim
  · exact disjoint_left.mpr (fun x hx => outside hx)

/-- Specialization when the disk parametrizations already track the moving
boundary. No control of the interior parametrizations is needed. -/
theorem filled_disjoint_of_noncrossing (F G : unitInterval → SmoothDiskEmbedding d)
    (hf : Continuous (fun z : unitInterval × RoundBall.Boundary d => (F z.1).boundaryMap z.2))
    (hg : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).boundaryMap z.2))
    (initial : Disjoint (F 0).image (G 0).image)
    (avoid : ∀ t x y, (F t).boundaryMap x ≠ (G t).boundaryMap y) (t : unitInterval) :
    Disjoint (F t).image (G t).image :=
  filled_disjoint_of_marked_noncrossing F G (fun s => (F s).boundaryContinuous)
    (fun s => (G s).boundaryContinuous) hf hg (fun s => (F s).boundaryMap_injective)
    (fun s => (G s).boundaryMap_injective) (fun _ => rfl) (fun _ => rfl) initial avoid t

open scoped ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  {bd : SmoothBoundary d M N} {R δ : ℝ}


/-- At a common positive tame scale the whole clearance argument can use
the physical end markings alone. No continuity is required of the chosen
fillings or their boundary parametrizations. -/
theorem fixed_scale_of_marked_noncrossing (control : OuterControl)
    (p q : TameParameterSpace.Point bd R) (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (a b : ∀ t, MarkedAnnularEnd (G t))
    (ha : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((a z.1).mark (z.2,1))))
    (hb : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((b z.1).mark (z.2,1))))
    {ρ : ℝ} (hρ : 0<ρ) (small : ∀ t, control.holds (a t).outer ρ ∧ control.holds (b t).outer ρ)
    (edge : ∀ t, t=0 ∨ t=1 → control.holds (a t).outer R ∧ control.holds (b t).outer R)
    (hδ : 0≤δ) (apart : 0<δ → ∀ t x y, (G t).map ((a t).mark (x,1)) ≠ (G t).map ((b t).mark (y,1)))
    (left : ∀ x∈(a 0).outer.image, ∀ y∈(b 0).outer.image, δ≤dist x y)
    (right : ∀ x∈(a 1).outer.image, ∀ y∈(b 1).outer.image, δ≤dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1≤k ∧
      ∃ U W : MarkedAnnularEnd (Γ t).f, TracksOuterEnds (a s) (b s) U W k ∧
        control.holds U.outer R ∧ control.holds W.outer R ∧
          ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  apply fixed_scale_with_tame_outer_boundaries control p q G hs h₀ h₁ a b ha hb hρ small edge hδ _ left right
  intro hd t
  let face {s : unitInterval} (e : MarkedAnnularEnd (G s)) : C(RoundBall.Boundary d, Ambient d) :=
    ⟨fun n => (G s).map (e.mark (n,1)),
      (G s).map.contMDiff.continuous.comp (e.mark.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have inj {s : unitInterval} (e : MarkedAnnularEnd (G s)) : Injective (face e) := by
    intro u v he
    change (G s).map (e.mark (u,1)) = (G s).map (e.mark (v,1)) at he
    rw [e.physical, e.physical] at he
    exact congrArg Prod.fst (e.embedded he)
  have ran {s : unitInterval} (e : MarkedAnnularEnd (G s)) : range (face e) = range e.outer.boundaryContinuous := by
    change range (fun n => (G s).map (e.mark (n,1))) = range e.outer.boundaryMap
    simp_rw [e.physical]
    exact e.outer_face.symm
  exact filled_disjoint_of_marked_noncrossing _ _ (fun s => face (a s)) (fun s => face (b s))
    ha hb (fun s => inj (a s)) (fun s => inj (b s)) (fun s => ran (a s)) (fun s => ran (b s))
    (disjoint_left.mpr (fun x hx hy => (not_lt_of_ge (left x hx x hy)) (by simpa using hd))) (apart hd) t

/-- A smooth regular family preserving the outer spheres gives the weakened
bridge conclusion. For positive clearance it only needs to avoid crossings
of the spheres themselves. -/
theorem tame_outer_deformation_of_noncrossing (control : OuterControl)
    (p q : TameParameterSpace.Point bd R) (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (a b : ∀ t, MarkedAnnularEnd (G t))
    (ha : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((a z.1).mark (z.2,1))))
    (hb : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((b z.1).mark (z.2,1))))
    (sa : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : unitInterval × RoundBall.Source d => (a z.1).outer.map z.2))
    (sb : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : unitInterval × RoundBall.Source d => (b z.1).outer.map z.2))
    (edge : ∀ t, t=0 ∨ t=1 → control.holds (a t).outer R ∧ control.holds (b t).outer R)
    (hδ : 0≤δ) (dis : 0<δ → ∀ t, ∀ x y, (a t).outer.boundaryMap x ≠ (b t).outer.boundaryMap y)
    (left : ∀ x∈(a 0).outer.image, ∀ y∈(b 0).outer.image, δ≤dist x y)
    (right : ∀ x∈(a 1).outer.image, ∀ y∈(b 1).outer.image, δ≤dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1≤k ∧
      ∃ U W : MarkedAnnularEnd (Γ t).f, TracksOuterEnds (a s) (b s) U W k ∧
        control.holds U.outer R ∧ control.holds W.outer R ∧
          ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  apply tame_outer_deformation_of_smooth_fillings control p q G hs h₀ h₁ a b ha hb sa sb edge hδ _ left right
  intro hd
  have initial : Disjoint (a 0).outer.image (b 0).outer.image :=
    disjoint_left.mpr (fun x hx hy => (not_lt_of_ge (left x hx x hy)) (by simpa using hd))
  have boundaryContinuous (H : unitInterval → SmoothDiskEmbedding d)
      (hc : Continuous (fun z : unitInterval × RoundBall.Source d => (H z.1).map z.2)) :
      Continuous (fun z : unitInterval × RoundBall.Boundary d => (H z.1).boundaryMap z.2) :=
    hc.comp (continuous_id.prodMap (RoundBall.contMDiff_boundaryInclusion d).continuous)
  exact filled_disjoint_of_noncrossing (fun t => (a t).outer) (fun t => (b t).outer)
    (boundaryContinuous (fun t => (a t).outer) sa.continuous)
    (boundaryContinuous (fun t => (b t).outer) sb.continuous) initial (dis hd)

end ExtendibilityPaper.SectionNine.BridgeFrame

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeFrame.tame_outer_deformation_of_noncrossing,
      ``ExtendibilityPaper.SectionNine.BridgeFrame.fixed_scale_of_marked_noncrossing] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
