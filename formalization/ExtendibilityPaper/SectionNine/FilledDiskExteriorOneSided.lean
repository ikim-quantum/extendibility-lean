import ExtendibilityPaper.SectionNine.FilledDiskExteriorTrack

/-! The occupied union of a smooth disk and a one-sided smooth annulus
adjoining its boundary is an actual smooth embedded disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private theorem images_agree_off_track (F G : SmoothDiskEmbedding d)
    (k : C(I × RoundBall.Boundary d, Ambient d))
    (h₀ : ∀ n, k (0,n)=F.boundaryMap n) (h₁ : ∀ n, k (1,n)=G.boundaryMap n)
    {x : Ambient d} (hx : ∀ p, k p≠x) :
    (x∈F.image ↔ x∈G.image) := by
  have hF (n : RoundBall.Boundary d) : F.boundaryContinuous n ≠ x := by
    change F.boundaryMap n≠x
    rw [←h₀ n]
    exact hx _
  have hG (n : RoundBall.Boundary d) : G.boundaryContinuous n ≠ x := by
    change G.boundaryMap n≠x
    rw [←h₁ n]
    exact hx _
  let g : C(I × RoundBall.Boundary d,Ambient d) := ⟨fun p => k p-x,k.continuous.sub continuous_const⟩
  have hg := SmoothDiskGauss.gaussMap_homotopic g (fun p => sub_ne_zero.mpr (hx p))
    F.boundaryContinuous G.boundaryContinuous x x (fun n => congrArg (·-x) (h₀ n).symm)
    (fun n => congrArg (·-x) (h₁ n).symm) hF hG
  have hFn : x∉range F.boundaryMap := fun ⟨n,hn⟩ => hF n hn
  have hGn : x∉range G.boundaryMap := fun ⟨n,hn⟩ => hG n hn
  have hI : x∈interior F.image ↔ x∈interior G.image := by
    rw [F.interior_image_eq_homotopyInterior,G.interior_image_eq_homotopyInterior]
    exact ⟨fun ⟨_,h⟩ => ⟨hG,fun hc => h ((MicroRecipe.nullhomotopic_iff_of_homotopic hg).mpr hc)⟩,
      fun ⟨_,h⟩ => ⟨hF,fun hc => h ((MicroRecipe.nullhomotopic_iff_of_homotopic hg).mp hc)⟩⟩
  exact ⟨fun h => interior_subset (hI.mp (F.image_diff_boundary_subset_interior ⟨h,hFn⟩)),
    fun h => interior_subset (hI.mpr (G.image_diff_boundary_subset_interior ⟨h,hGn⟩))⟩

/-- An embedded closed slab adjoining the original disk on its unoccupied
side gives an exact smooth filling of their union, with the outgoing
material sphere as its entire boundary. -/
theorem exists_one_sided_occupied_filling
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d)
    (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map)) :
    ∃ G : SmoothDiskEmbedding d, range G.boundaryMap=range (fun n => A.map (n,1)) ∧
      G.image=F.image ∪ range A.map := by
  obtain ⟨e,he⟩ := exists_one_sided_transfer A ha
  let G := F.postcompose e
  have hout : range G.boundaryMap=range (fun n => A.map (n,1)) := by
    change range (e ∘ F.boundaryMap)=_
    rw [range_comp,hin,←range_comp]
    exact congrArg range (funext he)
  obtain ⟨U,π,hU,hBU,hπ,hπb⟩ := exists_slice_retraction A ha 0
  let ρ (n : RoundBall.Boundary d) := π (F.boundaryMap n)
  have hmem (n : RoundBall.Boundary d) : F.boundaryMap n ∈ range (fun m => A.map (m,0)) := by
    rw [←hin]
    exact mem_range_self n
  have hρ (n : RoundBall.Boundary d) : A.map (ρ n,0)=F.boundaryMap n := by
    obtain ⟨m,hm⟩ := hmem n
    change A.map (π (F.boundaryMap n),0)=_
    rw [←hm,hπb]
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr (fun n =>
    (hπ.continuousOn.continuousAt (hU.mem_nhds (hBU (hmem n)))).comp
      F.boundaryMap.contMDiff.continuous.continuousAt)
  let k : C(I × RoundBall.Boundary d,Ambient d) := ⟨fun p => A.map (ρ p.2,p.1),
    A.map.contMDiff.continuous.comp ((hρc.comp continuous_snd).prodMk continuous_fst)⟩
  have h₁ (n : RoundBall.Boundary d) : k (1,n)=G.boundaryMap n :=
    (he (ρ n)).symm.trans (congrArg e (hρ n))
  have hoff {x : Ambient d} (hx : x∉range A.map) : x∈F.image ↔ x∈G.image :=
    images_agree_off_track F G k hρ h₁ (fun p hp => hx ⟨_,hp⟩)
  have hsub : F.image⊆G.image := by
    rw [←F.closure_interior_image]
    apply G.isClosed_image.closure_subset_iff.mpr
    intro x hx
    exact (hoff (fun h => Set.disjoint_left.mp hadj hx h)).mp (interior_subset hx)
  refine ⟨G,hout,Subset.antisymm (fun x hx => ?_) (union_subset hsub ?_)⟩
  · by_cases h : x∈range A.map
    · exact Or.inr h
    · exact Or.inl ((hoff h).mpr hx)
  · rintro _ ⟨⟨n,s⟩,rfl⟩
    by_cases hs : s=1
    · subst s
      have h : A.map (n,1)∈frontier G.image := by
        rw [←G.boundaryMap_range_eq_frontier,hout]
        exact ⟨n,rfl⟩
      exact G.isClosed_image.closure_eq ▸ h.1
    let ray (t : I) := A.map (n,t*s)
    have hcont : Continuous ray := A.map.contMDiff.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
    have havoid (t : I) : ray t ∉ frontier G.image := by
      rw [←G.boundaryMap_range_eq_frontier,hout]
      rintro ⟨m,hm⟩
      have heq : (1:ℝ)=t.val*s.val := congrArg (fun p : RoundAnnulus.Source d => p.2.val) (ha hm)
      have hlt : s.val<1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
      linarith [mul_le_mul_of_nonneg_right t.property.2 s.property.1]
    have hrange : range ray ⊆ interior G.image ∪ G.imageᶜ := by
      rintro _ ⟨t,rfl⟩
      by_cases h : ray t∈G.image
      · exact Or.inl (G.image_diff_boundary_subset_interior ⟨h,
          G.boundaryMap_range_eq_frontier ▸ havoid t⟩)
      · exact Or.inr h
    have hcon := (isPreconnected_range hcont).subset_or_subset isOpen_interior
      G.isClosed_image.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hrange
    obtain h | h := hcon
    · have h1 := interior_subset (h (mem_range_self (1:I)))
      simpa [ray] using h1
    · have hn := h (mem_range_self (0:I))
      have h0b : A.map (n,0) ∈ range F.boundaryMap := by rw [hin]; exact ⟨n,rfl⟩
      obtain ⟨m,hm⟩ := h0b
      have hmF : F.boundaryMap m∈F.image := ⟨_,rfl⟩
      exact (hn (by simpa [ray,hm] using hsub hmF)).elim

/-- Arbitrarily large round enclosures of the exact occupied disk and
one-sided annulus have smooth embedded exterior annuli, with prescribed
round outer depth. -/
theorem exists_exterior_of_one_sided_annulus
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d)
    (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map))
    (c : Ambient d) {depth : ℝ} (hd : 0≤depth) :
    let K := F.image ∪ range A.map
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L, L₀<L →
      ∃ B : ExteriorAnnulus K (interior K) c L depth,
        range (B.map ∘ RoundAnnulus.innerInclusion d)=range (fun n => A.map (n,1)) := by
  obtain ⟨G,hG,hK⟩ := exists_one_sided_occupied_filling A ha F hin hadj
  obtain ⟨C,hC,_,hall⟩ := exists_round_enclosure G c zero_lt_one hd
  dsimp only
  rw [←hK]
  refine ⟨max C 1 + depth,by linarith [le_max_left C 1],fun L hL => ?_⟩
  obtain ⟨B,hB⟩ := hall L hL
  exact ⟨B,hB.trans hG⟩

/-- At every sufficiently small positive scale the actual exterior of the
occupied union admits the relative tame path to the round terminal collar. -/
theorem exists_terminal_paths_of_one_sided_annulus
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d)
    (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map)) :
    let K := F.image ∪ range A.map
    ∃ (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g)
      (hreg : ∀ z, g z=1 → 0<‖fderiv ℝ g z‖),
      {z | g z≤1}=K ∧ {z | g z<1}=interior K ∧
      ∃ R : ℝ, 0<R ∧ ∀ Q (hQ : 0<Q), Q≤R → ∀ c : Ambient d,
        HasTerminalPaths g hg 1 Q c hQ hreg := by
  obtain ⟨G,_,hK⟩ := exists_one_sided_occupied_filling A ha F hin hadj
  dsimp only
  rw [←hK]
  exact exists_tame_terminal_paths G

end ExtendibilityPaper.SectionNine.FilledDiskExterior
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_one_sided_occupied_filling,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_exterior_of_one_sided_annulus,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_terminal_paths_of_one_sided_annulus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
