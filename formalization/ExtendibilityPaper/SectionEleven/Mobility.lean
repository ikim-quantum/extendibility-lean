import ExtendibilityPaper.SectionEleven.AnnulusTransport
import ExtendibilityPaper.SectionEleven.RoundCover
import ExtendibilityPaper.SectionEleven.RoundEndpoints

/-! Proposition `prop:mobility` for a locally finite Euclidean spin lattice.
The local operation is a finite-dimensional CPTP channel on a single bounded
ball. Its action on each finite exterior tensored with the ball is the
identity on the exterior tensored with that channel. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff ComplexOrder
namespace ExtendibilityPaper.SectionEleven
open Geometry TameParameterSpace TameRelative RoundAnnulus WorkingCollar
open FiniteSystem SectionTen TameStateFamily Geometry.MicroRecipe

universe u
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {ι : Type*} (K : LocalHamiltonian H.siteBasis ι)
variable {σ ρ : GlobalState H.siteBasis} {micro r R : ℝ}

/-- Excitations in balls of radius at least R may be moved between any two centers.
Here r is the local reference radius, and buffer is the outer radius of an
LTQO neighborhood of an r-ball. The reference ground state and the one
initial excitation are the only density-matrix inputs. -/
theorem mobility (c₀ c₁ : Ambient d) (radius buffer : ℝ) (hRad : R ≤ radius)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U := univ) (R := R) σ)
      (standardScheduledConfigurations d micro r))
    (hrange : ∀ j, ∀ a ∈ K.support j, ∀ b ∈ K.support j, dist (H.position a) (H.position b) < r)
    (hrb : r ≤ buffer) (hltqo : ∀ c : Ambient d, K.LTQO
      (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball (x := c) hrb)))
    (hσ : ZeroOutside K ∅ σ)
    (hρ : ZeroOutside K (H.regionSites (closedBall c₀ radius) isBounded_closedBall) ρ) :
    ∃ L : ℝ, closedBall c₀ radius ⊆ closedBall c₀ L ∧
      closedBall c₁ radius ⊆ closedBall c₀ L ∧
      ∃ Φ : QChannel (H.RegionBasis (closedBall c₀ L) isBounded_closedBall)
          (H.RegionBasis (closedBall c₀ L) isBounded_closedBall),
        ZeroOutside K (H.regionSites (closedBall c₁ radius) isBounded_closedBall) (applyLocal Φ ρ) := by
  have haR := MainScales.constants_working_width_lt hr hscale
  have hR : 0 < R := by linarith
  let s := radius+buffer+2*r+1
  have hs : R ≤ s := by dsimp [s]; linarith
  obtain ⟨L,hL,h₀,h₁,e,heCore,heOuter,p,q,⟨γ⟩,hp,hq⟩ :=
    exists_round_path c₀ c₁ hR hs hRad haR
  let B := closedBall c₀ L
  let V := visibleRegion (boundary d) (8*r)
  let W := selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)
  let F := terminalReference d c₀ L R hR hL
  let a := 8*r
  have ha : 0 ≤ a := by dsimp [a]; linarith
  let src' := workingSource H p.val.val a ha haR
  let dst' := workingSource H q.val.val a ha haR
  have srcEq : src'.map = (shellPoint c₀ hR hs h₀).completedMap a :=
    congrArg (fun v : Point (boundary d) R => v.completedMap a) hp
  have dstEq : dst'.map = e ∘ (shellPoint c₀ hR hRad h₁).completedMap a := hq
  have hsW : src'.map '' W = {z | s-2*r < dist z c₀ ∧ dist z c₀ ≤ L} := by
    rw [srcEq]
    exact shellPoint_witness c₀ hR hs h₀ hr haR
  have htW : dst'.map '' W = e '' {z | radius-2*r < dist z c₀ ∧ dist z c₀ ≤ L} := by
    rw [dstEq, Set.image_comp, shellPoint_witness c₀ hR hRad h₁ hr haR]
  have htV : dst'.map '' V = e '' {z | radius ≤ dist z c₀ ∧ dist z c₀ ≤ L} := by
    rw [dstEq, Set.image_comp, shellPoint_visible c₀ hR hRad h₁ a]
  have heB := preserves_outer_ball c₀ e heOuter
  have hXB : closedBall c₀ radius ⊆ B :=
    closedBall_subset_closedBall (by dsimp [s] at h₀; linarith)
  have hYB : closedBall c₁ radius ⊆ B := by
    intro z hz
    let y := z-(c₁-c₀)
    have hy : dist y c₀ = dist z c₁ := by
      simp only [y, dist_eq_norm]
      congr 1
      abel
    have hey := heCore y (mem_closedBall.mpr (by rw [hy]; linarith [mem_closedBall.mp hz]))
    change e y = (z-(c₁-c₀))+(c₁-c₀) at hey
    rw [sub_add_cancel] at hey
    change dist z c₀ ≤ L
    rw [← hey]
    exact (heB y).mpr (by rw [hy]; linarith [mem_closedBall.mp hz])
  have hpW : src'.map '' W ⊆ B := by rw [hsW]; exact fun z hz => hz.2
  have hqW : dst'.map '' W ⊆ B := by
    rw [htW]
    rintro _ ⟨z,hz,rfl⟩
    exact (heB z).mpr hz.2
  have hpinj : InjOn src'.map W := by
    rw [srcEq]
    exact (shellPoint_embedding c₀ hR hs h₀ ha haR).injective.injOn
  have hqembed : IsEmbedding dst'.map := by
    rw [dstEq]
    exact e.toHomeomorph.isEmbedding.comp (shellPoint_embedding c₀ hR hRad h₁ ha haR)
  have hbuf := ltqoBuffers_of_clearance (U := (univ : Set (Ambient d))) (R := R)
    K src' c₀ radius buffer hr hrb (W := W) (by
      rw [hsW]
      intro z hz
      dsimp [s] at hz
      linarith [hz.1]) hltqo
  have phys : PhysicalFixedCollar.physicalRegion F = shell d c₀ L R :=
    terminal_collar_physical_image d c₀ L R hR hL
  let C := H.regionSites (PhysicalFixedCollar.physicalRegion F) (PhysicalFixedCollar.physicalRegion_bounded F)
  have hCX : Disjoint C (H.regionSites (closedBall c₀ radius) isBounded_closedBall) := by
    refine Finset.disjoint_left.mpr fun i hi hx => ?_
    have hc := (H.mem_regionSites _ _ _).mp hi
    rw [phys] at hc
    have hd := mem_closedBall.mp ((H.mem_regionSites _ _ _).mp hx)
    dsimp [s] at h₀
    linarith [hc.1]
  refine ⟨L,hXB,hYB,?_⟩
  apply mobility_of_buffered_path (K := K) (hσ := hσ) (hρ := hρ) (F := F) (hr := hr)
    (hmicro := hmicro) (hsmall := hsmall) (hscale := hscale) (hdata := hdata) (γ := γ)
    (hZ := isBounded_closedBall) (hp := hpinj) (hpZ := hpW) (hqW := hqembed.injective.injOn)
    (hqWZ := hqW) (hbuf := hbuf) (hXB := H.regionSites_mono _ _ hXB) (hCX := hCX)
  apply round_term_cover K dst' _ c₀ c₁ L radius r R hqembed
  · rw [htV]
    intro z hz
    refine ⟨e.symm z, ⟨?_, (heB _).mp (by simpa using hz.1)⟩, e.apply_symm_apply z⟩
    exact (preimage_outside_hole c₀ c₁ e (by linarith : radius ≤ radius+R) heCore
      (lt_of_not_ge hz.2)).le
  · change ball c₀ L \ closedBall c₁ (radius-r) ⊆ dst'.map '' W
    rw [htW]
    intro z hz
    refine ⟨e.symm z, ⟨?_, (heB _).mp (by simpa using (mem_ball.mp hz.1).le)⟩, e.apply_symm_apply z⟩
    have hh := preimage_outside_hole c₀ c₁ e (by linarith : radius-r ≤ radius+R) heCore
      (lt_of_not_ge hz.2)
    linarith
  · intro i hi hnear
    apply (H.mem_regionSites _ _ i).mpr
    rw [phys]
    exact ⟨by linarith, hi⟩
  · exact hrange

/-- Expectation-value formulation for arbitrary positive finite-range
interactions. LTQO uses their local zero-energy spaces. -/
theorem mobility_positive_terms (support : ι → Finset H.Site)
    (h : (i : ι) → Operator (Basis H.siteBasis (support i))) (hpos : ∀ i, (h i).PosSemidef)
    (c₀ c₁ : Ambient d) (radius buffer : ℝ) (hRad : R ≤ radius)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U := univ) (R := R) σ)
      (standardScheduledConfigurations d micro r))
    (hrange : ∀ j, ∀ a ∈ support j, ∀ b ∈ support j, dist (H.position a) (H.position b) < r)
    (hrb : r ≤ buffer) (hltqo : ∀ c : Ambient d, (kernelHamiltonian support h hpos).LTQO
      (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball (x := c) hrb)))
    (hσ : ∀ i, energy (h i) (σ.state (support i)) = 0)
    (hρ : ∀ i, Disjoint (support i) (H.regionSites (closedBall c₀ radius) isBounded_closedBall) →
      energy (h i) (ρ.state (support i)) = 0) :
    ∃ L : ℝ, closedBall c₀ radius ⊆ closedBall c₀ L ∧ closedBall c₁ radius ⊆ closedBall c₀ L ∧
      ∃ Φ : QChannel (H.RegionBasis (closedBall c₀ L) isBounded_closedBall)
          (H.RegionBasis (closedBall c₀ L) isBounded_closedBall),
        ∀ i, Disjoint (support i) (H.regionSites (closedBall c₁ radius) isBounded_closedBall) →
          energy (h i) ((applyLocal Φ ρ).state (support i)) = 0 := by
  obtain ⟨L,hX,hY,Φ,hΦ⟩ := mobility (kernelHamiltonian support h hpos) c₀ c₁ radius buffer
    hRad hr hmicro hsmall hscale hdata hrange hrb hltqo
    ((zeroOutside_kernelHamiltonian_iff support h hpos ∅ σ).mpr (fun i _ => hσ i))
    ((zeroOutside_kernelHamiltonian_iff support h hpos _ ρ).mpr hρ)
  exact ⟨L,hX,hY,Φ,(zeroOutside_kernelHamiltonian_iff support h hpos _ _).mp hΦ⟩

end ExtendibilityPaper.SectionEleven
