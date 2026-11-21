import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapTameFamily
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds
import ExtendibilityPaper.Geometry.TameSelectedEnclosureSimilarity

/-! Actual supported flap motions preserve the enclosing ball and the
moving-boundary clearance. Thus selected witnesses stay in that same ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "K" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb

private theorem supported_mem (e : Ambient d ≃ₘ[ℝ] Ambient d)
    (he : ∀z,z∉F.image→e z=z) {S : Set (Ambient d)} (hS : F.image⊆S)
    {x : Ambient d} (hx : x∈S) : e x∈S := by
  by_contra h
  have hf := he (e x) (fun hz => h (hS hz))
  have hh := e.injective hf
  exact h (hh.symm ▸ hx)

include hcover hmargin hb in
/-- The actual two supported physical motions preserve any set containing
the disk. The native copy labels remain untouched. -/
theorem regularCompatibleHostMotion_mem
    (p q : ℝ→Ambient d ≃ₘ[ℝ] Ambient d)
    (hp : ∀t z,z∉F.image→p t z=z) (hq : ∀t z,z∉F.image→q t z=z)
    {S : Set (Ambient d)} (hS : F.image⊆S) (t : ℝ) (x : H) (hx : P x∈S) :
    F.regularCompatibleHostMotion i ha _ p q t x ∈ S := by
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  rcases DoubledCompactSource.physical_mem_or_height_pos_or_neg
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall) hne
    (F.regularCompatibleSharedRegion_subset_exterior i ha) x with he | hl | hr
  · rwa [F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq t x he]
  · rw [F.regularCompatibleHostMotion_eq_left i ha _ isClosed_closedBall hne p q hp hq t x hl]
    exact F.supported_mem (p t) (hp t) hS hx
  · rw [F.regularCompatibleHostMotion_eq_right i ha _ isClosed_closedBall hne p q hp hq t x hr]
    exact F.supported_mem (q t) (hq t) hS hx

/-- Quantitative bounds for the actual supported host motion. -/
theorem regularCompatibleHostMotion_enclosure
    (p q : ℝ→Ambient d ≃ₘ[ℝ] Ambient d)
    (hp : ∀t z,z∉F.image→p t z=z) (hq : ∀t z,z∉F.image→q t z=z) (t : ℝ) :
    (∀x : H,F.regularCompatibleHostMotion i ha _ p q t x∈closedBall F.outerBallCenter (L+b)) ∧
    (∀n : N,n∉K→F.regularCompatibleHostMotion i ha _ p q t n.val∈ball F.outerBallCenter (L-depth)) := by
  have hsmall : F.image⊆ball F.outerBallCenter (L-depth) :=
    (self_subset_thickening (by positivity : 0<2*a) F.image).trans hcover
  constructor
  · intro x
    apply F.regularCompatibleHostMotion_mem i ha hcover hmargin hb p q hp hq
      (hsmall.trans ((ball_subset_ball (show L-depth≤L+b by linarith)).trans ball_subset_closedBall)) t x
    rcases DoubledCompactSource.exists_copy x with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> exact z.property.1
  · intro n hn
    exact F.regularCompatibleHostMotion_mem i ha hcover hmargin hb p q hp hq hsmall t n.val
      (F.regularCompatibleHostBoundary_nonouter_lt i htame hΓ ha haR hL hcover hmargin hb n hn)

theorem exists_regularCompatibleHostFlapDeformation_enclosed :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ∃ g : ℝ → ImmersedRegion d H N,
      (∀ t, (g t).boundary=(I).boundary) ∧
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ×H => (g z.1).map z.2) ∧
      g 0=I ∧
      IsClosedEmbedding (g 1).map ∧
      (∀ t x, P x∉F.image → (g t).map x=P x) ∧
      ∀t, (∀x : H,(g t).map x∈closedBall F.outerBallCenter (L+b)) ∧
        (∀n : N,n∉K→(g t).map n.val∈ball F.outerBallCenter (L-depth)) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  obtain ⟨p,q,hps,hqs,hzero,hfix,hend⟩ :=
    F.exists_regularCompatibleSeparatedFlapMotions i ha
      (closedBall F.outerBallCenter (L+b)) (isCompact_closedBall _ _) hne
  have hp : ∀ t x, x∉F.image → p t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).1
  have hq : ∀ t x, x∉F.image → q t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).2
  let g := F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs
  refine ⟨g,fun _ => rfl,?_,?_,hend,?_,?_⟩
  · exact F.contMDiff_regularCompatibleHostMotion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs
  · exact F.regularCompatibleHostMotionImmersion_zero i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs hzero
  · exact F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq

  · intro t
    exact F.regularCompatibleHostMotion_enclosure i htame hΓ ha haR hL hcover hmargin hb p q hp hq t

local notation "pt" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb
local notation "ref" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb
local notation "Q" => regularCompatibleTameRadius d a

theorem exists_regularCompatibleHostFlapTameFamily_enclosed :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
      ∃ p : unitInterval → Point (I).boundary ε,
        Continuous p ∧ p 0=(pt).restrictScale hε hεQ ∧
        IsClosedEmbedding (p 1).f.map ∧
        IsClosedEmbedding ((p 1).completedMap (ε/2)) ∧
        (∀ t, EqOn (p t).f.map (I).map (ref).collar.region) ∧
        ∀t, (range (p t).f.map ⊆ closedBall F.outerBallCenter (L+b)) ∧
          (∀n : N,n∉K→(p t).f.map ((I).boundary.inclusion n)∈ball F.outerBallCenter (L-depth)) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  let : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  obtain ⟨g,hboundary,hsmooth,hzero,hend,hfixed,henclosed⟩ :=
    F.exists_regularCompatibleHostFlapDeformation_enclosed i htame hΓ ha haR hL hcover hmargin hb
  obtain ⟨δ,hδ,p,hp,hpf⟩ := (pt).collar.exists_uniform_tame_unitInterval
    (pt).positive g (fun t => (hboundary t).symm) hsmooth
  have hp1 : IsClosedEmbedding (p 1).f.map := by
    rw [hpf 1]
    exact hend
  obtain ⟨η,hη,_,hηemb⟩ := (p 1).exists_small_embedded_completion hp1.injective
  let ε := min δ (min Q η)
  have hε : 0<ε := lt_min hδ (lt_min (regularCompatibleTameRadius_pos d ha) hη)
  have hεδ : ε≤δ := min_le_left _ _
  have hεQ : ε≤Q := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε≤η := (min_le_right _ _).trans (min_le_right _ _)
  let q : unitInterval → Point (I).boundary ε := fun t => (p t).restrictScale hε hεδ
  have hqf (t : unitInterval) : (q t).f = g t.val := hpf t
  refine ⟨ε,hε,hεQ,q,(Point.continuous_restrictScale hε hεδ).comp hp,?_,?_,?_,?_,?_⟩
  · apply Point.eq_of_map_eq
    intro x
    change (q 0).f.map x=(I).map x
    rw [hqf 0]
    exact congrArg (fun f => (f : ImmersedRegion d H _).map x) hzero
  · change IsClosedEmbedding (p 1).f.map
    exact hp1
  · change IsClosedEmbedding ((p 1).completedMap (ε/2))
    exact hηemb (ε/2) (half_pos hε).le ((half_le_self hε.le).trans hεη)
  · intro t x hx
    rw [hqf t]
    exact hfixed t.val x (F.regularCompatibleHostReference_region_exterior i htame hΓ ha haR hL hcover hmargin hb hx)

  · intro t
    constructor
    · rintro _ ⟨x,rfl⟩
      rw [hqf t]
      exact (henclosed t.val).1 x
    · intro n hn
      rw [hqf t]
      exact (henclosed t.val).2 n hn


/-- The actual constructed family has selected witnesses inside the same amplified outer ball. -/
theorem exists_regularCompatibleHostFlapTameFamily_selected_enclosure :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
    letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
      ∃ p : unitInterval → Point (I).boundary ε,
        Continuous p ∧ p 0=(pt).restrictScale hε hεQ ∧
        IsClosedEmbedding (p 1).f.map ∧
        IsClosedEmbedding ((p 1).completedMap (ε/2)) ∧
        (∀ t, EqOn (p t).f.map (I).map (ref).collar.region) ∧
        ∀t (s : ℝ) (hs : 0<s) (width w : ℝ), w≤s*(depth+b) →
          (Point.similarity (F.outerBallCenter-s•F.outerBallCenter) s hs
            (LinearIsometryEquiv.refl ℝ (Ambient d)) (p t)).completedMap width ''
              WorkingCollar.selectedWitnessRegion (I).boundary width K w ⊆
                closedBall F.outerBallCenter (s*(L+b)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  obtain ⟨ε,hε,hεQ,p,hp,hzero,hend,hcompletion,hfixed,henclosed⟩ :=
    F.exists_regularCompatibleHostFlapTameFamily_enclosed i htame hΓ ha haR hL hcover hmargin hb
  refine ⟨ε,hε,hεQ,p,hp,hzero,hend,hcompletion,hfixed,?_⟩
  intro t s hs width w hw
  apply (p t).centeredSimilarity_selectedWitness_subset_closedBall K F.outerBallCenter
    (L+b) (depth+b) s hs (henclosed t).1
  · intro n hn
    have h := (mem_ball.mp ((henclosed t).2 n hn)).le
    change dist ((p t).f.map ((I).boundary.inclusion n)) F.outerBallCenter≤(L+b)-(depth+b)
    linarith
  · exact hw


/-- Enclosure for any supplied genuine Point with the exact supported-motion
map. No new family or normal is chosen by this wrapper. -/
theorem regularCompatibleHostMotion_point_selected_enclosure
    (p q : ℝ→Ambient d ≃ₘ[ℝ] Ambient d)
    (hp : ∀t z,z∉F.image→p t z=z) (hq : ∀t z,z∉F.image→q t z=z)
    (t : ℝ) {ε : ℝ} :
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  ∀v : Point (I).boundary ε,
    (∀x,v.f.map x=F.regularCompatibleHostMotion i ha _ p q t x) →
    ∀ (s : ℝ) (hs : 0<s) (width w : ℝ), w≤s*(depth+b) →
      (Point.similarity (F.outerBallCenter-s•F.outerBallCenter) s hs
        (LinearIsometryEquiv.refl ℝ (Ambient d)) v).completedMap width ''
          WorkingCollar.selectedWitnessRegion (I).boundary width K w ⊆
            closedBall F.outerBallCenter (s*(L+b)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro v hv s hs width w hw
  have hbounds := F.regularCompatibleHostMotion_enclosure i htame hΓ ha haR hL hcover hmargin hb p q hp hq t
  apply v.centeredSimilarity_selectedWitness_subset_closedBall K F.outerBallCenter
    (L+b) (depth+b) s hs
  · rintro _ ⟨x,rfl⟩
    rw [hv]
    exact hbounds.1 x
  · intro n hn
    rw [hv]
    have hd := mem_ball.mp (hbounds.2 n hn)
    change dist (F.regularCompatibleHostMotion i ha _ p q t ((I).boundary.inclusion n)) F.outerBallCenter<L-depth at hd
    change dist (F.regularCompatibleHostMotion i ha _ p q t ((I).boundary.inclusion n)) F.outerBallCenter≤(L+b)-(depth+b)
    linarith
  · exact hw

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_point_selected_enclosure,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_mem,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostMotion_enclosure,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapDeformation_enclosed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapTameFamily_enclosed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapTameFamily_selected_enclosure] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
