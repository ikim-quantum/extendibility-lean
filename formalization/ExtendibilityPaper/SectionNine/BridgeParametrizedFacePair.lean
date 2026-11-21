import ExtendibilityPaper.SectionNine.BridgeCapTubeFacesCollar
import ExtendibilityPaper.SectionNine.BridgeCapParametrizedPlacement
import ExtendibilityPaper.SectionNine.BridgeCapRimExtension

/-! Pointwise placement of both attaching disks of a handle.

The face parameters include the rim. Changes made in one angular chart
fix the complementary chart. Thus the two independently obtained
orthogonal changes of disk parameter can be realized by the same
diffeomorphism of the middle ball. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "Chart" => OpenPartialHomeomorph S E

/-- On the whole closed face the only residual change of parameter is an
orthogonal linear map. Sphere points outside the chart are fixed. -/
theorem place_face_in_chart (f : RoundBall.Source m → S)
    (sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (φ₀ : SphereMark (m+1)) (e : Chart) (inside : ∀ x, φ₀ (f x) ∈ e.source)
    (all : e.target = univ) (se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source)
    (si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target) {r : ℝ} (hr : 0 < r) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {b : ℝ}, 3/4 ≤ b → A (b • n.val) = b • (φ n : V)) ∧
      EqOn φ id e.sourceᶜ ∧ ∀ x, φ (φ₀ (f x)) = e.symm (r • O x.val) := by
  obtain ⟨D,coord⟩ := chart_disk f sm inj reg φ₀ e se si inside
  obtain ⟨u,ball,su,sui,agree⟩ := chart_of_disk_embedding D
  obtain ⟨O,K,H,compact,smooth,start,fixed,place⟩ :=
    place_parametrized_chart_disk u su sui zero_lt_one hr ball
  obtain ⟨A,φ,normA,core,collar,act,off⟩ :=
    lift_cap_chart_motion_supported e all se si H smooth start compact fixed
  refine ⟨O,A,φ,normA,core,collar,off,fun x => ?_⟩
  have eq := agree x.property
  change u x.val = D.ambientMap x.val at eq
  rw [D.ambientMap_coe,coord] at eq
  rw [act _ (inside x),←eq,place x.val x.property]

/-- Carry two parametrized faces into opposite disjoint charts by a
single radial reparametrization. The resulting formula also fixes the
radial parameter on the entire outer collar. -/
theorem place_two_faces_in_charts (f : Bool → RoundBall.Source m → S)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (reg : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (φ₀ : SphereMark (m+1)) (e : Bool → Chart)
    (inside : ∀ i x, φ₀ (f i x) ∈ (e i).source)
    (all : ∀ i, (e i).target = univ)
    (se : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i) (e i).source)
    (si : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i).symm (e i).target)
    (apart : Disjoint (e false).source (e true).source) {r : ℝ} (hr : 0 < r) :
    ∃ (O : Bool → E ≃ₗᵢ[ℝ] E) (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {b : ℝ}, 3/4 ≤ b → A (b • n.val) = b • (φ n : V)) ∧
      ∀ i x, φ (φ₀ (f i x)) = (e i).symm (r • O i x.val) := by
  choose O A φ normA core rad off place using fun i =>
    place_face_in_chart (f i) (sm i) (inj i) (reg i) φ₀ (e i) (inside i)
      (all i) (se i) (si i) hr
  refine ⟨O,(A false).trans (A true),(φ false).trans (φ true),
    fun x => ((normA true) _).trans (normA false x),?_,?_,?_⟩
  · intro x hx
    change A true (A false x) = x
    rw [show A false x = x from core false hx]
    exact core true hx
  · intro n b hb
    change A true (A false (b • n.val)) = b • (φ true (φ false n)).val
    rw [rad false n hb,rad true (φ false n) hb]
  · intro i x
    cases i
    · change φ true (φ false (φ₀ (f false x))) = _
      rw [place false x]
      exact off true (fun h => disjoint_left.mp apart
        ((e false).map_target (all false ▸ mem_univ _)) h)
    · change φ true (φ false (φ₀ (f true x))) = _
      rw [show φ false (φ₀ (f true x)) = φ₀ (f true x) from
        off false (fun h => disjoint_left.mp apart h (inside true x)),place true x]


/-- Two arbitrary faces can be normalized in any fixed pair of disjoint
charts containing the opposite model caps. No chart of the original
attaching disks is prescribed. -/
theorem normalize_face_pair_in_charts (f : Bool → RoundBall.Source m → S)
    (sm : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (reg : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apart : Disjoint (range (f false)) (range (f true)))
    (p : S) (e : Bool → Chart)
    (caps : ∀ i, stdCap (facePole p i) (1/2) '' closedBall 0 1 ⊆ (e i).source)
    (all : ∀ i, (e i).target = univ)
    (se : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i) (e i).source)
    (si : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i).symm (e i).target)
    (disj : Disjoint (e false).source (e true).source) :
    ∃ (O : Bool → E ≃ₗᵢ[ℝ] E) (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1)),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      (∀ (n : S) {r : ℝ}, 3/4 ≤ r → A (r • n.val) = r • (φ n : V)) ∧
      ∀ i x, φ (f i x) = (e i).symm (O i x.val) := by
  obtain ⟨B,χ,normB,coreB,shellB,faces⟩ := straighten_face_pair_caps f sm inj reg apart
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1) p
  have inside (i : Bool) (x : RoundBall.Source m) : χ (f i x) ∈ (e i).source :=
    caps i (faces i ▸ (show χ (f i x) ∈ χ '' range (f i) from ⟨_,⟨x,rfl⟩,rfl⟩))
  obtain ⟨O,A,φ,normA,coreA,shellA,h⟩ :=
    place_two_faces_in_charts f sm inj reg χ e inside all se si disj zero_lt_one
  refine ⟨O,B.trans A,χ.trans φ,fun x => (normA _).trans (normB x),?_,?_,?_⟩
  · intro x hx
    change A (B x) = x
    rw [show B x = x from coreB hx]
    exact coreA hx
  · intro n r hr
    change A (B (r • n.val)) = r • (φ (χ n)).val
    rw [shellB n hr,shellA (χ n) hr]
  · intro i x
    simpa using h i x

/-- The action of an orthogonal change of parameter on the closed disk. -/
def faceParameter (O : E ≃ₗᵢ[ℝ] E) (x : RoundBall.Source m) : RoundBall.Source m :=
  ⟨O x.val,mem_closedBall_zero_iff.mpr ((O.norm_map x.val).le.trans
    (mem_closedBall_zero_iff.mp x.property))⟩

/-- Match two pairs point by point throughout the outer collar. Both
linear changes of parameter are allowed to reverse orientation. -/
theorem match_parametrized_faces_in_charts (f g : Bool → RoundBall.Source m → S)
    (sf : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (injf : ∀ i, Injective (f i))
    (regf : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (sg : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (g i)) (injg : ∀ i, Injective (g i))
    (regg : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (g i) x))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (p : S) (e : Bool → Chart)
    (caps : ∀ i, stdCap (facePole p i) (1/2) '' closedBall 0 1 ⊆ (e i).source)
    (all : ∀ i, (e i).target = univ)
    (se : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i) (e i).source)
    (si : ∀ i, ContMDiffOn (𝓡 m) (𝓡 m) ∞ (e i).symm (e i).target)
    (disj : Disjoint (e false).source (e true).source) :
    ∃ (A : V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      ∀ i x (r : ℝ), 3/4 ≤ r →
        A (r • (f i x).val) = r • (g i (faceParameter (O i) x)).val := by
  obtain ⟨J,A,φ,normA,coreA,radA,placeA⟩ :=
    normalize_face_pair_in_charts f sf injf regf apartf p e caps all se si disj
  obtain ⟨K,B,χ,normB,coreB,radB,placeB⟩ :=
    normalize_face_pair_in_charts g sg injg regg apartg p e caps all se si disj
  let O (i : Bool) := (J i).trans (K i).symm
  refine ⟨A.trans B.symm,O,?_,?_,?_⟩
  · intro x
    change ‖B.symm (A x)‖ = ‖x‖
    rw [←normB (B.symm (A x)),B.apply_symm_apply,normA]
  · intro x hx
    change B.symm (A x) = x
    rw [show A x = x from coreA hx]
    exact B.injective ((B.apply_symm_apply x).trans (coreB hx).symm)
  · intro i x r hr
    have eq : χ (g i (faceParameter (O i) x)) = φ (f i x) := by
      rw [placeB,placeA]
      change (e i).symm (K i ((K i).symm (J i x.val))) = _
      rw [(K i).apply_symm_apply]
    change B.symm (A (r • (f i x).val)) = _
    rw [radA (f i x) hr,←eq,collar_symm B χ radB _ hr,χ.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_parametrized_faces_in_charts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
