import ExtendibilityPaper.SectionNine.BridgeCapStandardAttachment
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Build the auxiliary immersion on the original material manifold from
its annulus and handle sheets. The physical map may overlap itself. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)} {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

omit [NeZero m] in
theorem regular_postchart {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : OpenPartialHomeomorph E₁ E₂)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {g : M → E₁} {x : M} (hx : g x∈e.source) (dg : MDifferentiableAt (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)
    (reg : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₁) g x)) :
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,E₂) (e ∘ g) x) := by
  have de := (se.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have di := (si.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have near : e.symm ∘ e =ᶠ[𝓝 (g x)] id :=
    mem_of_superset (e.open_source.mem_nhds hx) (fun _ h => e.left_inv h)
  have der := (di.hasFDerivAt.comp (g x) de.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq near)
  have inj : Injective (fderiv ℝ e (g x)) := by
    intro v w eq
    have undo (z : E₁) := congrArg (fun D : E₁ →L[ℝ] E₁ => D z) der
    exact (undo v).symm.trans ((congrArg (fderiv ℝ e.symm (e (g x))) eq).trans (undo w))
  rw [mfderiv_comp x de.mdifferentiableAt dg,mfderiv_eq_fderiv]
  exact inj.comp reg

/-- Local coordinates of the rounded source in the material attachment.
The seam condition refers to cap and tube representatives of original
source points. Each chart has just one sheet over its image. -/
structure MaterialSheets (S : StandardAttachment F G c) (f : ImmersedRegion (m+1) M N) where
  cap : Bool → Set M
  tube : Set M
  open_cap : ∀ i, IsOpen (cap i)
  open_tube : IsOpen tube
  disjoint : Disjoint (cap false) (cap true)
  cover : ∀ x, (∃ i, x∈cap i) ∨ x∈tube
  coord : M → (ℝ × Ambient m)
  cap_source : ∀ i, MapsTo f.map (cap i) (S.annulus i).source
  cap_domain : ∀ i, MapsTo (S.annulus i ∘ f.map) (cap i) (S.capOpen i)
  tube_domain : MapsTo coord tube (S.tubeChart.source ∩ S.tubeChart ⁻¹' S.tubeOpen)
  cap_injective : ∀ i, InjOn f.map (cap i)
  tube_injective : InjOn coord tube
  smooth_coord : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,(ℝ × Ambient m)) ∞ coord tube
  regular_coord : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,(ℝ × Ambient m)) coord x)
  seam : ∀ i x, x∈cap i → ∀ y, y∈tube → (x=y ↔ ∃ p∈S.seam i,
    (S.placement i).symm (S.annulus i (f.map x))=S.collar i p ∧
    coord y=(portSign i*(1+p.1),p.2))

namespace MaterialSheets
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N} (L : MaterialSheets S f)

omit [NeZero m] in
private theorem across (i : Bool) {x y : M} (hx : x∈L.cap i) (hy : y∈L.tube) :
    S.annulus i (f.map x)=S.tubeChart (L.coord y) ↔ x=y := by
  rw [L.seam i x hx y hy]
  constructor
  · intro eq
    have ov := S.overlap i (S.annulus i (f.map x)) ⟨L.cap_domain i hx,by rw [eq]; exact (L.tube_domain hy).2⟩
    obtain ⟨p,hp,left,right⟩ := ov
    exact ⟨p,hp,left,by rwa [eq,S.tubeChart.left_inv (L.tube_domain hy).1] at right⟩
  · rintro ⟨p,hp,left,right⟩
    have h := congrArg (S.placement i) left
    rw [(S.placement i).apply_symm_apply,S.seam_placement i p hp] at h
    exact h.trans ((congrArg physicalHandle right).symm.trans (S.handle_map (L.tube_domain hy).1).symm)

def occupied : Set (ℝ × Ambient m) := ((S.annulus false ∘ f.map) '' L.cap false ∪
    (S.annulus true ∘ f.map) '' L.cap true) ∪ (S.tubeChart ∘ L.coord) '' L.tube

/-- The given manifold embeds smoothly and regularly in the auxiliary
atlas. Its image is computed from the occupied pieces. -/
theorem realize : ∃ h : M → (ℝ × Ambient m), ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,(ℝ × Ambient m)) ∞ h ∧
    (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,(ℝ × Ambient m)) h x)) ∧ Injective h ∧ range h=L.occupied ∧
    (∀ i x, x∈L.cap i → h x=S.annulus i (f.map x)) ∧ ∀ x∈L.tube, h x=S.tubeChart (L.coord x) := by
  classical
  let part : Option Bool → Set M := Option.elim' L.tube L.cap
  let val : Option Bool → M → (ℝ × Ambient m) := Option.elim' (S.tubeChart ∘ L.coord) (fun i => S.annulus i ∘ f.map)
  have op (i : Option Bool) : IsOpen (part i) := by cases i; exact L.open_tube; exact L.open_cap _
  have cover (x : M) : ∃ i, x∈part i := by
    rcases L.cover x with ⟨i,hi⟩|hi
    · exact ⟨some i,hi⟩
    · exact ⟨none,hi⟩
  have separate (z : ℝ × Ambient m) (left : z∈S.capOpen false) (right : z∈S.capOpen true) : False :=
    disjoint_left.mp S.cap_disjoint left right
  have compat (i j : Option Bool) {x y : M} (hx : x∈part i) (hy : y∈part j) :
      val i x=val j y ↔ x=y := by
    cases i with
    | none =>
      cases j with
      | none => exact ⟨fun eq => L.tube_injective hx hy (S.tubeChart.injOn (L.tube_domain hx).1 (L.tube_domain hy).1 eq),congrArg _⟩
      | some j => exact eq_comm.trans ((L.across j hy hx).trans eq_comm)
    | some i =>
      cases j with
      | none => exact L.across i hx hy
      | some j =>
        by_cases ij : i=j
        · subst j; exact ⟨fun eq => L.cap_injective i hx hy ((S.annulus i).injOn (L.cap_source i hx) (L.cap_source i hy) eq),congrArg _⟩
        · cases i <;> cases j <;> try contradiction
          · exact iff_of_false (fun eq => separate (val (some false) x) (L.cap_domain false hx) (by rw [eq]; exact L.cap_domain true hy))
              (fun eq => disjoint_left.mp L.disjoint hx (eq ▸ hy))
          · exact iff_of_false (fun eq => separate (val (some true) x) (by rw [eq]; exact L.cap_domain false hy) (L.cap_domain true hx))
              (fun eq => disjoint_left.mp L.disjoint (eq ▸ hy) hx)
  let h (x : M) := val (cover x).choose x
  have onPart (i : Option Bool) {x : M} (hx : x∈part i) : h x=val i x :=
    (compat _ _ (cover x).choose_spec hx).mpr rfl
  have germ (i : Option Bool) {x : M} (hx : x∈part i) : h =ᶠ[𝓝 x] val i :=
    mem_of_superset ((op i).mem_nhds hx) fun _ hy => onPart i hy
  have schart {x : M} (hx : x∈L.tube) := L.smooth_coord.contMDiffAt (L.open_tube.mem_nhds hx)
  refine ⟨h,?_,?_,fun x y eq => (compat _ _ (cover x).choose_spec (cover y).choose_spec).mp eq,?_,
    fun i _ hx => onPart (some i) hx,fun _ hx => onPart none hx⟩
  · intro x
    obtain ⟨i,hi⟩ := cover x
    apply ContMDiffAt.congr_of_eventuallyEq _ (germ i hi)
    cases i with
    | none => exact ((S.smooth_tube.contDiffAt (S.tubeChart.open_source.mem_nhds (L.tube_domain hi).1)).contMDiffAt).comp x (schart hi)
    | some i => exact ((S.smooth_annulus i |>.contDiffAt ((S.annulus i).open_source.mem_nhds (L.cap_source i hi))).contMDiffAt).comp x f.map.contMDiff.contMDiffAt
  · intro x
    obtain ⟨i,hi⟩ := cover x
    rw [(germ i hi).mfderiv_eq]
    cases i with
    | none =>
      exact regular_postchart S.tubeChart S.smooth_tube S.smooth_tube_inverse (L.tube_domain hi).1
        ((schart hi).mdifferentiableAt (by simp)) (L.regular_coord _ hi)
    | some i =>
      exact regular_postchart (S.annulus i) (S.smooth_annulus i) (S.smooth_annulus_inverse i)
        (L.cap_source i hi) (f.map.contMDiff.mdifferentiableAt (by simp)) (f.differential_injective _)
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      rcases L.cover x with ⟨i,hx⟩|hx
      · rw [onPart (some i) hx]; cases i
        · exact Or.inl (Or.inl ⟨x,hx,rfl⟩)
        · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
      · rw [onPart none hx]; exact Or.inr ⟨x,hx,rfl⟩
    · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · exact ⟨_,onPart (some false) hx⟩
      · exact ⟨_,onPart (some true) hx⟩
      · exact ⟨_,onPart none hx⟩
end MaterialSheets
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
