import ExtendibilityPaper.Transport.AtlasProtected
import ExtendibilityPaper.Transport.Pullback

/-!
# Comparison atlases along continuous families

Preimages pull the comparison atlas back to a parameter family. Its path
action is exactly the ambient atlas action on the image path. Consequently
readout preservation established in the family applies to the already
chosen ambient physical channel assignment, with no new representatives.
-/

noncomputable section
namespace ExtendibilityPaper.Transport
open scoped unitInterval

universe uX uY uF uI
variable {X : Type uX} [TopologicalSpace X]
variable {Y : Type uY} [TopologicalSpace Y]
variable {F : X → Type uF} {ι : Type uI}

namespace AtlasTransport

variable (L : AtlasTransport X F ι) (f : Y → X) (hf : Continuous f)

/-- Pull back the original charts and their comparisons by preimage. -/
def pullback : AtlasTransport Y (fun y => F (f y)) ι where
  domain c := f ⁻¹' L.domain c
  isOpen_domain c := (L.isOpen_domain c).preimage hf
  covers y := L.covers (f y)
  identify c _ _ hx hy := L.identify c hx hy
  identify_self c y hy := L.identify_self c (f y) hy
  identify_triangle c x y z hx hy hz := L.identify_triangle c (f x) (f y) (f z) hx hy hz
  overlap c d y hc hd := by
    obtain ⟨V,hVo,hyV,hV,hagree⟩ := L.overlap c d (f y) hc hd
    exact ⟨f ⁻¹' V,hVo.preimage hf,hyV,fun _ hz => hV hz,
      fun x z hx hz => hagree (f x) (f z) hx hz⟩

@[simp] theorem pullback_domain (c : ι) :
    (L.pullback f hf).domain c = f ⁻¹' L.domain c := rfl

@[simp] theorem pullback_identify (c : ι) {x y : Y}
    (hx : x ∈ (L.pullback f hf).domain c) (hy : y ∈ (L.pullback f hf).domain c) :
    (L.pullback f hf).identify c hx hy = L.identify c hx hy := rfl

/-- The identical subdivision data cover the image curve in ambient charts. -/
def imageSubdivision (γ : C(unitInterval,Y))
    (D : AtlasSubdivision (L.pullback f hf).domain γ) :
    AtlasSubdivision L.domain ((⟨f,hf⟩ : C(Y,X)).comp γ) where
  time := D.time
  time_zero := D.time_zero
  monotone_time := D.monotone_time
  length := D.length
  time_last := D.time_last
  covered := D.covered

theorem pullback_segment (γ : C(unitInterval,Y)) (a b : unitInterval) (hab : a ≤ b)
    (h : (L.pullback f hf).Covered γ a b) :
    (L.pullback f hf).segment γ a b hab h =
      L.segment ((⟨f,hf⟩ : C(Y,X)).comp γ) a b hab h := rfl

theorem pullback_intervalSequence (γ : C(unitInterval,Y)) (t : ℕ → unitInterval)
    (hm : Monotone t) (hc : ∀ n, (L.pullback f hf).Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : Y} (ha : γ (t 0) = a) (hb : γ (t n) = b) :
    (L.pullback f hf).intervalSequence γ t hm hc n ha hb =
      L.intervalSequence ((⟨f,hf⟩ : C(Y,X)).comp γ) t hm hc n
        (congrArg f ha) (congrArg f hb) := by
  subst a b
  rfl

/-- Pullback transport has exactly the ambient action on the image path,
even though the canonical subdivisions may have been chosen differently. -/
theorem pullback_pathAction {a b : Y} (p : Path a b) :
    (L.pullback f hf).pathAction p = L.pathAction (p.map hf) := by
  let D := (L.pullback f hf).subdivision p.toContinuousMap
  let E := L.imageSubdivision f hf p.toContinuousMap D
  rw [(L.pullback f hf).pathAction_eq p D,L.pathAction_eq (p.map hf) E]
  exact L.pullback_intervalSequence f hf p.toContinuousMap D.time D.monotone_time D.covered
    D.length (by rw [D.time_zero]; exact p.source) (by rw [D.time_last]; exact p.target)

end AtlasTransport

namespace AtlasTransport

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {ι : Type*}
variable {B : X → Type*} [∀ x,Fintype (B x)] [∀ x,DecidableEq (B x)]
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : ∀ x,StateSet (B x)} (L : AtlasTransport X (fun x => S x) ι)
variable (R : ∀ c x y, x ∈ L.domain c → y ∈ L.domain c → ChannelIso (S x) (S y))
variable (hR : ∀ c x y hx hy, (R c x y hx hy).toEquiv = L.identify c hx hy)
variable (f : Y → X) (hf : Continuous f)
variable (readout : ∀ y, QChannel (B (f y)) K)
variable (hlocal : (L.pullback f hf).LocallyPreservesReadout
  (fun y ρ => (readout y).mapState ρ.val))

include hlocal in
/-- Family-local readout laws protect the existing ambient image-path
channels. No atlas representatives are chosen on the family. -/
theorem quantumPullback_preservesReadout :
    ((L.quantumHomotopyTransport R hR).pullback f hf).PreservesReadout readout := by
  intro a b p ρ hρ
  have hp := (L.pullback f hf).pathAction_preserves_readout
    (fun y st => (readout y).mapState st.val) hlocal p ⟨ρ,hρ⟩
  rw [L.pullback_pathAction f hf p] at hp
  have he := congrArg (fun e : S (f a) ≃ S (f b) => (e ⟨ρ,hρ⟩).val)
    (L.pathComparison_toEquiv R hR (p.map hf))
  change (L.pathComparison R (p.map hf)).forward.mapState ρ =
    (L.pathAction (p.map hf) ⟨ρ,hρ⟩).val at he
  change (readout b).mapState ((L.pathComparison R (p.map hf)).forward.mapState ρ) = _
  rw [he]
  exact hp

/-- Protected fibers of a continuous family retain the original ambient
physical channel assignment, selected before the family readout and state. -/
def protectedQuantumPullback (τ : QState K) :
    QuantumHomotopyTransport (fun y => (S (f y)).fiber (readout y) τ) :=
  ((L.quantumHomotopyTransport R hR).pullback f hf).onFiber readout
    (L.quantumPullback_preservesReadout R hR f hf readout hlocal) τ

@[simp] theorem protectedQuantumPullback_forward (τ : QState K)
    {a b : Y} (p : Path a b) :
    ((L.protectedQuantumPullback R hR f hf readout hlocal τ).comparison p).forward =
      (L.pathComparison R (p.map hf)).forward := rfl

@[simp] theorem protectedQuantumPullback_backward (τ : QState K)
    {a b : Y} (p : Path a b) :
    ((L.protectedQuantumPullback R hR f hf readout hlocal τ).comparison p).backward =
      (L.pathComparison R (p.map hf)).backward := rfl

theorem protectedQuantumPullback_toEquiv (τ : QState K)
    {a b : Y} (p : Path a b) (ρ : (S (f a)).fiber (readout a) τ) :
    ⟨(((L.protectedQuantumPullback R hR f hf readout hlocal τ).comparison p).toEquiv ρ).val,
      (((L.protectedQuantumPullback R hR f hf readout hlocal τ).comparison p).toEquiv ρ).property.1⟩ =
      L.pathAction (p.map hf) ⟨ρ.val,ρ.property.1⟩ := by
  change (L.pathComparison R (p.map hf)).toEquiv ⟨ρ.val,ρ.property.1⟩ = _
  rw [L.pathComparison_toEquiv R hR]

end AtlasTransport
end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Transport.AtlasTransport.pullback,
      ``ExtendibilityPaper.Transport.AtlasTransport.pullback_intervalSequence,
      ``ExtendibilityPaper.Transport.AtlasTransport.pullback_pathAction,
      ``ExtendibilityPaper.Transport.AtlasTransport.quantumPullback_preservesReadout,
      ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback,
      ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback_forward,
      ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback_backward] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
