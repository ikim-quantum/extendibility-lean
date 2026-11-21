import ExtendibilityPaper.SectionNine.HairpinSeedGeometryProximal
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformModel

/-! Fixed paired proximal material at the physical cut x₀ = W. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace MovingAnnuli
variable {d : ℕ} {K W R ε r : ℝ} (hW : 0<W) (hK : 1≤K) {m n : ℕ}

def rawCut (K : ℝ) := K+1+1/4

abbrev OneProx (d : ℕ) {K W : ℝ} (hW : 0<W) (hK : 1≤K) (m : ℕ) :=
  proximal d (chainLength_nonneg hW hK m) (rawCut K)

abbrev PairProx (d : ℕ) {K W : ℝ} (hW : 0<W) (hK : 1≤K) (m : ℕ) :=
  OneProx d hW hK m ⊕ OneProx d hW hK m

instance (m : ℕ) : CompactSpace (OneProx d hW hK m) := isCompact_iff_compactSpace.mp (compact_proximal _ _)

def pairProxLabel : C(PairProx d hW hK m,RoundAnnulus.Source (d+2) ⊕ RoundAnnulus.Source (d+2)) :=
  ⟨Sum.map Subtype.val Subtype.val,continuous_subtype_val.sumMap continuous_subtype_val⟩

theorem pairProxLabel_injective : Function.Injective (pairProxLabel (d:=d) (m:=m) hW hK) :=
  Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩

include hW in
private theorem cut_bound (m : ℕ) : rawCut K≤terminalLength (4*W) K (((m:ℝ)+2)*W)+1 := by
  unfold rawCut terminalLength
  linarith [div_nonneg (show 0≤((m:ℝ)+2)*W by positivity) (show 0≤4*W by positivity)]

include hW in
private theorem min_bound (m n : ℕ) :
    rawCut K≤min (terminalLength (4*W) K (((m:ℝ)+2)*W)) (terminalLength (4*W) K (((n:ℝ)+2)*W))+1 := by
  rw [←min_add_add_right]; exact le_min (cut_bound hW _) (cut_bound hW _)

def pairProxHomeomorph (m n : ℕ) : PairProx d hW hK m ≃ₜ PairProx d hW hK n :=
  let e := proximalHomeomorph (d:=d) (chainLength_nonneg hW hK m) (chainLength_nonneg hW hK n) (min_bound hW m n)
  Homeomorph.sumCongr e e

theorem ChainFinger.terminal_host (F : ChainFinger d R ε hW hK m) :
    (F.host 1).f=inserted d (chainLength_nonneg hW hK m) := by
  rw [F.host_phys]
  simp only [Set.Icc.coe_one,Real.smoothTransition.one_of_one_le le_rfl,mul_one]

theorem ChainFinger.terminal_core (F : ChainFinger d R ε hW hK m) :
    (F.arm 1).f=(core d (chainLength_nonneg hW hK m)).toImmersedRegion := by
  rw [F.arm_phys]
  simp only [Set.Icc.coe_one,Real.smoothTransition.one_of_one_le le_rfl,mul_one]

/-- Both native terminal projections are the same point of the physical
ambient space under the fixed proximal material identification. -/
theorem pairProxHomeomorph_project (F : ChainFinger d R ε hW hK m) (G : ChainFinger d R ε hW hK n)
    (r : ℝ) (x : PairProx d hW hK m) :
    (G.pairHost (by positivity : 0<4*W) K r 1).f.map (pairProxLabel hW hK (pairProxHomeomorph hW hK m n x))=
      (F.pairHost (by positivity : 0<4*W) K r 1).f.map (pairProxLabel hW hK x) := by
  have HH (i : Bool) (y : OneProx d hW hK m) :
      (G.pairHost (by positivity : 0<4*W) K r 1).f.map
        (MaterialSum.tag i (proximalHomeomorph (chainLength_nonneg hW hK m) (chainLength_nonneg hW hK n) (min_bound hW m n) y).val)=
      (F.pairHost (by positivity : 0<4*W) K r 1).f.map (MaterialSum.tag i y.val) := by
    rw [UniformFinger.pairHost,UniformFinger.pairHost,pairPoint_map,pairPoint_map,F.terminal_host,G.terminal_host,
      proximalHomeomorph_project]
  cases x with
  | inl y => exact HH false y
  | inr y => exact HH true y

theorem pairProx_ring (m : ℕ) (i : Bool) (x : RoundAnnulus.Source (d+2)) :
    MaterialSum.tag i (ringOccurrence d x)∈range (pairProxLabel (d:=d) (m:=m) hW hK) := by
  let y : OneProx d hW hK m := ⟨ringOccurrence d x,Or.inl ⟨x,rfl⟩⟩
  exact ⟨MaterialSum.tag i y,by cases i <;> rfl⟩

theorem pairProxHomeomorph_ring (i : Bool) (x : RoundAnnulus.Source (d+2)) :
    let y : OneProx d hW hK m := ⟨ringOccurrence d x,Or.inl ⟨x,rfl⟩⟩
    pairProxLabel hW hK (pairProxHomeomorph hW hK m n (MaterialSum.tag i y))=
      MaterialSum.tag i (ringOccurrence d x) := by
  intro y
  have eq := proximalHomeomorph_ring (d:=d) (chainLength_nonneg hW hK m) (chainLength_nonneg hW hK n) (min_bound hW m n) x
  cases i <;> exact congrArg _ eq

/-- In physical units the chosen source includes the whole paired marked
annulus and exactly the marked cores truncated at x₀≤W. -/
theorem range_pairProxLabel (F : ChainFinger d R ε hW hK m) (r : ℝ) :
    range (pairProxLabel (d:=d) (m:=m) hW hK)=
      range (fun x => pairOccurrence (ringOccurrence d) (1,x)) ∪
        (fun x => pairOccurrence (coreOccurrence d) (1,x)) ''
          {x | (F.pairArm (by positivity : 0<4*W) K r 1).f.map x 0≤W} := by
  have tag' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X,Y)) (i : Bool) (x : X) :
      pairOccurrence j (1,MaterialSum.tag i x)=MaterialSum.tag i (j x) := by cases i <;> rfl
  have eq (i : Bool) (x : RoundBall.Source (d+2)) :
      (F.pairArm (by positivity : 0<4*W) K r 1).f.map (MaterialSum.tag i x) 0≤W ↔
      (core d (chainLength_nonneg hW hK m)).map x 0≤rawCut K := by
    rw [UniformFinger.pairArm,pairPoint_map,F.terminal_core]
    simp only [placedMap,PiLp.add_apply,PiLp.smul_apply,plane_zero,smul_eq_mul]
    change _ + (4*W)*(core d _).map x 0≤W ↔ _
    unfold rawCut
    constructor
    · intro hx; by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h hW]
    · intro hx
      nlinarith [mul_le_mul_of_nonneg_left hx hW.le]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,⟨u,hu⟩,rfl⟩ := MaterialSum.tag_surj z
    have hl : pairProxLabel hW hK (MaterialSum.tag i (⟨u,hu⟩ : OneProx d hW hK m))=MaterialSum.tag i u := by cases i <;> rfl
    rw [hl]
    rcases hu with ⟨v,rfl⟩|⟨v,hv,rfl⟩
    · exact Or.inl ⟨MaterialSum.tag i v,tag' _ i v⟩
    · exact Or.inr ⟨MaterialSum.tag i v,(eq i v).mpr hv,tag' _ i v⟩
  · rintro (⟨z,rfl⟩|⟨z,hz,rfl⟩)
    · obtain ⟨i,y,rfl⟩ := MaterialSum.tag_surj z
      dsimp only; rw [tag']; exact pairProx_ring hW hK m i y
    · obtain ⟨i,y,rfl⟩ := MaterialSum.tag_surj z
      dsimp only; rw [tag']
      let q : OneProx d hW hK m := ⟨coreOccurrence d y,Or.inr ⟨y,(eq i y).mp hz,rfl⟩⟩
      exact ⟨MaterialSum.tag i q,by cases i <;> rfl⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.range_pairProxLabel,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.pairProxHomeomorph_project,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.pairProxHomeomorph_ring] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
