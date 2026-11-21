import ExtendibilityPaper.SectionNine.HairpinFixedTube
import ExtendibilityPaper.SectionNine.HairpinJoinedWindow
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformReadout

/-! Join the actual finite portions of the two immersed annuli to the
shortened bend. The material parent retains only ring and arm occurrences. -/
noncomputable section
open Set Topology
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder
open MovingAnnuli TameParameterSpace WorkingCollar ImmersedConstraints SectionEight
variable {d : ℕ} {R ε s K len r c : ℝ}
variable (hs : 0<s) (hK : 1≤K) (hl : 0≤len)
variable (F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl))

def armMarks (d : ℕ) := range (fun y => pairOccurrence (coreOccurrence d) (1,y))
def ringMarks (d : ℕ) := range (fun y => pairOccurrence (ringOccurrence d) (1,y))

theorem armMarks_closed : IsClosed (armMarks d) :=
  (isCompact_range ((pairOccurrence (coreOccurrence d)).continuous.comp
    (continuous_const.prodMk continuous_id))).isClosed

theorem ringMarks_closed : IsClosed (ringMarks d) :=
  (isCompact_range ((pairOccurrence (ringOccurrence d)).continuous.comp
    (continuous_const.prodMk continuous_id))).isClosed

def retained (r : ℝ) := ringMarks d ∪
  (armMarks d ∩ {y | (F.pairHost hs K r 1).f.map y 0 ≤ s/4})

theorem retained_compact : IsCompact (retained hs hK hl F r) := by
  apply IsClosed.isCompact
  exact ringMarks_closed.union (armMarks_closed.inter (isClosed_le
    ((PiLp.continuous_apply 2 _ 0).comp (F.pairHost hs K r 1).f.map.contMDiff.continuous) continuous_const))

def retainedSource (H : AmbientSpinSystem (Hairpin.Ambient d)) :
    Source H (retained hs hK hl F r) where
  map x := (F.pairHost hs K r 1).f.map x.val
  continuous_map := (F.pairHost hs K r 1).f.map.contMDiff.continuous.comp continuous_subtype_val
  locally_injective := by
    intro x
    obtain ⟨U,ho,hx,hi⟩ := (F.pairHost hs K r 1).f.isLocallyInjective x.val
    exact ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hx,
      fun _ hp _ hq e => Subtype.ext (hi hp hq e)⟩

def retainedArms := (Subtype.val : retained hs hK hl F r → _) ⁻¹' armMarks d

theorem retainedArms_closed : IsClosed (retainedArms hs hK hl F (r:=r)) :=
  armMarks_closed.preimage continuous_subtype_val

variable (H : AmbientSpinSystem (Hairpin.Ambient d))
local notation "S" => retainedSource hs hK hl F (r:=r) H
local notation "Q" => retainedArms hs hK hl F (r:=r)
local notation "T" => Retraction.finalTube d r (s/4) c

theorem retained_coverage (x : Hairpin.Ambient d) (hx : x∈T) (h₀ : x 0∈Icc 0 (s/4)) :
    x∈(S).map '' Q := by
  obtain ⟨i,hi⟩ := (finalTube_proximal (by positivity) h₀).mp hx
  obtain ⟨y,hy⟩ := terminal_coverage hs hK hl F r i x h₀.1 (by linarith [h₀.2]) (by linarith only [hi])
  let v := MaterialSum.tag i y
  let z := pairOccurrence (coreOccurrence d) (1,v)
  have hz : (F.pairHost hs K r 1).f.map z=x := (F.pair_arm_occurrence hs K r 1 v).trans hy
  have hm : z∈armMarks d := ⟨v,rfl⟩
  exact ⟨⟨z,Or.inr ⟨hm,by change (F.pairHost hs K r 1).f.map z 0≤s/4; rw [hz]; exact h₀.2⟩⟩,hm,hz⟩

variable (hb : ∀ x : RoundAnnulus.Source (d+2), ‖(template d).map x‖≤K)
variable (hsep : s*(K+2)<r) (hε : 0≤ε)

include hb hsep hε in
theorem retained_injOn : InjOn (S).map Q := by
  have he := (F.pair_embedded hs K r hb hsep (a:=0) le_rfl hε zero_le_one).2.2 1
  intro x hx y hy eq
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  dsimp only at hu hv
  have huv : (F.pairArm hs K r 1).f.map u=(F.pairArm hs K r 1).f.map v := by
    rw [←F.pair_arm_occurrence hs K r 1 u,←F.pair_arm_occurrence hs K r 1 v,hu,hv]
    exact eq
  have heq := he (by simpa only [Point.completedMap_original] using huv :
    (F.pairArm hs K r 1).completedMap (s*0) (original _ _ u) =
    (F.pairArm hs K r 1).completedMap (s*0) (original _ _ v))
  have huv' := original_injective _ _ heq
  exact Subtype.ext (hu.symm.trans ((congrArg (fun w => pairOccurrence (coreOccurrence d) (1,w)) huv').trans hv))

local instance : CompactSpace (retained hs hK hl F r) :=
  isCompact_iff_compactSpace.mp (retained_compact hs hK hl F)

local notation "injQ" => retained_injOn hs hK hl F H hb hsep hε

/-- Actual joined target at width s/4, with cuts one and three quarters
of the way along that width. The shortening loss can be any c ≥ 0. -/
def terminalJoinedSource (hc : 0≤c) :
    Source H (Glued (toProximal S Q T (s/16) (3*s/16)) (toDistal S Q T (s/16) (3*s/16) injQ)) :=
  clippedSource S (a:=s/16) (b:=3*s/16) (by positivity) (by linarith) (retainedArms_closed hs hK hl F) (finalTube_compact _ _ _ hc) injQ
    (fun x hx h => retained_coverage hs hK hl F H x hx ⟨by linarith [h.1],by linarith [h.2]⟩)

local notation "l" => toProximal S Q T (s/16) (3*s/16)
local notation "k" => toDistal S Q T (s/16) (3*s/16) injQ

theorem terminalJoined_compact (hc : 0≤c) : CompactSpace (Glued l k) := by
  let : CompactSpace (proximal S Q T (3*s/16)) := isCompact_iff_compactSpace.mp
    (proximal_compact S Q T (retainedArms_closed hs hK hl F) (finalTube_compact _ _ _ hc).isClosed)
  let : CompactSpace (distal T (s/16)) := isCompact_iff_compactSpace.mp (distal_compact T (finalTube_compact _ _ _ hc))
  infer_instance

/-- The dichotomy uses actual material occurrences even where the original
long host overlaps itself in physical space. -/
theorem terminalJoined_patch_cover (hc : 0≤c) {ρ D : ℝ} (hρ : 0<ρ) (hsize : 16*ρ≤s)
    (U : Set (Hairpin.Ambient d)) (V : Set (Glued l k)) :
    letI := terminalJoined_compact hs hK hl F H hb hsep hε hc
    ∀ q : ReferenceQuery (terminalJoinedSource hs hK hl F H hb hsep hε hc) U V D ρ,
      q.branch.patch ⊆ range (Glued.left l k) ∨ q.branch.patch ⊆ range (Glued.right l k) := by
  let : CompactSpace (proximal S Q T (3*s/16)) := isCompact_iff_compactSpace.mp
    (proximal_compact S Q T (retainedArms_closed hs hK hl F) (finalTube_compact _ _ _ hc).isClosed)
  let : CompactSpace (distal T (s/16)) := isCompact_iff_compactSpace.mp (distal_compact T (finalTube_compact _ _ _ hc))
  intro q
  have hQ := retainedArms_closed hs hK hl F (r:=r)
  have hT := finalTube_compact (d:=d) r (s/4) c hc
  exact patch_cover l k (proximal_closedEmbedding S hQ hT) (distal_closedEmbedding S hQ hT injQ)
    (proximalSource S Q T _) (distalSource T _) (fun _ => rfl) hρ
    (a:=s/16) (b:=3*s/16) (by linarith)
    (proximal_cut S (by positivity))
    (distal_cut S injQ (fun x hx h => retained_coverage hs hK hl F H x hx ⟨by linarith [h.1],by linarith [h.2]⟩)) q

end ExtendibilityPaper.SectionNine.HairpinJoin
