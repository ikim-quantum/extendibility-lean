import ExtendibilityPaper.Geometry.TamePointReparametrization
import ExtendibilityPaper.Geometry.TameRelativeParameters

/-!
# Full closed fixed collars under source reparameterization

The boundary label is changed by its prescribed diffeomorphism and the
closed depth interval remains exactly [0,R]. Uniqueness of normal-ray lifts
proves agreement with the newly chosen inward collar. The physical embedding
of the entire reference collar is inherited through a parameter homeomorphism.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b)

/-- The full closed depth is unchanged, including its endpoint at R. -/
def closedCollarParameters (K : Set N) (R : ℝ) :
    (e.boundary ⁻¹' K) × Icc (0 : ℝ) R ≃ₜ K × Icc (0 : ℝ) R :=
  (e.boundary.toHomeomorph.subtype (fun _ => Iff.rfl)).prodCongr (Homeomorph.refl _)

@[simp] theorem closedCollarParameters_fst (K : Set N) (R : ℝ)
    (z : (e.boundary ⁻¹' K) × Icc (0 : ℝ) R) :
    (e.closedCollarParameters K R z).1.val = e.boundary z.1.val := rfl

@[simp] theorem closedCollarParameters_snd (K : Set N) (R : ℝ)
    (z : (e.boundary ⁻¹' K) × Icc (0 : ℝ) R) :
    (e.closedCollarParameters K R z).2 = z.2 := rfl

/-- The physical normal-ray formula commutes with the actual parameters. -/
theorem closedCollar_physical {R : ℝ} (p : Point b R) (K : Set N) :
    ClosedFixedNormalCollar.physical (e.point p) (e.boundary ⁻¹' K) =
      ClosedFixedNormalCollar.physical p K ∘ e.closedCollarParameters K R := by
  funext z
  simp only [ClosedFixedNormalCollar.physical,point_map,point_normal,e.commute,
    Function.comp_apply,closedCollarParameters_fst,closedCollarParameters_snd]

variable [T2Space M]

/-- Lift uniqueness identifies the chosen new collar with the old collar
in the new source coordinates, throughout every depth strictly below R. -/
theorem point_inwardStrip {R T : ℝ} (p : Point b R) (hTR : T<R)
    (z : N' × Icc (0 : ℝ) T) :
    (e.point p).inwardStrip T z =
      e.source.symm (p.inwardStrip T (e.boundary z.1,z.2)) := by
  have hT : 0≤T := z.2.property.1.trans z.2.property.2
  let : PreconnectedSpace (Icc (0 : ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : (fun t : Icc (0 : ℝ) T =>
      e.source ((e.point p).inwardStrip T (z.1,t))) =
      (fun t => p.inwardStrip T (e.boundary z.1,t)) := by
    refine (T2Space.isSeparatedMap p.f.map).eq_of_comp_eq p.f.isLocallyInjective
      (e.source.continuous.comp (((e.point p).continuous_inwardStrip hTR).comp
        (continuous_const.prodMk continuous_id)))
      ((p.continuous_inwardStrip hTR).comp (continuous_const.prodMk continuous_id))
      ?_ ⟨0,le_rfl,hT⟩ ?_
    · funext t
      change (e.point p).f.map ((e.point p).inwardStrip T (z.1,t)) =
        p.f.map (p.inwardStrip T (e.boundary z.1,t))
      rw [(e.point p).map_inwardStrip hTR,p.map_inwardStrip hTR]
      simp only [Point.inwardPhysical,point_map,point_normal,e.commute]
    · rw [(e.point p).inwardStrip_zero hT,p.inwardStrip_zero hT,e.commute]
  apply e.source.injective
  change e.source ((e.point p).inwardStrip T z) =
    e.source (e.source.symm (p.inwardStrip T (e.boundary z.1,z.2)))
  rw [e.source.apply_symm_apply]
  exact congrFun heq z.2

/-- Transport the full closed collar by the inverse source map. Its
endpoint is the original endpoint, with exactly the same closed depth. -/
def closedFixedNormalCollar {R : ℝ} {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) :
    ClosedFixedNormalCollar (e.point p) (e.boundary ⁻¹' K) where
  map z := e.source.symm (c.map (e.closedCollarParameters K R z))
  continuous_map := e.source.symm.continuous.comp
    (c.continuous_map.comp (e.closedCollarParameters K R).continuous)
  agrees_inner z hz := by
    rw [c.agrees_inner _ hz]
    exact (e.point_inwardStrip p hz (z.1.val,⟨z.2.val,z.2.property.1,le_rfl⟩)).symm
  boundary_eq n := by
    change e.source.symm (c.map (⟨e.boundary n.val,n.property⟩,⟨0,le_rfl,p.positive.le⟩)) = _
    rw [c.boundary_eq]
    apply e.source.injective
    change e.source (e.source.symm (b.inclusion (e.boundary n.val))) = e.source (b'.inclusion n.val)
    rw [e.source.apply_symm_apply,e.commute]
  normal_formula z := by
    change p.f.map (e.source (e.source.symm (c.map (e.closedCollarParameters K R z)))) = _
    rw [e.source.apply_symm_apply,c.normal_formula]
    simp only [point_map,point_normal,e.commute,closedCollarParameters_fst,closedCollarParameters_snd]

@[simp] theorem closedFixedNormalCollar_map {R : ℝ} {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (z : (e.boundary ⁻¹' K) × Icc (0 : ℝ) R) :
    (e.closedFixedNormalCollar c).map z =
      e.source.symm (c.map (e.closedCollarParameters K R z)) := rfl

/-- Equality of the entire closed source collar, including radius R. -/
theorem closedFixedNormalCollar_region {R : ℝ} {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) :
    (e.closedFixedNormalCollar c).region = e.source.symm '' c.region := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨c.map (e.closedCollarParameters K R z),mem_range_self _,rfl⟩
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := (e.closedCollarParameters K R).surjective z
    exact ⟨z,rfl⟩

/-- A relative reference in the new coordinates, with its actual full
closed collar, clopen fixed set, and physical embedding all derived. -/
def reference {R : ℝ} {K : Set N} (F : TameRelative.Reference b R K) :
    TameRelative.Reference b' R (e.boundary ⁻¹' K) where
  base := e.point F.base
  fixed_clopen := F.fixed_clopen.preimage e.boundary.continuous
  collar := e.closedFixedNormalCollar F.collar
  physical_isEmbedding := by
    rw [e.closedCollar_physical]
    exact F.physical_isEmbedding.comp (e.closedCollarParameters K R).isEmbedding

@[simp] theorem reference_base {R : ℝ} {K : Set N} (F : TameRelative.Reference b R K) :
    (e.reference F).base = e.point F.base := rfl

@[simp] theorem reference_collar_region {R : ℝ} {K : Set N} (F : TameRelative.Reference b R K) :
    (e.reference F).collar.region = e.source.symm '' F.collar.region :=
  e.closedFixedNormalCollar_region F.collar

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedCollarParameters,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedCollarParameters_fst,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedCollarParameters_snd,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedCollar_physical,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_inwardStrip,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedFixedNormalCollar,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedFixedNormalCollar_map,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.closedFixedNormalCollar_region,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.reference,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.reference_base,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.reference_collar_region] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
