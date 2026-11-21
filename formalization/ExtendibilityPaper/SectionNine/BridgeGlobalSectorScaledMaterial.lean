import ExtendibilityPaper.SectionNine.BridgeGlobalSectorMaterialCollar
import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleSector
import ExtendibilityPaper.SectionNine.HairpinOpenBufferedMaterial

/-! # Placing an immersed bridge on the joined material after dilation

A placement on the original normalized bridge suffices. Its fixed positive
collar width works simultaneously for all later realizations and spin systems.
Different sheets may have the same physical position. -/
noncomputable section
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Hairpin HairpinJoin MovingAnnuli SectionEight
open Geometry.MicroRecipe TameParameterSpace WorkingCollar ImmersedConstraints GeometricCollar GlobalSeed
universe u
variable {d n : ℕ} {S : BridgeShape d} {M : PhysicalModel.{u} d}
  {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
  {F : ChainFinger d M.R M.ε M.positive M.bound n}

/-- In any realization the normalized position map is locally injective. -/
theorem fixed_shape_locally_injective (B : FixedRealization (H:=H) F S) :
    IsLocallyInjective S.shapeMap := by
  intro z
  obtain ⟨U,ho,hu,hi⟩ := (fixedSource (H:=H) F).locally_injective (B.map z)
  refine ⟨B.map ⁻¹' U,ho.preimage B.continuous,hu,fun x hx y hy eq => B.injective (hi hx hy ?_)⟩
  exact (B.physical x).trans ((congrArg (fun v : Hairpin.Ambient d => (4*M.W) • v) eq).trans
    (B.physical y).symm)

variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
  [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
  {b : SmoothBoundary (d+2) X N} {R : ℝ} (p : Point b R) (ends : Bool → Set N)

/-- The width is chosen before the realization, the spin system, and the
physical working scale. At width eight and data radius one this applies as
soon as eight divided by the dilation factor fits inside the fixed width. -/
theorem exists_scaled_material_seed_width_of_buffer (localShape : IsLocallyInjective S.shapeMap)
    (place : X → S.Material) (cp : Continuous place) (inj : Injective place)
    (phys : ∀ x, S.shapeMap (place x)=p.f.map x) {η : ℝ} (hη : 0<η)
    (buffer : ∀ x, BufferedAt S.shapeMap (place x) η hη.le)
    (label : ∀ i, ∀ x∈halfCollar p (ends i), place x∈range S.ringPoint) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ {n} {M : PhysicalModel.{u} d}
      {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
      {F : ChainFinger d M.R M.ε M.positive M.bound n}
      (B : FixedRealization (H:=H) F S) (w : ℝ), 0≤w → w≤ε →
      Nonempty (SeedGeometry
        (Point.similarity 0 (4*M.W) (by linarith [M.positive]) (LinearIsometryEquiv.refl ℝ _) p)
        ((4*M.W)*w) 1 ends (fixedSource (H:=H) F) (joinedRings (H:=H) F)) := by
  obtain ⟨ε,hε,hR,hf⟩ := exists_small_material_completion p S.shapeMap S.continuous_shapeMap
    localShape place cp inj phys hη (fun x => by
      exact (phys x) ▸ buffer x)
  refine ⟨ε,hε,hR,?_⟩
  intro n M H F B w hw hwε
  have hs : 0<4*M.W := by linarith [M.positive]
  let L := LinearIsometryEquiv.refl ℝ (Hairpin.Ambient d)
  let e := scaleHomeomorph b (4*M.W) hs w
  obtain ⟨f,emb,pos,f0⟩ := hf w hw hwε
  refine ⟨⟨B.map ∘ f ∘ e.symm,(B.continuous.comp (emb.continuous.comp e.symm.continuous)).continuousOn,
    (B.injective.comp (emb.injective.comp e.symm.injective)).injOn,?_,?_⟩⟩
  · intro z _
    obtain ⟨x,rfl⟩ := e.surjective z
    change (fixedSource (H:=H) F).map (B.map (f (e.symm (e x))))=_
    rw [e.symm_apply_apply,B.physical,pos,Point.similarity_completedMap]
    simp
  · intro i
    rw [← HairpinPhysicalScale.scaleHomeomorph_image_occurrence 0 (4*M.W) hs L p (ends i)]
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    change B.map (f (e.symm (e (original b w x))))∈_
    rw [e.symm_apply_apply,f0]
    exact fixedRealization_ring_mem B (label i x hx)

/-- The width is chosen before the realization, the spin system, and the
physical working scale. At width eight and data radius one this applies as
soon as eight divided by the dilation factor fits inside the fixed width. -/
theorem exists_scaled_material_seed_width (localShape : IsLocallyInjective S.shapeMap)
    (place : X → S.Material) (cp : Continuous place) (inj : Injective place)
    (phys : ∀ x, S.shapeMap (place x)=p.f.map x) (win : ∀ x, place x∈S.window)
    (label : ∀ i, ∀ x∈halfCollar p (ends i), place x∈range S.ringPoint) :
    ∃ ε : ℝ, 0<ε ∧ ε<R ∧ ∀ {n} {M : PhysicalModel.{u} d}
      {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
      {F : ChainFinger d M.R M.ε M.positive M.bound n}
      (B : FixedRealization (H:=H) F S) (w : ℝ), 0≤w → w≤ε →
      Nonempty (SeedGeometry
        (Point.similarity 0 (4*M.W) (by linarith [M.positive]) (LinearIsometryEquiv.refl ℝ _) p)
        ((4*M.W)*w) 1 ends (fixedSource (H:=H) F) (joinedRings (H:=H) F)) := by
  obtain ⟨η,hη,buffer⟩ := S.exists_window_buffer
  exact exists_scaled_material_seed_width_of_buffer.{u} p ends localShape place cp inj phys hη
    (fun x => buffer (place x) (win x)) label

/-- At every realization large enough for the fixed bridge, the completed
physical witness of width eight has a joint vacuum sector at data radius one. -/
theorem exists_material_joint_seed_threshold_of_buffer (localShape : IsLocallyInjective S.shapeMap)
    (place : X → S.Material) (cp : Continuous place) (inj : Injective place)
    (phys : ∀ x, S.shapeMap (place x)=p.f.map x) {η : ℝ} (hη : 0<η)
    (buffer : ∀ x, BufferedAt S.shapeMap (place x) η hη.le)
    (label : ∀ i, ∀ x∈halfCollar p (ends i), place x∈range S.ringPoint) :
    ∃ threshold : ℝ, ∀ {n} {M : PhysicalModel.{u} d}
      {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
      {F : ChainFinger d M.R M.ε M.positive M.bound n}
      (_ : FixedRealization (H:=H) F S), threshold≤4*M.W →
      ∀ (g : GlobalState H.siteBasis) {micro : ℝ}, MicroExtendible H g micro 1 → 0 < micro →
      micro≤(MainScales.constants (d+2)).microscopic →
      micro≤1/(294912*((2*depth d : ℕ):ℝ)^2) →
      ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
      ∃ hR : 8<(4*M.W)*R, GlobalJointSectorNonempty (H:=reflectedSystem H) g
        (Point.similarity 0 (4*M.W) (by linarith [M.positive]) (LinearIsometryEquiv.refl ℝ _) p)
        (by norm_num : (0:ℝ)≤8) hR one_pos (by linarith) ends := by
  obtain ⟨ε,hε,hεR,seed⟩ := exists_scaled_material_seed_width_of_buffer.{u} p ends localShape place cp inj phys hη buffer label
  refine ⟨8/ε,?_⟩
  intro n M H F B scale g micro hg hm hsmall hstep D dim
  have hs : 0<4*M.W := by linarith [M.positive]
  have he : 8/(4*M.W)≤ε := (div_le_iff₀ hs).mpr (by
    simpa [mul_comm] using (div_le_iff₀ hε).mp scale)
  obtain ⟨P⟩ := seed B (8/(4*M.W)) (by positivity) he
  have width : (4*M.W)*(8/(4*M.W))=8 := by rw [mul_comm,div_mul_cancel₀ _ hs.ne']
  rw [width] at P
  have hR : 8<(4*M.W)*R := by
    rw [←width]
    exact mul_lt_mul_of_pos_left (he.trans_lt hεR) hs
  exact ⟨hR,M.global_joint_seed H g F hg hm hsmall hstep D dim P (by norm_num) hR (by linarith)⟩

/-- At every realization large enough for the fixed bridge, the completed
physical witness of width eight has a joint vacuum sector at data radius one. -/
theorem exists_material_joint_seed_threshold (localShape : IsLocallyInjective S.shapeMap)
    (place : X → S.Material) (cp : Continuous place) (inj : Injective place)
    (phys : ∀ x, S.shapeMap (place x)=p.f.map x) (win : ∀ x, place x∈S.window)
    (label : ∀ i, ∀ x∈halfCollar p (ends i), place x∈range S.ringPoint) :
    ∃ threshold : ℝ, ∀ {n} {M : PhysicalModel.{u} d}
      {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
      {F : ChainFinger d M.R M.ε M.positive M.bound n}
      (_ : FixedRealization (H:=H) F S), threshold≤4*M.W →
      ∀ (g : GlobalState H.siteBasis) {micro : ℝ}, MicroExtendible H g micro 1 → 0 < micro →
      micro≤(MainScales.constants (d+2)).microscopic →
      micro≤1/(294912*((2*depth d : ℕ):ℝ)^2) →
      ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
      ∃ hR : 8<(4*M.W)*R, GlobalJointSectorNonempty (H:=reflectedSystem H) g
        (Point.similarity 0 (4*M.W) (by linarith [M.positive]) (LinearIsometryEquiv.refl ℝ _) p)
        (by norm_num : (0:ℝ)≤8) hR one_pos (by linarith) ends := by
  obtain ⟨η,hη,buffer⟩ := S.exists_window_buffer
  exact exists_material_joint_seed_threshold_of_buffer.{u} p ends localShape place cp inj phys hη
    (fun x => buffer (place x) (win x)) label

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
#print axioms ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_scaled_material_seed_width

#print axioms ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_material_joint_seed_threshold
