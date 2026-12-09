module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraic
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
public import Lib.AlgebraicGeometry.Degeneration.UnitTorusGroupHom
public import Lib.General.Geometry.ProjectiveSpace
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Affinoid.QuotientNorm

/-!
# Global Unit-Torus Scheme Morphism and 1D Coordinate Slices

1. `genericFiberDVRFrac`, `genericFiberDVRFracIsoE`, `unitTorusPtK`: generic fiber over
   `Spec (DVRFrac V E)`, its canonical isomorphism to `A_E`, and the unit-torus group hom.
2. `exists_unitTorus_specHom`: glues `FourierAlgebraic.exists_unitTorus_fourier_of_linearSystem`
   via `ProjectiveMorphGlue.exists_lift_of_projEmbedding_of_injective_family` into a global
   scheme morphism `u_spec : Spec (Polyannulus (DVRFrac V E) g (unit g)) ⟶ A_K.left` agreeing
   with `unitTorusPtK` over every complete ultrametric field extension `F / DVRFrac V E`.
3. `unitTorusSliceHom`, `unitTorusSliceCoords`, `eval_coordSlice_ext`, `unitTorusSliceHom_agrees_pt`,
   `unitTorusSliceHom_eval_one`: 1D coordinate slices along `Polyannulus.coordSlice i`.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Filter TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section DVRBaseChange
variable (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- Generic fiber `A_K` over `Spec (DVRFrac V E)` via a single pullback along `Spec.algebraMap V (DVRFrac V E)`. -/
abbrev genericFiberDVRFrac (𝒜 : Over (Spec (CommRingCat.of V))) : Over (Spec (CommRingCat.of (DVRFrac V E))) :=
  (Over.pullback (Spec.algebraMap V (DVRFrac V E))).obj 𝒜
private lemma specMap_equiv_symm_comp_equiv :
    Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).toRingHom) = 𝟙 (Spec (.of (DVRFrac V E))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (WithVal.equiv (dvrValuation V E)).symm.toRingHom.comp
    (WithVal.equiv (dvrValuation V E)).toRingHom = RingHom.id (DVRFrac V E) from
      RingHom.ext (WithVal.equiv (dvrValuation V E)).symm_apply_apply, CommRingCat.ofHom_id, Spec.map_id]
private lemma specMap_equiv_comp_equiv_symm :
    Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom) = 𝟙 (Spec (.of E)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (WithVal.equiv (dvrValuation V E)).toRingHom.comp
    (WithVal.equiv (dvrValuation V E)).symm.toRingHom = RingHom.id E from
      RingHom.ext (WithVal.equiv (dvrValuation V E)).apply_symm_apply, CommRingCat.ofHom_id, Spec.map_id]
/-- Canonical scheme isomorphism `(genericFiberDVRFrac V E 𝒜).left ≅ A_E.left` induced by `WithVal.equiv`. -/
def genericFiberDVRFracIsoE (𝒜 : Over (Spec (CommRingCat.of V))) :
    (genericFiberDVRFrac V E 𝒜).left ≅ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left where
  hom := Limits.pullback.lift (Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (DVRFrac V E)))
    (Limits.pullback.snd 𝒜.hom (Spec.algebraMap V (DVRFrac V E)) ≫ Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom))
    (by rw [Category.assoc, show Spec.map _ ≫ Spec.algebraMap V E = Spec.algebraMap V (DVRFrac V E) by
          dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl]; exact Limits.pullback.condition)
  inv := Limits.pullback.lift (Limits.pullback.fst 𝒜.hom (Spec.algebraMap V E))
    (Limits.pullback.snd 𝒜.hom (Spec.algebraMap V E) ≫ Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).toRingHom))
    (by rw [Category.assoc, show Spec.map _ ≫ Spec.algebraMap V (DVRFrac V E) = Spec.algebraMap V E by
          dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl]; exact Limits.pullback.condition)
  hom_inv_id := Limits.pullback.hom_ext (by rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, Category.id_comp])
    (by rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, Category.assoc, specMap_equiv_symm_comp_equiv, Category.comp_id, Category.id_comp])
  inv_hom_id := Limits.pullback.hom_ext (by rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, Category.id_comp])
    (by rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, Category.assoc, specMap_equiv_comp_equiv_symm, Category.comp_id, Category.id_comp])
lemma isPullback_genericFiberDVRFracIsoE_hom (𝒜 : Over (Spec (CommRingCat.of V))) :
    IsPullback (genericFiberDVRFracIsoE V E 𝒜).hom (genericFiberDVRFrac V E 𝒜).hom ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom
      (Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom)) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).toRingHom), specMap_equiv_symm_comp_equiv V E, specMap_equiv_comp_equiv_symm V E⟩
  exact IsPullback.of_horiz_isIso ⟨Limits.pullback.lift_snd _ _ _⟩
end DVRBaseChange

section CoordinateSlices
variable {K κ : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

/-- The `i`-th 1D coordinate slice `Spec (Polyannulus K 1 (unit 1)) ⟶ A.left` of `u_spec`. -/
def unitTorusSliceHom {A : Over (Spec (CommRingCat.of K))}
    (u_spec : Spec (.of (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A.left) (i : Fin g) :
    Spec (.of (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A.left :=
  Spec.map (CommRingCat.ofHom (Polyannulus.coordSlice (K := K) i).toRingHom) ≫ u_spec
/-- The `i`-th 1D coordinate slice of a global homogeneous coordinate family `F_unit`. -/
def unitTorusSliceCoords (F_unit : κ → Polyannulus K g (PolyannulusRadii.unit g)) (i : Fin g) :
    κ → Polyannulus K 1 (PolyannulusRadii.unit 1) := fun k ↦ Polyannulus.coordSlice (K := K) i (F_unit k)
theorem ideal_span_unitTorusSliceCoords {F_unit : κ → Polyannulus K g (PolyannulusRadii.unit g)}
    (hF_span : Ideal.span (Set.range F_unit) = ⊤) (i : Fin g) : Ideal.span (Set.range (unitTorusSliceCoords F_unit i)) = ⊤ := by
  change Ideal.span (Set.range (⇑(Polyannulus.coordSlice (K := K) i).toRingHom ∘ F_unit)) = ⊤
  rw [Set.range_comp, ← Ideal.map_span, hF_span, Ideal.map_top]
theorem unitTorusSliceHom_over {A : Over (Spec (CommRingCat.of K))}
    {u_spec : Spec (.of (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A.left}
    (hu_over : u_spec ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))))) (i : Fin g) :
    unitTorusSliceHom u_spec i ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1)))) := by
  rw [unitTorusSliceHom, Category.assoc, hu_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun c ↦ (Polyannulus.coordSlice (K := K) i).commutes c
theorem unitTorusSliceHom_coords {A : Over (Spec (CommRingCat.of K))} {L : New.LineBundle A.left κ}
    {F_unit : κ → Polyannulus K g (PolyannulusRadii.unit g)} {u_spec : Spec (.of (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A.left}
    (hu_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K g (PolyannulusRadii.unit g) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u_spec) (fun k ↦ ψ (F_unit k)))
    (i : Fin g) (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B) :
    L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ unitTorusSliceHom u_spec i) (fun k ↦ ψ (unitTorusSliceCoords F_unit i k)) := by
  rw [unitTorusSliceHom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact hu_coords B (ψ.comp (Polyannulus.coordSlice (K := K) i).toRingHom)

/-- Extension-field version of `Polyannulus.eval_coordSlice` for any complete ultrametric `NormedAlgebra K F`. -/
theorem eval_coordSlice_ext {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra K F] (i : Fin g) (t : Fˣ) (ht : ‖(t : F)‖ = 1) (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    let ht₁ : ∀ j : Fin 1, (PolyannulusRadii.unit 1).ρ j ≤ ‖(t : F)‖ ∧ ‖(t : F)‖ ≤ (PolyannulusRadii.unit 1).R j := fun _ ↦ ⟨ht.ge, ht.le⟩
    let htg : ∀ j : Fin g, (PolyannulusRadii.unit g).ρ j ≤ ‖(Function.update (1 : Fin g → Fˣ) i t j : F)‖ ∧
      ‖(Function.update (1 : Fin g → Fˣ) i t j : F)‖ ≤ (PolyannulusRadii.unit g).R j :=
      fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, ht]
    Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁ (Polyannulus.coordSlice i f) =
      Polyannulus.eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Fˣ) i t) htg f := by
  classical
  intro ht₁ htg
  let L₁ : Polyannulus K g (PolyannulusRadii.unit g) →ₗ[K] F := (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁).toLinearMap.comp (Polyannulus.coordSlice i).toLinearMap
  let L₂ : Polyannulus K g (PolyannulusRadii.unit g) →ₗ[K] F := (Polyannulus.eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Fˣ) i t) htg).toLinearMap
  have hL₁ (h) : ‖L₁ h‖ ≤ ‖h‖ := (Polyannulus.norm_eval_le _ _ ht₁ _).trans (Polyannulus.norm_coordSlice_le i h)
  have hL₂ (h) : ‖L₂ h‖ ≤ ‖h‖ := Polyannulus.norm_eval_le _ _ htg h
  have hmon (m : Fin g → ℤ) (c : K) : L₁ (Polyannulus.monomial (PolyannulusRadii.unit g) m c) = L₂ (Polyannulus.monomial (PolyannulusRadii.unit g) m c) := by
    simp only [L₁, L₂, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polyannulus.coordSlice_monomial, Polyannulus.eval_monomial, evalChar, Fin.prod_univ_one]
    exact congrArg (algebraMap K F c * ·) (congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim)).trans (by simp)).symm)
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε); let s := hfin.toFinset
  let fs := ∑ m ∈ s, Polyannulus.monomial (PolyannulusRadii.unit g) m (f.coeff m)
  have hfs_lt : ‖f - fs‖ < ε := (Polyannulus.norm_le_iff.mpr fun k ↦ by
    have hsum (u : Finset (Fin g → ℤ)) : (∑ m ∈ u, Polyannulus.monomial (PolyannulusRadii.unit g) m (f.coeff m)).coeff k = if k ∈ u then f.coeff k else 0 := by
      induction u using Finset.induction_on with | empty => simp | insert a u ha ih =>
        rw [Finset.sum_insert ha, Polyannulus.add_coeff, ih, Polyannulus.monomial_coeff]; split_ifs <;> simp_all
    rw [Polyannulus.sub_coeff, hsum s]; split_ifs with hk; · simp [(half_pos hε).le]
    · rw [sub_zero]; exact (not_le.mp fun hge ↦ hk (hfin.mem_toFinset.mpr hge)).le).trans_lt (half_lt_self hε)
  change ‖L₁ f - L₂ f‖ ≤ 0 + ε
  rw [show L₁ f - L₂ f = L₁ (f - fs) - L₂ (f - fs) by simp [fs, map_sub, map_sum, hmon], zero_add, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hL₁ _).trans hfs_lt.le) ((norm_neg _).trans_le ((hL₂ _).trans hfs_lt.le)))
end CoordinateSlices

section UnitTorusSpecHom
variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom] {ϖ : V} (hϖ : Irreducible ϖ)
  {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜} [IsOpenImmersion j.left] [IsMonHom j]

/-- Generic-fiber unit-torus group homomorphism over `DVRFrac V E`. -/
def unitTorusPtK (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type)
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] :
    unitTorusSubgroup F g →* (Over.mk (Spec.algebraMap (DVRFrac V E) F) ⟶ genericFiberDVRFrac V E 𝒜) :=
  (restrictPullbackHom (Spec.algebraMap V (DVRFrac V E))
    (Over.homMk (Limits.pullback.lift (Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype))
      (Spec.algebraMap (DVRFrac V E) F) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2))
      (Limits.pullback.lift_snd _ _ _))).comp (unitTorusIntPt C F)
lemma unitTorusPtK_comp_isoE (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type)
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] (x : unitTorusSubgroup F g) :
    (unitTorusPtK hϖ C F x).left ≫ (genericFiberDVRFracIsoE V E 𝒜).hom = (unitTorusPt C F x).left := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, show (genericFiberDVRFracIsoE V E 𝒜).hom ≫ Limits.pullback.fst 𝒜.hom (Spec.algebraMap V E) =
        Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (DVRFrac V E)) from Limits.pullback.lift_fst _ _ _]
    have hK : (unitTorusPtK hϖ C F x).left ≫ Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (DVRFrac V E)) =
        Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype) ≫ (unitTorusIntPt C F x).left := by
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _ = _
      rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, Limits.pullback.lift_fst]
    have hE : (unitTorusPt C F x).left ≫ Limits.pullback.fst 𝒜.hom (Spec.algebraMap V E) =
        Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype) ≫ (unitTorusIntPt C F x).left :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (unitTorusIntPt C F x).left) (Limits.pullback.lift_fst _ _ _))))
    exact hK.trans hE.symm
  · rw [Category.assoc, show (genericFiberDVRFracIsoE V E 𝒜).hom ≫ Limits.pullback.snd 𝒜.hom (Spec.algebraMap V E) =
        (genericFiberDVRFrac V E 𝒜).hom ≫ Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom)
        from Limits.pullback.lift_snd _ _ _, ← Category.assoc, Over.w (unitTorusPtK hϖ C F x)]
    change Spec.algebraMap (DVRFrac V E) F ≫ Spec.map _ = (unitTorusPt C F x).left ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom
    rw [Over.w (unitTorusPt C F x)]; dsimp only [specExtOver, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
theorem unitTorusPtK_injective [IsSeparated 𝒜.hom] (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type)
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] :
    Function.Injective (unitTorusPtK hϖ C F) := fun x y hxy ↦
  unitTorusPt_injective C F (Over.OverMorphism.ext <| by rw [← unitTorusPtK_comp_isoE hϖ C F x, ← unitTorusPtK_comp_isoE hϖ C F y, hxy])
private lemma chartS_over' (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    {U_sub : AffinoidSubdomain (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))}
    {t : T_cover hϖ C} (hle : U_sub ≤ U_cover hϖ C t) :
    (Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict hle).toRingHom) ≫ stdCoverChartMorph hϖ C t) ≫
        ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (DVRFrac V E) U_sub.sections)) ≫
        Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom) := by
  dsimp only [stdCoverChartMorph]; rw [Category.assoc, Category.assoc, C.chartMorph_over, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2; ext e
  change AffinoidSubdomain.restrict hle (toStdCover hϖ C t (algebraMap (DVRFrac V E) _ _)) = _; rw [AlgHom.commutes, AlgHom.commutes]; rfl

private lemma exists_standardRational_eval_lift
    {S : Finset (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))} (hS : S.Nonempty)
    (hS_span : Ideal.span (S : Set (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) = ⊤)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    (x : unitTorusSubgroup F g) :
    let K := DVRFrac V E; let V_ref := standardRational (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)) hS_span
    ∃ (s₀ : S) (q_s : (V_ref s₀).sections →ₐ[K] F),
      q_s.comp (V_ref s₀).toSections = polyUnitEval V E F x ∧
      (letI := (V_ref s₀).isAffinoidAlgebra.residueNormedCommRing; Continuous q_s) := by
  classical
  let K := DVRFrac V E; let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
  let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  let V_ref := standardRational hA₁ hS_span; let ev : P₁ →ₐ[K] F := polyUnitEval V E F x
  obtain ⟨s_val, hs_mem, hs_max⟩ := S.exists_max_image (fun a : P₁ ↦ ‖ev a‖) hS; let s₀ : S := ⟨s_val, hs_mem⟩
  have hs₀_ne : ev s₀.1 ≠ 0 := fun h0 ↦ by
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (show (1 : P₁) ∈ Ideal.span (S : Set P₁) by rw [hS_span]; trivial)
    have h1 : ev 1 = 0 := by
      rw [← hc, map_sum]; refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [smul_eq_mul, map_mul, norm_eq_zero.mp (le_antisymm ((hs_max a ha).trans (by simp [s₀, h0])) (norm_nonneg _)), mul_zero]
    rw [map_one] at h1; exact one_ne_zero h1
  let f_vec : Fin S.card → P₁ := fun i ↦ (S.equivFin.symm i).1; let ratios : Fin S.card → F := fun i ↦ ev (f_vec i) / ev s₀.1
  have hratios_le (i : Fin S.card) : ‖ratios i‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ (hs_max _ (S.equivFin.symm i).2) (norm_nonneg _)
  let evTate : _root_.MvPowerSeries.IsRestricted.subring (R := P₁) (fun _ : Fin S.card ↦ 1) →ₐ[K] F :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂ ev.toRingHom ratios (norm_polyUnitEval_le F x) hratios_le
      commutes' c := by
        change _root_.MvPowerSeries.restrictedEval₂ ev.toRingHom ratios _ _ (algebraMap K _ c) = _
        rw [IsScalarTower.algebraMap_apply K P₁, _root_.MvPowerSeries.restrictedEval₂_algebraMap]; exact ev.commutes c }
  have hker : ∀ z ∈ rationalIdeal s₀.1 f_vec, evTate z = 0 := fun z hz ↦ by
    rw [rationalIdeal_eq_span] at hz
    refine Submodule.span_induction (p := fun y _ ↦ evTate y = 0) ?_ (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) (fun _ _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hz
    rintro _ ⟨i, rfl⟩; change _root_.MvPowerSeries.restrictedEval₂ ev.toRingHom ratios _ _ (algebraMap P₁ _ s₀.1 *
      ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩ - algebraMap P₁ _ (f_vec i)) = 0
    rw [map_sub, map_mul, _root_.MvPowerSeries.restrictedEval₂_algebraMap, _root_.MvPowerSeries.restrictedEval₂_algebraMap,
      _root_.MvPowerSeries.restrictedEval₂_X]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ratios]; rw [mul_div_cancel₀ _ hs₀_ne, sub_self]
  let evRat : RationalFraction s₀.1 f_vec →ₐ[K] F := Ideal.Quotient.liftₐ _ evTate hker
  have : IsClosed (rationalIdeal s₀.1 f_vec : Set (_root_.MvPowerSeries.IsRestricted.subring (R := P₁) (fun _ : Fin S.card ↦ 1))) :=
    (hA₁.isRestricted_subring (τ := Fin S.card)).isClosed_ideal _
  have hevRat_cont : Continuous evRat := AddMonoidHomClass.continuous_of_bound evRat 1 fun q ↦ by
    rw [one_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨G, rfl, hGn⟩ := Ideal.Quotient.exists_norm_mk_lt q hε; exact (_root_.MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ G).trans hGn.le
  have hspan_rat : Ideal.span (insert s₀.1 (Set.range f_vec)) = ⊤ := by
    have hr : Set.range f_vec = (S : Set P₁) := Set.ext fun a ↦
      ⟨by rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2, fun ha ↦ ⟨S.equivFin ⟨a, ha⟩, by simp [f_vec]⟩⟩
    rw [hr, Set.insert_eq_of_mem s₀.2, hS_span]
  have hV_coe : (V_ref s₀ : Set (MaximalSpectrum P₁)) = rationalDomain K s₀.1 f_vec := AffinoidSubdomain.coe_rational hA₁ _
  let e_s : (V_ref s₀).sections ≃ₐ[K] RationalFraction s₀.1 f_vec :=
    (V_ref s₀).sectionsAlgEquiv (hV_coe ▸ RationalFraction.isAffinoidSubdomainMap hA₁ hspan_rat)
  refine ⟨s₀, evRat.comp e_s.toAlgHom, AlgHom.ext fun a ↦ ?_, ?_⟩
  · change evRat (e_s ((V_ref s₀).toSections a)) = ev a
    rw [show e_s ((V_ref s₀).toSections a) = algebraMap P₁ _ a from (V_ref s₀).sectionsAlgEquiv_toSections _ a]
    exact _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ a
  · let _ := (V_ref s₀).isAffinoidAlgebra.residueNormedCommRing; let _ := (V_ref s₀).isAffinoidAlgebra.residueNormedAlgebra
    have _ := (V_ref s₀).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
    have _ := (V_ref s₀).isAffinoidAlgebra.completeSpace_residueNormedCommRing; have _ := (V_ref s₀).isAffinoidAlgebra.isNoetherianRing
    exact hevRat_cont.comp ((RationalFraction.isAffinoidAlgebra hA₁ s₀.1 f_vec).continuous_algHom e_s.toAlgHom)

private lemma norm_polyUnitEval_eq_one_of_continuous_lift (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type)
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    (x : unitTorusSubgroup F g) (t : T_cover hϖ C) (q_t : (U_cover hϖ C t).sections →ₐ[DVRFrac V E] F)
    (hq_comp : q_t.comp (U_cover hϖ C t).toSections = polyUnitEval V E F x)
    (hq_cont : let := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedCommRing; Continuous q_t) :
    ‖polyUnitEval V E F x t.1‖ = 1 := by
  classical
  let K := DVRFrac V E; let P₁ := Polyannulus K g (PolyannulusRadii.unit g); let α := chooseCoverIdx hϖ C t
  let _ := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedCommRing; let _ := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedAlgebra
  have _ := (U_cover hϖ C t).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
  have _ := (U_cover hϖ C t).isAffinoidAlgebra.completeSpace_residueNormedCommRing
  have _ : IsNoetherianRing (TateSub V E g) := ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin 1)).isNoetherianRing
  have hto : (toStdCover hϖ C t).comp (IsScalarTower.toAlgHom K P₁ _) = (U_cover hϖ C t).toSections := by
    let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
    exact ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h α).1)).existsUnique_algHom
      (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections (by
        rintro _ ⟨y, rfl⟩; rw [mem_laurentDomain]; refine ⟨fun i ↦ i.elim0, fun _ ↦ ?_⟩
        let xpt := (U_cover hϖ C t).isAffinoidAlgebra.maximalSpectrumComap (U_cover hϖ C t).toSections y
        have hy := (U_cover_mem_iff hϖ C t xpt).mp ((U_cover hϖ C t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩)
        obtain ⟨β, hβ⟩ := C.exists_pointNorm_eq_one xpt; rw [chooseCoverIdx_spec hϖ C t]
        exact hβ ▸ hy.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))).exists.choose_spec
  let ψ : TateSub V E g →ₐ[K] F := (q_t.comp (toStdCover hϖ C t)).comp (Ideal.Quotient.mkₐ K _)
  let ψ_clm : TateSub V E g →L[K] F := { ψ.toLinearMap with cont := hq_cont.comp ((U_cover hϖ C t).isAffinoidAlgebra.continuous_algHom
    ((toStdCover hϖ C t).comp (Ideal.Quotient.mkₐ K _))) }
  let X0 : TateSub V E g := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩
  have hX0_le : ‖X0‖ ≤ 1 := _root_.MvPowerSeries.norm_le_iff.mpr fun m ↦ by simp [X0, _root_.MvPowerSeries.coeff_X]; split_ifs <;> simp
  have hψX0_le : ‖ψ X0‖ ≤ 1 := by
    by_contra! hgt
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hgt).comp (tendsto_add_atTop_nat 1)) (‖ψ_clm‖ + 1)).exists
    dsimp only [Function.comp_apply] at hn
    have hpow : ‖ψ X0‖ ^ (n + 1) ≤ ‖ψ_clm‖ := (show ‖ψ X0‖ ^ (n + 1) = ‖ψ_clm (X0 ^ (n + 1))‖ by rw [← norm_pow, ← map_pow]; rfl).trans_le
      ((ψ_clm.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((norm_pow_le' X0 (Nat.succ_pos n)).trans
        (pow_le_one₀ (norm_nonneg _) hX0_le)) (norm_nonneg _)).trans_eq (mul_one _)))
    linarith
  have hmul : polyUnitEval V E F x (C.h α).1 * ψ X0 = 1 := by
    have h1 := congrArg (q_t.comp (toStdCover hϖ C t)) (TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h α).1) 0)
    rw [map_mul, map_one] at h1
    have h3 : (q_t.comp (toStdCover hϖ C t)) (algebraMap P₁ (LaurentAway (C.h α)) (C.h α).1) = polyUnitEval V E F x (C.h α).1 := by
      change q_t ((toStdCover hϖ C t).comp (IsScalarTower.toAlgHom K P₁ _) (C.h α).1) = _; rw [hto, ← AlgHom.comp_apply, hq_comp]
    rwa [h3] at h1
  have hge : 1 ≤ ‖polyUnitEval V E F x (C.h α).1‖ := by
    have h1 := congrArg norm hmul; rw [norm_mul, norm_one] at h1
    exact h1.symm.trans_le ((mul_le_mul_of_nonneg_left hψX0_le (norm_nonneg _)).trans_eq (mul_one _))
  rw [← chooseCoverIdx_spec hϖ C t]; exact le_antisymm (norm_polyUnitEval_unitTorusInt_le_one F x (C.h α)) hge

/-- Glues `FourierAlgebraic.exists_unitTorus_fourier_of_linearSystem` into a global scheme morphism
`u_spec : Spec (Polyannulus (DVRFrac V E) g (unit g)) ⟶ A_K.left` over `Spec (DVRFrac V E)` with
homogeneous coordinates `F_unit : κ → P₁` spanning `⊤`, agreeing with `unitTorusPtK` at every point
of `unitTorusSubgroup F g` over every complete ultrametric field extension `F / DVRFrac V E`. -/
theorem exists_unitTorus_specHom (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) {κ : Type} [Fintype κ]
    (L : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (hL : L.IsProjEmbedding ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom) :
    let K := DVRFrac V E; let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
    let A_K := genericFiberDVRFrac V E 𝒜; let L_K := L.pull (genericFiberDVRFracIsoE V E 𝒜).hom
    ∃ (F_unit : κ → P₁) (u_spec : Spec (.of P₁) ⟶ A_K.left),
      Ideal.span (Set.range F_unit) = ⊤ ∧
      u_spec ≫ A_K.hom = Spec.map (CommRingCat.ofHom (algebraMap K P₁)) ∧
      (∀ (B : Type) [CommRing B] (ψ : P₁ →+* B),
        L_K.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u_spec) (fun k ↦ ψ (F_unit k))) ∧
      (∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F]
        (x : unitTorusSubgroup F g),
        Spec.map (CommRingCat.ofHom (polyUnitEval V E F x).toRingHom) ≫ u_spec = (unitTorusPtK hϖ C F x).left) := by
  classical
  let K := DVRFrac V E; let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
  let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g); let _ : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
  let A_E := (Over.pullback (Spec.algebraMap V E)).obj 𝒜; let A_K := genericFiberDVRFrac V E 𝒜
  let isoKE := genericFiberDVRFracIsoE V E 𝒜; let L_K := L.pull isoKE.hom
  have hL_K : L_K.IsProjEmbedding A_K.hom := hL.of_isPullback (isPullback_genericFiberDVRFracIsoE_hom V E 𝒜)
  obtain ⟨S, hS, hS_span, t_of, hV_le, idx, F_unit, u_s, -, hF_span, hF_eq, hHomog, -, -⟩ :=
    exists_unitTorus_fourier_of_linearSystem hϖ C L hL.isLinearSystem
  let V_ref := standardRational hA₁ hS_span
  let chartS (s : S) : Spec (.of (V_ref s).sections) ⟶ A_E.left :=
    Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict (hV_le s)).toRingHom) ≫ stdCoverChartMorph hϖ C (t_of s)
  let chartS_K (s : S) : Spec (.of (V_ref s).sections) ⟶ A_K.left := chartS s ≫ isoKE.inv
  have hchartS_K_hom (s : S) : chartS_K s ≫ isoKE.hom = chartS s := by simp [chartS_K]
  have hchartS_K_over (s : S) : chartS_K s ≫ A_K.hom = Spec.map (CommRingCat.ofHom (algebraMap K (V_ref s).sections)) := by
    change (chartS s ≫ isoKE.inv) ≫ Limits.pullback.snd 𝒜.hom (Spec.algebraMap V K) = _
    rw [Category.assoc, show isoKE.inv ≫ Limits.pullback.snd 𝒜.hom (Spec.algebraMap V K) =
        A_E.hom ≫ Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).toRingHom) from Limits.pullback.lift_snd _ _ _,
      ← Category.assoc, chartS_over' hϖ C (hV_le s), Category.assoc, specMap_equiv_symm_comp_equiv V E, Category.comp_id]
  have hπ_inj : ∀ r : P₁, (∀ s : S, (V_ref s).toSections r = 0) → r = 0 := fun r hr ↦
    (existsUnique_gluing_of_standardCover hS hS_span V_ref (mem_standardRational hA₁ hS_span) (fun _ ↦ 0) (fun _ _ ↦ by simp)).unique hr (fun _ ↦ map_zero _)
  have hunit_idx (s : S) : IsUnit ((V_ref s).toSections (F_unit (idx s))) := by
    by_cases hlands : New.LandsIn (chartS s) (L.opens (idx s))
    · exact ((hHomog s).landsIn_iff_isUnit (idx s)).mp hlands
    · have h10 : (1 : (V_ref s).sections) = 0 := by
        have hmap := Ideal.map_span (V_ref s).toSections.toRingHom (Set.range F_unit)
        rw [hF_span, Ideal.map_top, ← Set.range_comp] at hmap
        have hbot : Ideal.span (Set.range ((V_ref s).toSections.toRingHom ∘ F_unit)) = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun a ha ↦ Ideal.span_le.mpr (by
            rintro _ ⟨k, rfl⟩; exact Ideal.mem_bot.mpr (by rw [Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, hF_eq s k, hL.isLinearSystem.transition_eq_zero k hlands, mul_zero])) ha
        rw [hbot] at hmap; exact Ideal.mem_bot.mp (hmap.symm ▸ Submodule.mem_top)
      exact isUnit_iff_exists_inv.mpr ⟨0, by rw [mul_zero, h10]⟩
  have hcoords (s : S) (k : κ) : L_K.IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom (algebraMap (V_ref s).sections (Localization.Away ((V_ref s).toSections (F_unit k))))) ≫ chartS_K s)
      (fun l ↦ algebraMap (V_ref s).sections (Localization.Away ((V_ref s).toSections (F_unit k))) ((V_ref s).toSections (F_unit l))) := by
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, Category.assoc, hchartS_K_hom s]
    exact (hHomog s).map hL.isLinearSystem (hunit_idx s) (CommRingCat.ofHom (algebraMap (V_ref s).sections _))
  obtain ⟨u_spec, ⟨hu_over, hu_coords, hu_restrict⟩, -⟩ :=
    exists_lift_of_projEmbedding_of_injective_family A_K L_K hL_K P₁ F_unit hF_span
      (fun s : S ↦ (V_ref s).sections) (fun s : S ↦ (V_ref s).toSections) hπ_inj chartS_K hchartS_K_over hcoords
  refine ⟨F_unit, u_spec, hF_span, hu_over, hu_coords, fun F _ _ _ _ x ↦ ?_⟩
  obtain ⟨s₀, q_s, hq_s_comp, hq_s_cont⟩ := exists_standardRational_eval_lift hS hS_span F x
  let q_t : (U_cover hϖ C (t_of s₀)).sections →ₐ[K] F := q_s.comp (AffinoidSubdomain.restrict (hV_le s₀))
  have hq_t_comp : q_t.comp (U_cover hϖ C (t_of s₀)).toSections = polyUnitEval V E F x :=
    AlgHom.ext fun a ↦ by simp [q_t, ← AlgHom.comp_apply, hq_s_comp]
  have hq_t_cont : let := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.residueNormedCommRing; Continuous q_t := by
    let _ := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.residueNormedCommRing; let _ := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.residueNormedAlgebra
    have _ := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
    have _ := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.completeSpace_residueNormedCommRing; have _ := (U_cover hϖ C (t_of s₀)).isAffinoidAlgebra.isNoetherianRing
    let _ := (V_ref s₀).isAffinoidAlgebra.residueNormedCommRing; let _ := (V_ref s₀).isAffinoidAlgebra.residueNormedAlgebra
    have _ := (V_ref s₀).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have _ := (V_ref s₀).isAffinoidAlgebra.completeSpace_residueNormedCommRing
    exact hq_s_cont.comp ((V_ref s₀).isAffinoidAlgebra.continuous_algHom (AffinoidSubdomain.restrict (hV_le s₀)))
  have hnorm_t := norm_polyUnitEval_eq_one_of_continuous_lift hϖ C F x (t_of s₀) q_t hq_t_comp hq_t_cont
  refine (cancel_mono isoKE.hom).mp ?_
  rw [unitTorusPtK_comp_isoE hϖ C F x, unitTorusPt_eq_stdCoverChartMorph C F x (t_of s₀) hnorm_t q_t hq_t_comp hq_t_cont,
    show (polyUnitEval V E F x).toRingHom = q_s.toRingHom.comp (V_ref s₀).toSections.toRingHom from congrArg AlgHom.toRingHom hq_s_comp.symm,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, ← Category.assoc _ u_spec, hu_restrict s₀, hchartS_K_hom s₀]
  dsimp only [chartS, q_t]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem unitTorusSliceHom_agrees_pt (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    {u_spec : Spec (.of (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) ⟶ (genericFiberDVRFrac V E 𝒜).left}
    (hu_agrees : ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
      (x : unitTorusSubgroup F g), Spec.map (CommRingCat.ofHom (polyUnitEval V E F x).toRingHom) ≫ u_spec = (unitTorusPtK hϖ C F x).left)
    (i : Fin g) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    (t : Fˣ) (ht : ‖(t : F)‖ = 1) :
    Spec.map (CommRingCat.ofHom (polyUnitEval V E F ⟨fun _ ↦ t, fun _ ↦ ht⟩).toRingHom) ≫ unitTorusSliceHom u_spec i =
      (unitTorusPtK hϖ C F ⟨Function.update (1 : Fin g → Fˣ) i t, fun k ↦ by by_cases hk : k = i <;> simp [hk, ht]⟩).left := by
  rw [unitTorusSliceHom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have heq : (polyUnitEval V E F ⟨fun _ ↦ t, fun _ ↦ ht⟩).toRingHom.comp (Polyannulus.coordSlice (K := DVRFrac V E) i).toRingHom =
      (polyUnitEval V E F ⟨Function.update (1 : Fin g → Fˣ) i t, fun k ↦ by by_cases hk : k = i <;> simp [hk, ht]⟩).toRingHom :=
    RingHom.ext fun f ↦ eval_coordSlice_ext i t ht f
  rw [heq]; exact hu_agrees F _

theorem unitTorusSliceHom_eval_one (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    {u_spec : Spec (.of (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) ⟶ (genericFiberDVRFrac V E 𝒜).left}
    (hu_agrees : ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
      (x : unitTorusSubgroup F g), Spec.map (CommRingCat.ofHom (polyUnitEval V E F x).toRingHom) ≫ u_spec = (unitTorusPtK hϖ C F x).left)
    (i : Fin g) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] :
    Spec.map (CommRingCat.ofHom (polyUnitEval V E F (1 : unitTorusSubgroup F 1)).toRingHom) ≫ unitTorusSliceHom u_spec i =
      (1 : Over.mk (Spec.algebraMap (DVRFrac V E) F) ⟶ genericFiberDVRFrac V E 𝒜).left := by
  have h1 := unitTorusSliceHom_agrees_pt hϖ C hu_agrees i F (1 : Fˣ) (by simp)
  have hsub : (⟨Function.update (1 : Fin g → Fˣ) i 1, fun k ↦ by by_cases hk : k = i <;> simp [hk]⟩ : unitTorusSubgroup F g) = 1 :=
    Subtype.ext (Function.update_eq_self i (1 : Fin g → Fˣ))
  rw [hsub, map_one] at h1; exact h1
end UnitTorusSpecHom

end Lib.AlgebraicGeometry.Degeneration
