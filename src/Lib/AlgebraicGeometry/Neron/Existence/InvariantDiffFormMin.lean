module

public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffFormMinHelpers
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.RingTheory.Kaehler.Conormal

/-! # Minimality of Invariant Differential Forms via Jacobian & Conormal Sequence (BLR §4.3) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace Order
open TauCeti.AlgebraicGeometry (isRegularLocalRing_stalk_of_smooth)
open scoped Matrix TensorProduct

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-! ### 3. Conormal sequence and strict order increase (BLR §4.3 Lemma 2) -/

/-- At `z = σ (closedPoint R)` of an `R`-section `σ`, `κ(z)` is formally smooth over `ResidueField R`. -/
theorem formallySmooth_residueField_stalk_of_section {X : Scheme.{u}} [X.Over (Spec (.of R))] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    have hz : (X ↘ Spec (.of R)) (σ (closedPoint R)) = closedPoint R := by change (σ ≫ X ↘ Spec (.of R)) (closedPoint R) = closedPoint R; rw [hσ]; rfl
    have : IsLocalHom (algebraMap R (X.presheaf.stalk (σ (closedPoint R)))) := isLocalHom_algebraMap_stalk_of_closedPoint hz
    letI : Algebra (ResidueField R) (ResidueField (X.presheaf.stalk (σ (closedPoint R)))) := (ResidueField.map (algebraMap R (X.presheaf.stalk (σ (closedPoint R))))).toAlgebra
    Algebra.FormallySmooth (ResidueField R) (ResidueField (X.presheaf.stalk (σ (closedPoint R)))) := by
  have hz : (X ↘ Spec (.of R)) (σ (closedPoint R)) = closedPoint R := by change (σ ≫ X ↘ Spec (.of R)) (closedPoint R) = closedPoint R; rw [hσ]; rfl
  have : IsLocalHom (algebraMap R (X.presheaf.stalk (σ (closedPoint R)))) := isLocalHom_algebraMap_stalk_of_closedPoint hz
  let : Algebra (ResidueField R) (ResidueField (X.presheaf.stalk (σ (closedPoint R)))) := (ResidueField.map (algebraMap R (X.presheaf.stalk (σ (closedPoint R))))).toAlgebra
  let p : Spec (.of R) := closedPoint R; let z := σ p; have : p.asIdeal.IsPrime := p.isPrime
  let φ_res : X.residueField z ⟶ CommRingCat.of p.asIdeal.ResidueField := σ.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso (.of R) p).hom
  have h1 : (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop ≫ X.Γevaluation z ≫ σ.residueFieldMap p = (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation p := by
    rw [Scheme.Γevaluation_naturality, ← Scheme.Hom.comp_appTop_assoc, hσ, Scheme.Hom.id_appTop, Category.id_comp]
  have h2 : ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation p) ≫ (Scheme.Spec.residueFieldIso (.of R) p).hom = CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField) :=
    ((Iso.comp_inv_eq _).mp (Scheme.Spec.algebraMap_residueFieldIso_inv (.of R) p)).symm
  have hres (r : R) : φ_res (algebraMap R (X.residueField z) r) = algebraMap R p.asIdeal.ResidueField r := by
    have hc : algebraMap R (X.residueField z) r = X.Γevaluation z ((X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
      rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply, Scheme.residue_baseRingToStalk, Scheme.Modules.baseRingToGlobalSections_apply]
    exact (congrArg φ_res hc).trans (congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of p.asIdeal.ResidueField ↦ φ r) <| (congrArg (· ≫ (Scheme.Spec.residueFieldIso (.of R) p).hom) h1).trans (by rw [Category.assoc]; exact h2))
  have hsurj_loc : Function.Surjective (algebraMap R (Localization.AtPrime p.asIdeal)) := fun q ↦ by
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl q; have hb := notMem_maximalIdeal.mp b.2
    have hmul : (hb.unit⁻¹ : Rˣ).val * (b : R) = 1 := (congrArg ((hb.unit⁻¹ : Rˣ).val * ·) hb.unit_spec.symm).trans (Units.inv_mul _)
    exact ⟨a * ↑hb.unit⁻¹, (IsLocalization.eq_mk'_iff_mul_eq (R := R) (S := Localization.AtPrime p.asIdeal)).mpr (by rw [← map_mul, mul_assoc, hmul, mul_one])⟩
  have h0 (r : R) (hr : r ∈ maximalIdeal R) : algebraMap R p.asIdeal.ResidueField r = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr <| (mem_maximalIdeal _).mpr fun hu ↦ by
    obtain ⟨u, hu⟩ := hu; obtain ⟨r', hr'⟩ := hsurj_loc ↑u⁻¹; have hy : algebraMap R (Localization.AtPrime p.asIdeal) (r * r') = 1 := by rw [map_mul, ← hu, hr', u.mul_inv]
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl _).mp (hy.trans (map_one _).symm)
    exact (mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr ⟨r', mul_left_injective₀ (notMem_maximalIdeal.mp s.2).ne_zero (by simpa [mul_comm (s : R)] using hs)⟩)
  let : Algebra (ResidueField R) p.asIdeal.ResidueField := (Ideal.Quotient.lift (maximalIdeal R) (algebraMap R p.asIdeal.ResidueField) h0).toAlgebra
  have he_bij : Function.Bijective (algebraMap (ResidueField R) p.asIdeal.ResidueField) := ⟨RingHom.injective _, fun x ↦ by
    obtain ⟨q, rfl⟩ := IsLocalRing.residue_surjective x; obtain ⟨r, rfl⟩ := hsurj_loc q; exact ⟨residue R r, rfl⟩⟩
  let e := (RingEquiv.ofBijective _ he_bij).symm; let ψ : ResidueField (X.presheaf.stalk z) →+* ResidueField R := e.toRingHom.comp φ_res.hom
  have hψ_comp (x : ResidueField R) : ψ (algebraMap (ResidueField R) (ResidueField (X.presheaf.stalk z)) x) = x := by
    obtain ⟨r, rfl⟩ := residue_surjective x; change e (φ_res (algebraMap R (X.residueField z) r)) = residue R r; rw [hres r]; exact (RingEquiv.ofBijective _ he_bij).symm_apply_apply (residue R r)
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId (ResidueField R) _) ⟨RingHom.injective _, fun y ↦ ⟨ψ y, RingHom.injective ψ (hψ_comp (ψ y))⟩⟩)

/-- If `z ∈ M.W_s` is NOT a generic point of `M.W_s` and `κ(z)` is formally smooth over `κ(R)`, then some `t ∈ 𝔪_z` has `1 ⊗ dt ≠ 0` in `κ(z) ⊗ Ω[𝒪_{M.W,z}⁄R]`. -/
theorem exists_mem_maximalIdeal_tmul_D_ne_zero (M : SmoothGenericModel R K A) (z : M.W)
    (hz : (M.W ↘ Spec (.of R)) z = closedPoint R) (hz_ng : ¬ IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) z)
    (hκ : have : IsLocalHom (algebraMap R (M.W.presheaf.stalk z)) := isLocalHom_algebraMap_stalk_of_closedPoint hz
      letI : Algebra (ResidueField R) (ResidueField (M.W.presheaf.stalk z)) := (ResidueField.map (algebraMap R (M.W.presheaf.stalk z))).toAlgebra
      Algebra.FormallySmooth (ResidueField R) (ResidueField (M.W.presheaf.stalk z))) :
    ∃ t ∈ maximalIdeal (M.W.presheaf.stalk z), (1 : ResidueField (M.W.presheaf.stalk z)) ⊗ₜ[M.W.presheaf.stalk z] KaehlerDifferential.D R (M.W.presheaf.stalk z) t ≠ 0 := by
  let O₂ := M.W.presheaf.stalk z; let κ := ResidueField O₂; let κR := ResidueField R; have : IsLocalHom (algebraMap R O₂) := isLocalHom_algebraMap_stalk_of_closedPoint hz
  let : Algebra κR κ := (ResidueField.map (algebraMap R O₂)).toAlgebra; have : Algebra.FormallySmooth κR κ := hκ; have : IsRegularLocalRing O₂ := isRegularLocalRing_stalk_of_smooth (M.W ↘ Spec (.of R)) z
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R; let π₂ : O₂ := algebraMap R O₂ π; have hπ₂_mem : π₂ ∈ maximalIdeal O₂ := (mem_maximalIdeal π₂).mpr fun hu ↦ hπ.not_isUnit (isUnit_of_map_unit _ _ hu)
  let I : Ideal O₂ := Ideal.span {π₂}; let S₂ := O₂ ⧸ I; have hI_le : I ≤ maximalIdeal O₂ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ₂_mem)
  have : Nontrivial S₂ := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ (maximalIdeal.isMaximal O₂).ne_top (top_le_iff.mp (h ▸ hI_le)); have : IsLocalRing S₂ := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax_S₂ : maximalIdeal S₂ = (maximalIdeal O₂).map (Ideal.Quotient.mk I) := le_antisymm
    (fun x hx ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (hu.map _)))
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal x).mp hx (by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((hu.unit⁻¹ : S₂ˣ) : S₂)
      exact isUnit_of_mul_isUnit_left (by rw [show x * b = 1 - (-(x * b - 1)) by ring]; exact isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp (hI_le (I.neg_mem (Ideal.Quotient.eq.mp (by simp [map_mul, map_one, hb]))))))))
  have hne_bot : maximalIdeal S₂ ≠ ⊥ := by
    obtain ⟨η₂, hη₂, hη₂z⟩ := exists_isGenericPointOfSpecialFiber_specializes (M.W ↘ Spec (.of R)) hz
    obtain ⟨t, ht_max, ht_q⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne (le_maximalIdeal (Ideal.comap_isPrime _ _).ne_top) ((TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff hη₂z).not.mpr fun h ↦ hz_ng (h ▸ hη₂)))
    have hI_q : I ≤ (maximalIdeal (M.W.presheaf.stalk η₂)).comap (M.W.presheaf.stalkSpecializes hη₂z).hom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| by
      have : IsLocalHom (algebraMap R (M.W.presheaf.stalk η₂)) := isLocalHom_algebraMap_stalk_of_closedPoint hη₂.1
      change (M.W.presheaf.stalkSpecializes hη₂z).hom (algebraMap R O₂ π) ∈ maximalIdeal _; rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply, ← CommRingCat.comp_apply, M.W.presheaf.germ_stalkSpecializes (U := ⊤) (x := η₂) (y := z) trivial hη₂z]
      exact (mem_maximalIdeal _).mpr fun hu ↦ hπ.not_isUnit (isUnit_of_map_unit (algebraMap R (M.W.presheaf.stalk η₂)) π <| by simpa only [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply] using hu))
    intro hbot; exact ht_q (hI_q (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← hbot, hmax_S₂]; exact Ideal.mem_map_of_mem _ ht_max))
  have hsq_lt : maximalIdeal S₂ ^ 2 < maximalIdeal S₂ := lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun h ↦ hne_bot <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal S₂) (maximalIdeal S₂) (maximalIdeal S₂).fg_of_isNoetherianRing (by rw [smul_eq_mul, ← pow_two, h]) (ringJacobson_eq_maximalIdeal S₂).ge
  obtain ⟨s₀, hs₀, hs₀_sq⟩ := IsConcreteLE.exists_of_lt hsq_lt; obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have ht_max : t ∈ maximalIdeal O₂ := by rw [hmax_S₂] at hs₀; obtain ⟨t', ht', ht'eq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hs₀; rw [show t = (t - t') + t' by ring]; exact add_mem (hI_le (Ideal.Quotient.eq.mp ht'eq.symm)) ht'
  let : Algebra κR S₂ := (Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk I).comp (algebraMap R O₂)) (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hr); rw [map_mul]; exact I.mul_mem_right _ (Ideal.subset_span rfl)))).toAlgebra
  let : Algebra S₂ κ := (Ideal.Quotient.lift I (residue O₂) fun a ha ↦ by obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; simp [(residue_eq_zero_iff π₂).mpr hπ₂_mem]).toAlgebra
  have : IsScalarTower κR S₂ κ := .of_algebraMap_eq fun x ↦ by obtain ⟨r, rfl⟩ := residue_surjective x; rfl
  have hpκ_surj : Function.Surjective (algebraMap S₂ κ) := fun y ↦ by obtain ⟨a, rfl⟩ := residue_surjective y; exact ⟨Ideal.Quotient.mk I a, rfl⟩
  have hker_pκ : RingHom.ker (algebraMap S₂ κ) = maximalIdeal S₂ := by
    ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; change residue O₂ a = 0 ↔ Ideal.Quotient.mk I a ∈ maximalIdeal S₂; rw [residue_eq_zero_iff, hmax_S₂, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨a', ha', haeq⟩ ↦ by rw [show a = (a - a') + a' by ring]; exact add_mem (hI_le (Ideal.Quotient.eq.mp haeq.symm)) ha'⟩
  have hcot_ne : Ideal.toCotangent (RingHom.ker (algebraMap S₂ κ)) ⟨Ideal.Quotient.mk I t, hker_pκ.symm ▸ hs₀⟩ ≠ 0 := by rw [Ne, Ideal.toCotangent_eq_zero]; convert hs₀_sq
  have htmul_S₂ : (1 : κ) ⊗ₜ[S₂] KaehlerDifferential.D κR S₂ (Ideal.Quotient.mk I t) ≠ 0 := fun h0 ↦
    hcot_ne (KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth (R := κR) (P := S₂) (S := κ) hpκ_surj (by rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, map_zero]; exact h0))
  have : SMulCommClass O₂ S₂ κ := ⟨fun a b c ↦ by simp only [Algebra.smul_def]; ring⟩
  let instO₂ : Module O₂ (κ ⊗[S₂] Ω[S₂ ⁄ κR]) := inferInstance
  let instR : Module R (κ ⊗[S₂] Ω[S₂ ⁄ κR]) := Module.compHom _ (algebraMap R O₂)
  have hTower : IsScalarTower R O₂ (κ ⊗[S₂] Ω[S₂ ⁄ κR]) := ⟨fun r a m ↦ by simp only [Algebra.smul_def]; exact mul_smul (algebraMap R O₂ r) a m⟩
  let d : Derivation R O₂ (κ ⊗[S₂] Ω[S₂ ⁄ κR]) :=
    { toFun := fun a ↦ (1 : κ) ⊗ₜ[S₂] KaehlerDifferential.D κR S₂ (Ideal.Quotient.mk I a), map_add' := fun a b ↦ by simp [map_add, TensorProduct.tmul_add]
      map_smul' := fun r a ↦ by
        simp only [Algebra.smul_def, map_mul, Derivation.leibniz]
        rw [show Ideal.Quotient.mk I (algebraMap R O₂ r) = algebraMap κR S₂ (residue R r) from rfl, Derivation.map_algebraMap, smul_zero, add_zero, TensorProduct.tmul_smul]
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        change (residue O₂ (algebraMap R O₂ r)) ⊗ₜ[S₂] _ = algebraMap R O₂ r • ((1 : κ) ⊗ₜ[S₂] _)
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]; rfl
      map_one_eq_zero' := by simp, leibniz' := fun a b ↦ by simp [TensorProduct.tmul_add, TensorProduct.tmul_smul]; rfl }
  let dLift : Ω[O₂ ⁄ R] →ₗ[O₂] (κ ⊗[S₂] Ω[S₂ ⁄ κR]) := @Derivation.liftKaehlerDifferential R O₂ _ _ _ (κ ⊗[S₂] Ω[S₂ ⁄ κR]) _ instR instO₂ hTower d
  let fL : κ →ₗ[O₂] (Ω[O₂ ⁄ R] →ₗ[O₂] κ ⊗[S₂] Ω[S₂ ⁄ κR]) :=
    { toFun := fun c ↦ { toFun := fun ω ↦ c • dLift ω, map_add' := fun _ _ ↦ by rw [map_add, smul_add], map_smul' := fun a ω ↦ by rw [LinearMap.map_smul]; exact smul_comm c (algebraMap O₂ κ a) _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _, map_smul' := fun a c ↦ LinearMap.ext fun _ ↦ mul_smul (algebraMap O₂ κ a) c _ }
  exact ⟨t, ht_max, fun h0 ↦ htmul_S₂ <| by
    have hL := congrArg (TensorProduct.lift fL) h0; rw [map_zero] at hL
    change (1 : κ) • dLift (KaehlerDifferential.D R O₂ t) = 0 at hL
    rwa [one_smul, @Derivation.liftKaehlerDifferential_comp_D R O₂ _ _ _ (κ ⊗[S₂] Ω[S₂ ⁄ κR]) _ instR instO₂ hTower d] at hL⟩

/-- **BLR §4.3 Lemma 2:** if `f η₁` is NOT a generic point of `M₂.W_s` and `κ(f η₁)` is formally smooth over `κ(R)`, then `¬ IsUnit J.det` and `k < diffFormOrder M₁ ω η₁ hη₁`. -/
theorem lt_diffFormOrder_of_not_isGenericPointOfSpecialFiber (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (f : M₁.W ⟶ M₂.W) [f.IsOver (Spec (.of R))] [IsDominant f]
    (hω : ∀ i, KaehlerDifferential.mapSemilinear (f.functionFieldAlgHom R) (M₂.transportInvariantBasis ω i) = M₁.transportInvariantBasis ω i)
    {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁)
    (b₁ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₁.W.presheaf.stalk η₁) Ω[M₁.W.presheaf.stalk η₁ ⁄ R])
    (b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₂.W.presheaf.stalk (f η₁)) Ω[M₂.W.presheaf.stalk (f η₁) ⁄ R])
    (k : ℤ) (hk : ∀ (η₂ : M₂.W) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) η₂), η₂ ⤳ f η₁ → k ≤ diffFormOrder M₂ ω η₂ hη₂)
    (hz_ng : ¬ IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) (f η₁))
    (hκ : have : IsLocalHom (algebraMap R (M₂.W.presheaf.stalk (f η₁))) := isLocalHom_algebraMap_stalk_of_closedPoint (by rw [← Scheme.Hom.comp_apply, ‹f.IsOver (Spec (.of R))›.comp_over]; exact hη₁.1)
      letI : Algebra (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := (ResidueField.map (algebraMap R (M₂.W.presheaf.stalk (f η₁)))).toAlgebra
      Algebra.FormallySmooth (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁)))) :
    ¬ IsUnit (jacobianMatrix M₁ M₂ f η₁ b₁ b₂).det ∧ k < diffFormOrder M₁ ω η₁ hη₁ := by
  let O₁ := M₁.W.presheaf.stalk η₁; let O₂ := M₂.W.presheaf.stalk (f η₁)
  have hz : (M₂.W ↘ Spec (.of R)) (f η₁) = closedPoint R := by rw [← Scheme.Hom.comp_apply, ‹f.IsOver (Spec (.of R))›.comp_over]; exact hη₁.1
  obtain ⟨t, ht_max, ht_ne⟩ := exists_mem_maximalIdeal_tmul_D_ne_zero M₂ (f η₁) hz hz_ng hκ
  let c : Fin _ → O₂ := fun i ↦ b₂.repr (KaehlerDifferential.D R O₂ t) i; have ht_rep : KaehlerDifferential.D R O₂ t = ∑ i, c i • b₂ i := (b₂.sum_repr _).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, IsUnit (c i₀) := by
    by_contra! hnu; apply ht_ne; rw [ht_rep, TensorProduct.tmul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ResidueField.algebraMap_eq, (residue_eq_zero_iff (c i)).mpr ((mem_maximalIdeal _).mpr (hnu i)), TensorProduct.zero_tmul]
  let φ : O₂ →ₐ[R] O₁ := { __ := (f.stalkMap η₁).hom, commutes' := f.stalkMap_algebraMap R η₁ }; have : IsDiscreteValuationRing O₁ := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₁
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R; have hπ₁ := irreducible_algebraMap_stalk_of_isGenericPointOfSpecialFiber hη₁ hπ
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hπ₁.maximalIdeal_eq ▸ map_nonunit (f.stalkMap η₁).hom t ht_max)
  have hD_map : KaehlerDifferential.mapSemilinear φ (KaehlerDifferential.D R O₂ t) = algebraMap R O₁ π • KaehlerDifferential.D R O₁ u := by
    change φ t = _ at hu; rw [KaehlerDifferential.mapSemilinear_D, hu, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  have hmul_vec (j) : (jacobianMatrix M₁ M₂ f η₁ b₁ b₂ *ᵥ (fun i ↦ φ (c i))) j = algebraMap R O₁ π * b₁.repr (KaehlerDifferential.D R O₁ u) j := by
    have h1 := congrArg (b₁.coord j) (congrArg (KaehlerDifferential.mapSemilinear φ) ht_rep)
    rw [hD_map, map_smul, Module.Basis.coord_apply, smul_eq_mul, map_sum] at h1
    have hsum : (∑ i, b₁.coord j (KaehlerDifferential.mapSemilinear φ (c i • b₂ i))) = ∑ i, jacobianMatrix M₁ M₂ f η₁ b₁ b₂ j i * φ (c i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]; rfl
    rw [map_sum, hsum] at h1; exact h1.symm
  have hnu_det : ¬ IsUnit (jacobianMatrix M₁ M₂ f η₁ b₁ b₂).det := fun hdetU ↦ by
    have hdet_κ : IsUnit ((jacobianMatrix M₁ M₂ f η₁ b₁ b₂).map (residue O₁)).det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetU.map _
    have hmv0 : (jacobianMatrix M₁ M₂ f η₁ b₁ b₂).map (residue O₁) *ᵥ (fun i ↦ residue O₁ (φ (c i))) = 0 := by
      ext j; have hsum : ((jacobianMatrix M₁ M₂ f η₁ b₁ b₂).map (residue O₁) *ᵥ (fun i ↦ residue O₁ (φ (c i)))) j = residue O₁ ((jacobianMatrix M₁ M₂ f η₁ b₁ b₂ *ᵥ (fun i ↦ φ (c i))) j) := by
        dsimp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; rw [map_sum]; simp_rw [map_mul]
      exact hsum.trans (by rw [hmul_vec j, map_mul, (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hπ₁.not_isUnit), zero_mul]; rfl)
    have hv0 := congrArg ((jacobianMatrix M₁ M₂ f η₁ b₁ b₂).map (residue O₁))⁻¹.mulVec hmv0; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_κ, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
    exact (residue_ne_zero_iff_isUnit _).mpr (hi₀.map φ.toRingHom) (congrFun hv0 i₀)
  have ⟨_, hmono, heq_unit⟩ := diffFormOrder_jacobian_mono M₁ M₂ ω f hω hη₁ b₁ b₂ k hk; exact ⟨hnu_det, lt_of_le_of_ne hmono fun heq ↦ hnu_det (heq_unit heq.symm)⟩

/-- **Contrapositive of BLR §4.3 Lemma 2:** if `diffFormOrder M₁ ω η₁ hη₁ ≤ k` and `κ(f η₁)` is formally smooth over `κ(R)`, then `f η₁` IS a generic point of `M₂.W_s` and `IsUnit J.det`. -/
theorem isGenericPointOfSpecialFiber_and_isUnit_det_of_diffFormOrder_le (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (f : M₁.W ⟶ M₂.W) [f.IsOver (Spec (.of R))] [IsDominant f]
    (hω : ∀ i, KaehlerDifferential.mapSemilinear (f.functionFieldAlgHom R) (M₂.transportInvariantBasis ω i) = M₁.transportInvariantBasis ω i)
    {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁)
    (b₁ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₁.W.presheaf.stalk η₁) Ω[M₁.W.presheaf.stalk η₁ ⁄ R])
    (b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₂.W.presheaf.stalk (f η₁)) Ω[M₂.W.presheaf.stalk (f η₁) ⁄ R])
    (k : ℤ) (hk : ∀ (η₂ : M₂.W) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) η₂), η₂ ⤳ f η₁ → k ≤ diffFormOrder M₂ ω η₂ hη₂) (hle : diffFormOrder M₁ ω η₁ hη₁ ≤ k)
    (hκ : have : IsLocalHom (algebraMap R (M₂.W.presheaf.stalk (f η₁))) := isLocalHom_algebraMap_stalk_of_closedPoint (by rw [← Scheme.Hom.comp_apply, ‹f.IsOver (Spec (.of R))›.comp_over]; exact hη₁.1)
      letI : Algebra (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁))) := (ResidueField.map (algebraMap R (M₂.W.presheaf.stalk (f η₁)))).toAlgebra
      Algebra.FormallySmooth (ResidueField R) (ResidueField (M₂.W.presheaf.stalk (f η₁)))) :
    IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) (f η₁) ∧ IsUnit (jacobianMatrix M₁ M₂ f η₁ b₁ b₂).det :=
  have ⟨_, hmono, heq_unit⟩ := diffFormOrder_jacobian_mono M₁ M₂ ω f hω hη₁ b₁ b₂ k hk
  ⟨by_contra fun hz_ng ↦ not_lt_of_ge hle (lt_diffFormOrder_of_not_isGenericPointOfSpecialFiber M₁ M₂ ω f hω hη₁ b₁ b₂ k hk hz_ng hκ).2, heq_unit (le_antisymm hle hmono)⟩

/-! ### 4. Minimal-order open subscheme and invariant differential scaling -/

theorem coheight_eq_one_of_isGenericPointOfSpecialFiber {W : Scheme.{u}} [W.Over (Spec (.of R))] [Smooth (W ↘ Spec (.of R))] [IsIntegral W] {η : W} (hη : IsGenericPointOfSpecialFiber (W ↘ Spec (.of R)) η) : Order.coheight η = 1 := by
  have := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη
  exact WithBot.coe_injective <| by rw [← ringKrullDim_stalk_eq_coheight η, IsDiscreteValuationRing.ringKrullDim_eq_one]; rfl

theorem finite_isGenericPointOfSpecialFiber (M : SmoothGenericModel R K A) [CompactSpace M.W] : {η : M.W | IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η}.Finite := by
  have : IsLocallyNoetherian M.W := LocallyOfFiniteType.isLocallyNoetherian (M.W ↘ Spec (.of R)); have : IsNoetherian M.W := {}
  have hfin := (M.W ↘ Spec (.of R)).finite_setOf_base_eq_closedPoint (IsDiscreteValuationRing.not_a_field R) ((M.W ↘ Spec (.of R)).base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))
  exact (hfin.image Subtype.val).subset fun η hη ↦ ⟨⟨η, coheight_eq_one_of_isGenericPointOfSpecialFiber hη⟩, hη.1, rfl⟩

/-- On a quasi-compact `SmoothGenericModel` with nonempty special fibre, `diffFormOrder` attains a minimum `n₀`. -/
theorem exists_min_diffFormOrder (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (hne : ∃ x : M.W, (M.W ↘ Spec (.of R)) x = closedPoint R) :
    ∃ n₀ : ℤ, (∀ (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η), n₀ ≤ diffFormOrder M ω η hη) ∧
      (∃ (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η), diffFormOrder M ω η hη = n₀) := by
  classical
  have : Finite {η : M.W // IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η} := (finite_isGenericPointOfSpecialFiber M).to_subtype
  obtain ⟨x, hx⟩ := hne; obtain ⟨η₀, hη₀, -⟩ := exists_isGenericPointOfSpecialFiber_specializes (M.W ↘ Spec (.of R)) hx
  have : Nonempty {η : M.W // IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η} := ⟨⟨η₀, hη₀⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_min (fun p : {η : M.W // IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η} ↦ diffFormOrder M ω p.1 p.2)
  exact ⟨diffFormOrder M ω m.1 m.2, fun η hη ↦ hm ⟨η, hη⟩, m.1, m.2, rfl⟩

def restrictOpenGenericIso (M : SmoothGenericModel R K A) (V : M.W.Opens)
    (hVK : ∀ x : M.W, (M.W ↘ Spec (.of R)) x ≠ closedPoint R → x ∈ V) :
    { e : TauCeti.genericFiber R K (V.toScheme ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (M.W ↘ Spec (.of R)) //
      e.inv.left ≫ TauCeti.genericFiberι R K (V.toScheme ↘ Spec (.of R)) ≫ V.ι =
        TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) } :=
  let fV := V.ι ≫ M.W ↘ Spec (.of R); let fW := M.W ↘ Spec (.of R); haveI : IsOpenImmersion (TauCeti.genericFiberι R K fW) := TauCeti.isOpenImmersion_genericFiberι R K fW
  let gKV := IsOpenImmersion.lift V.ι (TauCeti.genericFiberι R K fW) (by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; apply hVK; have hm : (TauCeti.genericFiberι R K fW ≫ fW) w ∈ (Spec.algebraMap R K).opensRange := by rw [TauCeti.genericFiberι_toBase]; exact ⟨_, rfl⟩
    exact (mem_opensRange_specAlgebraMap_iff R K _).mp hm)
  have hgKV : gKV ≫ V.ι = TauCeti.genericFiberι R K fW := IsOpenImmersion.lift_fac ..
  let ιV : (TauCeti.genericFiber R K fV).left ⟶ (TauCeti.genericFiber R K fW).left :=
    pullback.lift (TauCeti.genericFiberι R K fV ≫ V.ι) (TauCeti.genericFiber R K fV).hom (by dsimp; rw [Category.assoc]; exact TauCeti.genericFiberι_toBase R K _)
  let invV : (TauCeti.genericFiber R K fW).left ⟶ (TauCeti.genericFiber R K fV).left :=
    pullback.lift gKV (TauCeti.genericFiber R K fW).hom (by dsimp; change gKV ≫ V.ι ≫ fW = _; rw [← Category.assoc, hgKV]; exact TauCeti.genericFiberι_toBase R K _)
  have hfst1 : ιV ≫ TauCeti.genericFiberι R K fW = TauCeti.genericFiberι R K fV ≫ V.ι := pullback.lift_fst ..
  have hsnd1 : ιV ≫ (TauCeti.genericFiber R K fW).hom = (TauCeti.genericFiber R K fV).hom := pullback.lift_snd ..
  have hfst2 : invV ≫ TauCeti.genericFiberι R K fV = gKV := pullback.lift_fst ..
  have hsnd2 : invV ≫ (TauCeti.genericFiber R K fV).hom = (TauCeti.genericFiber R K fW).hom := pullback.lift_snd ..
  have h1 : ιV ≫ invV = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [← cancel_mono V.ι, Category.assoc]; change (ιV ≫ invV) ≫ TauCeti.genericFiberι R K fV ≫ V.ι = 𝟙 _ ≫ TauCeti.genericFiberι R K fV ≫ V.ι
      rw [Category.assoc, ← Category.assoc invV, hfst2, hgKV, hfst1, Category.id_comp]
    · change (ιV ≫ invV) ≫ (TauCeti.genericFiber R K fV).hom = 𝟙 _ ≫ (TauCeti.genericFiber R K fV).hom
      rw [Category.assoc, hsnd2, hsnd1, Category.id_comp]
  have h2 : invV ≫ ιV = 𝟙 _ := by
    apply pullback.hom_ext
    · change (invV ≫ ιV) ≫ TauCeti.genericFiberι R K fW = 𝟙 _ ≫ TauCeti.genericFiberι R K fW
      rw [Category.assoc, hfst1, ← Category.assoc, hfst2, hgKV, Category.id_comp]
    · change (invV ≫ ιV) ≫ (TauCeti.genericFiber R K fW).hom = 𝟙 _ ≫ (TauCeti.genericFiber R K fW).hom
      rw [Category.assoc, hsnd1, hsnd2, Category.id_comp]
  ⟨Over.isoMk { hom := ιV, inv := invV, hom_inv_id := h1, inv_hom_id := h2 } hsnd1, by
    change invV ≫ TauCeti.genericFiberι R K fV ≫ V.ι = _; rw [← Category.assoc, hfst2, hgKV]⟩

/-- Restrict a `SmoothGenericModel` to an open subscheme `V` containing the generic fibre `M.W_K`. -/
def SmoothGenericModel.restrictOpen (M : SmoothGenericModel R K A) (V : M.W.Opens) (hVK : ∀ x : M.W, (M.W ↘ Spec (.of R)) x ≠ closedPoint R → x ∈ V) : SmoothGenericModel R K A where
  W := V.toScheme; over := ⟨V.ι ≫ M.W ↘ Spec (.of R)⟩
  smoothDim := show SmoothOfRelativeDimension (Module.finrank K A.TangentSpace) (V.ι ≫ M.W ↘ Spec (.of R)) from by have : SmoothOfRelativeDimension (0 + Module.finrank K A.TangentSpace) (V.ι ≫ M.W ↘ Spec (.of R)) := inferInstance; simpa only [Nat.zero_add] using this
  U := M.U; nonempty_U := M.nonempty_U
  genericIso := (restrictOpenGenericIso M V hVK).1 ≪≫ M.genericIso

theorem diffFormOrder_restrictOpen (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (V : M.W.Opens) (hVK : ∀ x : M.W, (M.W ↘ Spec (.of R)) x ≠ closedPoint R → x ∈ V)
    {η : V.toScheme} (hη : IsGenericPointOfSpecialFiber ((M.restrictOpen V hVK).W ↘ Spec (.of R)) η) (hη' : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) (V.ι η)) :
    diffFormOrder (M.restrictOpen V hVK) ω η hη = diffFormOrder M ω (V.ι η) hη' := by
  let M' := M.restrictOpen V hVK
  let j : M'.W ⟶ M.W := V.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι)
  have : j.IsOver (Spec (.of R)) := ⟨rfl⟩
  refine diffFormOrder_of_isOpenImmersion M' M ω j (fun x ↦ ?_) hη hη'
  have : Nonempty M'.W := ⟨η⟩
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U
  have : IsIntegral (Over.mk (M'.U.ι ≫ A.toOver.hom)).left := M'.isIntegral_U
  have : IsIntegral (TauCeti.genericFiber R K (M'.W ↘ Spec (.of R))).left := M'.isIntegral_genericFiber
  have : IsIntegral (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left := M.isIntegral_genericFiber
  have : IsDominant j := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j
  have : IsDominant (TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))) := M'.isDominant_genericFiberι
  have : IsDominant (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := M.isDominant_genericFiberι
  have : IsDominant (TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R)) ≫ j) := inferInstance
  let e : TauCeti.genericFiber R K (M'.W ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (M.W ↘ Spec (.of R)) :=
    (restrictOpenGenericIso M V hVK).1
  have : IsIso M'.genericIso.inv.left := inferInstanceAs (IsIso ((Over.forget _).map M'.genericIso.inv))
  have : IsIso M.genericIso.inv.left := inferInstanceAs (IsIso ((Over.forget _).map M.genericIso.inv))
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have : IsDominant M'.genericIso.inv.left := inferInstance
  have : IsDominant e.inv.left := inferInstance
  have : IsDominant M.genericIso.inv.left := inferInstance
  have hinv_eq : M'.genericIso.inv.left = M.genericIso.inv.left ≫ e.inv.left := rfl
  have hpb : e.inv.left ≫ TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R)) ≫ j =
      TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)) := (restrictOpenGenericIso M V hVK).2
  have : IsDominant (e.inv.left ≫ TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R)) ≫ j) := hpb.symm ▸ M.isDominant_genericFiberι
  have : IsDominant (M.genericIso.inv.left ≫ e.inv.left) := hinv_eq ▸ (inferInstance : IsDominant M'.genericIso.inv.left)
  have h1a := @functionFieldMap_congr _ _ _ _ M'.genericIso.inv.left (M.genericIso.inv.left ≫ e.inv.left)
    (inferInstance : IsDominant M'.genericIso.inv.left)
    (hinv_eq ▸ (inferInstance : IsDominant M'.genericIso.inv.left)) hinv_eq
  have h1 : M'.genericIso.inv.left.functionFieldMap = e.inv.left.functionFieldMap ≫ M.genericIso.inv.left.functionFieldMap :=
    h1a.trans (Scheme.Hom.functionFieldMap_comp M.genericIso.inv.left e.inv.left)
  have h2 := functionFieldMap_congr hpb
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at h2
  change M'.functionFieldIso.hom (j.functionFieldMap x) = M.functionFieldIso.hom x
  dsimp only [SmoothGenericModel.functionFieldIso, asIso]
  change (inv M.U.ι.functionFieldMap) (M'.genericIso.inv.left.functionFieldMap
      ((TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))).functionFieldMap (j.functionFieldMap x))) =
    (inv M.U.ι.functionFieldMap) (M.genericIso.inv.left.functionFieldMap
      ((TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap x))
  have h1' (y) : M'.genericIso.inv.left.functionFieldMap y = M.genericIso.inv.left.functionFieldMap (e.inv.left.functionFieldMap y) :=
    (ConcreteCategory.congr_hom h1 y).trans (CommRingCat.comp_apply _ _ y)
  have h2' : e.inv.left.functionFieldMap ((TauCeti.genericFiberι R K (M'.W ↘ Spec (.of R))).functionFieldMap (j.functionFieldMap x)) =
      (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap x := by
    have := ConcreteCategory.congr_hom h2 x
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this
  rw [h1', h2']

/-- The minimal-order open subscheme `W_min = M.W \ ⋃ { closure {η} | η generic of M.W_s, diffFormOrder > n₀ }`. -/
def minOrderOpen (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (n₀ : ℤ) : M.W.Opens :=
  let S : Set M.W := {η : M.W | ∃ hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η, n₀ < diffFormOrder M ω η hη}
  ⟨(⋃ η ∈ S, closure ({η} : Set M.W))ᶜ, (((finite_isGenericPointOfSpecialFiber M).subset (t := S) fun _ ⟨hη, _⟩ ↦ hη).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩

theorem mem_minOrderOpen_of_ne_closedPoint (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (n₀ : ℤ) {x : M.W} (hx : (M.W ↘ Spec (.of R)) x ≠ closedPoint R) : x ∈ minOrderOpen M ω n₀ := by
  intro hmem; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hmem
  obtain ⟨η, ⟨hη, _⟩, hx_cl⟩ := hmem; exact hx ((closure_minimal (Set.singleton_subset_iff.mpr hη.1) ((isClosed_singleton_closedPoint R).preimage (M.W ↘ Spec (.of R)).continuous)) hx_cl)

/-- The restricted `SmoothGenericModel` on `minOrderOpen M ω n₀`. -/
def minOrderModel (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (n₀ : ℤ) : SmoothGenericModel R K A :=
  M.restrictOpen (minOrderOpen M ω n₀) (fun _ hx ↦ mem_minOrderOpen_of_ne_closedPoint M ω n₀ hx)

theorem compactSpace_minOrderModel (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (n₀ : ℤ) : CompactSpace (minOrderModel M ω n₀).W := by
  have : IsLocallyNoetherian M.W := LocallyOfFiniteType.isLocallyNoetherian (M.W ↘ Spec (.of R)); have : IsNoetherian M.W := {}
  exact ⟨Topology.IsInducing.subtypeVal.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩

theorem diffFormOrder_minOrderModel_eq (M : SmoothGenericModel R K A) [CompactSpace M.W] (ω : InvariantKaehlerBasis K A) (n₀ : ℤ)
    (hle : ∀ (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η), n₀ ≤ diffFormOrder M ω η hη)
    {η : (minOrderModel M ω n₀).W} (hη : IsGenericPointOfSpecialFiber ((minOrderModel M ω n₀).W ↘ Spec (.of R)) η) : diffFormOrder (minOrderModel M ω n₀) ω η hη = n₀ := by
  set V := minOrderOpen M ω n₀
  let η' : V.toScheme := η
  have hη' : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) (V.ι η') :=
    ⟨hη.1, fun z hz hfz ↦ congrArg Subtype.val (hη.2 (⟨z, hz.mem_open V.isOpen η'.2⟩ : V.toScheme) ((V.ι.isOpenEmbedding.isInducing.specializes_iff).mp hz) hfz)⟩
  dsimp only [minOrderModel]
  rw [diffFormOrder_restrictOpen M ω V _ hη hη']; exact le_antisymm (not_lt.mp fun hgt ↦ η'.2 (Set.mem_biUnion ⟨hη', hgt⟩ (subset_closure rfl))) (hle (V.ι η') hη')

/-- Scaling the 0-th invariant differential in `ω` by `c : Kˣ`. -/
def InvariantKaehlerBasis.scale (ω : InvariantKaehlerBasis K A) (c : Kˣ) : InvariantKaehlerBasis K A where
  basis := ω.basis.unitsSMul (fun i ↦ if i.1 = 0 then Units.mk0 (algebraMap K A.toScheme.functionField (c : K)) ((map_ne_zero _).mpr c.ne_zero) else 1)
  span_eq_range_rationalDifferentialStalk x := by
    rw [← ω.span_eq_range_rationalDifferentialStalk x]; apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩ <;> by_cases hi : i.1 = 0
    · simp only [Module.Basis.unitsSMul_apply, hi, ite_true, Units.smul_def, Units.val_mk0]; rw [IsScalarTower.algebraMap_apply K (A.toScheme.presheaf.stalk x) A.toScheme.functionField (c : K), IsScalarTower.algebraMap_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [Module.Basis.unitsSMul_apply, hi, ite_false, one_smul]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hc_inv : (algebraMap K (A.toScheme.presheaf.stalk x) ((c⁻¹ : Kˣ) : K)) • ((ω.basis.unitsSMul (fun j ↦ if j.1 = 0 then Units.mk0 (algebraMap K A.toScheme.functionField (c : K)) ((map_ne_zero _).mpr c.ne_zero) else 1)) i) = ω.basis i := by
        simp only [Module.Basis.unitsSMul_apply, hi, ite_true, Units.smul_def, Units.val_mk0]
        rw [IsScalarTower.algebraMap_smul (A.toScheme.presheaf.stalk x) ((c⁻¹ : Kˣ) : K), IsScalarTower.algebraMap_smul A.toScheme.functionField (c : K), ← smul_assoc, smul_eq_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]
      rw [← hc_inv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨i, by simp only [Module.Basis.unitsSMul_apply, hi, ite_false, one_smul]⟩
  map_translatePullbackHom := fun {L} _ _ g hg i ↦ by
    have : IsIntegral (pullback (Spec.algebraMap K L) A.toOver.hom) := isIntegral_pullback_abelianVariety A
    let : (pullback (Spec.algebraMap K L) A.toOver.hom).Over (Spec (.of L)) := ⟨pullback.fst _ _⟩
    let : Algebra K (pullback (Spec.algebraMap K L) A.toOver.hom).functionField := Algebra.compHom _ (algebraMap K L)
    have : IsScalarTower K L (pullback (Spec.algebraMap K L) A.toOver.hom).functionField := IsScalarTower.of_algebraMap_eq' rfl
    have : IsDominant (translatePullbackHom A g hg) := isDominant_translatePullbackHom A g hg
    have : IsDominant (pullback.snd (Spec.algebraMap K L) A.toOver.hom) := isDominant_snd_pullback_abelianVariety A
    by_cases hi : i.1 = 0
    · simp only [Module.Basis.unitsSMul_apply, hi, ite_true, Units.smul_def, Units.val_mk0]
      rw [KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, ω.map_translatePullbackHom g hg i]
      exact congrArg (· • _) ((AlgHom.commutes (baseChangeFunctionFieldAlgHom A (translatePullbackHom A g hg) (translatePullbackHom_comp_over A g hg)) (c : K)).trans (AlgHom.commutes (baseChangeFunctionFieldAlgHom A (pullback.snd (Spec.algebraMap K L) A.toOver.hom) pullback.condition.symm) (c : K)).symm)
    · simp only [Module.Basis.unitsSMul_apply, hi, ite_false, one_smul]; exact ω.map_translatePullbackHom g hg i

/-- Scaling `ω` by `π^m` shifts `diffFormOrder` by `+m` when `0 < dim A`. -/
theorem diffFormOrder_scale_zpow (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (hpos : 0 < Module.finrank K A.TangentSpace)
    {π : R} (hπ : Irreducible π) (m : ℤ) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) :
    diffFormOrder M (ω.scale (Units.mk0 (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero) ^ m)) η hη = diffFormOrder M ω η hη + m := by
  have : IsDiscreteValuationRing (M.W.presheaf.stalk η) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη
  have : Algebra.FormallyEtale (M.W.presheaf.stalk η) M.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  let O := M.W.presheaf.stalk η; let F := M.W.functionField; let bF := TauCeti.kaehlerBasisOfFormallyEtale R O F (M.stalkKaehlerBasis η)
  let : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K A.toScheme.functionField := .of_algebraMap_eq' rfl
  let πK : Kˣ := Units.mk0 (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero) ^ m
  let u : Fin (Module.finrank K A.TangentSpace) → F := fun j ↦ if j.1 = 0 then algebraMap R F π ^ m else 1
  have hπF_eq : M.functionFieldAlgEquiv.symm (algebraMap K A.toScheme.functionField (algebraMap R K π)) = algebraMap R F π :=
    M.functionFieldAlgEquiv.injective ((M.functionFieldAlgEquiv.apply_symm_apply _).trans (M.functionFieldIso_comm_algebraMap π).symm)
  have hcol (j) : M.transportInvariantBasis (ω.scale πK) j = u j • M.transportInvariantBasis ω j := by
    by_cases hj : j.1 = 0
    · simp only [u, hj, ite_true, SmoothGenericModel.transportInvariantBasis, InvariantKaehlerBasis.scale, mapBasisKaehlerEquiv_apply, Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
      have hπA : (algebraMap K A.toScheme.functionField) (πK : K) = algebraMap K A.toScheme.functionField (algebraMap R K π) ^ m := by simp [πK, map_zpow₀]
      rw [LinearEquiv.map_smul, KaehlerDifferential.mapSemilinear_smul, hπA, map_zpow₀]; exact congrArg (· ^ m • _) hπF_eq
    · simp only [u, hj, ite_false, one_smul, SmoothGenericModel.transportInvariantBasis, InvariantKaehlerBasis.scale, mapBasisKaehlerEquiv_apply, Module.Basis.map_apply, Module.Basis.unitsSMul_apply]
  have hmat : bF.toMatrix (M.transportInvariantBasis (ω.scale πK)) = bF.toMatrix (M.transportInvariantBasis ω) * Matrix.diagonal u := by ext i j; simp [Matrix.mul_diagonal, Module.Basis.toMatrix_apply, hcol j, mul_comm]
  have hdet : (bF.toMatrix (M.transportInvariantBasis (ω.scale πK))).det = (bF.toMatrix (M.transportInvariantBasis ω)).det * algebraMap R F π ^ m := by
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hpos⟩ (fun j _ hne ↦ by simp [u, Fin.ext_iff.not.mp hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [u, ite_true]
  have hπF : algebraMap R F π ≠ 0 := (map_ne_zero_iff _ algebraMap_functionField_injective_of_flat).mpr hπ.ne_zero
  have h0_old := det_toMatrix_ne_zero bF (M.transportInvariantBasis ω); have hm_ord : dvrOrder O F (zpow_ne_zero m hπF) = m := dvrOrder_smul_zpow_uniformizer O F (irreducible_algebraMap_stalk_of_isGenericPointOfSpecialFiber hη hπ) 1 m _ (by rw [one_smul, ← IsScalarTower.algebraMap_apply R O F])
  dsimp only [diffFormOrder, diffFormOrderAt]; exact (dvrOrder_congr _ (mul_ne_zero h0_old (zpow_ne_zero m hπF)) hdet).trans ((dvrOrder_mul O F h0_old (zpow_ne_zero m hπF)).trans (congrArg (_ + ·) hm_ord))
end Lib.AlgebraicGeometry.Neron.Existence
