module

public import Lib.General.Groups.RationalGL2.FixedFunctor
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree

/-!
# Cofree and injective acyclicity for Hochschild cohomology and `fixedFunctor`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace RationalGL2

universe u

section CofreeAcyclicity

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [Bialgebra R H]

private noncomputable def cochainsTransferEquiv {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) :
    (n : ℕ) → TauCeti.Comodule.Cohomology.cochains R H M₁ n ≃ₗ[R]
      TauCeti.Comodule.hochschildCochains R H M₂ n
  | 0 => e
  | n + 1 => (cochainsTransferEquiv e n).rTensor H

private theorem cochainsTransferEquiv_coface {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁]
    [TauCeti.Comodule R H M₁] [AddCommGroup M₂] [Module R M₂] [TauCeti.Comodule R H M₂]
    (e : M₁ ≃ₗ[R] M₂)
    (he : ∀ x : M₁, e.rTensor H (TauCeti.Comodule.coact (R := R) (C := H) x) =
      TauCeti.Comodule.coact (R := R) (C := H) (e x))
    (n : ℕ) (i : Fin (n + 2)) :
    (cochainsTransferEquiv R H e (n + 1)).toLinearMap ∘ₗ
        TauCeti.Comodule.Cohomology.coface R H M₁ n i =
      TauCeti.Comodule.hochschildCoface R H M₂ n i ∘ₗ
        (cochainsTransferEquiv R H e n).toLinearMap := by
  induction n with
  | zero =>
    ext x
    induction i using Fin.lastCases with
    | last =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        TauCeti.Comodule.Cohomology.coface_last_apply,
        TauCeti.Comodule.hochschildCoface_last_apply]
      rfl
    | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
        TauCeti.Comodule.Cohomology.coface_zero_zero,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
        TauCeti.Comodule.hochschildCoface_zero_castSucc]
      exact he x
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      refine TensorProduct.ext' fun x h ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        show Fin.last (n + 2) = Fin.last ((n + 1) + 1) from rfl,
        TauCeti.Comodule.Cohomology.coface_last_apply,
        TauCeti.Comodule.hochschildCoface_last_apply]
      rfl
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        refine TensorProduct.ext' fun x h ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
          TauCeti.Comodule.Cohomology.coface_succ_castSucc_last_apply,
          TauCeti.Comodule.hochschildCoface_succ_castSucc_last,
          TauCeti.Comodule.cofreeCoact_def]
        change (cochainsTransferEquiv R H e (n + 1)).rTensor H
            ((TensorProduct.assoc R _ H H).symm (x ⊗ₜ[R] Coalgebra.comul (R := R) h)) =
          (TensorProduct.assoc R _ H H).symm
            ((cochainsTransferEquiv R H e n x) ⊗ₜ[R] Coalgebra.comul (R := R) h)
        generalize Coalgebra.comul (R := R) h = t
        induction t with
        | tmul a b => simp [cochainsTransferEquiv]
        | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | cast k =>
        rw [TauCeti.Comodule.Cohomology.coface_succ_castSucc_castSucc,
          TauCeti.Comodule.hochschildCoface_succ_castSucc_castSucc]
        simpa [cochainsTransferEquiv, ← LinearMap.rTensor_comp] using
          congrArg (·.rTensor H) (ih k.castSucc)

/-- Positive-degree Hochschild cohomology vanishes on every cofree comodule `N ⊗[R] H`. -/
theorem isZero_cohomology_cofree_succ (N : ModuleCat.{u} R) (n : ℕ) :
    IsZero ((TauCeti.Comodule.Cohomology.cohomologyFunctor R H (n + 1)).obj
      ((TauCeti.ComoduleCat.cofreeFunctor R H).obj N)) := by
  let M := (TauCeti.ComoduleCat.cofreeFunctor R H).obj N
  let _ := TauCeti.Comodule.cofree R H N
  let e : M ≃ₗ[R] N ⊗[R] H :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he : ∀ x : M, e.rTensor H (TauCeti.Comodule.coact (R := R) (C := H) x) =
      TauCeti.Comodule.coact (R := R) (C := H) (M := N ⊗[R] H) (e x) := by
    intro x
    have h1 : TauCeti.Comodule.coact (R := R) (C := H) (M := M) x =
        (TensorProduct.assoc R N H H).symm (Coalgebra.comul.lTensor N x) :=
      LinearMap.congr_fun (TauCeti.ComoduleCat.cofree_coact (R := R) (C := H)) x
    have h2 : TauCeti.Comodule.coact (R := R) (C := H) (M := N ⊗[R] H) (e x) =
        (TensorProduct.assoc R N H H).symm (Coalgebra.comul.lTensor N x) :=
      LinearMap.congr_fun (TauCeti.Comodule.cofree_coact (R := R) (C := H) (M := N)) x
    rw [h1, h2]
    suffices ∀ u : M ⊗[R] H, e.rTensor H u = u from this _
    intro u
    induction u with
    | tmul p q => rfl
    | add s t hs ht => simp only [map_add, hs, ht]; rfl
  have iso : (TauCeti.Comodule.Cohomology.cochainComplexFunctor R H).obj M ≅
      TauCeti.Comodule.hochschildComplex R H (N ⊗[R] H) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (cochainsTransferEquiv R H e k).toModuleIso) fun k m hkm ↦ by
      obtain rfl : k + 1 = m := hkm
      dsimp only [TauCeti.Comodule.Cohomology.cochainComplexFunctor]
      rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ,
        TauCeti.Comodule.hochschildComplex_d]
      apply ModuleCat.hom_ext
      ext x
      let x' : TauCeti.Comodule.Cohomology.cochains R H M k := x
      change TauCeti.Comodule.hochschildDifferential R H (N ⊗[R] H) k
          (cochainsTransferEquiv R H e k x') =
        cochainsTransferEquiv R H e (k + 1) (TauCeti.Comodule.Cohomology.d R H M k x')
      rw [TauCeti.Comodule.Cohomology.d_apply, TauCeti.Comodule.hochschildDifferential_apply,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      have hc := LinearMap.congr_fun (cochainsTransferEquiv_coface R H e he k i) x'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
      rw [hc, ← Int.cast_smul_eq_zsmul R]
      simp
  exact IsZero.of_iso (TauCeti.Comodule.isZero_homology_hochschildComplex_cofree R H N n)
    ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso iso)

/-- Positive-degree Hochschild cohomology vanishes on every injective `H`-comodule. -/
theorem isZero_cohomology_injective_succ [Module.Flat R H]
    (I : TauCeti.ComoduleCat.{u, u, u} R H) [Injective I] (n : ℕ) :
    IsZero (TauCeti.Comodule.Cohomology.cohomology R H I (n + 1)) := by
  let ι : I ⟶ (TauCeti.ComoduleCat.cofreeFunctor R H).obj (ModuleCat.of R I) :=
    (TauCeti.ComoduleCat.cofreeAdjunction R H).unit.app I
  have hmono : Mono ι := by
    refine (forget₂ _ (ModuleCat.{u} R)).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 ?_)
    intro a b hab
    apply TauCeti.Comodule.coact_injective (R := R) (C := H) (M := I)
    have hι : (ι : I → (I ⊗[R] H)) = TauCeti.Comodule.coact (R := R) (C := H) (M := I) :=
      congrArg DFunLike.coe (TauCeti.ComoduleCat.cofreeAdjunction_unit_app_toLinearMap R H I)
    have hab' : (ι : I → (I ⊗[R] H)) a = (ι : I → (I ⊗[R] H)) b := hab
    rwa [hι] at hab'
  have hzero : IsZero ((TauCeti.Comodule.Cohomology.cohomologyFunctor R H (n + 1)).obj
      ((TauCeti.ComoduleCat.cofreeFunctor R H).obj (ModuleCat.of R I))) :=
    isZero_cohomology_cofree_succ R H (ModuleCat.of R I) n
  rw [← TauCeti.Comodule.Cohomology.cohomologyFunctor_obj, IsZero.iff_id_eq_zero,
    ← (TauCeti.Comodule.Cohomology.cohomologyFunctor R H (n + 1)).map_id,
    ← Injective.comp_factorThru (𝟙 I) ι, Functor.map_comp,
    hzero.eq_of_tgt ((TauCeti.Comodule.Cohomology.cohomologyFunctor R H (n + 1)).map ι),
    zero_comp]

noncomputable abbrev injectiveResolutionOfExact {C : Type*} [Category* C] [Abelian C]
    {Z : C} (K : CochainComplex C ℕ) (hI : ∀ n, Injective (K.X n)) (ι₀ : Z ⟶ K.X 0)
    (h0 : ι₀ ≫ K.d 0 1 = 0) (hmono : Mono ι₀)
    (hex0 : (ShortComplex.mk ι₀ (K.d 0 1) h0).Exact) (hex : ∀ n, K.ExactAt (n + 1)) :
    InjectiveResolution Z where
  cocomplex := K
  injective := hI
  ι := (CochainComplex.fromSingle₀Equiv K Z).symm ⟨ι₀, h0⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hex0, hmono⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      all_goals simp
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact hex n
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

private noncomputable def fixedCofreeIso (M : ModuleCat.{u} R) :
    (fixedFunctor R H).obj ((TauCeti.ComoduleCat.cofreeFunctor R H).obj M) ≅ M where
  hom := ModuleCat.ofHom
    { toFun := fun x ↦ TauCeti.Comodule.cofreeCounit R H M (x.1 : M ⊗[R] H)
      map_add' := fun x y ↦ map_add _ _ _
      map_smul' := fun r x ↦ map_smul _ _ _ }
  inv := ModuleCat.ofHom
    { toFun := fun m ↦ ⟨(m ⊗ₜ[R] (1 : H) : M ⊗[R] H),
        TauCeti.Comodule.mem_fixedSubcomodule.mpr (by
          have hc : TauCeti.Comodule.coact (R := R) (C := H)
              (M := (TauCeti.ComoduleCat.cofreeFunctor R H).obj M) =
              (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ
                Coalgebra.comul.lTensor M :=
            TauCeti.ComoduleCat.cofree_coact R H
          rw [hc]
          exact show (TensorProduct.assoc R M H H).symm (m ⊗ₜ[R] Coalgebra.comul (R := R) 1) =
            (m ⊗ₜ[R] (1 : H)) ⊗ₜ[R] (1 : H) by
            simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (TensorProduct.add_tmul m₁ m₂ 1)
      map_smul' := fun r m ↦ Subtype.ext (TensorProduct.smul_tmul' r m 1) }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    ext x
    apply Subtype.ext
    have hc : TauCeti.Comodule.coact (R := R) (C := H)
        (M := (TauCeti.ComoduleCat.cofreeFunctor R H).obj M) =
        (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor M :=
      TauCeti.ComoduleCat.cofree_coact R H
    have hx : TauCeti.Comodule.cofreeCoact R H M x.1 = x.1 ⊗ₜ[R] (1 : H) := by
      have hx' := TauCeti.Comodule.mem_fixedSubcomodule.mp x.2
      rwa [hc, ← TauCeti.Comodule.cofreeCoact_def] at hx'
    have hid := LinearMap.congr_fun
      (TauCeti.Comodule.rTensor_cofreeCounit_comp_cofreeCoact (R := R) (C := H) (M := M)) x.1
    have h := congrArg ((TauCeti.Comodule.cofreeCounit R H M).rTensor H) hx
    have h2 := (hid.symm.trans h).symm
    change (TauCeti.Comodule.cofreeCounit R H M x.1) ⊗ₜ[R] (1 : H) = x.1
    exact (LinearMap.rTensor_tmul _ _ _ _).symm.trans h2
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext m
    change TauCeti.Comodule.cofreeCounit R H M (m ⊗ₜ[R] (1 : H)) = m
    simp

/-- Every cofree comodule `N ⊗[R] H` is acyclic for `fixedFunctor R H` when `H` is flat. -/
theorem isZero_rightDerived_fixedFunctor_cofree_succ [Module.Flat R H]
    (N : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((fixedFunctor R H).rightDerived (n + 1)).obj
      ((TauCeti.ComoduleCat.cofreeFunctor R H).obj N)) := by
  let G := TauCeti.ComoduleCat.cofreeFunctor R H
  have : G.Additive := ⟨fun {M₁ M₂ f g} ↦ by
    apply TauCeti.Comodule.Hom.ext
    intro x
    exact LinearMap.congr_fun (LinearMap.rTensor_add H f.hom g.hom) x⟩
  have hG : Functor.PreservesHomology G := by
    refine (Functor.exact_tfae G |>.out 1 3).1 fun S hS ↦ ?_
    refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · exact rTensor_exact H ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        hS.exact) hS.moduleCat_surjective_g
    · exact Module.Flat.rTensor_preserves_injective_linearMap _ hS.moduleCat_injective_f
    · exact LinearMap.rTensor_surjective H hS.moduleCat_surjective_g
  let J := CategoryTheory.injectiveResolution N
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  have h0 : G.map (J.ι.f 0) ≫ K.d 0 1 = 0 := by
    change G.map (J.ι.f 0) ≫ G.map (J.cocomplex.d 0 1) = 0
    rw [← G.map_comp, J.ι_f_zero_comp_complex_d, G.map_zero]
  have hex0 : (ShortComplex.mk (G.map (J.ι.f 0)) (K.d 0 1) h0).Exact := by
    have h0' := J.exact₀.map G
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp [K]))).1 h0'
  let I : InjectiveResolution (G.obj N) := injectiveResolutionOfExact K
    (fun k ↦ by change Injective (TauCeti.ComoduleCat.cofree R H (J.cocomplex.X k)); infer_instance)
    (G.map (J.ι.f 0)) h0 (Functor.map_mono G (J.ι.f 0)) hex0
    (fun k ↦ (J.cocomplex_exactAt_succ k).map G)
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj (fixedFunctor R H) (n + 1))
  let iso : ((fixedFunctor R H).mapHomologicalComplex _).obj I.cocomplex ≅ J.cocomplex :=
    HomologicalComplex.Hom.isoOfComponents (fun k ↦ fixedCofreeIso R H (J.cocomplex.X k))
      (fun k m hkm ↦ by
        obtain rfl : k + 1 = m := hkm
        apply ModuleCat.hom_ext
        ext x
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
        dsimp only [fixedCofreeIso]
        have hfx : ((TauCeti.Comodule.Hom.fixedMap (G.map (J.cocomplex.d k (k + 1)))) x :
            (G.obj (J.cocomplex.X (k + 1)))) = (G.map (J.cocomplex.d k (k + 1))) x.1 :=
          TauCeti.Comodule.Hom.fixedMap_apply _ _
        change (J.cocomplex.d k (k + 1)).hom (TauCeti.Comodule.cofreeCounit R H _ x.1) =
          TauCeti.Comodule.cofreeCounit R H _
            ((TauCeti.Comodule.Hom.fixedMap (G.map (J.cocomplex.d k (k + 1)))) x).1
        rw [hfx]
        exact (LinearMap.congr_fun
          (TauCeti.Comodule.cofreeCounit_comp_rTensor (J.cocomplex.d k (k + 1)).hom) x.1).symm)
  exact IsZero.of_iso (J.cocomplex_exactAt_succ n).isZero_homology
    ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso iso)

end CofreeAcyclicity

end RationalGL2
