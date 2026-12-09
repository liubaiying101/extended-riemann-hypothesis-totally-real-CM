module

public import Lib.General.Groups.RationalGL2.BigCellCotensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

/-!
# Two-open Čech complex for `Rⁱ Ind_B^{GL₂}`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma localization_coact_coassoc {x : OGL2 R} (ρ : Localization.Away x →ₐ[R] OB R ⊗[R] Localization.Away x)
    (hρ : ∀ a, ρ (IsScalarTower.toAlgHom R (OGL2 R) _ a) = Algebra.TensorProduct.map
      (AlgHom.id R (OB R)) (IsScalarTower.toAlgHom R (OGL2 R) _) (gl2LeftBCoact R a)) :
    (TensorProduct.assoc R (OB R) (OB R) (Localization.Away x)).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := OB R)).rTensor (Localization.Away x) ∘ₗ ρ.toLinearMap =
      ρ.toLinearMap.lTensor (OB R) ∘ₗ ρ.toLinearMap := by
  let ι := IsScalarTower.toAlgHom R (OGL2 R) (Localization.Away x)
  have hgl2a : (TensorProduct.assoc R (OB R) (OB R) (OGL2 R)).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := OB R)).rTensor (OGL2 R) ∘ₗ (gl2LeftBCoact R).toLinearMap =
      (gl2LeftBCoact R).toLinearMap.lTensor (OB R) ∘ₗ (gl2LeftBCoact R).toLinearMap := by
    ext a; have h1 := congrArg (TensorProduct.map (gl2ToB R).hom.toLinearMap (TensorProduct.map (gl2ToB R).hom.toLinearMap
      (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))) (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := OGL2 R)) a)
    change (TensorProduct.assoc R (OB R) (OB R) (OGL2 R)) ((Coalgebra.comul (R := R) (A := OB R)).rTensor (OGL2 R)
      (gl2LeftBCoact R a)) = (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) (gl2LeftBCoact R).toLinearMap ∘ₗ
        (TensorProduct.map (gl2ToB R).hom.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul)) a
    dsimp only [LinearMap.comp_apply, LinearMap.lTensor_def, LinearMap.rTensor_def] at h1
    rw [← LinearMap.comp_apply (f := TensorProduct.map _ (TensorProduct.map _ _)), TensorProduct.map_map_comp_assoc_eq,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := TensorProduct.map _ _), ← TensorProduct.map_comp,
      LinearMap.comp_id, ← LinearMap.rTensor_def, (gl2ToB R).hom.toCoalgHom.map_comp_comul, LinearMap.rTensor_comp_apply,
      ← LinearMap.comp_apply (f := TensorProduct.map (gl2ToB R).hom.toLinearMap _), ← TensorProduct.map_comp,
      LinearMap.comp_id] at h1
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]; exact h1
  exact congrArg AlgHom.toLinearMap <| IsLocalization.algHom_ext (Submonoid.powers x)
      (f := (Algebra.TensorProduct.assoc R R R (OB R) (OB R) (Localization.Away x)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (OB R)) (AlgHom.id R _)).comp ρ))
      (g := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) ρ).comp ρ) <| AlgHom.ext fun a ↦ by
    change TensorProduct.assoc R (OB R) (OB R) _ ((Coalgebra.comul (R := R) (A := OB R)).rTensor _ (ρ (ι a))) =
      ρ.toLinearMap.lTensor (OB R) (ρ (ι a)); rw [hρ a]
    have hmap := congrArg (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R)
      (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ι.toLinearMap)) (LinearMap.congr_fun hgl2a a)
    dsimp only [LinearMap.comp_apply, LinearMap.rTensor_def, LinearMap.lTensor_def] at hmap
    rw [← LinearMap.comp_apply (f := TensorProduct.map LinearMap.id _), TensorProduct.map_map_comp_assoc_eq,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := TensorProduct.map (TensorProduct.map _ _) _),
      ← TensorProduct.map_comp, LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_comp,
      ← LinearMap.comp_apply (f := TensorProduct.map LinearMap.id (TensorProduct.map _ _)),
      ← TensorProduct.map_comp, LinearMap.id_comp] at hmap
    have hL : (Coalgebra.comul (R := R) (A := OB R)).rTensor _ ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) ι)
        (gl2LeftBCoact R a)) = TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) ι.toLinearMap
        (gl2LeftBCoact R a) := by
      change (TensorProduct.map Coalgebra.comul LinearMap.id ∘ₗ
        TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ι.toLinearMap) _ = _
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    have hR : (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ρ.toLinearMap)
        ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) ι) (gl2LeftBCoact R a)) = TensorProduct.map (LinearMap.id :
        OB R →ₗ[R] OB R) (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ι.toLinearMap ∘ₗ
        (gl2LeftBCoact R).toLinearMap) (gl2LeftBCoact R a) := by
      change (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ρ.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R) ι.toLinearMap) _ = _
      rw [← TensorProduct.map_comp, LinearMap.id_comp]; congr 2; ext b; exact hρ b
    rw [hL]; erw [hmap, ← hR]; rfl
section
attribute [local instance] TauCeti.Comodule.cofree
private lemma cechDiff_surjective_of_injective (I : BMod R) [Injective I] : Function.Surjective (cechDiff R I) := by
  let C := TauCeti.ComoduleCat.cofree R (OB R) I; let u : I ⟶ C := TauCeti.Comodule.Hom.cofreeUnit I
  have hu_inj : Function.Injective u := fun x y h ↦ by
    have h1 := congrArg (TauCeti.Comodule.cofreeCounit R (OB R) I) h
    change (TensorProduct.rid R I) ((Coalgebra.counit (R := R) (A := OB R)).lTensor I (TauCeti.Comodule.coact x)) =
      (TensorProduct.rid R I) ((Coalgebra.counit (R := R) (A := OB R)).lTensor I (TauCeti.Comodule.coact y)) at h1
    simpa only [TauCeti.Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul] using h1
  have : Mono u := (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hu_inj)
  let r := Injective.factorThru (𝟙 I) u; have hr : u ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) u
  have hmem {x : OGL2 R} (ρ : Localization.Away x →ₐ[R] OB R ⊗[R] Localization.Away x)
      (hρ : ∀ a, ρ (IsScalarTower.toAlgHom R (OGL2 R) _ a) = Algebra.TensorProduct.map
        (AlgHom.id R (OB R)) (IsScalarTower.toAlgHom R (OGL2 R) _) (gl2LeftBCoact R a))
      (w : I ⊗[R] Localization.Away x) : (TensorProduct.assoc R I (OB R) _).symm (ρ.toLinearMap.lTensor I w) ∈
        cotensorB R C _ ρ.toLinearMap := (mem_cotensorB_iff R).mpr <| by
    let Ψ := (TensorProduct.assoc R (I ⊗[R] OB R) (OB R) (Localization.Away x)).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc R I (OB R) (OB R ⊗[R] Localization.Away x)).symm.toLinearMap
    refine w.inductionOn (fun n a ↦ ?_) fun _ _ ha hb ↦ by simp only [map_add] at ha hb ⊢; rw [ha, hb]
    have h1 : ∀ z : OB R ⊗[R] Localization.Away x, (TauCeti.Comodule.coact (R := R) (C := OB R) (M := C)).rTensor _
        ((TensorProduct.assoc R I (OB R) _).symm (n ⊗ₜ z)) =
        Ψ (n ⊗ₜ (TensorProduct.assoc R (OB R) (OB R) _ ((Coalgebra.comul (R := R) (A := OB R)).rTensor _ z))) := fun z ↦
      z.inductionOn (fun b _ ↦ by
        change ((TensorProduct.assoc R I (OB R) (OB R)).symm (n ⊗ₜ Coalgebra.comul b)) ⊗ₜ _ =
          Ψ (n ⊗ₜ (TensorProduct.assoc R (OB R) (OB R) _ (Coalgebra.comul b ⊗ₜ _)))
        generalize Coalgebra.comul (R := R) (A := OB R) b = u; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Ψ]
        induction u using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy])
        fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    have h2 : ∀ z : OB R ⊗[R] Localization.Away x, (TensorProduct.assoc R (I ⊗[R] OB R) (OB R) _).symm (ρ.toLinearMap.lTensor
        (I ⊗[R] OB R) ((TensorProduct.assoc R I (OB R) _).symm (n ⊗ₜ z))) = Ψ (n ⊗ₜ (ρ.toLinearMap.lTensor (OB R) z)) :=
      fun z ↦ z.inductionOn (fun _ _ ↦ by simp only [TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, Ψ]) fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    rw [LinearMap.lTensor_tmul, h1, h2]
    exact congrArg (fun z ↦ Ψ (n ⊗ₜ z)) (LinearMap.congr_fun (localization_coact_coassoc R ρ hρ) a)
  intro z; let zC := cotensorMap R u (ou01LeftBCoact R).toLinearMap z
  let εI := (TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OU01 R); let eP := TensorProduct.prodRight R R I (OU0 R) (OU1 R)
  let π₀ : OU0 R × OU1 R →ₗ[R] OU01 R :=
    (ou0ToOU01 R).toLinearMap.comp (LinearMap.fst R _ _) - (ou1ToOU01 R).toLinearMap.comp (LinearMap.snd R _ _)
  obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective I (g := π₀) (ou_mayerVietoris_exact R).2.2 (εI zC.1)
  let v0 : cech0 R C := ⟨_, hmem (ou0LeftBCoact R) (fun a ↦ IsLocalization.lift_eq _ a) (eP w).1⟩
  let v1 : cech1 R C := ⟨_, hmem (ou1LeftBCoact R) (fun a ↦ IsLocalization.lift_eq _ a) (eP w).2⟩
  have hzC : (TensorProduct.assoc R I (OB R) (OU01 R)).symm ((ou01LeftBCoact R).toLinearMap.lTensor I (εI zC.1)) = zC.1 := by
    have h1 := congrArg (((TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OB R)).rTensor (OU01 R)) ((mem_cotensorB_iff R).mp zC.2)
    have hL : (((TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OB R)).rTensor (OU01 R))
        ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := C)).rTensor (OU01 R) zC.1) = zC.1 := by
      rw [← LinearMap.rTensor_comp_apply]; change ((TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OB R) ∘ₗ
        TauCeti.Comodule.cofreeCoact R (OB R) I).rTensor (OU01 R) zC.1 = zC.1
      rw [TauCeti.Comodule.rTensor_cofreeCounit_comp_cofreeCoact, LinearMap.rTensor_id_apply]
    have hR : (((TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OB R)).rTensor (OU01 R)) ∘ₗ
        (TensorProduct.assoc R (I ⊗[R] OB R) (OB R) (OU01 R)).symm.toLinearMap ∘ₗ
          (ou01LeftBCoact R).toLinearMap.lTensor (I ⊗[R] OB R) =
        (TensorProduct.assoc R I (OB R) (OU01 R)).symm.toLinearMap ∘ₗ (ou01LeftBCoact R).toLinearMap.lTensor I ∘ₗ εI := by
      refine TensorProduct.ext' fun p a ↦ p.inductionOn (fun _ _ ↦ ?_)
        fun _ _ hx hy ↦ by simp only [TensorProduct.add_tmul, map_add, hx, hy]
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TauCeti.Comodule.cofreeCounit_tmul, εI]
      induction (ou01LeftBCoact R).toLinearMap a using TensorProduct.inductionOn with
      | tmul _ _ => simp [TauCeti.Comodule.cofreeCounit_tmul, TensorProduct.smul_tmul]
      | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    rw [hL] at h1; erw [← LinearMap.comp_apply (g := (ou01LeftBCoact R).toLinearMap.lTensor (I ⊗[R] OB R)),
      ← LinearMap.comp_apply (f := ((TauCeti.Comodule.cofreeCounit R (OB R) I).rTensor (OB R)).rTensor (OU01 R)), hR] at h1
    exact h1.symm
  have hdiff : cechDiff R C (v0, v1) = zC := Subtype.ext <| by
    have hint : ∀ {x : OGL2 R} (f : Localization.Away x →ₐ[R] OB R ⊗[R] Localization.Away x) (g : Localization.Away x →ₐ[R] OU01 R)
        (_ : (ou01LeftBCoact R).toLinearMap ∘ₗ g.toLinearMap = TensorProduct.map LinearMap.id g.toLinearMap ∘ₗ f.toLinearMap)
        (w : I ⊗[R] Localization.Away x),
        g.toLinearMap.lTensor (I ⊗[R] OB R) ((TensorProduct.assoc R I (OB R) _).symm (f.toLinearMap.lTensor I w)) =
          (TensorProduct.assoc R I (OB R) (OU01 R)).symm ((ou01LeftBCoact R).toLinearMap.lTensor I (g.toLinearMap.lTensor I w)) :=
      fun f g hi w ↦ w.inductionOn (fun n a ↦ by
        have h1 := LinearMap.congr_fun hi a
        change (ou01LeftBCoact R).toLinearMap (g a) = (TensorProduct.map LinearMap.id g.toLinearMap) (f a) at h1
        simp only [LinearMap.lTensor_tmul]; change g.toLinearMap.lTensor (I ⊗[R] OB R)
          ((TensorProduct.assoc R I (OB R) _).symm (n ⊗ₜ f a)) = (TensorProduct.assoc R I (OB R) (OU01 R)).symm
            (n ⊗ₜ (ou01LeftBCoact R).toLinearMap (g a)); rw [h1]; generalize f a = y
        induction y using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])
        fun _ _ ha hb ↦ by simp only [map_add, ha, hb]
    change (ou0ToOU01 R).toLinearMap.lTensor (I ⊗[R] OB R) v0.1 - (ou1ToOU01 R).toLinearMap.lTensor (I ⊗[R] OB R) v1.1 = zC.1
    rw [hint (ou0LeftBCoact R) (ou0ToOU01 R) (ouToOU01_intertwines R (ou0LeftBCoact R) (ou0ToOU01 R)
      (fun a ↦ IsLocalization.lift_eq _ a) (fun a ↦ IsLocalization.lift_eq _ a)) (eP w).1,
      hint (ou1LeftBCoact R) (ou1ToOU01 R) (ouToOU01_intertwines R (ou1LeftBCoact R) (ou1ToOU01 R)
      (fun a ↦ IsLocalization.lift_eq _ a) (fun a ↦ IsLocalization.lift_eq _ a)) (eP w).2, ← map_sub, ← map_sub,
      show (ou0ToOU01 R).toLinearMap.lTensor I (eP w).1 - (ou1ToOU01 R).toLinearMap.lTensor I (eP w).2 = εI zC.1 from
        (show ∀ t : I ⊗[R] (OU0 R × OU1 R), (ou0ToOU01 R).toLinearMap.lTensor I (eP t).1 -
          (ou1ToOU01 R).toLinearMap.lTensor I (eP t).2 = π₀.lTensor I t from fun t ↦ t.inductionOn (fun _ _ ↦ by
            simp [eP, π₀]) fun _ _ ha hb ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add] at ha hb ⊢; rw [← ha, ← hb]; abel)
          w |>.trans hw, hzC]
  refine ⟨(cotensorMap R r _ v0, cotensorMap R r _ v1), ?_⟩
  change cechDiff R I ((cotensorMap R r _).prodMap (cotensorMap R r _) (v0, v1)) = z
  rw [cechDiff_nat R r (v0, v1), hdiff]; apply Subtype.ext
  change r.toLinearMap.rTensor (OU01 R) (u.toLinearMap.rTensor (OU01 R) z.1) = z.1
  rw [← LinearMap.rTensor_comp_apply, show r.toLinearMap ∘ₗ u.toLinearMap = LinearMap.id from
    congrArg TauCeti.Comodule.Hom.toLinearMap hr, LinearMap.rTensor_id_apply]
end
private lemma cech_exactness_data (M : BMod R) :
    let I := injectiveResolution M; let dA (n : ℕ) := ((indBToGL2 R).map (I.cocomplex.d n (n + 1))).toLinearMap
    (∀ n, Function.Exact (dA (n + 1)) (dA (n + 2))) ∧
    Nonempty ((LinearMap.ker (dA 1) ⧸ LinearMap.range ((dA 0).codRestrict (LinearMap.ker (dA 1)) fun x ↦
      LinearMap.mem_ker.mpr (by
        change ((indBToGL2 R).map (I.cocomplex.d 1 2)) ((indBToGL2 R).map (I.cocomplex.d 0 1) x) = 0
        rw [← TauCeti.ComoduleCat.comp_apply, ← Functor.map_comp, I.cocomplex.d_comp_d, Functor.map_zero]; rfl))) ≃ₗ[R]
      (cech01 R M ⧸ LinearMap.range (cechDiff R M))) := by
  intro I dA; obtain ⟨e₀, he₀⟩ := (ou_leftB_trivializations R).1
  obtain ⟨e₁, he₁⟩ := (ou_leftB_trivializations R).2.1; obtain ⟨e₀₁, he₀₁⟩ := (ou_leftB_trivializations R).2.2
  have : Module.Flat R (Polynomial R) := by change Module.Flat R (AddMonoidAlgebra R ℕ); infer_instance
  have : Module.Flat R (LaurentPolynomial R) := by change Module.Flat R (AddMonoidAlgebra R ℤ); infer_instance
  have ht0 := cotensor_exact_of_triv R (ou0LeftBCoact R).toLinearMap e₀.toLinearEquiv
    (LinearMap.ext fun f ↦ by simpa [LinearMap.rTensor_def] using he₀ f)
  have ht1 := cotensor_exact_of_triv R (ou1LeftBCoact R).toLinearMap e₁.toLinearEquiv
    (LinearMap.ext fun f ↦ by simpa [LinearMap.rTensor_def] using he₁ f)
  have ht01 := cotensor_exact_of_triv R (ou01LeftBCoact R).toLinearMap e₀₁.toLinearEquiv
    (LinearMap.ext fun f ↦ by simpa [LinearMap.rTensor_def] using he₀₁ f)
  let dB {X Y : BMod R} (f : X ⟶ Y) : cech0 R X × cech1 R X →ₗ[R] cech0 R Y × cech1 R Y :=
    (cotensorMap R f (ou0LeftBCoact R).toLinearMap).prodMap (cotensorMap R f (ou1LeftBCoact R).toLinearMap)
  have hexP : ∀ {X Y Z : BMod R} (f : X ⟶ Y) (g : Y ⟶ Z), Function.Exact f g → Function.Exact (dB f) (dB g) :=
    fun f g h ⟨x, y⟩ ↦ ⟨fun hxy ↦ by
      obtain ⟨a, ha⟩ := (ht0.1 f g h x).mp (congrArg Prod.fst hxy)
      obtain ⟨b, hb⟩ := (ht1.1 f g h y).mp (congrArg Prod.snd hxy)
      exact ⟨(a, b), Prod.ext ha hb⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ Prod.ext ((ht0.1 f g h x).mpr ⟨a, congrArg Prod.fst hab⟩)
        ((ht1.1 f g h y).mpr ⟨b, congrArg Prod.snd hab⟩)⟩
  have hB : ∀ n, Function.Exact (dB (I.cocomplex.d n (n + 1))) (dB (I.cocomplex.d (n + 1) (n + 2))) :=
    fun n ↦ hexP _ _ ((ShortComplex.comoduleCat_exact_iff_function_exact _).mp (I.exact_succ n))
  have hC : ∀ n, Function.Exact (cotensorMap R (I.cocomplex.d n (n + 1)) _) (cotensorMap R (I.cocomplex.d (n + 1) (n + 2)) _) :=
    fun n ↦ ht01.1 _ _ ((ShortComplex.comoduleCat_exact_iff_function_exact _).mp (I.exact_succ n))
  have hdA_sq : ∀ n x, dA (n + 1) (dA n x) = 0 := fun n x ↦ by
    change ((indBToGL2 R).map (I.cocomplex.d (n + 1) (n + 2))) ((indBToGL2 R).map (I.cocomplex.d n (n + 1)) x) = 0
    rw [← TauCeti.ComoduleCat.comp_apply, ← Functor.map_comp, I.cocomplex.d_comp_d, Functor.map_zero]; rfl
  have hdB_sq : ∀ {X Y Z : BMod R} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ g = 0 → ∀ b, dB g (dB f b) = 0 :=
    fun f g h ⟨x, y⟩ ↦ by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      · change g.toLinearMap.rTensor _ (f.toLinearMap.rTensor _ _) = 0
        rw [← LinearMap.rTensor_comp_apply, show g.toLinearMap ∘ₗ f.toLinearMap = 0 from
          congrArg TauCeti.Comodule.Hom.toLinearMap h, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hex_A : ∀ n, Function.Exact (dA (n + 1)) (dA (n + 2)) := fun n a ↦ ⟨fun ha ↦ by
    obtain ⟨b, hb⟩ := (hB (n + 1) (indToCech01 R _ a)).mp (by
      rw [← indToCech01_nat, show (indBToGL2 R).map _ a = dA (n + 2) a from rfl, ha, map_zero])
    obtain ⟨c, hc⟩ := (hC n (cechDiff R _ b)).mp (by rw [← cechDiff_nat, hb, ((indToCech01_inj_exact R _).2 _).mpr ⟨a, rfl⟩])
    obtain ⟨b', hb'⟩ := cechDiff_surjective_of_injective R (I.cocomplex.X n) c
    obtain ⟨a', ha'⟩ := ((indToCech01_inj_exact R _).2 _).mp (by
      show cechDiff R _ (b - dB (I.cocomplex.d n (n + 1)) b') = 0; rw [map_sub, cechDiff_nat, hb', hc, sub_self])
    refine ⟨a', (indToCech01_inj_exact R _).1 ?_⟩
    rw [show dA (n + 1) a' = (indBToGL2 R).map _ a' from rfl, indToCech01_nat, ha', map_sub,
      hdB_sq _ _ (I.cocomplex.d_comp_d n (n + 1) (n + 2)), sub_zero, hb], fun ⟨a', ha'⟩ ↦ ha' ▸ hdA_sq (n + 1) a'⟩
  have hex₀ := (ShortComplex.comoduleCat_exact_iff_function_exact _).mp I.exact₀
  have hB₀ := hexP (I.ι.f 0) (I.cocomplex.d 0 1) hex₀; have hC₀ := ht01.1 (I.ι.f 0) (I.cocomplex.d 0 1) hex₀
  have hCinj := ht01.2 (I.ι.f 0) ((ModuleCat.mono_iff_injective _).mp ((forget₂ (BMod R) (ModuleCat.{u} R)).map_mono (I.ι.f 0)))
  refine ⟨hex_A, ?_⟩
  let d0 : ((indBToGL2 R).obj (I.cocomplex.X 0) : Type u) →ₗ[R] LinearMap.ker (dA 1) :=
    (dA 0).codRestrict (LinearMap.ker (dA 1)) fun x ↦ LinearMap.mem_ker.mpr (hdA_sq 0 x)
  let qK := Submodule.mkQ (LinearMap.range d0)
  have hlift : ∀ c : cech01 R M, ∃ a : LinearMap.ker (dA 1), ∃ b : cech0 R (I.cocomplex.X 0) × cech1 R (I.cocomplex.X 0),
      cechDiff R _ b = cotensorMap R (I.ι.f 0) _ c ∧ dB (I.cocomplex.d 0 1) b = indToCech01 R _ a.1 := fun c ↦ by
    obtain ⟨b, hb⟩ := cechDiff_surjective_of_injective R (I.cocomplex.X 0) (cotensorMap R (I.ι.f 0) _ c)
    obtain ⟨a, ha⟩ := ((indToCech01_inj_exact R _).2 _).mp (by
      rw [cechDiff_nat, hb]; apply Subtype.ext; change (I.cocomplex.d 0 1).toLinearMap.rTensor _
        ((I.ι.f 0).toLinearMap.rTensor _ c.1) = 0; rw [← LinearMap.rTensor_comp_apply,
        show (I.cocomplex.d 0 1).toLinearMap ∘ₗ (I.ι.f 0).toLinearMap = 0 from congrArg TauCeti.Comodule.Hom.toLinearMap
          I.ι_f_zero_comp_complex_d, LinearMap.rTensor_zero, LinearMap.zero_apply])
    exact ⟨⟨a, (indToCech01_inj_exact R _).1 (by
      rw [show dA 1 a = (indBToGL2 R).map _ a from rfl, indToCech01_nat, ha,
        hdB_sq _ _ (I.cocomplex.d_comp_d 0 1 2), map_zero])⟩, b, hb, ha.symm⟩
  have huniq : ∀ {c : cech01 R M} {a₁ a₂ : LinearMap.ker (dA 1)} {b₁ b₂},
      cechDiff R _ b₁ = cotensorMap R (I.ι.f 0) _ c → dB (I.cocomplex.d 0 1) b₁ = indToCech01 R _ a₁.1 →
      cechDiff R _ b₂ = cotensorMap R (I.ι.f 0) _ c → dB (I.cocomplex.d 0 1) b₂ = indToCech01 R _ a₂.1 →
      qK a₁ = qK a₂ := fun {c a₁ a₂ b₁ b₂} hb₁ ha₁ hb₂ ha₂ ↦ by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨a₀, ha₀⟩ := ((indToCech01_inj_exact R (I.cocomplex.X 0)).2 (b₁ - b₂)).mp (by rw [map_sub, hb₁, hb₂, sub_self])
    refine ⟨a₀, Subtype.ext ((indToCech01_inj_exact R (I.cocomplex.X 1)).1 ?_)⟩
    rw [show (d0 a₀).1 = (indBToGL2 R).map (I.cocomplex.d 0 1) a₀ from rfl, indToCech01_nat, ha₀, map_sub, ha₁, ha₂, ← map_sub]; rfl
  let Φ : cech01 R M →ₗ[R] LinearMap.ker (dA 1) ⧸ LinearMap.range d0 :=
    { toFun c := qK (hlift c).choose
      map_add' c₁ c₂ := by
        obtain ⟨b₁, hb₁, ha₁⟩ := (hlift c₁).choose_spec; obtain ⟨b₂, hb₂, ha₂⟩ := (hlift c₂).choose_spec
        obtain ⟨b, hb, ha⟩ := (hlift (c₁ + c₂)).choose_spec
        exact huniq hb ha (b₂ := b₁ + b₂) (a₂ := (hlift c₁).choose + (hlift c₂).choose)
          (by rw [map_add, hb₁, hb₂, map_add]) (by rw [map_add, ha₁, ha₂, Submodule.coe_add, map_add])
      map_smul' r c := by
        obtain ⟨b₁, hb₁, ha₁⟩ := (hlift c).choose_spec; obtain ⟨b, hb, ha⟩ := (hlift (r • c)).choose_spec
        exact huniq hb ha (b₂ := r • b₁) (a₂ := r • (hlift c).choose)
          (by rw [map_smul, hb₁, map_smul]) (by rw [map_smul, ha₁, Submodule.coe_smul, map_smul]) }
  have hkerΦ : LinearMap.ker Φ = LinearMap.range (cechDiff R M) := by
    ext c; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hc; obtain ⟨b, hb, ha⟩ := (hlift c).choose_spec; change qK (hlift c).choose = 0 at hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc; obtain ⟨a₀, ha₀⟩ := hc
      obtain ⟨bM, hbM⟩ := (hB₀ (b - indToCech01 R _ a₀)).mp (by rw [map_sub, ha, ← indToCech01_nat,
        show (indBToGL2 R).map (I.cocomplex.d 0 1) a₀ = (d0 a₀).1 from rfl, ha₀, sub_self])
      refine ⟨bM, hCinj ?_⟩
      erw [← cechDiff_nat, hbM, map_sub, hb, ((indToCech01_inj_exact R _).2 _).mpr ⟨a₀, rfl⟩, sub_zero]
    · rintro ⟨bM, rfl⟩; obtain ⟨b, hb, ha⟩ := (hlift (cechDiff R M bM)).choose_spec
      exact (huniq hb ha (b₂ := dB (I.ι.f 0) bM) (a₂ := 0) (show cechDiff R _ (dB (I.ι.f 0) bM) = _ from cechDiff_nat R (I.ι.f 0) bM)
        (by rw [hdB_sq _ _ I.ι_f_zero_comp_complex_d bM, show (0 : LinearMap.ker (dA 1)).1 = 0 from rfl, map_zero])).trans (map_zero qK)
  have hsurjΦ : Function.Surjective Φ := fun q ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨b, hb⟩ := (hB 0 (indToCech01 R _ a)).mp (by
      rw [← indToCech01_nat, show (indBToGL2 R).map _ a = dA 1 a from rfl, ha, map_zero])
    obtain ⟨c, hc⟩ := (hC₀ (cechDiff R _ b)).mp (by rw [← cechDiff_nat, hb, ((indToCech01_inj_exact R _).2 _).mpr ⟨a, rfl⟩])
    obtain ⟨b', hb', ha'⟩ := (hlift c).choose_spec; exact ⟨c, huniq hb' ha' (b₂ := b) (a₂ := ⟨a, ha⟩) hc.symm hb⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hkerΦ.symm).trans (Φ.quotKerEquivOfSurjective hsurjΦ)).symm⟩
private noncomputable def rightDerivedInd_scIso (M : BMod R) (n : ℕ) :
    ModuleCat.of R ((rightDerivedInd R (n + 1)).obj M) ≅ (((((indBToGL2 R).mapHomologicalComplex _).obj
      (injectiveResolution M).cocomplex).sc' n (n + 1) (n + 2)).map (forget₂ (GL2Mod R) (ModuleCat.{u} R))).homology :=
  LinearEquiv.toModuleIso (LinearEquiv.refl R _) ≪≫ (forget₂ (GL2Mod R) (ModuleCat.{u} R)).mapIso
    ((injectiveResolution M).isoRightDerivedObj (indBToGL2 R) (n + 1)) ≪≫
    (forget₂ (GL2Mod R) (ModuleCat.{u} R)).mapIso ((HomologicalComplex.homologyFunctorIso' (GL2Mod R)
      (ComplexShape.up ℕ) n (n + 1) (n + 2) (by simp) (by simp)).app _) ≪≫
    (((((indBToGL2 R).mapHomologicalComplex _).obj (injectiveResolution M).cocomplex).sc'
      n (n + 1) (n + 2)).mapHomologyIso (forget₂ (GL2Mod R) (ModuleCat.{u} R))).symm

/-- `R¹ Ind_B^{GL₂}(M)` is identified as an `R`-module with `coker(cechDiff R M)`. -/
theorem rightDerivedInd_one_equiv_cechCoker (M : BMod R) :
    Nonempty (((rightDerivedInd R 1).obj M : Type u) ≃ₗ[R]
      (cech01 R M ⧸ LinearMap.range (cechDiff R M))) := by
  let S := ((((indBToGL2 R).mapHomologicalComplex _).obj (injectiveResolution M).cocomplex).sc'
    0 1 2).map (forget₂ (GL2Mod R) (ModuleCat.{u} R))
  obtain ⟨e⟩ := (cech_exactness_data R M).2
  exact ⟨((rightDerivedInd_scIso R M 0 ≪≫ S.moduleCatLeftHomologyData.homologyIso).toLinearEquiv).trans e⟩

/-- Cohomological dimension `1` of `GL₂ / B ≅ ℙ¹`: `Rⁱ Ind_B^{GL₂}(M) = 0` for all `i > 1`. -/
theorem rightDerivedInd_isZero_of_gt_one (M : BMod R) {i : ℕ} (hi : 1 < i) :
    Limits.IsZero ((rightDerivedInd R i).obj M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
  let S := ((((indBToGL2 R).mapHomologicalComplex _).obj (injectiveResolution M).cocomplex).sc'
    (k + 1) (k + 2) (k + 3)).map (forget₂ (GL2Mod R) (ModuleCat.{u} R))
  have hex : S.Exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr ((cech_exactness_data R M).1 k)
  have hz : Limits.IsZero (ModuleCat.of R ((rightDerivedInd R (k + 2)).obj M)) :=
    Limits.IsZero.of_iso ((S.exact_iff_isZero_homology).mp hex) (rightDerivedInd_scIso R M (k + 1))
  rw [Limits.IsZero.iff_id_eq_zero]; ext x
  exact congrArg (fun φ : ModuleCat.of R _ ⟶ ModuleCat.of R _ ↦ φ x) (hz.eq_of_src _ _)

end RationalGL2
