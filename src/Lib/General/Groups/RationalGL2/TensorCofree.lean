module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
import Mathlib.Tactic.Lemma

/-!
# Tensor-with-cofree isomorphism and `Res_B` monoidality
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def tensorCofreeFwd {H : Type u} [CommRing H] [HopfAlgebra R H]
    (M : TauCeti.ComoduleCat.{u, u, u} R H) (N : ModuleCat.{u} R) :
    M ⊗[R] (N ⊗[R] H) →ₗ[R] (M ⊗[R] N) ⊗[R] H :=
  TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
    (TauCeti.Comodule.coact (R := R) (C := H) (M := M)).rTensor (N ⊗[R] H)

noncomputable def tensorCofreeEquiv {H : Type u} [CommRing H] [HopfAlgebra R H]
    (M : TauCeti.ComoduleCat.{u, u, u} R H) (N : ModuleCat.{u} R) :
    M ⊗[R] (N ⊗[R] H) ≃ₗ[R] (M ⊗[R] N) ⊗[R] H :=
  let coactM := TauCeti.Comodule.coact (R := R) (C := H) (M := M)
  let fwd := tensorCofreeFwd R M N
  let inv : (M ⊗[R] N) ⊗[R] H →ₗ[R] M ⊗[R] (N ⊗[R] H) :=
    (TensorProduct.assoc R M N H).toLinearMap ∘ₗ (LinearMap.mul' R H).lTensor (M ⊗[R] N) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R M H N H).toLinearMap ∘ₗ
      ((HopfAlgebra.antipode R).lTensor M ∘ₗ coactM).rTensor (N ⊗[R] H) ∘ₗ
      (TensorProduct.assoc R M N H).toLinearMap
  have hcancel (f : H ⊗[R] H →ₗ[R] H)
      (hf : f ∘ₗ Coalgebra.comul = Algebra.linearMap R H ∘ₗ Coalgebra.counit) (m : M) :
      f.lTensor M (TensorProduct.assoc R M H H (coactM.rTensor H (coactM m))) = m ⊗ₜ[R] (1 : H) := by
    have ha := LinearMap.congr_fun (TauCeti.Comodule.coassoc (R := R) (C := H) (M := M)) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at ha ⊢
    rw [ha, ← LinearMap.comp_apply (f.lTensor M), ← LinearMap.lTensor_comp, hf, LinearMap.lTensor_comp]
    simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  LinearEquiv.ofLinearMap fwd inv
    (TensorProduct.ext' fun mn h ↦ by
      have hmn : (fwd ∘ₗ inv) ∘ₗ (TensorProduct.mk R (M ⊗[R] N) H).flip h =
          LinearMap.id ∘ₗ (TensorProduct.mk R (M ⊗[R] N) H).flip h := TensorProduct.ext' fun m n ↦ by
        let L : M ⊗[R] (H ⊗[R] H) →ₗ[R] (M ⊗[R] N) ⊗[R] H :=
          TensorProduct.map ((TensorProduct.mk R M N).flip n) (LinearMap.mulRight R h) ∘ₗ
            (LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).lTensor H).lTensor M
        let f₀ (c : H) : M ⊗[R] H →ₗ[R] (M ⊗[R] N) ⊗[R] H :=
          TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
            (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] (HopfAlgebra.antipode R c * h))
        let F₁ : M ⊗[R] H →ₗ[R] (M ⊗[R] N) ⊗[R] H :=
          fwd ∘ₗ (TensorProduct.assoc R M N H).toLinearMap ∘ₗ
            (LinearMap.mul' R H).lTensor (M ⊗[R] N) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R M H N H).toLinearMap ∘ₗ
            (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h) ∘ₗ
            (HopfAlgebra.antipode R).lTensor M
        have h1 : F₁ = L ∘ₗ (TensorProduct.assoc R M H H).toLinearMap ∘ₗ coactM.rTensor H :=
          TensorProduct.ext' fun m₀ c ↦ by
            have h1₀ : f₀ c =
                (L ∘ₗ (TensorProduct.assoc R M H H).toLinearMap) ∘ₗ
                  (TensorProduct.mk R (M ⊗[R] H) H).flip c :=
              TensorProduct.ext' fun m₀₀ c₀ ↦ by simp [f₀, L, mul_assoc]
            have h1₁ : F₁ (m₀ ⊗ₜ[R] c) = f₀ c (coactM m₀) := by
              simp [F₁, f₀, fwd, tensorCofreeFwd, coactM]
            simpa [LinearMap.comp_apply] using h1₁.trans (LinearMap.congr_fun h1₀ (coactM m₀))
        have h1' := LinearMap.congr_fun h1 (coactM m)
        change fwd (inv ((m ⊗ₜ[R] n) ⊗ₜ[R] h)) = (m ⊗ₜ[R] n) ⊗ₜ[R] h
        dsimp [F₁, L, inv] at h1' ⊢
        rw [h1', hcancel _ HopfAlgebra.mul_antipode_lTensor_comul]; simp
      exact LinearMap.congr_fun hmn mn)
    (TensorProduct.ext_threefold' fun m n h ↦ by
      let R' : M ⊗[R] (H ⊗[R] H) →ₗ[R] M ⊗[R] (N ⊗[R] H) :=
        TensorProduct.map LinearMap.id ((TensorProduct.mk R N H n) ∘ₗ LinearMap.mulRight R h) ∘ₗ
          (LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H).lTensor M
      let F₂ : M ⊗[R] H →ₗ[R] M ⊗[R] (N ⊗[R] H) :=
        inv ∘ₗ TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
          (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h)
      have h2 : F₂ = R' ∘ₗ (TensorProduct.assoc R M H H).toLinearMap ∘ₗ coactM.rTensor H :=
        TensorProduct.ext' fun m₀ c ↦ by
          have h2₀ : (TensorProduct.assoc R M N H).toLinearMap ∘ₗ
                (LinearMap.mul' R H).lTensor (M ⊗[R] N) ∘ₗ
                (TensorProduct.tensorTensorTensorComm R M H N H).toLinearMap ∘ₗ
                (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] (c * h)) ∘ₗ
                (HopfAlgebra.antipode R).lTensor M =
              (R' ∘ₗ (TensorProduct.assoc R M H H).toLinearMap) ∘ₗ
                (TensorProduct.mk R (M ⊗[R] H) H).flip c :=
            TensorProduct.ext' fun m₀₀ c₀ ↦ by simp [R', mul_assoc]
          have h2₁ : F₂ (m₀ ⊗ₜ[R] c) =
              ((TensorProduct.assoc R M N H).toLinearMap ∘ₗ
                (LinearMap.mul' R H).lTensor (M ⊗[R] N) ∘ₗ
                (TensorProduct.tensorTensorTensorComm R M H N H).toLinearMap ∘ₗ
                (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] (c * h)) ∘ₗ
                (HopfAlgebra.antipode R).lTensor M) (coactM m₀) := by
            simp [F₂, inv, coactM]
          simpa [LinearMap.comp_apply] using h2₁.trans (LinearMap.congr_fun h2₀ (coactM m₀))
      have h2' := LinearMap.congr_fun h2 (coactM m)
      change inv (fwd (m ⊗ₜ[R] (n ⊗ₜ[R] h))) = m ⊗ₜ[R] (n ⊗ₜ[R] h)
      dsimp [F₂, R', fwd, tensorCofreeFwd] at h2' ⊢
      rw [h2', hcancel _ HopfAlgebra.mul_antipode_rTensor_comul]; simp)

noncomputable def tensorCofreeIso {H : Type u} [CommRing H] [HopfAlgebra R H]
    (M : TauCeti.ComoduleCat.{u, u, u} R H) (N : ModuleCat.{u} R) :
    letI : TauCeti.Comodule R H (N ⊗[R] H) := TauCeti.Comodule.cofree R H N
    letI : TauCeti.Comodule R H (M ⊗[R] (N ⊗[R] H)) := TauCeti.Comodule.tensor R H M (N ⊗[R] H)
    TauCeti.ComoduleCat.of R H (M ⊗[R] (N ⊗[R] H)) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R H).obj (ModuleCat.of R (M ⊗[R] N)) := by
  letI : TauCeti.Comodule R H (N ⊗[R] H) := TauCeti.Comodule.cofree R H N
  letI : TauCeti.Comodule R H (M ⊗[R] (N ⊗[R] H)) := TauCeti.Comodule.tensor R H M (N ⊗[R] H)
  let e := tensorCofreeEquiv R M N
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R H e ?_
  refine TensorProduct.ext_threefold' fun m n h ↦ ?_
  have he (x : M ⊗[R] (N ⊗[R] H)) : e x = tensorCofreeFwd R M N x := rfl
  have hco : (TauCeti.Comodule.coact (R := R) (C := H)).rTensor H
        (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m) =
      (TensorProduct.assoc R M H H).symm
        (Coalgebra.comul.lTensor M (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)) := by
    rw [← TauCeti.Comodule.coassoc_apply]; simp
  simp only [LinearMap.comp_apply, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
  have hR : TauCeti.Comodule.cofreeCoact R H (M ⊗[R] N) (e (m ⊗ₜ[R] (n ⊗ₜ[R] h))) =
      (TensorProduct.assoc R (M ⊗[R] N) H H).symm
        (TensorProduct.map ((TensorProduct.mk R M N).flip n)
          (LinearMap.mulRight R (Coalgebra.comul (R := R) h) ∘ₗ Coalgebra.comul)
          (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)) := by
    rw [he]
    have hR0 : TauCeti.Comodule.cofreeCoact R H (M ⊗[R] N) ∘ₗ
          TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
          (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h) =
        (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
          TensorProduct.map ((TensorProduct.mk R M N).flip n)
            (LinearMap.mulRight R (Coalgebra.comul (R := R) h) ∘ₗ Coalgebra.comul) :=
      TensorProduct.ext' fun m₀ m₁ ↦ by
        simp [LinearMap.mulRight_apply]
    exact LinearMap.congr_fun hR0 (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)
  let LHS : H ⊗[R] H →ₗ[R] ((M ⊗[R] N) ⊗[R] H) ⊗[R] H :=
    TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
      TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N ⊗[R] H) ∘ₗ
      TensorProduct.mk R (M ⊗[R] H) ((N ⊗[R] H) ⊗[R] H)
        (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m) ∘ₗ
      (TensorProduct.assoc R N H H).symm.toLinearMap ∘ₗ TensorProduct.mk R N (H ⊗[R] H) n
  let RHS : H ⊗[R] H →ₗ[R] ((M ⊗[R] N) ⊗[R] H) ⊗[R] H :=
    (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
      TensorProduct.map ((TensorProduct.mk R M N).flip n) (LinearMap.mul' R (H ⊗[R] H)) ∘ₗ
      (TensorProduct.assoc R M (H ⊗[R] H) (H ⊗[R] H)).toLinearMap ∘ₗ
      TensorProduct.mk R (M ⊗[R] (H ⊗[R] H)) (H ⊗[R] H)
        (Coalgebra.comul.lTensor M (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m))
  have hR' : (TensorProduct.assoc R (M ⊗[R] N) H H).symm
        (TensorProduct.map ((TensorProduct.mk R M N).flip n)
          (LinearMap.mulRight R (Coalgebra.comul (R := R) h) ∘ₗ Coalgebra.comul)
          (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)) =
      RHS (Coalgebra.comul (R := R) h) := by
    have h0 : (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
          TensorProduct.map ((TensorProduct.mk R M N).flip n)
            (LinearMap.mulRight R (Coalgebra.comul (R := R) h) ∘ₗ Coalgebra.comul) =
        (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
          TensorProduct.map ((TensorProduct.mk R M N).flip n) (LinearMap.mul' R (H ⊗[R] H)) ∘ₗ
          (TensorProduct.assoc R M (H ⊗[R] H) (H ⊗[R] H)).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (H ⊗[R] H)).flip (Coalgebra.comul (R := R) h) ∘ₗ
          Coalgebra.comul.lTensor M :=
      TensorProduct.ext' fun m₀ m₁ ↦ by simp
    exact LinearMap.congr_fun h0 (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)
  change LHS (Coalgebra.comul (R := R) h) =
    TauCeti.Comodule.cofreeCoact R H (M ⊗[R] N) (e (m ⊗ₜ[R] (n ⊗ₜ[R] h)))
  rw [hR, hR']
  have hLR : LHS = RHS := TensorProduct.ext' fun h₁ h₂ ↦ by
    have hL0 : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
          TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N ⊗[R] H) ∘ₗ
          (TensorProduct.mk R (M ⊗[R] H) ((N ⊗[R] H) ⊗[R] H)).flip
            ((TensorProduct.assoc R N H H).symm (n ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂))) =
        TensorProduct.map (TensorProduct.map ((TensorProduct.mk R M N).flip n)
          (LinearMap.mulLeft R h₁)) (LinearMap.mulRight R h₂) ∘ₗ
          (TauCeti.Comodule.coact (R := R) (C := H) (M := M)).rTensor H :=
      TensorProduct.ext' fun m₀ m₁ ↦ by
        have hL1 : (TensorProduct.mk R ((M ⊗[R] N) ⊗[R] H) H).flip (m₁ * h₂) ∘ₗ
              TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
              (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h₁) =
            TensorProduct.map (TensorProduct.map ((TensorProduct.mk R M N).flip n)
              (LinearMap.mulLeft R h₁)) (LinearMap.mulRight R h₂) ∘ₗ
              (TensorProduct.mk R (M ⊗[R] H) H).flip m₁ :=
          TensorProduct.ext' fun m₀₀ c₀ ↦ by simp [mul_comm c₀ h₁]
        have hL2 : (TensorProduct.map e.toLinearMap LinearMap.id)
              (TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N ⊗[R] H)
                ((m₀ ⊗ₜ[R] m₁) ⊗ₜ[R] ((n ⊗ₜ[R] h₁) ⊗ₜ[R] h₂))) =
            ((TensorProduct.mk R ((M ⊗[R] N) ⊗[R] H) H).flip (m₁ * h₂) ∘ₗ
              TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
              (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h₁))
              (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m₀) := by
          simp [he, tensorCofreeFwd]
        simpa [LinearMap.comp_apply] using
          hL2.trans (LinearMap.congr_fun hL1 (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m₀))
    have hL := LinearMap.congr_fun hL0 (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)
    change LHS (h₁ ⊗ₜ[R] h₂) = RHS (h₁ ⊗ₜ[R] h₂)
    calc LHS (h₁ ⊗ₜ[R] h₂)
        = (TensorProduct.map (TensorProduct.map ((TensorProduct.mk R M N).flip n)
            (LinearMap.mulLeft R h₁)) (LinearMap.mulRight R h₂))
            ((TauCeti.Comodule.coact (R := R) (C := H)).rTensor H
              (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)) := by
            simpa [LHS] using hL
      _ = _ := by
          rw [hco]
          have hfinal : TensorProduct.map (TensorProduct.map ((TensorProduct.mk R M N).flip n)
                (LinearMap.mulLeft R h₁)) (LinearMap.mulRight R h₂) ∘ₗ
              (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor M =
              (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
                TensorProduct.map ((TensorProduct.mk R M N).flip n) (LinearMap.mul' R (H ⊗[R] H)) ∘ₗ
                (TensorProduct.assoc R M (H ⊗[R] H) (H ⊗[R] H)).toLinearMap ∘ₗ
                (TensorProduct.mk R _ (H ⊗[R] H)).flip (h₁ ⊗ₜ[R] h₂) ∘ₗ Coalgebra.comul.lTensor M :=
            TensorProduct.ext' fun m₀ m₁ ↦ by
              have h0 : TensorProduct.map (TensorProduct.map ((TensorProduct.mk R M N).flip n)
                    (LinearMap.mulLeft R h₁)) (LinearMap.mulRight R h₂) ∘ₗ
                    (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ TensorProduct.mk R M (H ⊗[R] H) m₀ =
                  (TensorProduct.assoc R (M ⊗[R] N) H H).symm.toLinearMap ∘ₗ
                    TensorProduct.map ((TensorProduct.mk R M N).flip n)
                      (LinearMap.mulRight R (h₁ ⊗ₜ[R] h₂)) ∘ₗ TensorProduct.mk R M (H ⊗[R] H) m₀ :=
                TensorProduct.ext' fun c₁ c₂ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm c₁ h₁]
              simpa using LinearMap.congr_fun h0 (Coalgebra.comul (R := R) m₁)
          simpa [RHS] using LinearMap.congr_fun hfinal (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)
  exact LinearMap.congr_fun hLR (Coalgebra.comul (R := R) h)

noncomputable def tensorMapG {V₁ V₂ W₁ W₂ : GL2Mod R} (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    tensorGL2 R V₁ W₁ ⟶ tensorGL2 R V₂ W₂ :=
  letI := (tensorGL2 R V₁ W₁).instComodule; letI := (tensorGL2 R V₂ W₂).instComodule
  TauCeti.Comodule.Hom.tensorMap f g

noncomputable def tensorMapB {M₁ M₂ N₁ N₂ : BMod R} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    tensorB R M₁ N₁ ⟶ tensorB R M₂ N₂ :=
  letI := (tensorB R M₁ N₁).instComodule; letI := (tensorB R M₂ N₂).instComodule
  TauCeti.Comodule.Hom.tensorMap f g

private lemma bialgHom_toAlgHom_toLinearMap {A B : Type u} [CommRing A] [CommRing B]
    [Bialgebra R A] [Bialgebra R B] (f : A →ₐc[R] B) :
    f.toAlgHom.toLinearMap = f.toLinearMap := rfl

noncomputable def resBTensorIso (V W : GL2Mod R) :
    (resB R).obj (tensorGL2 R V W) ≅ tensorB R ((resB R).obj V) ((resB R).obj W) :=
  letI := (tensorB R ((resB R).obj V) ((resB R).obj W)).instComodule
  let e : ((resB R).obj (tensorGL2 R V W) : Type u) ≃ₗ[R]
      (tensorB R ((resB R).obj V) ((resB R).obj W) : Type u) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) e (by
    have h0 := TauCeti.Comodule.lTensor_comp_tensorCombine (R := R) (M := V) (N := W)
      (gl2ToB R).hom.toAlgHom
    rw [bialgHom_toAlgHom_toLinearMap] at h0
    have h_eq : TensorProduct.map e.toLinearMap (LinearMap.id : OB R →ₗ[R] OB R) =
        LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have htG : TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (M := V) (N := W) =
        TauCeti.Comodule.tensorCombine ∘ₗ
          TensorProduct.map TauCeti.Comodule.coact TauCeti.Comodule.coact :=
      TensorProduct.ext' fun _ _ ↦ TauCeti.Comodule.tensorCoact_tmul _ _
    have htB : TauCeti.Comodule.tensorCoact (R := R) (C := OB R)
          (M := (resB R).obj V) (N := (resB R).obj W) =
        TauCeti.Comodule.tensorCombine ∘ₗ
          TensorProduct.map TauCeti.Comodule.coact TauCeti.Comodule.coact :=
      TensorProduct.ext' fun _ _ ↦ TauCeti.Comodule.tensorCoact_tmul _ _
    refine LinearMap.ext fun x ↦ ?_
    have hl : TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := (resB R).obj (tensorGL2 R V W)) x =
        (gl2ToB R).hom.toLinearMap.lTensor (V ⊗[R] W)
          (TauCeti.Comodule.tensorCombine
            (TensorProduct.map TauCeti.Comodule.coact TauCeti.Comodule.coact x)) := by
      have hc := LinearMap.congr_fun
        (TauCeti.Comodule.corestrictCoact_eq_lTensor (R := R) (C := OGL2 R) (D := OB R)
          (M := tensorGL2 R V W) (gl2ToB R).hom.toCoalgHom) x
      have ht := LinearMap.congr_fun htG x
      exact hc.trans (congr_arg _ ht)
    have hr : TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := tensorB R ((resB R).obj V) ((resB R).obj W)) (e x) =
        TauCeti.Comodule.tensorCombine (TensorProduct.map
          ((gl2ToB R).hom.toLinearMap.lTensor V ∘ₗ TauCeti.Comodule.coact)
          ((gl2ToB R).hom.toLinearMap.lTensor W ∘ₗ TauCeti.Comodule.coact) x) := by
      have ht := LinearMap.congr_fun htB (e x)
      have hv : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) =
          (gl2ToB R).hom.toLinearMap.lTensor V ∘ₗ TauCeti.Comodule.coact := by
        exact TauCeti.Comodule.corestrictCoact_eq_lTensor (R := R) (C := OGL2 R) (D := OB R)
          (M := V) (gl2ToB R).hom.toCoalgHom
      have hw : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj W) =
          (gl2ToB R).hom.toLinearMap.lTensor W ∘ₗ TauCeti.Comodule.coact := by
        exact TauCeti.Comodule.corestrictCoact_eq_lTensor (R := R) (C := OGL2 R) (D := OB R)
          (M := W) (gl2ToB R).hom.toCoalgHom
      exact ht.trans (congr_arg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (M := V) (N := W))
        (LinearMap.congr_fun (congr_arg₂ TensorProduct.map hv hw) x))
    have h1 := LinearMap.congr_fun h_eq
      (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (tensorGL2 R V W)) x)
    have h0x : (gl2ToB R).hom.toLinearMap.lTensor (V ⊗[R] W)
          (TauCeti.Comodule.tensorCombine
            (TensorProduct.map TauCeti.Comodule.coact TauCeti.Comodule.coact x)) =
        TauCeti.Comodule.tensorCombine (TensorProduct.map
          ((gl2ToB R).hom.toLinearMap.lTensor V ∘ₗ TauCeti.Comodule.coact)
          ((gl2ToB R).hom.toLinearMap.lTensor W ∘ₗ TauCeti.Comodule.coact) x) :=
      (LinearMap.congr_fun h0
        (TensorProduct.map TauCeti.Comodule.coact TauCeti.Comodule.coact x)).trans
        (congr_arg _ (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _).symm x))
    exact h1.trans (hl.trans (h0x.trans hr.symm)))

lemma resBTensorIso_natural {V₁ V₂ W₁ W₂ : GL2Mod R} (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    (resB R).map (tensorMapG R f g) ≫ (resBTensorIso R V₂ W₂).hom =
      (resBTensorIso R V₁ W₁).hom ≫ tensorMapB R ((resB R).map f) ((resB R).map g) :=
  TauCeti.Comodule.Hom.toLinearMap_injective rfl


lemma counit_tensorCofreeFwd {H : Type u} [CommRing H] [HopfAlgebra R H]
    (M : TauCeti.ComoduleCat.{u, u, u} R H) (N : ModuleCat.{u} R) :
    TauCeti.Comodule.cofreeCounit R H (M ⊗[R] N) ∘ₗ tensorCofreeFwd R M N =
      TensorProduct.map LinearMap.id (TauCeti.Comodule.cofreeCounit R H N) := by
  refine TensorProduct.ext_threefold' fun m n h ↦ ?_
  have h1 : TauCeti.Comodule.cofreeCounit R H (M ⊗[R] N) ∘ₗ
        TauCeti.Comodule.tensorCombine (R := R) (C := H) (M := M) (N := N) ∘ₗ
        (TensorProduct.mk R (M ⊗[R] H) (N ⊗[R] H)).flip (n ⊗ₜ[R] h) =
      (TensorProduct.mk R M N).flip (Coalgebra.counit (R := R) h • n) ∘ₗ
        (TensorProduct.rid R M).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := H)).lTensor M :=
    TensorProduct.ext' fun m₀ c₀ ↦ by
      simp [TauCeti.Comodule.cofreeCounit, mul_smul, smul_comm (Coalgebra.counit (R := R) c₀)]
  have h2 := LinearMap.congr_fun h1 (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m)
  have hc : (Coalgebra.counit (R := R) (A := H)).lTensor M
        (TauCeti.Comodule.coact (R := R) (C := H) (M := M) m) = m ⊗ₜ[R] 1 := by
    have := LinearMap.congr_fun
      (TauCeti.Comodule.lTensor_counit_comp_coact (R := R) (C := H) (M := M)) m
    simp at this ⊢
  simpa [tensorCofreeFwd, TauCeti.Comodule.cofreeCounit, hc, TensorProduct.smul_tmul] using h2

/-- Hopf-antipode shear isomorphism `V|_B ⊗ (N ⊗ O(B)) ≅ (V ⊗ N) ⊗ O(B)` in `BMod R`. -/
theorem tensorB_cofree_iso (V : GL2Mod R) (N : ModuleCat.{u} R) :
    Nonempty (tensorB R ((resB R).obj V) ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R (V ⊗[R] N))) :=
  ⟨tensorCofreeIso R ((resB R).obj V) N⟩

end RationalGL2
