module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.LerayUnitFlat
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.InductionBasic
import Lib.General.Groups.RationalGL2.KempfVanishing
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Lib.General.Groups.RationalGL2.LerayEdgeMap
import Lib.General.Groups.RationalGL2.LerayLowDeg
import Lib.General.Groups.RationalGL2.TensorIdentity
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Degenerate Leray spectral sequence for `B ↪ GL₂`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma acyclic_resB_of_flat (V : GL2Mod R) [Module.Flat R V] (k : ℕ) (hk : 0 < k) :
    Limits.IsZero ((rightDerivedInd R k).obj ((resB R).obj V)) := by
  have e0 : (resB R).obj V ≅ tensorB R ((resB R).obj V) (charModule R 0 0) := by
    let eLin : ((resB R).obj V : Type u) ≃ₗ[R]
        (((resB R).obj V : Type u) ⊗[R] (charModule R 0 0 : Type u)) :=
      (TensorProduct.rid R ((resB R).obj V)).symm
    refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) eLin (LinearMap.ext fun v ↦ ?_)
    let oneC : charModule R 0 0 := (1 : R)
    have h1 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 0) oneC =
        oneC ⊗ₜ[R] (1 : OB R) :=
      (TauCeti.Comodule.groupLike_coact_apply (R := R) (C := OB R) (weightChar R 0 0) (1 : R)).trans
        (by rw [weightChar_zero, GroupLike.val_one]; rfl)
    change TensorProduct.map eLin.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v) =
      TauCeti.Comodule.tensorCoact (R := R) (C := OB R)
        (M := (resB R).obj V) (N := charModule R 0 0) (v ⊗ₜ[R] oneC)
    rw [TauCeti.Comodule.tensorCoact_tmul, h1]
    induction TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v using
        TensorProduct.inductionOn with
    | tmul v' b =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply,
        TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one]
      rfl
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  obtain ⟨eT, _⟩ := rightDerivedInd_tensor_identity_natural R (charModule R 0 0) k
  have hZ0 := kempf_vanishing_nabla R 0 hk
  have h0 : ∀ z : (rightDerivedInd R k).obj (charModule R 0 0), z = 0 := fun z ↦
    congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (hZ0.eq_of_src (𝟙 _) 0)) z
  let _ : Subsingleton ((rightDerivedInd R k).obj (charModule R 0 0)) :=
    ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  have hsub : Subsingleton (tensorGL2 R V ((rightDerivedInd R k).obj (charModule R 0 0))) :=
    ⟨fun x y ↦ by
      have hz : ∀ t : V ⊗[R] ((rightDerivedInd R k).obj (charModule R 0 0)), t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul v w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact (hz x).trans (hz y).symm⟩
  let _ := hsub
  have hZ' : Limits.IsZero (tensorGL2 R V ((rightDerivedInd R k).obj (charModule R 0 0))) :=
    ⟨fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero]; rfl⟩⟩,
     fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun y ↦ Subsingleton.elim _ _⟩⟩⟩
  exact Limits.IsZero.of_iso hZ' (((rightDerivedInd R k).mapIso e0 ≪≫ eT V))

/-- **Borel restriction isomorphism** (`BS2` L641, Jantzen I.4.5(b)/I.4.8):
for every `R`-flat `GL₂`-module `V`, `resBCohomology R V i : Hⁱ(GL₂, V) ⟶ Hⁱ(B, V|_B)` is an
isomorphism for all `i ≥ 0`. -/
theorem resBCohomology_isIso_of_flat (V : GL2Mod R) [Module.Flat R V] (i : ℕ) :
    IsIso (resBCohomology R V i) := by
  rw [resBCohomology_eq_map_unit_comp_edge]
  have : IsIso ((frobeniusReciprocity R).unit.app V) := isIso_unit_of_flat R V
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (Functor.map_isIso (gl2CohomologyFunctor R i) ((frobeniusReciprocity R).unit.app V))
    (isIso_edgeMap_of_acyclic R i ((resB R).obj V) (acyclic_resB_of_flat R V))

/-- **Degeneration of the Leray spectral sequence for `V(j)`** (`BS2` Eq. (7.5), L661):
for `j ≥ 1`, `i ≥ 0`, and any `R`-flat `GL₂`-module `V`, there is a natural isomorphism
`H^{i+1}(B, V(j)) ≅ Hⁱ(GL₂, V ⊗ Δ₀(2j - 2))`. -/
theorem exists_borelCohomology_twist_iso_gl2Cohomology_weyl (j : ℕ) (hj : 1 ≤ j) (i : ℕ) :
    ∃ e : ∀ (V : GL2Mod R) [Module.Flat R V],
        borelCohomology R (twistBModule R V (j : ℤ)) (i + 1) ≅
          gl2Cohomology R (tensorGL2 R V (weylSL R (j - 1))) i,
      ∀ {V W : GL2Mod R} [Module.Flat R V] [Module.Flat R W] (f : V ⟶ W),
        (borelCohomologyFunctor R (i + 1)).map (twistBModuleMap R f (j : ℤ)) ≫ (e W).hom =
          (e V).hom ≫
            (gl2CohomologyFunctor R i).map
              (TauCeti.Comodule.Hom.tensorMap f (𝟙 (weylSL R (j - 1)))) := by
  obtain ⟨eL, hL⟩ := leray_deg_one R i
  obtain ⟨eT, hT⟩ := rightDerivedInd_tensor_identity_natural R (charModule R (j : ℤ) (-(j : ℤ))) 1
  obtain ⟨hZ₀, ⟨eW⟩⟩ := rightDerivedInd_twistChar R j hj
  have hZ : ∀ (V : GL2Mod R) [Module.Flat R V],
      Limits.IsZero ((indBToGL2 R).obj (twistBModule R V (j : ℤ))) := fun V _ ↦ by
    obtain ⟨eV⟩ := tensor_identity R V (charModule R (j : ℤ) (-(j : ℤ)))
    have h0 : ∀ z : nablaWeight R (j : ℤ) (-(j : ℤ)), z = 0 := fun z ↦
      congrFun (congrArg (fun g : nablaWeight R (j : ℤ) (-(j : ℤ)) ⟶ _ ↦ (g : _ → _))
        (hZ₀.eq_of_src (𝟙 _) 0)) z
    let _ : Subsingleton (nablaWeight R (j : ℤ) (-(j : ℤ))) := ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
    have hsub : Subsingleton (tensorGL2 R V (nablaWeight R (j : ℤ) (-(j : ℤ)))) := ⟨fun x y ↦ by
      have hz : ∀ t : V ⊗[R] nablaWeight R (j : ℤ) (-(j : ℤ)), t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul v w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact (hz x).trans (hz y).symm⟩
    let _ := hsub
    have hZ' : Limits.IsZero (tensorGL2 R V (nablaWeight R (j : ℤ) (-(j : ℤ)))) :=
      ⟨fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]; rfl⟩⟩,
       fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun y ↦ Subsingleton.elim _ _⟩⟩⟩
    exact Limits.IsZero.of_iso hZ' eV
  let eL' (M : BMod R) (hM : Limits.IsZero ((indBToGL2 R).obj M)) :
      (borelCohomologyFunctor R (i + 1)).obj M ≅
        (gl2CohomologyFunctor R i).obj ((rightDerivedInd R 1).obj M) := eL M hM
  let eT' (V : GL2Mod R) [Module.Flat R V] :
      (rightDerivedInd R 1).obj (twistBModule R V (j : ℤ)) ≅
        tensorGL2 R V ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ)))) := eT V
  let tensorW (V : GL2Mod R) :
      tensorGL2 R V ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ)))) ≅
        tensorGL2 R V (weylSL R (j - 1)) :=
    letI : TauCeti.Comodule R (OGL2 R)
        (V ⊗[R] ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))) :=
      (tensorGL2 R V ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))).instComodule
    letI : TauCeti.Comodule R (OGL2 R) (V ⊗[R] weylSL R (j - 1)) :=
      (tensorGL2 R V (weylSL R (j - 1))).instComodule
    { hom := TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.hom
      inv := TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.inv
      hom_inv_id := by
        change TauCeti.Comodule.Hom.comp (TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.inv)
            (TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.hom) = _
        rw [← TauCeti.Comodule.Hom.tensorMap_comp]
        change TauCeti.Comodule.Hom.tensorMap (𝟙 V ≫ 𝟙 V) (eW.hom ≫ eW.inv) = _
        rw [Category.comp_id, eW.hom_inv_id]
        apply TauCeti.Comodule.Hom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul v w => rfl
        | add a b ha hb => exact (map_add _ a b).trans (by rw [ha, hb]; rfl)
      inv_hom_id := by
        change TauCeti.Comodule.Hom.comp (TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.hom)
            (TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.inv) = _
        rw [← TauCeti.Comodule.Hom.tensorMap_comp]
        change TauCeti.Comodule.Hom.tensorMap (𝟙 V ≫ 𝟙 V) (eW.inv ≫ eW.hom) = _
        rw [Category.comp_id, eW.inv_hom_id]
        apply TauCeti.Comodule.Hom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul v w => rfl
        | add a b ha hb => exact (map_add _ a b).trans (by rw [ha, hb]; rfl) }
  refine ⟨fun V _ ↦ eL' (twistBModule R V (j : ℤ)) (hZ V) ≪≫
    (gl2CohomologyFunctor R i).mapIso (eT' V ≪≫ tensorW V), fun {V W} _ _ f ↦ ?_⟩
  let _ : TauCeti.Comodule R (OGL2 R)
      (V ⊗[R] ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))) :=
    (tensorGL2 R V ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))).instComodule
  let _ : TauCeti.Comodule R (OGL2 R)
      (W ⊗[R] ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))) :=
    (tensorGL2 R W ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))).instComodule
  let _ : TauCeti.Comodule R (OGL2 R) (V ⊗[R] weylSL R (j - 1)) :=
    (tensorGL2 R V (weylSL R (j - 1))).instComodule
  let _ : TauCeti.Comodule R (OGL2 R) (W ⊗[R] weylSL R (j - 1)) :=
    (tensorGL2 R W (weylSL R (j - 1))).instComodule
  have h1 : (borelCohomologyFunctor R (i + 1)).map (twistBModuleMap R f (j : ℤ)) ≫
        (eL' (twistBModule R W (j : ℤ)) (hZ W)).hom =
      (eL' (twistBModule R V (j : ℤ)) (hZ V)).hom ≫
        (gl2CohomologyFunctor R i).map ((rightDerivedInd R 1).map (twistBModuleMap R f (j : ℤ))) :=
    hL (hZ V) (hZ W) (twistBModuleMap R f (j : ℤ))
  have h2 : (rightDerivedInd R 1).map (twistBModuleMap R f (j : ℤ)) ≫ (eT' W).hom =
      (eT' V).hom ≫ TauCeti.Comodule.Hom.tensorMap f
        (𝟙 ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))) := hT f
  have h3 : TauCeti.Comodule.Hom.tensorMap f
        (𝟙 ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ))))) ≫ (tensorW W).hom =
      (tensorW V).hom ≫ TauCeti.Comodule.Hom.tensorMap f (𝟙 (weylSL R (j - 1))) := by
    change TauCeti.Comodule.Hom.comp (TauCeti.Comodule.Hom.tensorMap (𝟙 W) eW.hom)
        (TauCeti.Comodule.Hom.tensorMap f
          (𝟙 ((rightDerivedInd R 1).obj (charModule R (j : ℤ) (-(j : ℤ)))))) =
      TauCeti.Comodule.Hom.comp (TauCeti.Comodule.Hom.tensorMap f (𝟙 (weylSL R (j - 1))))
        (TauCeti.Comodule.Hom.tensorMap (𝟙 V) eW.hom)
    rw [← TauCeti.Comodule.Hom.tensorMap_comp, ← TauCeti.Comodule.Hom.tensorMap_comp]
    change TauCeti.Comodule.Hom.tensorMap (f ≫ 𝟙 W) (𝟙 _ ≫ eW.hom) =
      TauCeti.Comodule.Hom.tensorMap (𝟙 V ≫ f) (eW.hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
  have h_main : (borelCohomologyFunctor R (i + 1)).map (twistBModuleMap R f (j : ℤ)) ≫
        (eL' (twistBModule R W (j : ℤ)) (hZ W) ≪≫
          (gl2CohomologyFunctor R i).mapIso (eT' W ≪≫ tensorW W)).hom =
      (eL' (twistBModule R V (j : ℤ)) (hZ V) ≪≫
          (gl2CohomologyFunctor R i).mapIso (eT' V ≪≫ tensorW V)).hom ≫
        (gl2CohomologyFunctor R i).map (TauCeti.Comodule.Hom.tensorMap f (𝟙 (weylSL R (j - 1)))) := by
    dsimp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc]
    congr 1
    rw [← (gl2CohomologyFunctor R i).map_comp]
    erw [← (gl2CohomologyFunctor R i).map_comp]
    congr 1
    erw [← Category.assoc, h2, Category.assoc, h3]
    exact (Category.assoc _ _ _).symm
  exact h_main


end RationalGL2
