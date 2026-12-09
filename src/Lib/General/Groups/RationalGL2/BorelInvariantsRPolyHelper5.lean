module

public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper1
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper4
import Lib.General.Groups.RationalGL2.KoszulBorelAcyclicity
import Lib.General.Groups.RationalGL2.MatrixGoodFiltration

/-!
# Helper part 5 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

/-- Inductive cup-product surjectivity along `e : Fin r₁ ↪ Fin r₂` and any `S₁ : Finset (Fin r₁)`:
`Hʲ(B, R_poly(r₂, S₁.map e)(j))` is generated as an additive group by images of
`Hʲ(B, R_poly(r₁, S₁)(j))` under `rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a`. -/
theorem borelCup_rPoly_surjective {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) (S₁ : Finset (Fin r₁))
    (j : ℕ) (y : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) (j : ℤ)) j) :
    y ∈ AddSubgroup.closure
      { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁) (j : ℤ)) j)
              (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
          z = ((borelCohomologyFunctor ℤ j).map
            (bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a) (j : ℤ))).hom c } := by
  induction S₁ using Finset.induction generalizing j with
  | empty =>
    let V₁ := matrixCoordExtObj ℤ R₀ r₁
    let V₂ := matrixCoordExtObj ℤ R₀ r₂
    let unit₁ : trivialGL2 ℤ ⟶ V₁ := gl2Unit ℤ R₀ r₁
    let mulL : gl2Cohomology ℤ V₂ 0 →+ (V₂ ⟶ V₂) := gl2MulL ℤ R₀ r₂
    have hunit : ∀ a₀ : gl2Cohomology ℤ V₂ 0,
        unit₁ ≫ matrixCoordEmbHom R₀ ℤ e ≫ mulL a₀ = gl2H0ToHom V₂ a₀ :=
      gl2Unit_mulL_eq ℤ R₀ e
    have hsurj := borelCup_surjective (isGoodIntModule_matrixCoordExtObj R₀ r₂)
      (matrixCoordEmbHom R₀ ℤ e) unit₁ mulL hunit j
    let iso₁ : twistBModule ℤ V₁ (j : ℤ) ≅ bTwist ℤ (rPolyBMod ℤ R₀ r₁ ∅) (j : ℤ) :=
      (bTwistFunctor ℤ (j : ℤ)).mapIso (rPolyEmptyIso ℤ R₀ r₁)
    let iso₂ : twistBModule ℤ V₂ (j : ℤ) ≅
        bTwist ℤ (rPolyBMod ℤ R₀ r₂ ((∅ : Finset (Fin r₁)).map e)) (j : ℤ) :=
      (bTwistFunctor ℤ (j : ℤ)).mapIso
        ((rPolyEmptyIso ℤ R₀ r₂).trans
          (eqToIso (congrArg (rPolyBMod ℤ R₀ r₂) (Finset.map_empty (f := e)).symm)))
    let hIso₂ := bCohomologyIso ℤ iso₂ j
    obtain ⟨t, ht⟩ := hsurj (hIso₂.symm y)
    have ht' : y = hIso₂ (borelCupMap (matrixCoordEmbHom R₀ ℤ e) mulL j t) := by
      rw [ht, LinearEquiv.apply_symm_apply]
    rw [ht']
    clear ht ht'
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add]; exact add_mem hu hv
    | tmul c₀ a₀ =>
      let a := gl2H0ToFixed ℤ R₀ r₂ a₀
      let c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ ∅) (j : ℤ)) j :=
        ((borelCohomologyFunctor ℤ j).map iso₁.hom).hom c₀
      have htmul : borelCupMap (matrixCoordEmbHom R₀ ℤ e) mulL j (c₀ ⊗ₜ[ℤ] a₀) =
          ((borelCohomologyFunctor ℤ j).map
            (twistBModuleMap ℤ (matrixCoordEmbHom R₀ ℤ e ≫ mulL a₀) (j : ℤ))).hom c₀ :=
        my_intTensorLift_tmul _ _ _ c₀ a₀
      rw [htmul]
      refine AddSubgroup.subset_closure ⟨c, a, ?_⟩
      have hcomm := rPolyEmptyIso_comm ℤ R₀ e j a
      have hmap := congrArg (fun φ : borelCohomology ℤ (twistBModule ℤ V₁ (j : ℤ)) j ⟶ _ ↦ φ.hom c₀)
        ((borelCohomologyFunctor ℤ j).congr_map hcomm)
      have hL : hIso₂ (((borelCohomologyFunctor ℤ j).map
            (twistBModuleMap ℤ (matrixCoordEmbHom R₀ ℤ e ≫ mulL a₀) (j : ℤ))).hom c₀) =
          ((borelCohomologyFunctor ℤ j).map
            (twistBModuleMap ℤ (matrixCoordEmbHom R₀ ℤ e ≫ gl2MulInv ℤ R₀ a) (j : ℤ) ≫
              bTwistMap ℤ ((rPolyEmptyIso ℤ R₀ r₂).hom ≫
                eqToHom (congrArg (rPolyBMod ℤ R₀ r₂) (Finset.map_empty (f := e)).symm)) (j : ℤ))).hom c₀ := by
        erw [Functor.map_comp]; rfl
      have hR : ((borelCohomologyFunctor ℤ j).map
            (bTwistMap ℤ (rPolyEmb R₀ ℤ e (∅ : Finset (Fin r₁)) ≫
              rPolyMulInv R₀ ℤ ((∅ : Finset (Fin r₁)).map e) a) (j : ℤ))).hom c =
          ((borelCohomologyFunctor ℤ j).map
            (bTwistMap ℤ (rPolyEmptyIso ℤ R₀ r₁).hom (j : ℤ) ≫
              bTwistMap ℤ (rPolyEmb R₀ ℤ e (∅ : Finset (Fin r₁)) ≫
                rPolyMulInv R₀ ℤ ((∅ : Finset (Fin r₁)).map e) a) (j : ℤ))).hom c₀ := by
        erw [Functor.map_comp]; rfl
      exact hL.trans (hmap.trans hR.symm)
  | @insert τ S₁ hτ ih =>
    have hτ' : e τ ∉ S₁.map e := by simpa [e.injective.eq_iff] using hτ
    have hS₁ : (rPolyInsertShortComplex ℤ R₀ S₁ τ).ShortExact :=
      shortExact_rPolyInsertShortComplex ℤ R₀ S₁ hτ
    have hS₂ : (rPolyInsertShortComplex ℤ R₀ (S₁.map e) (e τ)).ShortExact :=
      shortExact_rPolyInsertShortComplex ℤ R₀ (S₁.map e) hτ'
    let X₁ := (rPolyInsertShortComplex ℤ R₀ S₁ τ).map (bTwistFunctor ℤ (j : ℤ))
    let X₂ := (rPolyInsertShortComplex ℤ R₀ (S₁.map e) (e τ)).map (bTwistFunctor ℤ (j : ℤ))
    have hX₁ : X₁.ShortExact := bTwistFunctor_shortExact ℤ hS₁ (j : ℤ)
    have hX₂ : X₂.ShortExact := bTwistFunctor_shortExact ℤ hS₂ (j : ℤ)
    let F (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)) : X₁ ⟶ X₂ :=
      (bTwistFunctor ℤ (j : ℤ)).mapShortComplex.map (embMulInvShortComplexHom ℤ R₀ e S₁ τ a)
    let G₂ : AddSubgroup (borelCohomology ℤ X₂.X₃ j) := AddSubgroup.closure
      { z | ∃ (c : borelCohomology ℤ X₁.X₃ j)
              (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
          z = ((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom c }
    let eEq : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₂ ((insert τ S₁).map e)) (j : ℤ)) j ≃ₗ[ℤ]
        borelCohomology ℤ X₂.X₃ j :=
      bCohomologyIso ℤ ((bTwistFunctor ℤ (j : ℤ)).mapIso
        (eqToIso (congrArg (rPolyBMod ℤ R₀ r₂) (Finset.map_insert e τ S₁)))) j
    have hy₂ : eEq y ∈ G₂ := by
      let δ₁ := TauCeti.Comodule.Cohomology.δ (R := ℤ) (H := OB ℤ) hX₁ j (j + 1) rfl
      let δ₂ := TauCeti.Comodule.Cohomology.δ (R := ℤ) (H := OB ℤ) hX₂ j (j + 1) rfl
      have hIsZero : Limits.IsZero (borelCohomology ℤ X₁.X₂ (j + 1)) := by
        have hsub : Subsingleton (borelCohomology ℤ X₁.X₂ (j + 1)) :=
          @Equiv.subsingleton _ _
            (bCohomologyIso ℤ
              ((bTwistFunctor ℤ (j : ℤ)).mapIso (trivTensorRPolyIso ℤ R₀ r₁ S₁)) (j + 1)).symm.toEquiv
            (borelCohomology_tensor_rPoly_twist_subsingleton_of_gt R₀ isGoodIntModule_trivial
              r₁ S₁ j (Nat.lt_succ_self j))
        exact (Limits.IsZero.iff_id_eq_zero _).2
          (ModuleCat.hom_ext (LinearMap.ext fun x ↦ @Subsingleton.elim _ hsub x 0))
      have hδ₁_surj : Function.Surjective δ₁.hom := (ModuleCat.epi_iff_surjective δ₁).mp
        (TauCeti.Comodule.Cohomology.epi_δ_of_isZero (R := ℤ) (H := OB ℤ) hX₁ j hIsZero)
      have hδy : δ₂.hom (eEq y) ∈ G₂.map δ₂.hom.toAddMonoidHom := by
        let twIso₁ := (borelCohomologyFunctor ℤ (j + 1)).mapIso
          ((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₁ S₁) 1 (j : ℤ)).trans
            (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁))
              (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega))))
        let twIso₂ := (borelCohomologyFunctor ℤ (j + 1)).mapIso
          ((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) 1 (j : ℤ)).trans
            (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)))
              (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega))))
        have hIH := ih (j + 1) (twIso₂.hom.hom (δ₂.hom (eEq y)))
        have hpull : (G₂.map δ₂.hom.toAddMonoidHom).comap
            twIso₂.inv.hom.toAddMonoidHom ≥
            AddSubgroup.closure
              { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁) ((j + 1 : ℕ) : ℤ)) (j + 1))
                      (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
                  z = ((borelCohomologyFunctor ℤ (j + 1)).map
                    (bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a)
                      ((j + 1 : ℕ) : ℤ))).hom c } := by
          refine (AddSubgroup.closure_le _).mpr ?_
          rintro _ ⟨c', a, rfl⟩
          let c'' : borelCohomology ℤ X₁.X₁ (j + 1) := twIso₁.inv.hom c'
          obtain ⟨c, hc⟩ := hδ₁_surj c''
          refine ⟨((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom c,
            AddSubgroup.subset_closure ⟨c, a, rfl⟩, ?_⟩
          have hnatδ := congrArg (fun φ : borelCohomology ℤ X₁.X₃ j ⟶ _ ↦ φ.hom c)
            (TauCeti.Comodule.Cohomology.δ_naturality (R := ℤ) (H := OB ℤ) hX₁ hX₂ (F a) j (j + 1) rfl)
          dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatδ
          have hnatδ' : δ₂.hom (((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom c) =
              ((borelCohomologyFunctor ℤ (j + 1)).map (F a).τ₁).hom (δ₁.hom c) := hnatδ.symm
          change δ₂.hom (((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom c) = _
          rw [hnatδ', hc]
          have htw : (F a).τ₁ ≫ ((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) 1 (j : ℤ)).trans
              (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)))
                (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega)))).hom =
              ((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₁ S₁) 1 (j : ℤ)).trans
                (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁))
                  (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega)))).hom ≫
              bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a) ((j + 1 : ℕ) : ℤ) :=
            bTwistTwistIso_eqToHom_nat ℤ
              (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a)
              (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega)
          have htw' := congrArg (fun φ : borelCohomology ℤ X₁.X₁ (j + 1) ⟶ _ ↦ φ.hom c'')
            ((borelCohomologyFunctor ℤ (j + 1)).congr_map htw)
          have htw₂ : twIso₂.hom.hom (((borelCohomologyFunctor ℤ (j + 1)).map (F a).τ₁).hom c'') =
              ((borelCohomologyFunctor ℤ (j + 1)).map
                (bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a)
                  ((j + 1 : ℕ) : ℤ))).hom (twIso₁.hom.hom c'') := by
            have hL : twIso₂.hom.hom (((borelCohomologyFunctor ℤ (j + 1)).map (F a).τ₁).hom c'') =
                ((borelCohomologyFunctor ℤ (j + 1)).map ((F a).τ₁ ≫
                  ((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) 1 (j : ℤ)).trans
                    (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)))
                      (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega)))).hom)).hom c'' := by
              erw [Functor.map_comp]; rfl
            have hR : ((borelCohomologyFunctor ℤ (j + 1)).map
                  (((bTwistTwistIso ℤ (rPolyBMod ℤ R₀ r₁ S₁) 1 (j : ℤ)).trans
                    (eqToIso (congrArg (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁))
                      (show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega)))).hom ≫
                  bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a)
                    ((j + 1 : ℕ) : ℤ))).hom c'' =
                ((borelCohomologyFunctor ℤ (j + 1)).map
                  (bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a)
                    ((j + 1 : ℕ) : ℤ))).hom (twIso₁.hom.hom c'') := by
              erw [Functor.map_comp]; rfl
            exact hL.trans (htw'.trans hR)
          have h1 : twIso₂.inv.hom (twIso₂.hom.hom
              (((borelCohomologyFunctor ℤ (j + 1)).map (F a).τ₁).hom c'')) =
              ((borelCohomologyFunctor ℤ (j + 1)).map (F a).τ₁).hom c'' :=
            moduleIso_inv_hom_apply twIso₂ _
          have h2 : twIso₁.hom.hom c'' = c' := moduleIso_hom_inv_apply twIso₁ c'
          have hcancel := congrArg twIso₂.inv.hom htw₂
          rw [h2] at hcancel
          exact (hcancel.symm.trans h1).symm
        have hmem : twIso₂.inv.hom (twIso₂.hom.hom (δ₂.hom (eEq y))) ∈
            G₂.map δ₂.hom.toAddMonoidHom := (AddSubgroup.mem_comap).mp (hpull hIH)
        have hid : twIso₂.inv.hom (twIso₂.hom.hom (δ₂.hom (eEq y))) =
            δ₂.hom (eEq y) := moduleIso_inv_hom_apply twIso₂ (δ₂.hom (eEq y))
        rw [hid] at hmem
        exact hmem
      obtain ⟨u, huG, huδ⟩ := hδy
      have hex : δ₂.hom (eEq y - u) = 0 := by
        rw [map_sub, show δ₂.hom u = δ₂.hom (eEq y) from huδ, sub_self]
      obtain ⟨y₀, hy₀⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (R := ℤ) (H := OB ℤ)
          hX₂ (i := j) (j := j + 1) rfl) (eEq y - u)).1 hex
      change ((borelCohomologyFunctor ℤ j).map X₂.g).hom y₀ = eEq y - u at hy₀
      let y₀' : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) (j : ℤ)) j := y₀
      have hy₀_mem : y₀' ∈ AddSubgroup.closure
          { z | ∃ (d : borelCohomology ℤ X₁.X₂ j) (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
              z = ((borelCohomologyFunctor ℤ j).map (F a).τ₂).hom d } := ih j y₀'
      have hlift : ((borelCohomologyFunctor ℤ j).map X₂.g).hom y₀ ∈ G₂ := by
        have hsub : AddSubgroup.closure
            { z | ∃ (d : borelCohomology ℤ X₁.X₂ j) (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
                z = ((borelCohomologyFunctor ℤ j).map (F a).τ₂).hom d } ≤
            G₂.comap ((borelCohomologyFunctor ℤ j).map X₂.g).hom.toAddMonoidHom := by
          refine (AddSubgroup.closure_le _).mpr ?_
          rintro _ ⟨d, a, rfl⟩
          refine (AddSubgroup.mem_comap).mpr ?_
          have hc23 := congrArg (fun φ : (borelCohomologyFunctor ℤ j).obj X₁.X₂ ⟶ _ ↦ φ.hom d)
            ((borelCohomologyFunctor ℤ j).congr_map (F a).comm₂₃.symm)
          have hc23' : ((borelCohomologyFunctor ℤ j).map X₂.g).hom
              (((borelCohomologyFunctor ℤ j).map (F a).τ₂).hom d) =
              ((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom
                (((borelCohomologyFunctor ℤ j).map X₁.g).hom d) := by
            erw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
              LinearMap.comp_apply, LinearMap.comp_apply] at hc23
            exact hc23.symm
          exact AddSubgroup.subset_closure ⟨((borelCohomologyFunctor ℤ j).map X₁.g).hom d, a, hc23'⟩
        exact (AddSubgroup.mem_comap).mp (hsub hy₀_mem)
      rw [hy₀] at hlift
      have hadd := add_mem hlift huG
      let u' : borelCohomology ℤ X₂.X₃ j := u
      have hadd' : (eEq y - u') + u' ∈ G₂ := hadd
      rw [sub_add_cancel] at hadd'
      exact hadd'
    have hle : G₂ ≤ (AddSubgroup.closure
        { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ (insert τ S₁)) (j : ℤ)) j)
                (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
            z = ((borelCohomologyFunctor ℤ j).map
              (bTwistMap ℤ (rPolyEmb R₀ ℤ e (insert τ S₁) ≫
                rPolyMulInv R₀ ℤ ((insert τ S₁).map e) a) (j : ℤ))).hom c }).comap
        eEq.symm.toLinearMap.toAddMonoidHom := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨c, a, rfl⟩
      refine (AddSubgroup.mem_comap).mpr ?_
      refine AddSubgroup.subset_closure ⟨c, a, ?_⟩
      have hcomm3 := rPolyInsert_comm₃ ℤ R₀ e S₁ τ (j : ℤ) a
      have hcomm3' : (F a).τ₃ ≫ (bTwistFunctor ℤ (j : ℤ)).map
          (eqToHom (congrArg (rPolyBMod ℤ R₀ r₂) (Finset.map_insert e τ S₁).symm)) =
          bTwistMap ℤ (rPolyEmb R₀ ℤ e (insert τ S₁) ≫
            rPolyMulInv R₀ ℤ ((insert τ S₁).map e) a) (j : ℤ) := hcomm3
      have hmap := congrArg (fun φ : borelCohomology ℤ X₁.X₃ j ⟶ _ ↦ φ.hom c)
        ((borelCohomologyFunctor ℤ j).congr_map hcomm3')
      rw [Functor.map_comp] at hmap
      have hmap' : eEq.symm (((borelCohomologyFunctor ℤ j).map (F a).τ₃).hom c) = _ := hmap
      exact hmap'
    have hy_mem : eEq.symm (eEq y) ∈ AddSubgroup.closure
        { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ (insert τ S₁)) (j : ℤ)) j)
                (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
            z = ((borelCohomologyFunctor ℤ j).map
              (bTwistMap ℤ (rPolyEmb R₀ ℤ e (insert τ S₁) ≫
                rPolyMulInv R₀ ℤ ((insert τ S₁).map e) a) (j : ℤ))).hom c } :=
      (AddSubgroup.mem_comap).mp (hle hy₂)
    have hy_eq : eEq.symm (eEq y) = y := eEq.symm_apply_apply y
    exact hy_eq ▸ hy_mem

end

end BorelInvariantsRPolyHelper

end RationalGL2
