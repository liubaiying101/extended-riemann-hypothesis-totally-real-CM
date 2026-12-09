module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.TiltingFieldHelper2
import Lib.General.Groups.RationalGL2.BorelWeightBound
import Lib.General.Groups.RationalGL2.InductionBasic
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Lib.General.Groups.RationalGL2.LerayDegZero
import Lib.General.Groups.RationalGL2.LerayDegeneration
import Lib.General.Groups.RationalGL2.TensorIdentity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Lemma

/-!
# Vanishing of twisted Borel cohomology (helpers for `TiltingFieldHelpers`)

Split off from `TiltingFieldHelpers` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

namespace TiltingFieldHelper

section FieldLevelHelpers

lemma resT_resB_tensorGL2_tmul {k : Type u} [Field k] {A B : GL2Mod k}
    {a₁ b₁ a₂ b₂ : ℤ} {x : (resB k).obj A} {y : (resB k).obj B}
    (hx : x ∈ tWeightSpace k (bResT k ((resB k).obj A)) a₁ b₁)
    (hy : y ∈ tWeightSpace k (bResT k ((resB k).obj B)) a₂ b₂) :
    ((x ⊗ₜ[k] y : tensorGL2 k A B) : (resB k).obj (tensorGL2 k A B)) ∈
      tWeightSpace k (bResT k ((resB k).obj (tensorGL2 k A B))) (a₁ + a₂) (b₁ + b₂) := by
  let xy : (resB k).obj (tensorGL2 k A B) := (x ⊗ₜ[k] y : tensorGL2 k A B)
  change xy ∈ _; rw [mem_tWeightSpace] at hx hy ⊢
  let φ : OGL2 k →ₐ[k] OT k := ((bToT k).hom.toAlgHom).comp ((gl2ToB k).hom.toAlgHom)
  have hco : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom
        (M := (resB k).obj (tensorGL2 k A B)) xy =
      TauCeti.Comodule.tensorCombine (R := k) (C := OT k)
        (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj A) x ⊗ₜ[k]
          TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj B) y) := by
    let xA : A := x; let yB : B := y
    let xyG : tensorGL2 k A B := xA ⊗ₜ[k] yB
    have hco0 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k A B) xyG =
        TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OGL2 k) xA ⊗ₜ[k]
          TauCeti.Comodule.coact (R := k) (C := OGL2 k) yB) := tensorGL2_coact_tmul (R := k) (A := A) (B := B) xA yB
    have hstep : (TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
          (TauCeti.Comodule.corestrictCoact (gl2ToB k).hom.toCoalgHom (M := tensorGL2 k A B) xyG) =
        (TensorProduct.map LinearMap.id φ.toLinearMap) (TauCeti.Comodule.tensorCombine
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) xA ⊗ₜ[k]
            TauCeti.Comodule.coact (R := k) (C := OGL2 k) yB)) := by
      rw [TauCeti.Comodule.corestrictCoact_apply, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, LinearMap.id_comp, hco0]; rfl
    change (TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
      (TauCeti.Comodule.corestrictCoact (gl2ToB k).hom.toCoalgHom (M := tensorGL2 k A B) xyG) = _
    have hcomb := LinearMap.congr_fun
      (TauCeti.Comodule.lTensor_comp_tensorCombine (M := A) (N := B) φ)
      (TauCeti.Comodule.coact (R := k) (C := OGL2 k) xA ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := OGL2 k) yB)
    simp only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul] at hcomb
    have hfin {M : GL2Mod k} (m : (resB k).obj M) :
        (TensorProduct.map LinearMap.id φ.toLinearMap)
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) (m : M)) =
          TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj M) m := by
      let m₀ : M := m
      have hco_res : TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj M) m =
          (TensorProduct.map (LinearMap.id : M →ₗ[k] (resB k).obj M) (gl2ToB k).hom.toLinearMap)
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀) := by
        change TauCeti.Comodule.corestrictCoact (gl2ToB k).hom.toCoalgHom (M := M) m₀ = _
        rw [TauCeti.Comodule.corestrictCoact_apply]
      rw [TauCeti.Comodule.corestrictCoact_apply, hco_res]
      change (TensorProduct.map LinearMap.id φ.toLinearMap)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀) =
        ((TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap).comp
          (TensorProduct.map (LinearMap.id : M →ₗ[k] (resB k).obj M) (gl2ToB k).hom.toLinearMap))
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀)
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
      change (TensorProduct.map LinearMap.id φ.toLinearMap)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀) =
        (TensorProduct.map (LinearMap.id : M →ₗ[k] (resB k).obj M) φ.toLinearMap)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀)
      generalize TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := M) m₀ = z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a g => simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [hstep, hcomb, hfin x, hfin y]; rfl
  change TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (tensorGL2 k A B)) xy = _
  change TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj A) x = _ at hx
  change TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj B) y = _ at hy
  rw [hco, hx, hy, TauCeti.Comodule.tensorCombine_tmul_tmul, MonoidAlgebra.single_mul_single,
    one_mul, torusWeight_add]; rfl

lemma detPow_one_mem_tWeightSpace (k : Type u) [Field k] (s : ℤ) :
    ((1 : k) : (resB k).obj (detPowModule k s)) ∈
      tWeightSpace k (bResT k ((resB k).obj (detPowModule k s))) s s := by
  let oneD : (resB k).obj (detPowModule k s) := (1 : k)
  change oneD ∈ _; rw [mem_tWeightSpace]
  let oneD₀ : detPowModule k s := (1 : k)
  have hco1 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := detPowModule k s) oneD₀ =
      oneD₀ ⊗ₜ[k] ((detGroupLike k ^ s : GroupLike k (OGL2 k)) : OGL2 k) := by
    dsimp only [detPowModule]
    erw [TauCeti.ComoduleCat.of_coact]
    exact TauCeti.Comodule.groupLike_coact_apply (detGroupLike k ^ s) (1 : k)
  change (TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
    ((TensorProduct.map LinearMap.id (gl2ToB k).hom.toLinearMap)
      (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := detPowModule k s) oneD₀)) = _
  rw [hco1, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
  change oneD ⊗ₜ[k] (bToT k).hom ((gl2ToB k).hom ((detGroupLike k ^ s : GroupLike k (OGL2 k)) : OGL2 k)) = _
  congr 1
  have hg : (gl2ToB k).hom ((detGroupLike k ^ s : GroupLike k (OGL2 k)) : OGL2 k) =
      (weightChar k s s : OB k) := by
    let φ : GroupLike k (OGL2 k) →* Units (OB k) :=
      (Units.map (gl2ToB k).hom.toMonoidHom).comp (GroupLike.toUnits k (A := OGL2 k))
    have h1 : φ (detGroupLike k) = GroupLike.toUnits k (weightChar k 1 1) :=
      Units.ext (map_detGroupLike_gl2ToB k)
    have hval : (gl2ToB k).hom ((detGroupLike k ^ s : GroupLike k (OGL2 k)) : OGL2 k) =
        ((φ (detGroupLike k ^ s) : Units (OB k)) : OB k) := rfl
    rw [hval, map_zpow, h1, ← map_zpow]
    change ((GroupLike.toUnits k (weightChar k 1 1 ^ s) : Units (OB k)) : OB k) = _
    simp only [weightChar, mul_zpow, zpow_one]; rfl
  rw [hg, bToT_weightChar]

lemma borelCohomology_nabla_twist_subsingleton_of_ne_zero (k : Type u) [Field k]
    {a b : ℤ} (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = 0))
    {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    Subsingleton (borelCohomology k (twistBModule k (nablaWeight k a b) (j : ℤ)) i) := by
  let s := j - 1; let m := i - 1
  have hm : m + 1 = i := by omega
  have hsm : s ≤ m := by omega
  obtain ⟨eLeray, _⟩ := exists_borelCohomology_twist_iso_gl2Cohomology_weyl k j hj m
  let M := tensorB k ((resB k).obj (weylSL k s)) (charModule k a b)
  obtain ⟨eTI⟩ := tensor_identity k (weylSL k s) (charModule k a b)
  have hacyc (q : ℕ) (hq : 0 < q) : Limits.IsZero ((rightDerivedInd k q).obj M) := by
    obtain ⟨eT, _⟩ := rightDerivedInd_tensor_identity_natural k (charModule k a b) q
    have hZ : Limits.IsZero (tensorGL2 k (weylSL k s) ((rightDerivedInd k q).obj (charModule k a b))) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply tensor_hom_ext k fun v w ↦ ?_
      have hw0 : w = 0 := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
        ((kempf_vanishing_weight k hab hq).eq_of_src (𝟙 _) 0)) w
      rw [hw0, TensorProduct.tmul_zero]
      have h1 : (𝟙 (tensorGL2 k (weylSL k s) ((rightDerivedInd k q).obj (charModule k a b)))) 0 = 0 := rfl
      have h2 : (0 : tensorGL2 k (weylSL k s) ((rightDerivedInd k q).obj (charModule k a b)) ⟶
        tensorGL2 k (weylSL k s) ((rightDerivedInd k q).obj (charModule k a b))) 0 = 0 := rfl
      exact h1.trans h2.symm
    exact Limits.IsZero.of_iso hZ (eT (weylSL k s))
  obtain ⟨eDeg⟩ := leray_deg_zero k M hacyc m
  have eAll : borelCohomology k (twistBModule k (nablaWeight k a b) (j : ℤ)) i ≅ borelCohomology k M m :=
    (eqToIso (by rw [hm])).symm ≪≫ (eLeray (nablaWeight k a b)) ≪≫
      (gl2CohomologyFunctor k m).mapIso
        ((tensorCommIso k (nablaWeight k a b) (weylSL k s)).trans eTI.symm) ≪≫ eDeg
  refine @Equiv.subsingleton _ _ eAll.toLinearEquiv.toEquiv ?_
  refine borelCohomology_subsingleton_of_weight_bound k M m fun c hc ↦ ?_
  let := finite_degree_eq (2 * s)
  let := Fintype.ofFinite {d : Fin 2 →₀ ℕ // d.degree = 2 * s}
  let : TauCeti.Comodule k (OGL2 k) (Module.Dual k (symPowStd k (2 * s))) :=
    TauCeti.Comodule.dual k (OGL2 k) (symPowStd k (2 * s))
  let : TauCeti.Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) M :=
    ((resT k).obj M).instComodule
  let K := LinearMap.ker (TauCeti.Comodule.weightProj k (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) M
    (torusWeight.{u} c (-c)))
  have hK : ∀ z : M, z ∈ K := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul w r =>
      let r' : k := r; let oneC : charModule k a b := (1 : k)
      rw [show (w ⊗ₜ[k] r : M) = r' • (w ⊗ₜ[k] oneC : M) by
        rw [show r = r' • oneC from ((smul_eq_mul r' (1 : k)).trans (mul_one r')).symm,
          TensorProduct.tmul_smul]]
      refine Submodule.smul_mem _ r' ?_
      change w ∈ LinearMap.ker ((TauCeti.Comodule.weightProj k _ M (torusWeight.{u} c (-c))).comp
        ((TensorProduct.mk k ((resB k).obj (weylSL k s)) (charModule k a b)).flip oneC))
      let w₀ : Module.Dual k (symPowStd k (2 * s)) ⊗[k] detPowModule k (s : ℤ) := w
      change w₀ ∈ _
      induction w₀ using TensorProduct.inductionOn with
      | add u v hu hv => exact Submodule.add_mem _ hu hv
      | tmul φ r₁ =>
        let r₁' : k := r₁; let oneD : detPowModule k (s : ℤ) := (1 : k)
        rw [show (φ ⊗ₜ[k] r₁ : Module.Dual k (symPowStd k (2 * s)) ⊗[k] detPowModule k (s : ℤ)) =
            r₁' • (φ ⊗ₜ[k] oneD) by
          rw [show r₁ = r₁' • oneD from ((smul_eq_mul r₁' (1 : k)).trans (mul_one r₁')).symm,
            TensorProduct.tmul_smul]]
        refine Submodule.smul_mem _ r₁' ?_
        let B := symPowStdBasis k (2 * s)
        rw [← B.dualBasis.sum_repr φ, TensorProduct.sum_tmul]
        refine Submodule.sum_mem _ fun d _ ↦ ?_
        let xd : (resB k).obj (weylSL k s) := (B.dualBasis d ⊗ₜ[k] oneD : weylSL k s)
        have h1 : (((B.dualBasis.repr φ d • B.dualBasis d : Module.Dual k (symPowStd k (2 * s))) ⊗ₜ[k]
            oneD : weylSL k s) : (resB k).obj (weylSL k s)) = B.dualBasis.repr φ d • xd :=
          TensorProduct.smul_tmul' _ _ _
        let f : (resB k).obj (weylSL k s) → M := (· ⊗ₜ[k] oneC)
        have hterm : ((((B.dualBasis.repr φ d • B.dualBasis d : Module.Dual k (symPowStd k (2 * s))) ⊗ₜ[k]
            oneD : weylSL k s) : (resB k).obj (weylSL k s)) ⊗ₜ[k] oneC : M) =
            B.dualBasis.repr φ d • (xd ⊗ₜ[k] oneC : M) :=
          (congrArg f h1).trans (TensorProduct.smul_tmul' _ xd oneC)
        change ((((B.dualBasis.repr φ d • B.dualBasis d : Module.Dual k (symPowStd k (2 * s))) ⊗ₜ[k]
            oneD : weylSL k s) : (resB k).obj (weylSL k s)) ⊗ₜ[k] oneC : M) ∈ K
        rw [hterm]
        refine Submodule.smul_mem _ _ ?_
        have hwt_d : (xd ⊗ₜ[k] oneC : M) ∈
            borelWeightSpace k M (a + (s : ℤ) - (d.1 0 : ℤ)) (b + (s : ℤ) - (d.1 1 : ℤ)) := by
          let xM : M := xd ⊗ₜ[k] oneC
          change xM ∈ _; rw [mem_borelWeightSpace, mem_tWeightSpace]
          have hd1 := (mem_tWeightSpace k (bResT k ((resB k).obj (weylSL k s)))).mp
            (resT_resB_tensorGL2_tmul (symPowStdDualBasis_mem_tWeightSpace k (2 * s) d)
              (detPow_one_mem_tWeightSpace k (s : ℤ)))
          have hC : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := charModule k a b) oneC =
              oneC ⊗ₜ[k] MonoidAlgebra.single (torusWeight.{u} a b) (1 : k) := by
            have hcoC : TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k a b) oneC =
                oneC ⊗ₜ[k] (weightChar k a b : OB k) := by
              dsimp only [charModule]; erw [TauCeti.ComoduleCat.of_coact]
              exact TauCeti.Comodule.groupLike_coact_apply (weightChar k a b) (1 : k)
            rw [TauCeti.Comodule.corestrictCoact_apply, hcoC, TensorProduct.map_tmul, LinearMap.id_apply]
            change oneC ⊗ₜ[k] (bToT k).hom (weightChar k a b : OB k) = _
            rw [bToT_weightChar]
          have hcoM : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := M) xM =
              TauCeti.Comodule.tensorCombine (R := k) (C := OT k)
                (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (weylSL k s)) xd ⊗ₜ[k]
                  TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := charModule k a b) oneC) := by
            rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.corestrictCoact_apply]
            have hco0 : TauCeti.Comodule.coact (R := k) (C := OB k) (M := M) xM =
                TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) xd ⊗ₜ[k]
                  TauCeti.Comodule.coact (R := k) (C := OB k) oneC) :=
              TauCeti.Comodule.tensorCoact_tmul xd oneC
            rw [hco0]
            have hcomb := LinearMap.congr_fun
              (TauCeti.Comodule.lTensor_comp_tensorCombine (M := (resB k).obj (weylSL k s))
                (N := charModule k a b) (bToT k).hom.toAlgHom)
              (TauCeti.Comodule.coact (R := k) (C := OB k) xd ⊗ₜ[k]
                TauCeti.Comodule.coact (R := k) (C := OB k) oneC)
            rw [LinearMap.lTensor_def] at hcomb
            exact hcomb.trans rfl
          change TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := M) xM = _
          change TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (weylSL k s)) xd =
            xd ⊗ₜ[k] _ at hd1
          rw [hcoM, hd1, hC, TauCeti.Comodule.tensorCombine_tmul_tmul, MonoidAlgebra.single_mul_single,
            one_mul, ← torusWeight_add]
          rw [show -(d.1 0 : ℤ) + (s : ℤ) + a = a + (s : ℤ) - (d.1 0 : ℤ) by omega,
            show -(d.1 1 : ℤ) + (s : ℤ) + b = b + (s : ℤ) - (d.1 1 : ℤ) by omega]
          rfl
        have hne_wt : torusWeight.{u} c (-c) ≠
            torusWeight.{u} (a + (s : ℤ) - (d.1 0 : ℤ)) (b + (s : ℤ) - (d.1 1 : ℤ)) := by
          intro heq; rcases torusWeight_injective heq with ⟨hc1, hc2⟩
          have hsum : d.1 0 + d.1 1 = 2 * s := by
            simpa [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _), Fin.sum_univ_two] using d.2
          have hab0 : a + b = 0 := by omega
          have ha_neg : a ≤ -1 := by omega
          omega
        exact TauCeti.Comodule.weightProj_of_mem_of_ne hne_wt hwt_d
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hx : x.1 = 0 := by
    have h1 := LinearMap.mem_ker.mp (hK x.1); rwa [TauCeti.Comodule.weightProj_of_mem x.2] at h1
  have hy : y.1 = 0 := by
    have h1 := LinearMap.mem_ker.mp (hK y.1); rwa [TauCeti.Comodule.weightProj_of_mem y.2] at h1
  exact hx.trans hy.symm

noncomputable def twistBModuleMapIso {k : Type u} [Field k] {V W : GL2Mod k} (e : V ≅ W) (j : ℤ) :
    twistBModule k V j ≅ twistBModule k W j where
  hom := twistBModuleMap k e.hom j
  inv := twistBModuleMap k e.inv j
  hom_inv_id := TauCeti.ComoduleCat.hom_ext k (OB k) (LinearMap.congr_fun
    (TensorProduct.ext' (M := (resB k).obj V) (N := charModule k j (-j)) fun v r ↦ by
      let v₀ : V := v
      have hv : e.inv (e.hom v₀) = v₀ := by
        rw [← TauCeti.ComoduleCat.comp_apply, e.hom_inv_id]; rfl
      change e.inv (e.hom v₀) ⊗ₜ[k] r = v₀ ⊗ₜ[k] r; rw [hv]))
  inv_hom_id := TauCeti.ComoduleCat.hom_ext k (OB k) (LinearMap.congr_fun
    (TensorProduct.ext' (M := (resB k).obj W) (N := charModule k j (-j)) fun w r ↦ by
      let w₀ : W := w
      have hw : e.hom (e.inv w₀) = w₀ := by
        rw [← TauCeti.ComoduleCat.comp_apply, e.inv_hom_id]; rfl
      change e.hom (e.inv w₀) ⊗ₜ[k] r = w₀ ⊗ₜ[k] r; rw [hw]))

noncomputable def twistBModuleTrivialIso (k : Type u) [Field k] (j : ℤ) :
    twistBModule k (trivialGL2 k) j ≅ charModule k j (-j) := by
  let e : twistBModule k (trivialGL2 k) j ≃ₗ[k] charModule k j (-j) := TensorProduct.lid k k
  refine TauCeti.ComoduleCat.isoOfLinearEquiv k (OB k) e (TensorProduct.ext' fun (r s : k) ↦ ?_)
  have hr : TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (trivialGL2 k)) r =
      (r : (resB k).obj (trivialGL2 k)) ⊗ₜ[k] (1 : OB k) := by
    change (TensorProduct.map LinearMap.id (gl2ToB k).hom.toLinearMap) (r ⊗ₜ[k] (1 : OGL2 k)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg ((r : (resB k).obj (trivialGL2 k)) ⊗ₜ[k] ·) (map_one (gl2ToB k).hom)
  let r' : (resB k).obj (trivialGL2 k) := r
  let s' : charModule k j (-j) := s
  have hr' : TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (trivialGL2 k)) r' =
      r' ⊗ₜ[k] (1 : OB k) := hr
  have hco_t : TauCeti.Comodule.coact (R := k) (C := OB k) (M := twistBModule k (trivialGL2 k) j) (r' ⊗ₜ[k] s') =
      TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (trivialGL2 k)) r' ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k j (-j)) s') :=
    TauCeti.Comodule.tensorCoact_tmul r' s'
  have hs' : TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k j (-j)) s' =
      s' ⊗ₜ[k] (weightChar k j (-j) : OB k) := by
    dsimp only [charModule]; erw [TauCeti.ComoduleCat.of_coact]
    exact TauCeti.Comodule.groupLike_coact_apply (weightChar k j (-j)) s
  have hres : (TensorProduct.map e.toLinearMap LinearMap.id)
      (TauCeti.Comodule.coact (R := k) (C := OB k) (M := twistBModule k (trivialGL2 k) j) (r' ⊗ₜ[k] s')) =
      (r • s) ⊗ₜ[k] (weightChar k j (-j) : OB k) := by
    rw [hco_t]
    change (TensorProduct.map e.toLinearMap LinearMap.id)
      (TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (trivialGL2 k)) r' ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k j (-j)) s')) = _
    let rs : twistBModule k (trivialGL2 k) j := r' ⊗ₜ[k] s'
    have hcomb : TauCeti.Comodule.tensorCombine
          (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (trivialGL2 k)) r' ⊗ₜ[k]
            TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k j (-j)) s') =
        rs ⊗ₜ[k] (weightChar k j (-j) : OB k) := by
      rw [hr', hs', TauCeti.Comodule.tensorCombine_tmul_tmul, one_mul]; rfl
    rw [hcomb, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  exact hres.trans (TauCeti.Comodule.groupLike_coact_apply (weightChar k j (-j)) (r • s)).symm

noncomputable def twistBModuleZeroIso (k : Type u) [Field k] (V : GL2Mod k) :
    twistBModule k V 0 ≅ (resB k).obj V := by
  let e : twistBModule k V 0 ≃ₗ[k] (resB k).obj V := TensorProduct.rid k ((resB k).obj V)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv k (OB k) e (TensorProduct.ext' fun v r ↦ ?_)
  have hco_t : TauCeti.Comodule.coact (R := k) (C := OB k) (M := twistBModule k V 0) (v ⊗ₜ[k] r) =
      TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) v ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k 0 (-0)) r) :=
    TauCeti.Comodule.tensorCoact_tmul v r
  have hr0 : TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k 0 (-0)) r =
      r ⊗ₜ[k] (1 : OB k) := by
    have hw0 : (weightChar k 0 (-0) : OB k) = 1 := by simp [weightChar_zero]
    rw [← hw0]; dsimp only [charModule]; erw [TauCeti.ComoduleCat.of_coact]
    exact TauCeti.Comodule.groupLike_coact_apply (weightChar k 0 (-0)) r
  change (TensorProduct.map e.toLinearMap LinearMap.id)
      (TauCeti.Comodule.coact (R := k) (C := OB k) (M := twistBModule k V 0) (v ⊗ₜ[k] r)) =
    TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) (e (v ⊗ₜ[k] r))
  rw [hco_t]
  let r' : k := r
  change (TensorProduct.map e.toLinearMap LinearMap.id)
      (TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) v ⊗ₜ[k]
        TauCeti.Comodule.coact (R := k) (C := OB k) (M := charModule k 0 (-0)) r)) =
    TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) (r' • v)
  have hrid : (TensorProduct.map e.toLinearMap LinearMap.id)
      (TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) v ⊗ₜ[k]
        (r ⊗ₜ[k] (1 : OB k)))) =
      r' • TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) v :=
    TauCeti.Comodule.tensorCombine_rid
      (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj V) v) r'
  rw [hr0, hrid, map_smul]

end FieldLevelHelpers

end TiltingFieldHelper

end RationalGL2
