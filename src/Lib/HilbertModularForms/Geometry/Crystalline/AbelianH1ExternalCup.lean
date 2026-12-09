module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AffineKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross

/-!
# External Cup Product and Tensor Product of Čech Cochains

For compact separated schemes `X, Y` over `Spec (.of K)` (`K` a field):
1. Constructs the external cup cochain map `Č•(U, 𝒪_X) ⊗_K Č•(V, 𝒪_Y) ⟶ Č•(U × V, 𝒪_{X ×_K Y})`
   and identifies its composition with `homologyCross` as `u ⊗ v ↦ p₁^*(u) ∪ p₂^*(v)`.
2. Identifies the degree `(p, q)` tensor summand `Č^p(U, 𝒪_X) ⊗_K Č^q(V, 𝒪_Y)` with the product
   of `Γ(X ×_K Y, p₁⁻¹ (∏ U_{a_i}) ⊓ p₂⁻¹ (∏ V_{b_j}))` over pairs `(a, b)`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section ExternalCup

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)

/-- Pullback of Čech cochains along `p₁ : X ×_K Y ⟶ X` to the product cover. -/
@[expose] def prodFstPull :
    cechAlgebraComplex U (structureAlgPresheaf K X) ⟶
      cechAlgebraComplex (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y)) :=
  cechPullbackChain K (prodFst K X Y) U ≫
    cechComplexMap (structureAlgPresheaf K (prodScheme K X Y) ⋙ forget₂ _ _)
      ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩

/-- Pullback of Čech cochains along `p₂ : X ×_K Y ⟶ Y` to the product cover. -/
@[expose] def prodSndPull :
    cechAlgebraComplex V (structureAlgPresheaf K Y) ⟶
      cechAlgebraComplex (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y)) :=
  cechPullbackChain K (prodSnd K X Y) V ≫
    cechComplexMap (structureAlgPresheaf K (prodScheme K X Y) ⋙ forget₂ _ _)
      ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩

private def externalCupDegree {p q n : ℕ} (h : p + q = n) :
    (cechAlgebraComplex U (structureAlgPresheaf K X)).X p ⊗
        (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q ⟶
      (cechAlgebraComplex (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y))).X n :=
  ModuleCat.ofHom <| TensorProduct.lift <|
    ((cechCup p q n h).compl₂ ((prodSndPull K U V).f q).hom).comp
      ((prodFstPull K U V).f p).hom

/-- External cup cochain map `Č•(U, 𝒪_X) ⊗_K Č•(V, 𝒪_Y) ⟶ Č•(U × V, 𝒪_{X ×_K Y})`. -/
def externalCupMap :
    HomologicalComplex.tensorObj (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) ⟶
      cechAlgebraComplex (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y)) where
  f n := HomologicalComplex.mapBifunctorDesc (fun p q h ↦ externalCupDegree K U V h)
  comm' n j hj := by
    obtain rfl : n + 1 = j := hj
    refine HomologicalComplex.mapBifunctor.hom_ext
      (K₁ := cechAlgebraComplex U (structureAlgPresheaf K X))
      (K₂ := cechAlgebraComplex V (structureAlgPresheaf K Y))
      (F := curriedTensor (ModuleCat.{u} K)) (c := .up ℕ) fun p q hpq ↦ ?_
    apply ModuleCat.hom_ext; refine TensorProduct.ext' fun x y ↦ ?_
    change p + q = n at hpq
    let CU := cechAlgebraComplex U (structureAlgPresheaf K X)
    let CV := cechAlgebraComplex V (structureAlgPresheaf K Y)
    have hstep : HomologicalComplex.ιTensorObj CU CV p q n hpq ≫
        (HomologicalComplex.tensorObj CU CV).d n (n + 1) ≫
        HomologicalComplex.mapBifunctorDesc (fun p q h ↦ externalCupDegree K U V h) =
        ((CU.d p (p + 1) ▷ CV.X q) ≫ externalCupDegree K U V (by omega)) +
        (((-1 : ℤ) ^ p) • ((CU.X p ◁ CV.d q (q + 1)) ≫ externalCupDegree K U V (by omega))) := by
      rw [← Category.assoc]
      change (HomologicalComplex.ιMapBifunctor CU CV (curriedTensor (ModuleCat.{u} K))
            (.up ℕ) p q n hpq ≫
          (HomologicalComplex.mapBifunctor CU CV (curriedTensor (ModuleCat.{u} K))
            (.up ℕ)).d n (n + 1)) ≫
          HomologicalComplex.mapBifunctorDesc (K₁ := CU) (K₂ := CV)
            (F := curriedTensor (ModuleCat.{u} K)) (c := .up ℕ)
            (fun p q h ↦ externalCupDegree K U V h) = _
      rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
        HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
        HomologicalComplex.mapBifunctor.d₁_eq CU CV _ (.up ℕ)
          (rfl : (ComplexShape.up ℕ).Rel p (p + 1)) q (n + 1) (by change p + 1 + q = n + 1; omega),
        HomologicalComplex.mapBifunctor.d₂_eq CU CV _ (.up ℕ) p
          (rfl : (ComplexShape.up ℕ).Rel q (q + 1)) (n + 1) (by change p + (q + 1) = n + 1; omega)]
      simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
        HomologicalComplex.ι_mapBifunctorDesc]
      change (1 : ℤ) • _ + ((-1 : ℤˣ) ^ p : ℤ) • _ = _
      rw [one_zsmul, Units.val_neg, Units.val_one]; rfl
    have hLHS := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[K] y)) hstep
    rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at hLHS
    have h1 : ((CU.d p (p + 1) ▷ CV.X q) ≫ externalCupDegree K U V (by omega)).hom (x ⊗ₜ[K] y) =
        cechCup (p + 1) q (n + 1) (by omega)
          (((prodFstPull K U V).f (p + 1)).hom ((CU.d p (p + 1)).hom x))
          (((prodSndPull K U V).f q).hom y) := rfl
    have h2 : ((CU.X p ◁ CV.d q (q + 1)) ≫ externalCupDegree K U V (by omega)).hom (x ⊗ₜ[K] y) =
        cechCup p (q + 1) (n + 1) (by omega)
          (((prodFstPull K U V).f p).hom x)
          (((prodSndPull K U V).f (q + 1)).hom ((CV.d q (q + 1)).hom y)) := rfl
    rw [h1, h2] at hLHS
    have hRHS : ((HomologicalComplex.ιTensorObj CU CV p q n hpq) ≫
        (HomologicalComplex.mapBifunctorDesc (fun p q h ↦ externalCupDegree K U V h) ≫
          (cechAlgebraComplex (prodCover K U V)
            (structureAlgPresheaf K (prodScheme K X Y))).d n (n + 1))).hom (x ⊗ₜ[K] y) =
        ((cechAlgebraComplex (prodCover K U V)
          (structureAlgPresheaf K (prodScheme K X Y))).d n (n + 1)).hom
          (cechCup p q n hpq (((prodFstPull K U V).f p).hom x)
            (((prodSndPull K U V).f q).hom y)) := by
      rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]; rfl
    have hx : ((prodFstPull K U V).f (p + 1)).hom ((CU.d p (p + 1)).hom x) =
        ((cechAlgebraComplex (prodCover K U V)
          (structureAlgPresheaf K (prodScheme K X Y))).d p (p + 1)).hom
          (((prodFstPull K U V).f p).hom x) :=
      congrArg (fun φ ↦ φ.hom x) ((prodFstPull K U V).comm p (p + 1)).symm
    have hy : ((prodSndPull K U V).f (q + 1)).hom ((CV.d q (q + 1)).hom y) =
        ((cechAlgebraComplex (prodCover K U V)
          (structureAlgPresheaf K (prodScheme K X Y))).d q (q + 1)).hom
          (((prodSndPull K U V).f q).hom y) :=
      congrArg (fun φ ↦ φ.hom y) ((prodSndPull K U V).comm q (q + 1)).symm
    change ((HomologicalComplex.ιTensorObj CU CV p q n hpq) ≫
        (HomologicalComplex.mapBifunctorDesc _ ≫
          (cechAlgebraComplex (prodCover K U V) _).d n (n + 1))).hom (x ⊗ₜ[K] y) =
      ((HomologicalComplex.ιTensorObj CU CV p q n hpq) ≫
        ((HomologicalComplex.tensorObj CU CV).d n (n + 1) ≫
          HomologicalComplex.mapBifunctorDesc _)).hom (x ⊗ₜ[K] y)
    rw [hRHS, hLHS, hx, hy, d_cechCup hpq]

theorem externalCupMap_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n)
    (x : (cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
    (y : (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q) :
    ((externalCupMap K U V).f n).hom
      ((HomologicalComplex.ιTensorObj (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n h).hom (x ⊗ₜ[K] y)) =
      cechCup p q n h (((prodFstPull K U V).f p).hom x) (((prodSndPull K U V).f q).hom y) := by
  dsimp only [externalCupMap]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.ι_mapBifunctorDesc]
  rfl

theorem homologyMap_externalCupMap_comp_homologyKunneth [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤)
    {p q n : ℕ} (h : p + q = n) (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :
    let P := prodScheme K X Y
    letI : CompactSpace P := compactSpace_prodScheme K X Y
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
      cohomologyBaseModule K X _ p
    letI : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
      cohomologyBaseModule K Y _ q
    letI : Module K (Cohomology (SheafOfModules.unit P.ringCatSheaf) n) :=
      cohomologyBaseModule K P _ n
    let eU := cechCohomologyLinearEquiv K X U hU hUcov p
    let eV := cechCohomologyLinearEquiv K Y V hV hVcov q
    let eUV := cechCohomologyLinearEquiv K P (prodCover K U V)
      (isAffineOpen_prodCover_inf K hU hV) (iSup_prodCover_eq_top K hUcov hVcov) n
    eUV ((HomologicalComplex.homologyMap (externalCupMap K U V) n).hom
      ((HomologicalComplex.homologyCross
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n h).hom
        (eU.symm u ⊗ₜ[K] eV.symm v))) =
      cohomologyCup K P p q n h (cechPullbackHom K (prodFst K X Y) p u)
        (cechPullbackHom K (prodSnd K X Y) q v) := by
  let : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) := cohomologyBaseModule K X _ p
  let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) := cohomologyBaseModule K Y _ q
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  dsimp only
  let CU := cechAlgebraComplex U (structureAlgPresheaf K X)
  let CV := cechAlgebraComplex V (structureAlgPresheaf K Y)
  let CP := cechAlgebraComplex (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y))
  obtain ⟨a, ha⟩ := CU.moduleCat_homologyπ_surjective p
    ((cechCohomologyLinearEquiv K X U hU hUcov p).symm u)
  obtain ⟨b, hb⟩ := CV.moduleCat_homologyπ_surjective q
    ((cechCohomologyLinearEquiv K Y V hV hVcov q).symm v)
  have hcross : (HomologicalComplex.homologyMap (externalCupMap K U V) n).hom
      ((HomologicalComplex.homologyCross CU CV p q n h).hom
        ((CU.homologyπ p).hom a ⊗ₜ[K] (CV.homologyπ q).hom b)) =
      cechCupHomology (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y)) p q n h
        ((HomologicalComplex.homologyMap (prodFstPull K U V) p).hom ((CU.homologyπ p).hom a))
        ((HomologicalComplex.homologyMap (prodSndPull K U V) q).hom ((CV.homologyπ q).hom b)) := by
    have hpi := congrArg (fun φ ↦ φ.hom (a ⊗ₜ[K] b))
      (HomologicalComplex.homologyπ_tensorHom_homologyCross CU CV p q n h)
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
      TensorProduct.map_tmul] at hpi
    rw [← TensorProduct.map_tmul, hpi]
    change ((HomologicalComplex.homologyMap (externalCupMap K U V) n).hom
        (((HomologicalComplex.tensorObj CU CV).homologyπ n).hom
          ((HomologicalComplex.cyclesCross CU CV p q n h).hom (a ⊗ₜ[K] b)))) =
      cechCupHomology (prodCover K U V) (structureAlgPresheaf K (prodScheme K X Y)) p q n h
        ((HomologicalComplex.homologyMap (prodFstPull K U V) p).hom ((CU.homologyπ p).hom a))
        ((HomologicalComplex.homologyMap (prodSndPull K U V) q).hom ((CV.homologyπ q).hom b))
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    change ((CP.homologyπ n).hom _) = cechCupHomology (prodCover K U V)
        (structureAlgPresheaf K (prodScheme K X Y)) p q n h
      ((CP.homologyπ p).hom _) ((CP.homologyπ q).hom _)
    rw [cechCupHomology_homologyπ]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hcyc := congrArg (fun φ ↦ φ.hom (a ⊗ₜ[K] b))
      (HomologicalComplex.cyclesCross_iCycles CU CV p q n h)
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
      TensorProduct.map_tmul] at hcyc
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hcyc]
    exact externalCupMap_f_ιTensorObj_tmul K U V h ((CU.iCycles p).hom a) ((CV.iCycles q).hom b)
  rw [← ha, ← hb, hcross, cechCohomologyLinearEquiv_cup,
    show (cechCohomologyLinearEquiv K (prodScheme K X Y) (prodCover K U V)
      (isAffineOpen_prodCover_inf K hU hV) (iSup_prodCover_eq_top K hUcov hVcov) p)
        ((HomologicalComplex.homologyMap (prodFstPull K U V) p).hom ((CU.homologyπ p).hom a)) =
      cechPullbackHom K (prodFst K X Y) p u from ?_,
    show (cechCohomologyLinearEquiv K (prodScheme K X Y) (prodCover K U V)
      (isAffineOpen_prodCover_inf K hU hV) (iSup_prodCover_eq_top K hUcov hVcov) q)
        ((HomologicalComplex.homologyMap (prodSndPull K U V) q).hom ((CV.homologyπ q).hom b)) =
      cechPullbackHom K (prodSnd K X Y) q v from ?_]
  · rw [cechPullbackHom_eq K (prodSnd K X Y) V (prodCover K U V) hV
      (isAffineOpen_prodCover_inf K hU hV) hVcov (iSup_prodCover_eq_top K hUcov hVcov)
      ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩ q]
    dsimp only [cechPullbackAlong, prodSndPull, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hb]
  · rw [cechPullbackHom_eq K (prodFst K X Y) U (prodCover K U V) hU
      (isAffineOpen_prodCover_inf K hU hV) hUcov (iSup_prodCover_eq_top K hUcov hVcov)
      ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩ p]
    dsimp only [cechPullbackAlong, prodFstPull, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ha]

end ExternalCup

section CechTensorProd

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]

/-- Tensor product of finite dependent products distributes over product pairs. -/
def piTensorPiEquiv {α β : Type u} [Fintype α] [Fintype β]
    (M : α → Type u) (N : β → Type u)
    [∀ a, AddCommGroup (M a)] [∀ a, Module K (M a)]
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] :
    ((Π a, M a) ⊗[K] (Π b, N b)) ≃ₗ[K] (Π ab : α × β, M ab.1 ⊗[K] N ab.2) :=
  letI := Classical.decEq α
  letI := Classical.decEq β
  let toFun : ((Π a, M a) ⊗[K] (Π b, N b)) →ₗ[K] (Π ab : α × β, M ab.1 ⊗[K] N ab.2) :=
    TensorProduct.lift <| LinearMap.mk₂ K (fun f g ab ↦ f ab.1 ⊗ₜ[K] g ab.2)
      (fun f₁ f₂ g ↦ funext fun ab ↦ TensorProduct.add_tmul _ _ _)
      (fun c f g ↦ funext fun ab ↦ (TensorProduct.smul_tmul' _ _ _).symm)
      (fun f g₁ g₂ ↦ funext fun ab ↦ TensorProduct.tmul_add _ _ _)
      (fun c f g ↦ funext fun ab ↦ by rw [Pi.smul_apply, TensorProduct.tmul_smul]; rfl)
  let invFun : (Π ab : α × β, M ab.1 ⊗[K] N ab.2) →ₗ[K] ((Π a, M a) ⊗[K] (Π b, N b)) :=
    ∑ ab : α × β, (TensorProduct.map (LinearMap.single K M ab.1) (LinearMap.single K N ab.2)).comp
      (LinearMap.proj ab)
  { toLinearMap := toFun
    invFun := invFun
    left_inv := fun z ↦ TensorProduct.inductionOn z
      (fun f g ↦ by
        change invFun (toFun (f ⊗ₜ[K] g)) = f ⊗ₜ[K] g
        dsimp only [invFun, toFun]
        rw [TensorProduct.lift.tmul, LinearMap.sum_apply]
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mk₂_apply,
          TensorProduct.map_tmul, Fintype.sum_prod_type]
        trans (∑ a : α, (LinearMap.single K M a) (f a)) ⊗ₜ[K]
            (∑ b : β, (LinearMap.single K N b) (g b))
        · rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [TensorProduct.tmul_sum]
        · congr 1
          · exact funext fun _ ↦ by simp
          · exact funext fun _ ↦ by simp)
      (fun z₁ z₂ h₁ h₂ ↦ by
        change invFun (toFun (z₁ + z₂)) = z₁ + z₂
        rw [LinearMap.map_add, LinearMap.map_add]
        exact congrArg₂ (· + ·) h₁ h₂)
    right_inv := fun h ↦ by
      funext ab
      change toFun (invFun h) ab = h ab
      dsimp only [invFun]
      rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
      have hterm (cd : α × β) (t : M cd.1 ⊗[K] N cd.2) :
          toFun (TensorProduct.map (LinearMap.single K M cd.1) (LinearMap.single K N cd.2) t) ab =
            if hcd : cd = ab then hcd ▸ t else 0 := by
        refine TensorProduct.inductionOn t (fun m n ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ ?_)
        · simp only [toFun, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
            LinearMap.single_apply]
          by_cases hcd : cd = ab
          · subst hcd; simp
          · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hcd]
            rcases eq_or_ne cd.1 ab.1 with h1 | h1
            · have h2 : cd.2 ≠ ab.2 := fun h2 ↦ hcd (Prod.ext h1 h2)
              rw [Pi.single_eq_of_ne h2.symm, TensorProduct.tmul_zero]
            · rw [Pi.single_eq_of_ne h1.symm, TensorProduct.zero_tmul]
        · rw [map_add, map_add]
          change toFun ((TensorProduct.map (LinearMap.single K M cd.1)
              (LinearMap.single K N cd.2)) t₁) ab +
            toFun ((TensorProduct.map (LinearMap.single K M cd.1)
              (LinearMap.single K N cd.2)) t₂) ab = _
          rw [h₁, h₂]
          by_cases hcd : cd = ab
          · subst hcd; simp
          · simp [hcd]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, hterm, Finset.sum_dite_eq',
        Finset.mem_univ]
      simp }

/-- `K`-linear equivalence identifying `Č^p(U, 𝒪_X) ⊗_K Č^q(V, 𝒪_Y)` with sections of
`𝒪_{X ×_K Y}` on `p₁⁻¹ (∏ U_{a_i}) ⊓ p₂⁻¹ (∏ V_{b_j})`. -/
def cechTensorProdEquiv {ι κ : Type u} [Fintype ι] [Fintype κ]
    (U : ι → X.Opens) (V : κ → Y.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) (p q : ℕ) :
    letI : ∀ ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
        Module K Γ(prodScheme K X Y, prodInterOpen K U V ab.1 ab.2) := fun ab ↦
      (((prodScheme K X Y).baseRingToStructurePresheaf K).app
        (op (prodInterOpen K U V ab.1 ab.2))).hom.toAlgebra.toModule
    ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p ⊗[K]
        (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q) ≃ₗ[K]
      Π ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
        Γ(prodScheme K X Y, prodInterOpen K U V ab.1 ab.2) :=
  letI : ∀ a : Fin (p + 1) → ι, Algebra K Γ(X, ∏ᶜ fun i ↦ U (a i)) := fun _ ↦
    ((X.baseRingToStructurePresheaf K).app _).hom.toAlgebra
  letI : ∀ b : Fin (q + 1) → κ, Algebra K Γ(Y, ∏ᶜ fun j ↦ V (b j)) := fun _ ↦
    ((Y.baseRingToStructurePresheaf K).app _).hom.toAlgebra
  letI : ∀ ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
      Module K Γ(prodScheme K X Y, prodInterOpen K U V ab.1 ab.2) := fun ab ↦
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app
      (op (prodInterOpen K U V ab.1 ab.2))).hom.toAlgebra.toModule
  let eU : (cechAlgebraComplex U (structureAlgPresheaf K X)).X p ≃ₗ[K]
      Π a : Fin (p + 1) → ι, Γ(X, ∏ᶜ fun i ↦ U (a i)) :=
    { toFun := fun c a ↦ cechComponent a c
      invFun := cechOfComponents (U := U) (F := structureAlgPresheaf K X)
      left_inv := fun _ ↦ cechCochain_ext fun _ ↦ cechComponent_cechOfComponents _ _
      right_inv := fun f ↦ funext fun a ↦
        cechComponent_cechOfComponents (U := U) (F := structureAlgPresheaf K X) f a
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  let eV : (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q ≃ₗ[K]
      Π b : Fin (q + 1) → κ, Γ(Y, ∏ᶜ fun j ↦ V (b j)) :=
    { toFun := fun c b ↦ cechComponent b c
      invFun := cechOfComponents (U := V) (F := structureAlgPresheaf K Y)
      left_inv := fun _ ↦ cechCochain_ext fun _ ↦ cechComponent_cechOfComponents _ _
      right_inv := fun f ↦ funext fun b ↦
        cechComponent_cechOfComponents (U := V) (F := structureAlgPresheaf K Y) f b
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  (TensorProduct.congr eU eV) ≪≫ₗ
    (piTensorPiEquiv K _ _) ≪≫ₗ
    LinearEquiv.piCongrRight fun ab ↦
      let : Algebra K Γ(prodScheme K X Y,
          prodFst K X Y ⁻¹ᵁ (∏ᶜ fun i ↦ U (ab.1 i)) ⊓
            prodSnd K X Y ⁻¹ᵁ (∏ᶜ fun j ↦ V (ab.2 j))) :=
        (((prodScheme K X Y).baseRingToStructurePresheaf K).app _).hom.toAlgebra
      (affineProdSectionsEquiv K (isAffineOpen_pi_of_finset hU ab.1)
        (isAffineOpen_pi_of_finset hV ab.2)).toLinearEquiv

theorem cechTensorProdEquiv_tmul {ι κ : Type u} [Fintype ι] [Fintype κ]
    (U : ι → X.Opens) (V : κ → Y.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) {p q : ℕ}
    (x : (cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
    (y : (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q)
    (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) :
    letI : Algebra K Γ(prodScheme K X Y, prodInterOpen K U V a b) :=
      (((prodScheme K X Y).baseRingToStructurePresheaf K).app
        (op (prodInterOpen K U V a b))).hom.toAlgebra
    cechTensorProdEquiv K U V hU hV p q (x ⊗ₜ[K] y) (a, b) =
      ((prodFst K X Y).appLE _ (prodInterOpen K U V a b) inf_le_left).hom (cechComponent a x) *
        ((prodSnd K X Y).appLE _ (prodInterOpen K U V a b) inf_le_right).hom
          (cechComponent b y) := by
  let : Algebra K Γ(prodScheme K X Y, prodInterOpen K U V a b) :=
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app
      (op (prodInterOpen K U V a b))).hom.toAlgebra
  dsimp only [cechTensorProdEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    piTensorPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, LinearEquiv.piCongrRight_apply, AlgEquiv.toLinearEquiv_apply]
  exact affineProdSectionsEquiv_tmul K (isAffineOpen_pi_of_finset hU a)
    (isAffineOpen_pi_of_finset hV b) _ _

end CechTensorProd

end Lib.HilbertModularForms.Geometry.Crystalline

end