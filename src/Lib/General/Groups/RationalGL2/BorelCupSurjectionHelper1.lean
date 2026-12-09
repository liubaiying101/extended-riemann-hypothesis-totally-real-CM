module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.CohomologyBaseChange
public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.LerayDegeneration
public import Lib.General.Groups.RationalGL2.TiltingBase
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 1 for `BorelCupSurjection`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelCupSurjectionHelper

universe u

lemma twistBModuleMap_add {R : Type u} [CommRing R] {V W : GL2Mod R} (f g : V ⟶ W) (j : ℤ) :
    twistBModuleMap R (f + g) j = twistBModuleMap R f j + twistBModuleMap R g j := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  change (TensorProduct.map ((resB R).map (f + g)).toLinearMap LinearMap.id) x =
    (TensorProduct.map ((resB R).map f).toLinearMap LinearMap.id) x +
    (TensorProduct.map ((resB R).map g).toLinearMap LinearMap.id) x
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]; abel
  | tmul v r => simp only [TensorProduct.map_tmul, LinearMap.id_apply]; exact TensorProduct.add_tmul _ _ _

/-- Polymorphic bilinear tensor lift avoiding `Module ℤ` instance diamonds. -/
noncomputable def bilinearTensorLift {R : Type*} [CommRing R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (hsmulL : ∀ (r : R) a b, f (r • a) b = r • f a b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (hsmulR : ∀ (r : R) a b, f a (r • b) = r • f a b) :
    (A ⊗[R] B) →ₗ[R] C :=
  TensorProduct.lift (LinearMap.mk₂ R f haddL hsmulL haddR hsmulR)

/-- Lift a bi-additive map on `ℤ`-modules to their tensor product over `ℤ`. -/
noncomputable def intTensorLift {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) :
    (A ⊗[ℤ] B) →ₗ[ℤ] C := by
  have hA : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hC : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  subst hA; subst hB; subst hC
  exact bilinearTensorLift (R := ℤ) f haddL
    (fun n a b ↦ map_zsmul (AddMonoidHom.mk' (fun x ↦ f x b) fun x y ↦ haddL x y b) n a)
    haddR
    (fun n a b ↦ map_zsmul (AddMonoidHom.mk' (fun y ↦ f a y) fun x y ↦ haddR a x y) n b)

/-- The `GL₂`-module morphism `trivialGL2 ℤ ⟶ V` sending `1` to the invariant corresponding to
`a ∈ H⁰(GL₂, V)`. -/
noncomputable def gl2H0ToHom (V : GL2Mod ℤ) (a : gl2Cohomology ℤ V 0) : trivialGL2 ℤ ⟶ V :=
  (trivialHomEquivFixed ℤ V).symm
    ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V).hom a)

/-- Canonical evaluation map `Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, V) →ₗ[ℤ] Hⁱ(B, V(i))` sending
`c ⊗ a ↦ Hⁱ(B, (gl2H0ToHom V a)(i))(c)`. -/
noncomputable def borelTwistEval (V : GL2Mod ℤ) (i : ℕ) :
    (borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i ⊗[ℤ] gl2Cohomology ℤ V 0) →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ V (i : ℤ)) i :=
  intTensorLift
    (fun (c : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i)
         (a : gl2Cohomology ℤ V 0) ↦
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (gl2H0ToHom V a) (i : ℤ))).hom c)
    (fun c₁ c₂ a ↦ map_add _ c₁ c₂)
    (fun c a₁ a₂ ↦ by
      have hadd : gl2H0ToHom V (a₁ + a₂) = gl2H0ToHom V a₁ + gl2H0ToHom V a₂ := by simp [gl2H0ToHom]
      rw [hadd, twistBModuleMap_add, Functor.map_add]; rfl)

/-- Cup-product / scalar-multiplication map
`Hⁱ(B, S₁(i)) ⊗_ℤ H⁰(GL₂, S₂) →ₗ[ℤ] Hⁱ(B, S₂(i))` induced by `ι : S₁ ⟶ S₂` and an additive
multiplication action `mulL : H⁰(GL₂, S₂) →+ (S₂ ⟶ S₂)`. -/
noncomputable def borelCupMap {S₁ S₂ : GL2Mod ℤ} (ι : S₁ ⟶ S₂)
    (mulL : gl2Cohomology ℤ S₂ 0 →+ (S₂ ⟶ S₂)) (i : ℕ) :
    (borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i ⊗[ℤ] gl2Cohomology ℤ S₂ 0) →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ S₂ (i : ℤ)) i :=
  intTensorLift
    (fun (c : borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i)
         (a : gl2Cohomology ℤ S₂ 0) ↦
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (ι ≫ mulL a) (i : ℤ))).hom c)
    (fun c₁ c₂ a ↦ map_add _ c₁ c₂)
    (fun c a₁ a₂ ↦ by
      rw [map_add, Preadditive.comp_add, twistBModuleMap_add, Functor.map_add]; rfl)

lemma intTensorLift_tmul {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (a : A) (b : B) :
    intTensorLift f haddL haddR (a ⊗ₜ[ℤ] b) = f a b := by
  have hA : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hC : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  subst hA; subst hB; subst hC
  exact TensorProduct.lift.tmul a b

lemma borelTwistEval_tmul (V : GL2Mod ℤ) (i : ℕ)
    (c : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i)
    (a : gl2Cohomology ℤ V 0) :
    borelTwistEval V i (c ⊗ₜ[ℤ] a) =
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (gl2H0ToHom V a) (i : ℤ))).hom c :=
  intTensorLift_tmul _ _ _ c a

lemma borelCupMap_tmul {S₁ S₂ : GL2Mod ℤ} (ι : S₁ ⟶ S₂)
    (mulL : gl2Cohomology ℤ S₂ 0 →+ (S₂ ⟶ S₂)) (i : ℕ)
    (c : borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i)
    (a : gl2Cohomology ℤ S₂ 0) :
    borelCupMap ι mulL i (c ⊗ₜ[ℤ] a) =
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (ι ≫ mulL a) (i : ℤ))).hom c :=
  intTensorLift_tmul _ _ _ c a

lemma twistBModuleMap_comp {R : Type u} [CommRing R] {U V W : GL2Mod R}
    (f : U ⟶ V) (g : V ⟶ W) (j : ℤ) :
    twistBModuleMap R (f ≫ g) j = twistBModuleMap R f j ≫ twistBModuleMap R g j := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  change (TensorProduct.map ((resB R).map (f ≫ g)).toLinearMap LinearMap.id) x =
    (TensorProduct.map ((resB R).map g).toLinearMap LinearMap.id)
      ((TensorProduct.map ((resB R).map f).toLinearMap LinearMap.id) x)
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul u r => simp only [TensorProduct.map_tmul, LinearMap.id_apply, Functor.map_comp]; rfl

lemma twistBModuleMap_tmul {R : Type u} [CommRing R] {V W : GL2Mod R}
    (f : V ⟶ W) (j : ℤ) (v : (resB R).obj V) (r : charModule R j (-j)) :
    twistBModuleMap R f j (v ⊗ₜ[R] r) = ((resB R).map f v) ⊗ₜ[R] r := rfl

noncomputable def trivialGL2OneFixed (R : Type u) [CommRing R] :
    TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (trivialGL2 R) :=
  let one : trivialGL2 R := (1 : R)
  ⟨one, (TauCeti.Comodule.mem_fixedSubcomodule).mpr (trivialGL2_coact R one)⟩

noncomputable def trivialGL2H0Unit : gl2Cohomology ℤ (trivialGL2 ℤ) 0 :=
  (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) (trivialGL2 ℤ)).inv.hom
    (trivialGL2OneFixed ℤ)

lemma fixedMap_val {R : Type u} [CommRing R] {H : Type u} [Ring H] [Bialgebra R H]
    {M N : TauCeti.ComoduleCat.{u, u, u} R H} (f : M ⟶ N)
    (v : TauCeti.Comodule.fixedSubcomodule R H M) :
    (TauCeti.Comodule.Hom.fixedMap f v).1 = f v.1 :=
  TauCeti.Comodule.Hom.fixedMap_apply f v

lemma gl2Cohomology_map_gl2H0ToHom_unit (V : GL2Mod ℤ) (a : gl2Cohomology ℤ V 0) :
    ((gl2CohomologyFunctor ℤ 0).map (gl2H0ToHom V a)).hom trivialGL2H0Unit = a := by
  let eV := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V
  let eT := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) (trivialGL2 ℤ)
  apply ((ModuleCat.mono_iff_injective eV.hom).mp inferInstance)
  have hnat := congrArg (fun k ↦ k.hom trivialGL2H0Unit)
    (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom (gl2H0ToHom V a))
  have heT : eT.hom.hom trivialGL2H0Unit = trivialGL2OneFixed ℤ :=
    congrArg (fun k ↦ k.hom (trivialGL2OneFixed ℤ)) eT.inv_hom_id
  change eV.hom.hom (((gl2CohomologyFunctor ℤ 0).map (gl2H0ToHom V a)).hom trivialGL2H0Unit) =
    eV.hom.hom a
  erw [hnat, ModuleCat.hom_comp, LinearMap.comp_apply, heT]
  apply Subtype.ext
  erw [ModuleCat.hom_ofHom, fixedMap_val]
  exact trivialHomEquivFixed_symm_one ℤ V (eV.hom.hom a)

lemma gl2H0ToHom_comp {V W : GL2Mod ℤ} (f : V ⟶ W) (a : gl2Cohomology ℤ V 0) :
    gl2H0ToHom W (((gl2CohomologyFunctor ℤ 0).map f).hom a) = gl2H0ToHom V a ≫ f := by
  apply (trivialHomEquivFixed ℤ W).injective
  change (trivialHomEquivFixed ℤ W) ((trivialHomEquivFixed ℤ W).symm _) = _
  erw [EquivLike.apply_inv_apply]
  have hnat := congrArg (fun k ↦ k.hom a)
    (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom f)
  apply Subtype.ext
  have hval := congrArg Subtype.val hnat
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, fixedMap_val] at hval
  change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) W).hom.hom
      (((gl2CohomologyFunctor ℤ 0).map f).hom a)).1 =
    f (gl2H0ToHom V a ((1 : ℤ) : trivialGL2 ℤ))
  erw [hval]
  rw [gl2H0ToHom]
  exact congrArg f (trivialHomEquivFixed_symm_one ℤ V _).symm

lemma isGoodIntModule_of_isGoodFiniteIntModule {W : GL2Mod ℤ}
    (hW : IsGoodFiniteIntModule W) : IsGoodIntModule W := by
  classical
  refine ⟨hW.1, Unit, inferInstance, fun _ ↦ W, fun _ ↦ 𝟙 W, fun _ _ _ h ↦ h, ?_, fun _ ↦ hW⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w ↦ DirectSum.of _ () ⟨w, ⟨w, rfl⟩⟩,
    fun u ↦ DirectSum.ext fun α ↦ ?_, fun w ↦ by simp⟩
  obtain rfl : α = () := Subsingleton.elim α ()
  have hu : u = DirectSum.of _ () (u ()) := by
    conv_lhs => rw [← DirectSum.sum_support_of u]
    by_cases h0 : () ∈ u.support
    · exact Finset.sum_eq_single () (fun β _ hβ ↦ (hβ (Subsingleton.elim β ())).elim)
        (fun h ↦ (h h0).elim)
    · rw [Finset.sum_eq_zero (fun β hβ ↦ (h0 (Subsingleton.elim β () ▸ hβ)).elim),
        DFinsupp.notMem_support_iff.mp h0, map_zero]
  conv_lhs => rw [hu]
  simp [DirectSum.of_eq_same]

noncomputable def twistBModuleZeroIso (R : Type u) [CommRing R] (V : GL2Mod R) :
    twistBModule R V 0 ≅ (resB R).obj V := by
  let eLin : (twistBModule R V 0 : Type u) ≃ₗ[R] ((resB R).obj V : Type u) :=
    TensorProduct.rid R ((resB R).obj V)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) eLin
    (TensorProduct.ext' fun (v : (resB R).obj V) (r : charModule R 0 0) ↦ ?_)
  let r' : R := r
  change (TensorProduct.map eLin.toLinearMap LinearMap.id)
      (TauCeti.Comodule.tensorCoact (R := R) (C := OB R)
        (M := (resB R).obj V) (N := charModule R 0 0) (v ⊗ₜ[R] r)) =
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) (r' • v)
  have h1 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 0) r =
      r ⊗ₜ[R] (1 : OB R) :=
    (TauCeti.Comodule.groupLike_coact_apply (R := R) (C := OB R) (weightChar R 0 0) r').trans
      (by rw [weightChar_zero, GroupLike.val_one]; rfl)
  rw [TauCeti.Comodule.tensorCoact_tmul, h1, map_smul]
  generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v = cv
  induction cv using TensorProduct.inductionOn with
  | add a b ha hb => erw [TensorProduct.add_tmul, map_add, map_add, smul_add, ha, hb]
  | tmul v' b =>
    rw [TauCeti.Comodule.tensorCombine_tmul_tmul (R := R) (C := OB R)]
    change (r' • v') ⊗ₜ[R] (b * 1) = r' • (v' ⊗ₜ[R] b)
    rw [mul_one, TensorProduct.smul_tmul']

noncomputable def twistBModuleZeroOneFixed (R : Type u) [CommRing R] :
    TauCeti.Comodule.fixedSubcomodule R (OB R) (twistBModule R (trivialGL2 R) 0) :=
  let one0 : trivialGL2 R := (1 : R)
  let oneB : (resB R).obj (trivialGL2 R) := one0
  (twistBModuleZeroIso R (trivialGL2 R)).inv.fixedMap
    ⟨oneB, (TauCeti.Comodule.mem_fixedSubcomodule).mpr (by
      change TauCeti.Comodule.corestrictCoact (gl2ToB R).hom.toCoalgHom (M := trivialGL2 R) one0 = _
      rw [TauCeti.Comodule.corestrictCoact_apply, trivialGL2_coact R one0,
        TensorProduct.map_tmul, LinearMap.id_apply]
      change oneB ⊗ₜ[R] (gl2ToB R).hom (1 : OGL2 R) = _
      rw [map_one])⟩

lemma resBCohomology_zero_cohomologyZeroIso (V : GL2Mod ℤ) (a : gl2Cohomology ℤ V 0) :
    ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OB ℤ) ((resB ℤ).obj V)).hom.hom
        ((resBCohomology ℤ V 0).hom a)).1 =
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V).hom.hom a).1 := by
  let eGL := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V
  let eB := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OB ℤ) ((resB ℤ).obj V)
  let t := eGL.hom.hom a
  have ha : a = eGL.inv.hom t := (congrArg (fun k ↦ k.hom a) eGL.hom_inv_id).symm
  have hinv := (TauCeti.Comodule.Cohomology.homologyπ_cocyclesMk_zero
    (R := ℤ) (H := OGL2 ℤ) (M := V) t).symm
  have hπnat := congrArg (fun φ : _ ⟶ _ ↦ (ModuleCat.Hom.hom φ)
      (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : V)
        (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2)))
    (HomologicalComplex.homologyπ_naturality (resBCochainComplexMap ℤ V) 0)
  have hpi : (HomologicalComplex.homologyMap (resBCochainComplexMap ℤ V) 0).hom a =
      ((TauCeti.Comodule.Cohomology.cochainComplex ℤ (OB ℤ) ((resB ℤ).obj V)).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (resBCochainComplexMap ℤ V) 0).hom
          (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : V)
            (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2))) := by
    conv_lhs => rw [ha]
    rw [hinv]
    exact hπnat
  have h1 : (eB.hom.hom ((resBCohomology ℤ V 0).hom a)).1 =
      ((TauCeti.Comodule.Cohomology.cochainComplex ℤ (OB ℤ) ((resB ℤ).obj V)).iCycles 0).hom
        ((HomologicalComplex.cyclesMap (resBCochainComplexMap ℤ V) 0).hom
          (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : V)
            (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2))) := by
    erw [hpi, TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ]
  refine h1.trans ?_
  erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  rw [HomologicalComplex.cyclesMap_i]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.Comodule.Cohomology.iCycles_cocyclesMk]

lemma borelTwistEval_zero_surjective {W : GL2Mod ℤ} (hW : Module.Flat ℤ W) :
    Function.Surjective (borelTwistEval W 0) := by
  intro y
  let eW := twistBModuleZeroIso ℤ W
  have _ : IsIso (resBCohomology ℤ W 0) := resBCohomology_isIso_of_flat ℤ W 0
  let y' : borelCohomology ℤ ((resB ℤ).obj W) 0 :=
    ((borelCohomologyFunctor ℤ 0).map eW.hom).hom y
  obtain ⟨a, ha⟩ : ∃ a : gl2Cohomology ℤ W 0, (resBCohomology ℤ W 0).hom a = y' :=
    ⟨(inv (resBCohomology ℤ W 0)).hom y',
      congrArg (fun k ↦ k.hom y') (IsIso.inv_hom_id (resBCohomology ℤ W 0))⟩
  let c0Fixed := twistBModuleZeroOneFixed ℤ
  let iso0 := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OB ℤ) (twistBModule ℤ (trivialGL2 ℤ) 0)
  let c₀ : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) 0) 0 := iso0.inv.hom c0Fixed
  refine ⟨c₀ ⊗ₜ[ℤ] a, ?_⟩
  let isoW := TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OB ℤ) (twistBModule ℤ W 0)
  apply ((ModuleCat.mono_iff_injective isoW.hom).mp inferInstance)
  apply Subtype.ext
  have h1 : (isoW.hom.hom (borelTwistEval W 0 (c₀ ⊗ₜ[ℤ] a))).1 =
      ((gl2H0ToHom W a) ((1 : ℤ) : trivialGL2 ℤ)) ⊗ₜ[ℤ] ((1 : ℤ) : charModule ℤ 0 0) := by
    rw [borelTwistEval_tmul]
    have hnat := congrArg (fun k ↦ k.hom c₀)
      (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
        (twistBModuleMap ℤ (gl2H0ToHom W a) 0))
    have hc0 : iso0.hom.hom c₀ = c0Fixed := congrArg (fun k ↦ k.hom c0Fixed) iso0.inv_hom_id
    have hval := congrArg Subtype.val hnat
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, fixedMap_val, hc0] at hval
    erw [hval]
    dsimp only [c0Fixed, twistBModuleZeroOneFixed]
    erw [fixedMap_val]
    rfl
  have hy_val : (isoW.hom.hom y).1 =
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) W).hom.hom a).1 ⊗ₜ[ℤ]
        ((1 : ℤ) : charModule ℤ 0 0) := by
    have hnatW := congrArg (fun k ↦ k.hom y)
      (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom eW.hom)
    have hres := resBCohomology_zero_cohomologyZeroIso W a
    rw [ha] at hres
    have hvalW := congrArg Subtype.val hnatW
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, fixedMap_val] at hvalW
    have hy' : eW.hom (isoW.hom.hom y).1 =
        ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) W).hom.hom a).1 :=
      hvalW.symm.trans hres
    have hy'' := congrArg eW.inv hy'
    have hinv : eW.inv (eW.hom (isoW.hom.hom y).1) = (isoW.hom.hom y).1 :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) eW.hom_inv_id) _
    rw [hinv] at hy''
    exact hy''
  rw [h1, hy_val, gl2H0ToHom, trivialHomEquivFixed_symm_one]

lemma zmod_tensor_eq_one_tmul' {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [instA : Module ℤ A] {m : Module ℤ (ZMod p)} (x : ZMod p ⊗[ℤ] A) :
    ∃ a : A, x = (1 : ZMod p) ⊗ₜ[ℤ] a := by
  have hm : m = AddCommGroup.toIntModule (ZMod p) := Subsingleton.elim _ _
  have hA : instA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  subst hm; subst hA
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    refine ⟨(c.val : ℤ) • a, ?_⟩
    rw [← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, mul_one]
  | add _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩

end BorelCupSurjectionHelper

end RationalGL2
