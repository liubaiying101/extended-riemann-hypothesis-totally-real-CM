module

public import Lib.HilbertModularForms.Geometry.Engine.CuspPUnramBasis
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# Boundary Skyscraper Sheaf and Completed Stalks along Closed Immersions

1. Proves that along any surjective local ring homomorphism `R_y →+* S_z`, the maximal ideals
   satisfy `(𝔪_y)^n • E = (𝔪_z)^n • E` on any `S_z`-module `E`, yielding an `R_y`-linear
   isomorphism `adicCompletion_equiv_of_surjective_localHom` between `𝔪_y`-adic and `𝔪_z`-adic
   completions.
2. Upgrades `TauCeti.Topology.pushforwardStalkIso` for a closed immersion `i : Z ⟶ Y` to an
   `𝒪_{Y, i(z)}`-linear stalk equivalence `pushforward_closedImmersion_stalkEquiv` and a completed
   stalk equivalence `pushforward_closedImmersion_adicCompletionEquiv`.
3. Constructs `smulBdryOfCusps` and `bdryCuspSheafOfCusps` from `C_pkSpace_equiv_cuspPUnram_pi`
   and an `R`-algebra map `A →ₐ[R] (CuspPUnramFin p 𝔫 → R)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section SurjectiveLocalHomCompletion

variable {R_y S_z : Type*} [CommRing R_y] [CommRing S_z] [IsLocalRing R_y] [IsLocalRing S_z]
  [Algebra R_y S_z] [IsLocalHom (algebraMap R_y S_z)]

/-- A surjective local ring homomorphism maps the maximal ideal onto the maximal ideal. -/
theorem map_maximalIdeal_of_surjective_localHom
    (hsurj : Function.Surjective (algebraMap R_y S_z)) :
    (IsLocalRing.maximalIdeal R_y).map (algebraMap R_y S_z) = IsLocalRing.maximalIdeal S_z := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun r hr ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
      (IsLocalRing.mem_maximalIdeal _).mp hr (isUnit_of_map_unit (algebraMap R_y S_z) r hu)
  · intro s hs
    obtain ⟨r, rfl⟩ := hsurj s
    refine Ideal.mem_map_of_mem (algebraMap R_y S_z) ?_
    by_contra hr
    exact (IsLocalRing.mem_maximalIdeal _).mp hs
      ((IsLocalRing.notMem_maximalIdeal.mp hr).map (algebraMap R_y S_z))

/-- For a surjective local ring homomorphism `R_y →+* S_z` and an `S_z`-module `E`, the `n`-th
powers of the maximal ideals cut out the exact same `AddSubgroup` of `E`. -/
theorem pow_maximalIdeal_smul_top_eq_of_surjective_localHom
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (n : ℕ) :
    ((IsLocalRing.maximalIdeal R_y) ^ n • ⊤ : Submodule R_y E) =
      ((IsLocalRing.maximalIdeal S_z) ^ n • ⊤ : Submodule S_z E).restrictScalars R_y := by
  have hmap : ((IsLocalRing.maximalIdeal R_y) ^ n).map (algebraMap R_y S_z) =
      (IsLocalRing.maximalIdeal S_z) ^ n := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective_localHom hsurj]
  apply le_antisymm
  · refine Submodule.smul_le.mpr fun r hr e _ ↦ ?_
    rw [← algebraMap_smul S_z r e]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hr
  · intro e he
    change e ∈ ((IsLocalRing.maximalIdeal S_z) ^ n • ⊤ : Submodule S_z E) at he
    refine Submodule.smul_induction_on he (fun s hs m _ ↦ ?_)
      (fun x y hx hy ↦ Submodule.add_mem _ hx hy)
    rw [← hmap, Ideal.mem_map_iff_of_surjective _ hsurj] at hs
    rcases hs with ⟨r, hr, rfl⟩
    rw [algebraMap_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Helper quotient equivalence `E ⧸ (I ^ n • ⊤) ≃+ E ⧸ (J ^ n • ⊤)` for a surjective local hom. -/
def quotEquivOfSurjectiveLocalHom
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (n : ℕ) :
    (E ⧸ ((IsLocalRing.maximalIdeal R_y) ^ n • ⊤ : Submodule R_y E)) ≃+
      (E ⧸ ((IsLocalRing.maximalIdeal S_z) ^ n • ⊤ : Submodule S_z E)) :=
  have heq := pow_maximalIdeal_smul_top_eq_of_surjective_localHom hsurj E n
  let I_n : Submodule R_y E := (IsLocalRing.maximalIdeal R_y) ^ n • ⊤
  let J_n : Submodule R_y E :=
    ((IsLocalRing.maximalIdeal S_z) ^ n • ⊤ : Submodule S_z E).restrictScalars R_y
  { toFun := I_n.liftQ J_n.mkQ fun e he ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| by
      simpa only [I_n, J_n, heq] using he
    invFun := J_n.liftQ I_n.mkQ fun e he ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| by
      simpa only [I_n, J_n, ← heq] using he
    left_inv := fun q ↦ by
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl
    right_inv := fun q ↦ by
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl
    map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂ }

@[simp]
theorem quotEquivOfSurjectiveLocalHom_mk
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (n : ℕ) (e : E) :
    quotEquivOfSurjectiveLocalHom hsurj E n (Submodule.Quotient.mk e) =
      Submodule.Quotient.mk e :=
  rfl

@[simp]
theorem quotEquivOfSurjectiveLocalHom_symm_mk
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (n : ℕ) (e : E) :
    (quotEquivOfSurjectiveLocalHom hsurj E n).symm (Submodule.Quotient.mk e) =
      Submodule.Quotient.mk e :=
  rfl

/-- For a surjective local ring homomorphism `R_y →+* S_z` and an `S_z`-module `E`, the `𝔪_y`-adic
completion and `𝔪_z`-adic completion of `E` are canonically additively isomorphic. -/
def adicCompletion_equiv_of_surjective_localHom
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] :
    AdicCompletion (IsLocalRing.maximalIdeal R_y) E ≃+
      AdicCompletion (IsLocalRing.maximalIdeal S_z) E where
  toFun x :=
    { val := fun n ↦ quotEquivOfSurjectiveLocalHom hsurj E n (x.val n)
      property := fun {m n} hmn ↦ by
        have hprop := x.property hmn
        obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        have h1 : x.val n = Submodule.Quotient.mk e := he.symm
        change (AdicCompletion.transitionMap (IsLocalRing.maximalIdeal S_z) E hmn)
            (quotEquivOfSurjectiveLocalHom hsurj E n (x.val n)) =
          quotEquivOfSurjectiveLocalHom hsurj E m (x.val m)
        rw [h1] at hprop ⊢
        rw [quotEquivOfSurjectiveLocalHom_mk, ← hprop]
        calc (AdicCompletion.transitionMap (IsLocalRing.maximalIdeal S_z) E hmn)
              (Submodule.Quotient.mk e)
            = Submodule.Quotient.mk e := Submodule.factor_mk _ e
          _ = quotEquivOfSurjectiveLocalHom hsurj E m (Submodule.Quotient.mk e) :=
              (quotEquivOfSurjectiveLocalHom_mk hsurj E m e).symm
          _ = quotEquivOfSurjectiveLocalHom hsurj E m
                ((AdicCompletion.transitionMap (IsLocalRing.maximalIdeal R_y) E hmn)
                  (Submodule.Quotient.mk e)) :=
              congrArg (quotEquivOfSurjectiveLocalHom hsurj E m) (Submodule.factor_mk _ e).symm }
  invFun y :=
    { val := fun n ↦ (quotEquivOfSurjectiveLocalHom hsurj E n).symm (y.val n)
      property := fun {m n} hmn ↦ by
        have hprop := y.property hmn
        obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
        have h1 : y.val n = Submodule.Quotient.mk e := he.symm
        change (AdicCompletion.transitionMap (IsLocalRing.maximalIdeal R_y) E hmn)
            ((quotEquivOfSurjectiveLocalHom hsurj E n).symm (y.val n)) =
          (quotEquivOfSurjectiveLocalHom hsurj E m).symm (y.val m)
        rw [h1] at hprop ⊢
        rw [quotEquivOfSurjectiveLocalHom_symm_mk, ← hprop]
        calc (AdicCompletion.transitionMap (IsLocalRing.maximalIdeal R_y) E hmn)
              (Submodule.Quotient.mk e)
            = Submodule.Quotient.mk e := Submodule.factor_mk _ e
          _ = (quotEquivOfSurjectiveLocalHom hsurj E m).symm (Submodule.Quotient.mk e) :=
              (quotEquivOfSurjectiveLocalHom_symm_mk hsurj E m e).symm
          _ = (quotEquivOfSurjectiveLocalHom hsurj E m).symm
                ((AdicCompletion.transitionMap (IsLocalRing.maximalIdeal S_z) E hmn)
                  (Submodule.Quotient.mk e)) :=
              congrArg (quotEquivOfSurjectiveLocalHom hsurj E m).symm
                (Submodule.factor_mk _ e).symm }
  left_inv x := by
    ext n
    exact (quotEquivOfSurjectiveLocalHom hsurj E n).symm_apply_apply (x.val n)
  right_inv y := by
    ext n
    exact (quotEquivOfSurjectiveLocalHom hsurj E n).apply_symm_apply (y.val n)
  map_add' x₁ x₂ := by
    ext n
    exact (quotEquivOfSurjectiveLocalHom hsurj E n).map_add (x₁.val n) (x₂.val n)

/-- `adicCompletion_equiv_of_surjective_localHom` is semilinear along `algebraMap R_y S_z`. -/
theorem adicCompletion_equiv_of_surjective_localHom_smul
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (r : R_y)
    (x : AdicCompletion (IsLocalRing.maximalIdeal R_y) E) :
    adicCompletion_equiv_of_surjective_localHom hsurj E (r • x) =
      algebraMap R_y S_z r • adicCompletion_equiv_of_surjective_localHom hsurj E x := by
  ext n
  change quotEquivOfSurjectiveLocalHom hsurj E n ((r • x).val n) =
    (algebraMap R_y S_z r • adicCompletion_equiv_of_surjective_localHom hsurj E x).val n
  rw [AdicCompletion.val_smul, AdicCompletion.val_smul, Pi.smul_apply, Pi.smul_apply]
  change quotEquivOfSurjectiveLocalHom hsurj E n (r • x.val n) =
    algebraMap R_y S_z r • quotEquivOfSurjectiveLocalHom hsurj E n (x.val n)
  obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← he, ← Submodule.Quotient.mk_smul, quotEquivOfSurjectiveLocalHom_mk,
    quotEquivOfSurjectiveLocalHom_mk, ← Submodule.Quotient.mk_smul, algebraMap_smul]

/-- `adicCompletion_equiv_of_surjective_localHom` commutes with the canonical embedding `of`. -/
theorem adicCompletion_equiv_of_surjective_localHom_of
    (hsurj : Function.Surjective (algebraMap R_y S_z)) (E : Type*) [AddCommGroup E]
    [Module S_z E] [Module R_y E] [IsScalarTower R_y S_z E] (e : E) :
    adicCompletion_equiv_of_surjective_localHom hsurj E (AdicCompletion.of _ E e) =
      AdicCompletion.of _ E e := by
  ext n
  dsimp only [adicCompletion_equiv_of_surjective_localHom]
  rfl

end SurjectiveLocalHomCompletion

section ClosedImmersionPushforwardStalk

/-- Upgrade of `TopCat.Presheaf.stalkPushforward` for a closed immersion `i : Z ⟶ Y`:
`i_* M` at `i(z)` identifies with `M_z` as an `𝒪_{Y, i(z)}`-module via `i.stalkMap z`. -/
def pushforward_closedImmersion_stalkEquiv {Z Y : Scheme} (i : Z ⟶ Y) [IsClosedImmersion i]
    (M : Z.Modules) (z : Z) :
    letI : Module (Y.presheaf.stalk (i.base z)) (M.presheaf.stalk z) :=
      Module.compHom (M.presheaf.stalk z) (i.stalkMap z).hom
    ((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i.base z) ≃ₗ[Y.presheaf.stalk (i.base z)]
      M.presheaf.stalk z := by
  letI : Module (Y.presheaf.stalk (i.base z)) (M.presheaf.stalk z) :=
    Module.compHom (M.presheaf.stalk z) (i.stalkMap z).hom
  have h_bij : Function.Bijective
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z) := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have hx' : (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z)
          (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
      obtain ⟨U, hzU, s, hs⟩ :=
        (((Scheme.Modules.pushforward i).obj M).presheaf).exists_germ_eq (x₁ - x₂)
      rw [← hs] at hx' ⊢
      have hs0 : M.presheaf.germ (i ⁻¹ᵁ U) z hzU s =
          M.presheaf.germ (i ⁻¹ᵁ U) z hzU 0 := by
        change (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z)
            ((((TopCat.Presheaf.pushforward AddCommGrpCat i.base).obj M.presheaf).germ
              U (i.base z) hzU) s) = 0 at hx'
        erw [TopCat.Presheaf.stalkPushforward_germ_apply] at hx'
        rw [hx', map_zero]
      obtain ⟨V, hzV, hVU, _, hres0⟩ := TopCat.Presheaf.germ_eq M.presheaf z hzU hzU s 0 hs0
      rw [map_zero] at hres0
      obtain ⟨W, hW_open, hVW⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
      let W' : Y.Opens := ⟨W, hW_open⟩ ⊓ U
      have hzW' : i.base z ∈ W' := ⟨hVW.symm.subset hzV, hzU⟩
      have hW'_sub_V : i ⁻¹ᵁ W' ≤ V := fun x hx ↦ hVW.subset hx.1
      have hres_W' : ((Scheme.Modules.pushforward i).obj M).presheaf.map
          (homOfLE (inf_le_right : W' ≤ U)).op s = 0 := by
        let s' : M.presheaf.obj (op ((TopologicalSpace.Opens.map i.base).obj (unop (op U)))) := s
        change M.presheaf.map (hVU.op ≫ (homOfLE hW'_sub_V).op) s' = 0
        rw [M.presheaf.map_comp_apply, hres0, map_zero]
      rw [← TopCat.Presheaf.germ_res_apply (((Scheme.Modules.pushforward i).obj M).presheaf)
        (homOfLE (inf_le_right : W' ≤ U)) (i.base z) hzW' s, hres_W']
      exact map_zero _
    · obtain ⟨V, hzV, m₀, rfl⟩ := M.presheaf.exists_germ_eq y
      obtain ⟨U, hU_open, hUV⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
      let U' : Y.Opens := ⟨U, hU_open⟩
      have heq_open : i ⁻¹ᵁ U' = V := TopologicalSpace.Opens.ext hUV
      have hzU' : i.base z ∈ U' := hUV.symm.subset hzV
      let m' : (((Scheme.Modules.pushforward i).obj M).presheaf.obj (op U')) :=
        M.presheaf.map (eqToHom heq_open).op m₀
      refine ⟨(((Scheme.Modules.pushforward i).obj M).presheaf.germ U' (i.base z) hzU') m', ?_⟩
      erw [TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i.base M.presheaf U' z hzU' m']
      exact TopCat.Presheaf.germ_res_apply M.presheaf (eqToHom heq_open) z hzU' m₀
  haveI : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h_bij
  let eAdd : (((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i.base z)) ≃+
      M.presheaf.stalk z :=
    (asIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z))
      |>.addCommGroupIsoToAddEquiv
  refine { toAddEquiv := eAdd, map_smul' := fun r m ↦ ?_ }
  obtain ⟨U, hzU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hzV, m₀, rfl⟩ := (((Scheme.Modules.pushforward i).obj M).presheaf).exists_germ_eq m
  let W : Y.Opens := U ⊓ V
  have hzW : i.base z ∈ W := ⟨hzU, hzV⟩
  have hrW : Y.presheaf.germ U (i.base z) hzU r₀ =
      Y.presheaf.germ W (i.base z) hzW (Y.presheaf.map (homOfLE inf_le_left).op r₀) :=
    (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE inf_le_left) (i.base z) hzW r₀).symm
  have hmW : ((Scheme.Modules.pushforward i).obj M).presheaf.germ V (i.base z) hzV m₀ =
      ((Scheme.Modules.pushforward i).obj M).presheaf.germ W (i.base z) hzW
        (((Scheme.Modules.pushforward i).obj M).presheaf.map (homOfLE inf_le_right).op m₀) :=
    (TopCat.Presheaf.germ_res_apply (((Scheme.Modules.pushforward i).obj M).presheaf)
      (homOfLE inf_le_right) (i.base z) hzW m₀).symm
  rw [hrW, hmW]
  simp only [RingHom.id_apply]
  set r₁ := Y.presheaf.map (homOfLE inf_le_left).op r₀
  set m₁ := ((Scheme.Modules.pushforward i).obj M).presheaf.map (homOfLE inf_le_right).op m₀
  rw [← AlgebraicGeometry.Scheme.Modules.germ_smul ((Scheme.Modules.pushforward i).obj M)
    (i.base z) W hzW r₁ m₁]
  have h1 := TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i.base M.presheaf W z hzW
    (r₁ • m₁)
  have h2 := TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i.base M.presheaf W z hzW m₁
  change (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z)
      ((((Scheme.Modules.pushforward i).obj M).presheaf.germ W (i.base z) hzW) (r₁ • m₁)) =
    ((i.stalkMap z).hom (Y.presheaf.germ W (i.base z) hzW r₁)) •
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat i.base M.presheaf z)
        ((((Scheme.Modules.pushforward i).obj M).presheaf.germ W (i.base z) hzW) m₁)
  erw [h1, h2, Scheme.Hom.germ_stalkMap_apply]
  let m₁' : M.presheaf.obj (op (i ⁻¹ᵁ W)) := m₁
  exact AlgebraicGeometry.Scheme.Modules.germ_smul M z (i ⁻¹ᵁ W) hzW (i.app W r₁) m₁'

/-- For a closed immersion `i : Z ⟶ Y` and `M : Z.Modules`, the `𝔪_{i(z)}`-adic completion of
the stalk `(i_* M)_{i(z)}` is additively isomorphic to the `𝔪_z`-adic completion of `M_z`. -/
def pushforward_closedImmersion_adicCompletionEquiv {Z Y : Scheme} (i : Z ⟶ Y)
    [IsClosedImmersion i] (M : Z.Modules) (z : Z) :
    AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
        (((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i.base z)) ≃+
      AdicCompletion (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) (M.presheaf.stalk z) :=
  letI : Algebra (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z) := (i.stalkMap z).hom.toAlgebra
  letI : Module (Y.presheaf.stalk (i.base z)) (M.presheaf.stalk z) :=
    Module.compHom (M.presheaf.stalk z) (i.stalkMap z).hom
  letI : IsScalarTower (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z) (M.presheaf.stalk z) :=
    IsScalarTower.of_compHom _ _ _
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (i.stalkMap z).hom)
  let e₁ := (AdicCompletion.congr (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
    (pushforward_closedImmersion_stalkEquiv i M z)).toAddEquiv
  let e₂ := adicCompletion_equiv_of_surjective_localHom
    (R_y := Y.presheaf.stalk (i.base z)) (S_z := Z.presheaf.stalk z)
    (AlgebraicGeometry.SurjectiveOnStalks.stalkMap_surjective i z) (M.presheaf.stalk z)
  e₁.trans e₂

/-- `pushforward_closedImmersion_adicCompletionEquiv` is semilinear along `i.stalkMap z`. -/
theorem pushforward_closedImmersion_adicCompletionEquiv_smul {Z Y : Scheme} (i : Z ⟶ Y)
    [IsClosedImmersion i] (M : Z.Modules) (z : Z) (r : Y.presheaf.stalk (i.base z))
    (x : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
      (((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i.base z))) :
    pushforward_closedImmersion_adicCompletionEquiv i M z (r • x) =
      (i.stalkMap z).hom r • pushforward_closedImmersion_adicCompletionEquiv i M z x := by
  let _ : Algebra (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z) := (i.stalkMap z).hom.toAlgebra
  let _ : Module (Y.presheaf.stalk (i.base z)) (M.presheaf.stalk z) :=
    Module.compHom (M.presheaf.stalk z) (i.stalkMap z).hom
  let _ : IsScalarTower (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z) (M.presheaf.stalk z) :=
    IsScalarTower.of_compHom _ _ _
  let _ : IsLocalHom (algebraMap (Y.presheaf.stalk (i.base z)) (Z.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (i.stalkMap z).hom)
  dsimp only [pushforward_closedImmersion_adicCompletionEquiv, AddEquiv.trans_apply]
  have h1 : (AdicCompletion.congr (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
      (pushforward_closedImmersion_stalkEquiv i M z)) (r • x) =
      r • (AdicCompletion.congr (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
        (pushforward_closedImmersion_stalkEquiv i M z)) x := by
    rw [← algebraMap_smul (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk (i.base z)))
      (Y.presheaf.stalk (i.base z))) r, LinearEquiv.map_smul, algebraMap_smul]
  erw [h1]
  exact adicCompletion_equiv_of_surjective_localHom_smul
    (R_y := Y.presheaf.stalk (i.base z)) (S_z := Z.presheaf.stalk z)
    (AlgebraicGeometry.SurjectiveOnStalks.stalkMap_surjective i z) (M.presheaf.stalk z) r _

end ClosedImmersionPushforwardStalk

section CuspSkyscraperConstruction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Pointwise `R`-algebra action of `(CuspPUnramFin p 𝔫 → R)` on `C_pkSpace p k 𝔫 R` via
`C_pkSpace_equiv_cuspPUnram_pi`. -/
def cuspPointwiseEnd {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {R : Type} [CommRing R]
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {k : ℤ} (hk : Even (k - (k₀ : ℤ))) :
    (CuspPUnramFin p 𝔫 → R) →ₐ[R] Module.End R (C_pkSpace p k 𝔫 R) :=
  let e := C_pkSpace_equiv_cuspPUnram_pi hadm hk
  { toFun := fun f ↦ e.symm.toLinearMap ∘ₗ LinearMap.mulLeft R f ∘ₗ e.toLinearMap
    map_one' := by ext φ; simp [e]
    map_mul' := fun f₁ f₂ ↦ by
      ext φ
      simp [e]
    map_zero' := by ext φ; simp [e]
    map_add' := fun f₁ f₂ ↦ by
      ext φ
      simp [e, add_mul]
    commutes' := fun r ↦ by
      ext φ
      simp [e, Algebra.algebraMap_eq_smul_one] }

/-- Induced `A`-action on `C_pkSpace p k 𝔫 R` from `A →ₐ[R] (CuspPUnramFin p 𝔫 → R)`. -/
abbrev smulBdryOfCusps {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {k : ℤ} (hk : Even (k - (k₀ : ℤ)))
    (σ : A →ₐ[R] (CuspPUnramFin p 𝔫 → R)) : A →ₐ[R] Module.End R (C_pkSpace p k 𝔫 R) :=
  (cuspPointwiseEnd hadm hk).comp σ

end CuspSkyscraperConstruction

end Lib.HilbertModularForms.Geometry.Engine
