module

public import Lib.ClassField.ClassFormationDuality.FiniteDescent
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Mathlib.Tactic.TypeStar

/-!
# Local tateCoinflation for Tate splitting modules of unit formations

* `tateCoinf_H2_map_conj`: inner automorphisms act trivially on `H²`.
* `tateCoinf_splittingNorm_mk`: the norm on `N`-coinvariants of a refined splitting module.
* `tateCoinf_exists_localCoinflation`: for a tower `Kv ⊆ M ⊆ L` of finite Galois extensions and a class
  formation `cf` on the units of `Kˢ`, the tateCoinflation map `V_L → V_M` of splitting modules (from
  `exists_coinflation_splittingEquiv_strong`) with equivariance, surjectivity, kernel, projection
  and extension compatibilities. No commutativity is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TauCeti.ClassFieldTheory
open Lib.ClassField.ClassFormationDuality

namespace Lib.BrumerStark.RitterWeiss

/-- **Inner automorphisms act trivially on `H²`**: the compatible pair `(g ↦ τ g τ⁻¹, ρ(τ⁻¹))`
induces the identity on `H²(G, A)`. -/
theorem tateCoinf_H2_map_conj {G : Type} [Group G] (A : Rep ℤ G) (τ : G) (u : groupCohomology A 2) :
    groupCohomology.map (MulAut.conj τ).toMonoidHom (Rep.ofHom ⟨A.ρ τ⁻¹, fun g ↦
      LinearMap.ext fun a ↦ by
        change (A.ρ τ⁻¹ * A.ρ (τ * g * τ⁻¹)) a = (A.ρ g * A.ρ τ⁻¹) a
        rw [← map_mul, ← map_mul]; congr 2; group⟩) 2 u = u := by
  rw [← Rep.H2π_h2Representative A u, groupCohomology.H2π_comp_map_apply,
    groupCohomology.H2π_eq_iff]
  set f : G × G → A := ⇑(Rep.h2Representative A u) with hfdef
  have hc : ∀ g h j : G, f (g * h, j) + f (g, h) = A.ρ g (f (h, j)) + f (g, h * j) :=
    (groupCohomology.mem_cocycles₂_iff _).mp (Rep.h2Representative A u).property
  refine ⟨fun z ↦ A.ρ τ⁻¹ (f (τ * z * τ⁻¹, τ) - f (τ, z)), funext fun ⟨x, y⟩ ↦ ?_⟩
  set X := τ * x * τ⁻¹
  set Y := τ * y * τ⁻¹
  have hρ (a b : G) (m : A) : A.ρ a (A.ρ b m) = A.ρ (a * b) m := by rw [map_mul]; rfl
  have e1 : τ * x = X * τ := by simp [X]
  have e2 : τ * y = Y * τ := by simp [Y]
  have e3 : X * Y = τ * (x * y) * τ⁻¹ := by simp [X, Y, mul_assoc]
  have A1 := hc τ x y
  have A2 := hc X τ y
  have A3 := hc X Y τ
  rw [e1] at A1
  rw [e2] at A2
  have hx : A.ρ x (A.ρ τ⁻¹ (f (Y, τ) - f (τ, y))) = A.ρ τ⁻¹ (A.ρ X (f (Y, τ) - f (τ, y))) := by
    rw [hρ, hρ]; congr 2; simp [X, mul_assoc]
  have hf : f (x, y) = A.ρ τ⁻¹ (A.ρ τ (f (x, y))) := by rw [hρ, inv_mul_cancel, map_one]; rfl
  simp only [groupCohomology.d₁₂_hom_apply, Pi.sub_apply]
  change A.ρ x (A.ρ τ⁻¹ (f (Y, τ) - f (τ, y))) -
      A.ρ τ⁻¹ (f (τ * (x * y) * τ⁻¹, τ) - f (τ, x * y)) + A.ρ τ⁻¹ (f (X, τ) - f (τ, x)) =
    A.ρ τ⁻¹ (f (X, Y)) - f (x, y)
  rw [hx, hf, ← e3, ← map_sub (A.ρ τ⁻¹), ← map_add (A.ρ τ⁻¹), ← map_sub (A.ρ τ⁻¹)]
  congr 1
  have B1 : A.ρ τ (f (x, y)) = f (X * τ, y) + f (τ, x) - f (τ, x * y) := by
    rw [A1]; abel
  have B2 : f (X * τ, y) = A.ρ X (f (τ, y)) + f (X, Y * τ) - f (X, τ) := eq_sub_of_add_eq A2
  have B3 : f (X, Y) = f (X, Y * τ) - f (X * Y, τ) + A.ρ X (f (Y, τ)) := by
    rw [eq_sub_of_add_eq' A3]; abel
  rw [B1, B2, B3, map_sub]
  abel

/-- The norm on the `N`-coinvariants of a refined Tate splitting module is the sum over `N`. -/
theorem tateCoinf_splittingNorm_mk {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {Fm : Formation G} (cf : ClassFormation Fm)
    {old new : NormalLayer G} (T : LayerRefinement old new) [Fintype T.galHom.ker]
    (v : (tateSplittingModule cf new).V) :
    (splittingNormCoinvariantsToInvariants cf T
        (Representation.Coinvariants.mk
          (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ v)).1 =
      ∑ n : T.galHom.ker, (tateSplittingModule cf new).ρ n.1 v := by
  classical
  simp only [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
  erw [QuotientAddGroup.lift_mk']
  simp only [Representation.norm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [LinearMap.sum_apply]
  convert rfl
  rfl

section LocalAbstract

/-- An additive map commutes with an arbitrary `ℤ`-module scalar multiplication. -/
theorem tateCoinf_addHom_smul' {A B : Type*} [AddCommGroup A] [AddCommGroup B] (m : Module ℤ A)
    (f : A →+ B) (r : ℤ) (x : A) :
    f (@HSMul.hSMul ℤ A A (@instHSMul _ _ m.toSMul) r x) = r • f x := by
  cases Subsingleton.elim m (AddCommGroup.toIntModule A); exact f.map_zsmul r x

/-- Iterated `mapDomain` is `mapDomain` of the composite. -/
theorem tateCoinf_mapDomain_mapDomain' {A B C : Type} (f : A → B) (g : B → C)
    (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f z) =
      MonoidAlgebra.mapDomain (g ∘ f) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb,
      MonoidAlgebra.mapDomain_add]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

/-- The fundamental class of a finite Galois extension `L / Kv` for a class formation on the
units of `Kˢ`, read in `H²(Gal(L/Kv), Lˣ)` through `IsSepClosed.lift`. -/
abbrev tateCoinfLocClass {Kv : Type} [Field Kv] (cf : ClassFormation (unitsFormation Kv)) (L : Type)
    [Field L] [Algebra Kv L] [FiniteDimensional Kv L] [IsGalois Kv L] :
    groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[Kv] L) Lˣ) 2 :=
  layerCohomologyEquiv (IsSepClosed.lift : L →ₐ[Kv] SeparableClosure Kv) 2
    (cf.fundamentalClass (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv L)))

/-- The splitting module `V_L` of `tateCoinfLocClass cf L`. -/
abbrev tateCoinfLocV {Kv : Type} [Field Kv] (cf : ClassFormation (unitsFormation Kv)) (L : Type)
    [Field L] [Algebra Kv L] [FiniteDimensional Kv L] [IsGalois Kv L] :
    Rep ℤ (L ≃ₐ[Kv] L) :=
  Rep.splittingModule (Rep.ofMulDistribMulAction (L ≃ₐ[Kv] L) Lˣ) (tateCoinfLocClass cf L)

variable {Kv M L : Type} [Field Kv] [Field M] [Field L] [Algebra Kv M] [Algebra M L]
  [Algebra Kv L] [IsScalarTower Kv M L] [FiniteDimensional Kv M] [FiniteDimensional Kv L]
  [IsGalois Kv M] [IsGalois Kv L] [FiniteDimensional M L]

/-- **Local tateCoinflation** `V_L → V_M` for a tower `Kv ⊆ M ⊆ L` of finite Galois extensions. -/
theorem tateCoinf_exists_localCoinflation (cf : ClassFormation (unitsFormation Kv)) :
    ∃ π : (tateCoinfLocV cf L).V →+ (tateCoinfLocV cf M).V,
      (∀ (g : L ≃ₐ[Kv] L) (x : (tateCoinfLocV cf L).V),
        π ((tateCoinfLocV cf L).ρ g x) = (tateCoinfLocV cf M).ρ (AlgEquiv.restrictNormalHom M g) (π x)) ∧
      Function.Surjective π ∧
      (∀ x, π x = 0 → x ∈ AddSubgroup.closure {z | ∃ n : L ≃ₐ[Kv] L,
        AlgEquiv.restrictNormalHom M n = 1 ∧ ∃ y, z = (tateCoinfLocV cf L).ρ n y - y}) ∧
      (∀ x, (Rep.augmentationι ℤ (M ≃ₐ[Kv] M)).hom
          ((Rep.splittingModuleProj _ (tateCoinfLocClass cf M)).hom (π x)) =
        MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom M)
          ((Rep.augmentationι ℤ (L ≃ₐ[Kv] L)).hom
            ((Rep.splittingModuleProj _ (tateCoinfLocClass cf L)).hom x))) ∧
      (∀ (u : Mˣ) (x : (tateCoinfLocV cf L).V),
        (∑ n : L ≃ₐ[M] L, (tateCoinfLocV cf L).ρ (AlgEquiv.restrictScalars Kv n) x) =
            (Rep.splittingModuleIncl _ (tateCoinfLocClass cf L)).hom
              (Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap M L : M →* L) u))) →
          π x = (Rep.splittingModuleIncl _ (tateCoinfLocClass cf M)).hom
            (Rep.toAdditive.symm (Additive.ofMul u))) ∧
      (∀ u : Mˣ, ∃ x : (tateCoinfLocV cf L).V,
        π x = (Rep.splittingModuleIncl _ (tateCoinfLocClass cf M)).hom
          (Rep.toAdditive.symm (Additive.ofMul u)) ∧
        (∑ n : L ≃ₐ[M] L, (tateCoinfLocV cf L).ρ (AlgEquiv.restrictScalars Kv n) x) =
          (Rep.splittingModuleIncl _ (tateCoinfLocClass cf L)).hom
            (Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap M L : M →* L) u)))) := by
  classical
  let ιL : L →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let ιM : M →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let ιM' : M →ₐ[Kv] SeparableClosure Kv := ιL.comp (IsScalarTower.toAlgHom Kv M L)
  obtain ⟨τ, hτ⟩ := ιM.exists_comp_eq_of_normal ιM'
  let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv M)
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv L)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal,
      fixingOpenNormalSubgroup_toSubgroup ιL, fixingOpenNormalSubgroup_toSubgroup ιM']
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    rintro _ ⟨k, rfl⟩
    exact hg _ ⟨algebraMap M L k, rfl⟩
  let T : LayerRefinement old new :=
    ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eL : new.Gal ≃* (L ≃ₐ[Kv] L) := layerGalEquiv ιL
  let eM : old.Gal ≃* (M ≃ₐ[Kv] M) := layerGalEquiv ιM
  let eM' : old.Gal ≃* (M ≃ₐ[Kv] M) := layerGalEquiv ιM'
  have heM' (γ : old.Gal) : eM' γ = τ⁻¹ * eM γ * τ := by
    change layerGalEquiv ιM' γ = _; rw [← hτ, layerGalEquiv_comp]
  have heM_gal (g : new.Gal) : eM' (T.galHom g) = AlgEquiv.restrictNormalHom M (eL g) := by
    induction g using QuotientGroup.induction_on with | H s =>
    rw [T.galHom_mk]
    change layerGalEquiv ιM' _ = AlgEquiv.restrictNormalHom M (layerGalEquiv ιL s)
    rw [layerGalEquiv_mk, layerGalEquiv_mk]
    ext k
    apply ιM'.injective
    change ιM' ((ιM'.restrictNormalHom s.1) k) =
      ιM' ((AlgEquiv.restrictNormalHom M (ιL.restrictNormalHom s.1)) k)
    rw [AlgHom.restrictNormalHom_commutes]
    change s.1 (ιL (algebraMap M L k)) = ιL (algebraMap M L _)
    rw [← AlgHom.restrictNormalHom_commutes]
    exact congrArg ιL (AlgEquiv.restrictNormal_commutes (ιL.restrictNormalHom s.1) M k).symm
  let RM := Rep.ofMulDistribMulAction (M ≃ₐ[Kv] M) Mˣ
  let cohL : Rep.res eL.symm.toMonoidHom (new.rep (unitsFormation Kv)) ⟶
      Rep.ofMulDistribMulAction (L ≃ₐ[Kv] L) Lˣ := layerCoefficientHom ιL
  let cohM : Rep.res eM.symm.toMonoidHom (old.rep (unitsFormation Kv)) ⟶ RM :=
    layerCoefficientHom ιM
  have hcohL (x : new.rep (unitsFormation Kv)) : cohL.hom x = layerCoefficientEquiv ιL x :=
    layerCoefficientHom_apply ιL x
  have hcohM (x : old.rep (unitsFormation Kv)) : cohM.hom x = layerCoefficientEquiv ιM x :=
    layerCoefficientHom_apply ιM x
  have hρM (a b : M ≃ₐ[Kv] M) (x : RM) : RM.ρ a (RM.ρ b x) = RM.ρ (a * b) x := by
    rw [map_mul]; rfl
  have heMs (g : M ≃ₐ[Kv] M) : eM (eM'.symm g) = τ * g * τ⁻¹ := by
    have h := heM' (eM'.symm g)
    rw [MulEquiv.apply_symm_apply] at h
    calc eM (eM'.symm g) = τ * (τ⁻¹ * eM (eM'.symm g) * τ) * τ⁻¹ := by group
      _ = τ * g * τ⁻¹ := by rw [← h]
  let actτ : Rep.res (MulAut.conj τ).toMonoidHom RM ⟶ RM := Rep.ofHom ⟨RM.ρ τ⁻¹, fun g ↦
    LinearMap.ext fun a ↦ by
      change (RM.ρ τ⁻¹ * RM.ρ (τ * g * τ⁻¹)) a = (RM.ρ g * RM.ρ τ⁻¹) a
      rw [← map_mul, ← map_mul]; congr 2; group⟩
  let eclsM : Rep.res eM'.symm.toMonoidHom (old.rep (unitsFormation Kv)) ⟶ RM :=
    Rep.ofHom ⟨RM.ρ τ⁻¹ ∘ₗ (layerCoefficientEquiv ιM).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      change RM.ρ τ⁻¹ (layerCoefficientEquiv ιM ((old.rep (unitsFormation Kv)).ρ (eM'.symm g) x)) =
        RM.ρ g (RM.ρ τ⁻¹ (layerCoefficientEquiv ιM x))
      rw [layerCoefficientEquiv_ρ]
      change RM.ρ τ⁻¹ (RM.ρ (eM (eM'.symm g)) _) = _
      rw [heMs, hρM, hρM]; congr 2; group⟩
  have hfundM : groupCohomology.map eM'.symm.toMonoidHom eclsM 2 (cf.fundamentalClass old) =
      tateCoinfLocClass cf M := by
    have hsplit : groupCohomology.map eM'.symm.toMonoidHom eclsM 2 =
        groupCohomology.map eM.symm.toMonoidHom cohM 2 ≫
          groupCohomology.map (MulAut.conj τ).toMonoidHom actτ 2 := by
      rw [← groupCohomology.map_comp]
      refine groupCohomology.map_congr ?_ ?_ 2
      · ext g
        change eM'.symm g = eM.symm (τ * g * τ⁻¹)
        rw [← heMs, MulEquiv.symm_apply_apply]
      · ext x
        change RM.ρ τ⁻¹ (layerCoefficientEquiv ιM x) = RM.ρ τ⁻¹ (cohM.hom x)
        rw [hcohM]
    rw [hsplit, ModuleCat.comp_apply]
    change _ = layerCohomologyEquiv ιM 2 _
    rw [layerCohomologyEquiv_apply]
    exact tateCoinf_H2_map_conj RM τ _
  have hbijL : Function.Bijective cohL.hom := by
    rw [show ⇑cohL.hom = ⇑(layerCoefficientEquiv ιL) from funext hcohL]
    exact (layerCoefficientEquiv ιL).bijective
  have hbijM : Function.Bijective eclsM.hom := by
    have hρ : Function.Bijective (RM.ρ τ⁻¹) :=
      ⟨fun x y h ↦ by
        have h' := congrArg (RM.ρ τ) h
        rwa [hρM, hρM, mul_inv_cancel, map_one] at h',
        fun y ↦ ⟨RM.ρ τ y, by rw [hρM, inv_mul_cancel, map_one]; rfl⟩⟩
    exact hρ.comp (layerCoefficientEquiv ιM).bijective
  obtain ⟨ψL, hψL_bij, hψL_inc, hψL_proj⟩ := tateCoinfSplittingEquivOfIso eL.symm
    cohL hbijL (cf.fundamentalClass new) (tateCoinfLocClass cf L)
    (layerCohomologyEquiv_apply ιL 2 _).symm
  obtain ⟨ψM, hψM_bij, hψM_inc, hψM_proj⟩ := tateCoinfSplittingEquivOfIso eM'.symm eclsM hbijM
    (cf.fundamentalClass old) (tateCoinfLocClass cf M) hfundM
  obtain ⟨e_coinv, -, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let ψLe := AddEquiv.ofBijective ψL.hom hψL_bij
  let mkN := Representation.Coinvariants.mk
    (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  let π : (tateCoinfLocV cf L).V →+ (tateCoinfLocV cf M).V :=
    { toFun := fun x ↦ ψM.hom (e_coinv (mkN (ψLe.symm x)))
      map_zero' := by rw [map_zero, map_zero, map_zero, map_zero]
      map_add' := fun a b ↦ by rw [map_add, map_add, map_add, map_add] }
  have hπ_def (x : (tateCoinfLocV cf L).V) : π x = ψM.hom (e_coinv (mkN (ψLe.symm x))) := rfl
  have hψL_comm (h : new.Gal) (v : (tateSplittingModule cf new).V) :
      ψL.hom ((tateSplittingModule cf new).ρ h v) = (tateCoinfLocV cf L).ρ (eL h) (ψL.hom v) :=
    Rep.hom_comm_apply ψL h v
  have hψM_comm (h : old.Gal) (v : (tateSplittingModule cf old).V) :
      ψM.hom ((tateSplittingModule cf old).ρ h v) = (tateCoinfLocV cf M).ρ (eM' h) (ψM.hom v) :=
    Rep.hom_comm_apply ψM h v
  have hψLi (g : L ≃ₐ[Kv] L) (x : (tateCoinfLocV cf L).V) :
      ψLe.symm ((tateCoinfLocV cf L).ρ g x) = (tateSplittingModule cf new).ρ (eL.symm g) (ψLe.symm x) := by
    apply ψLe.injective
    rw [AddEquiv.apply_symm_apply]
    change _ = ψL.hom _
    rw [hψL_comm, MulEquiv.apply_symm_apply]
    exact congrArg _ (ψLe.apply_symm_apply x).symm
  have hM := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιM
  have hL := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιL
  have hlev (a : old.rep (unitsFormation Kv)) :
      layerCoefficientEquiv ιL ((T.repHom (unitsFormation Kv)).hom a) =
        Additive.ofMul (Units.map (algebraMap M L : M →* L) (Rep.toAdditive (eclsM.hom a)).toMul) := by
    obtain ⟨y, rfl⟩ := (unitsLevelEquiv ιM hM).surjective a
    have hy : eclsM.hom (unitsLevelEquiv ιM hM y) = RM.ρ τ⁻¹ y := by
      change RM.ρ τ⁻¹ (layerCoefficientEquiv ιM (unitsLevelEquiv ιM hM y)) = _
      rw [layerCoefficientEquiv_unitsLevelEquiv]
    rw [hy]
    have hT : (T.repHom (unitsFormation Kv)).hom (unitsLevelEquiv ιM hM y) =
        unitsLevelEquiv ιL hL (Additive.ofMul (Units.map (algebraMap M L : M →* L)
          (Rep.toAdditive (RM.ρ τ⁻¹ y)).toMul)) := by
      apply Subtype.ext
      rw [T.repHom_hom_apply_coe, unitsLevelEquiv_apply_coe, unitsLevelEquiv_apply_coe]
      congr 2
      apply Units.ext
      change ιM (y.toMul : M) = ιL (algebraMap M L ((τ⁻¹ • y.toMul : Mˣ) : M))
      rw [show ιL (algebraMap M L ((τ⁻¹ • y.toMul : Mˣ) : M)) =
        ιM (τ ((τ⁻¹ • y.toMul : Mˣ) : M)) from (DFunLike.congr_fun hτ _).symm]
      change ιM (y.toMul : M) = ιM (τ (τ⁻¹ (y.toMul : M)))
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [hT, layerCoefficientEquiv_unitsLevelEquiv]
  have hinc (a : old.rep (unitsFormation Kv)) :
      ψL.hom ((tateSplittingIncl cf new).hom ((T.repHom (unitsFormation Kv)).hom a)) =
        (Rep.splittingModuleIncl _ (tateCoinfLocClass cf L)).hom (Additive.ofMul
          (Units.map (algebraMap M L : M →* L) (Rep.toAdditive (eclsM.hom a)).toMul)) := by
    change ψL.hom ((Rep.splittingModuleIncl _ _).hom _) = _
    rw [hψL_inc, hcohL, hlev]; rfl
  have hres1 (σ : L ≃ₐ[M] L) :
      AlgEquiv.restrictNormalHom M (AlgEquiv.restrictScalars Kv σ) = 1 := by
    ext k; apply (algebraMap M L).injective
    rw [AlgEquiv.one_apply, ← σ.commutes k]
    exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars Kv σ) M k
  let i : (L ≃ₐ[M] L) → T.galHom.ker := fun σ ↦ ⟨eL.symm (AlgEquiv.restrictScalars Kv σ), by
    rw [MonoidHom.mem_ker]; apply eM'.injective
    rw [heM_gal, MulEquiv.apply_symm_apply, hres1, map_one]⟩
  have hi : Function.Bijective i := by
    refine ⟨fun σ τ' h ↦ AlgEquiv.restrictScalars_injective Kv
      (eL.symm.injective (congrArg Subtype.val h)), fun n ↦ ?_⟩
    have hn : AlgEquiv.restrictNormalHom M (eL n.1) = 1 := by
      rw [← heM_gal, MonoidHom.mem_ker.1 n.2, map_one]
    have hfix (k : M) : eL n.1 (algebraMap M L k) = algebraMap M L k := by
      rw [← AlgEquiv.restrictNormal_commutes]
      exact congrArg (algebraMap M L) (DFunLike.congr_fun hn k)
    refine ⟨AlgEquiv.ofRingEquiv (f := (eL n.1).toRingEquiv) hfix, Subtype.ext ?_⟩
    change eL.symm _ = n.1
    rw [MulEquiv.symm_apply_eq]; ext y; rfl
  have hsumψ (v : (tateSplittingModule cf new).V) :
      (∑ σ : L ≃ₐ[M] L, (tateCoinfLocV cf L).ρ (AlgEquiv.restrictScalars Kv σ) (ψL.hom v)) =
        ψL.hom (∑ n : T.galHom.ker, (tateSplittingModule cf new).ρ n.1 v) := by
    rw [map_sum]
    simp_rw [hψL_comm]
    exact Fintype.sum_bijective i hi _ _ (fun σ ↦ by
      change _ = (tateCoinfLocV cf L).ρ (eL (eL.symm _)) _
      rw [MulEquiv.apply_symm_apply])
  refine ⟨π, fun g x ↦ ?_, fun z ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun u x hx ↦ ?_, fun u ↦ ?_⟩
  · rw [hπ_def, hπ_def, hψLi, he₂, hψM_comm, heM_gal, MulEquiv.apply_symm_apply]
  · obtain ⟨w, rfl⟩ := hψM_bij.2 z
    obtain ⟨c, rfl⟩ := e_coinv.surjective w
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
    exact ⟨ψLe v, by rw [hπ_def, AddEquiv.symm_apply_apply]⟩
  · have h1 : mkN (ψLe.symm x) = 0 := e_coinv.injective (by
      rw [map_zero]; refine hψM_bij.1 ?_; rw [map_zero]; exact hx)
    have h2 := (Representation.Coinvariants.mk_eq_zero _).1 h1
    have hx' : x = ψLe (ψLe.symm x) := (ψLe.apply_symm_apply x).symm
    rw [hx']
    refine Submodule.span_induction
      (p := fun y _ ↦ ψLe y ∈ AddSubgroup.closure _) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨⟨n, y⟩, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨eL n.1, ?_, ψLe y, ?_⟩
      · rw [← heM_gal, MonoidHom.mem_ker.1 n.2, map_one]
      · rw [map_sub ψLe]
        change ψL.hom ((tateSplittingModule cf new).ρ n.1 y) - ψL.hom y = _
        rw [hψL_comm]; rfl
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro r a _ ha
      convert AddSubgroup.zsmul_mem _ ha r using 1
      exact tateCoinf_addHom_smul' _ ψLe.toAddMonoidHom r a
  · set v := ψLe.symm x with hv
    have hx' : x = ψL.hom v := (ψLe.apply_symm_apply x).symm
    rw [hπ_def, hψM_proj, tateCoinf_augIdealMap_apply, hx', hψL_proj, tateCoinf_augIdealMap_apply]
    erw [he₄]
    have hmdl (z : MonoidAlgebra ℤ new.Gal) :
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom z = MonoidAlgebra.mapDomain T.galHom z := rfl
    rw [hmdl, tateCoinf_mapDomain_mapDomain', tateCoinf_mapDomain_mapDomain']
    congr 1
    · funext g
      exact heM_gal g
    · erw [ψLe.symm_apply_apply]; rfl
  · obtain ⟨a, ha⟩ := hbijM.2 (Rep.toAdditive.symm (Additive.ofMul u))
    set v := ψLe.symm x with hv
    have hψv : ψL.hom v = x := ψLe.apply_symm_apply _
    have hnorm : (splittingNormCoinvariantsToInvariants cf T (mkN v)).1 =
        (tateSplittingIncl cf new).hom ((T.repHom (unitsFormation Kv)).hom a) := by
      rw [tateCoinf_splittingNorm_mk]
      apply ψLe.injective
      change ψL.hom _ = ψL.hom _
      rw [← hsumψ, hinc, hψv, hx, ha]; rfl
    rw [hπ_def, he₃ a (mkN v) hnorm]
    change ψM.hom ((Rep.splittingModuleIncl _ _).hom a) = _
    rw [hψM_inc, ha]
  · obtain ⟨a, ha⟩ := hbijM.2 (Rep.toAdditive.symm (Additive.ofMul u))
    have hmem : (tateSplittingIncl cf new).hom ((T.repHom (unitsFormation Kv)).hom a) ∈
        (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.invariants := by
      refine (Representation.mem_invariants _ _).2 fun n ↦ ?_
      change (tateSplittingModule cf new).ρ n.1 _ = _
      rw [← Rep.hom_comm_apply, ← Rep.hom_comm_apply (T.repHom (unitsFormation Kv))]
      change (tateSplittingIncl cf new).hom ((T.repHom _).hom
        ((old.rep (unitsFormation Kv)).ρ (T.galHom n.1) a)) = _
      rw [MonoidHom.mem_ker.1 n.2, map_one]; rfl
    obtain ⟨w, hw⟩ := (splittingNormCoinvariantsToInvariants_bijective cf T).2 ⟨_, hmem⟩
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ w
    have hw' := congrArg Subtype.val hw
    refine ⟨ψL.hom v, ?_, ?_⟩
    · rw [hπ_def]
      erw [ψLe.symm_apply_apply]
      rw [he₃ a _ hw']
      change ψM.hom ((Rep.splittingModuleIncl _ _).hom a) = _
      rw [hψM_inc, ha]
    · rw [hsumψ, ← tateCoinf_splittingNorm_mk]
      erw [hw']
      rw [hinc, ha]; rfl

end LocalAbstract

end Lib.BrumerStark.RitterWeiss
