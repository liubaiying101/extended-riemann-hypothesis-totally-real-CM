module

public import Lib.General.Groups.RationalGL2.CochainsBaseChange
public import Lib.General.Groups.RationalGL2.MatrixCoordRing
import Mathlib.Tactic.Lemma

/-!
# Helper part 4 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

lemma gl2CohomologyBaseChangeMap_zero_tmul {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (V : GL2Mod R) (s : S) (v : gl2Fixed R V) :
    ((TauCeti.Comodule.Cohomology.cohomologyZeroIso S (OGL2 S) (gl2BaseChange S V)).hom.hom
      (gl2CohomologyBaseChangeMap S V 0
        (s ⊗ₜ[R] (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).inv.hom v))).1 =
      s ⊗ₜ[R] v.1 := by
  let _ : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S
  let C := TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V
  let D := TauCeti.Comodule.Cohomology.cochainComplex S (OGL2 S) (gl2BaseChange S V)
  let z := TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (v.1 : V)
    (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule v.2)
  have hpi : (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).inv.hom v =
      (C.homologyπ 0).hom z :=
    (TauCeti.Comodule.Cohomology.homologyπ_cocyclesMk_zero (R := R) (H := OGL2 R) (M := V) v).symm
  rw [hpi]
  let _ : Module R (D.homology 0) := Module.compHom (D.homology 0) (algebraMap R S)
  let _ : IsScalarTower R S (D.homology 0) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let ψ : (S ⊗[R] V) →ₗ[S] gl2BaseChange S V :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : ∀ n : ℕ, (S ⊗[R] C.X n) →ₗ[S] D.X n := fun n ↦
    cochainsCorestrictMap S (H₁ := S ⊗[R] OGL2 R) (H₂ := OGL2 S)
      (ogl2BaseChangeIso (R := R) S).hom.hom ψ n ∘ₗ
      (cochainsBaseChangeEquiv S (OGL2 R) V n).toLinearMap
  have hφ0 : φ 0 ((1 : S) ⊗ₜ[R] (C.iCycles 0).hom z) = (1 : S) ⊗ₜ[R] v.1 := by
    simp only [φ, cochainsBaseChangeEquiv, cochainsCorestrictMap, ψ]
    erw [TauCeti.Comodule.Cohomology.iCycles_cocyclesMk]
    rfl
  dsimp only [gl2CohomologyBaseChangeMap, homologyBaseChangeOfCochains]
  rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
  have hsc : ∀ (u : S ⊗[R] C.X 0), (C.d 0 1).hom.baseChange S u = 0 →
      (D.d 0 1).hom (φ 0 u) = 0 := fun u hu ↦ by
    have hcomm : (D.d 0 1).hom ∘ₗ φ 0 = φ 1 ∘ₗ (C.d 0 1).hom.baseChange S := by
      refine LinearMap.ext fun v₀ ↦ ?_
      dsimp only [φ]
      simp only [LinearMap.comp_apply]
      rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ,
        TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
      change TauCeti.Comodule.Cohomology.d S (OGL2 S) (gl2BaseChange S V) 0
          (cochainsCorestrictMap S (ogl2BaseChangeIso (R := R) S).hom.hom ψ 0
            (cochainsBaseChangeEquiv S (OGL2 R) V 0 v₀)) = _
      have h1 := LinearMap.congr_fun (d_comp_cochainsCorestrictMap S
          (ogl2BaseChangeIso (R := R) S).hom.hom ψ (fun _ ↦ rfl) 0)
        (cochainsBaseChangeEquiv S (OGL2 R) V 0 v₀)
      have h2 := LinearMap.congr_fun (d_comp_cochainsBaseChangeEquiv S (OGL2 R) V 0) v₀
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1]
      erw [h2]
      rfl
    simpa [hu] using LinearMap.congr_fun hcomm u
  have h0 : ∀ w : C.cycles 0, (C.d 0 1).hom ((C.iCycles 0).hom w) = 0 := fun w ↦ by
    have h := congr(ModuleCat.Hom.hom $(C.iCycles_d 0 1) w)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    exact h
  have h0' : ∀ w : C.cycles 0,
      (C.d 0 1).hom.baseChange S ((1 : S) ⊗ₜ[R] (C.iCycles 0).hom w) = 0 := fun w ↦ by
    rw [LinearMap.baseChange_tmul, h0 w, TensorProduct.tmul_zero]
  let mkCyc : C.cycles 0 → D.cycles 0 := fun w ↦
    D.cyclesMk (φ 0 (1 ⊗ₜ[R] (C.iCycles 0).hom w)) 1 (by simp) (hsc _ (h0' w))
  have hmk : ∀ w : C.cycles 0, (D.iCycles 0).hom (mkCyc w) =
      φ 0 (1 ⊗ₜ[R] (C.iCycles 0).hom w) := fun w ↦ D.i_cyclesMk _ 1 (by simp) _
  let cycMap : C.cycles 0 →ₗ[R] D.homology 0 :=
    { toFun := fun w ↦ (D.homologyπ 0).hom (mkCyc w)
      map_add' := fun w₁ w₂ ↦ by
        rw [← map_add]; congr 1
        apply (ModuleCat.mono_iff_injective (D.iCycles 0)).mp inferInstance
        change (D.iCycles 0).hom (mkCyc (w₁ + w₂)) = (D.iCycles 0).hom (mkCyc w₁ + mkCyc w₂)
        rw [map_add, hmk, hmk, hmk, map_add, TensorProduct.tmul_add, map_add]
      map_smul' := fun r w ↦ by
        change (D.homologyπ 0).hom (mkCyc (r • w)) =
          algebraMap R S r • (D.homologyπ 0).hom (mkCyc w)
        rw [← map_smul]; congr 1
        apply (ModuleCat.mono_iff_injective (D.iCycles 0)).mp inferInstance
        change (D.iCycles 0).hom (mkCyc (r • w)) =
          (D.iCycles 0).hom (algebraMap R S r • mkCyc w)
        rw [map_smul, hmk, hmk, map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
          ← smul_eq_mul, ← TensorProduct.smul_tmul' (algebraMap R S r) 1, map_smul] }
  have hk : C.toCycles ((ComplexShape.up ℕ).prev 0) 0 ≫ ModuleCat.ofHom cycMap = 0 := by
    apply ModuleCat.hom_ext
    ext x
    change cycMap ((C.toCycles ((ComplexShape.up ℕ).prev 0) 0).hom x) = 0
    have hzero : (C.iCycles 0).hom ((C.toCycles ((ComplexShape.up ℕ).prev 0) 0).hom x) = 0 := by
      have h := congr(ModuleCat.Hom.hom $(C.toCycles_i ((ComplexShape.up ℕ).prev 0) 0) x)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, C.shape _ 0 (by simp),
        ModuleCat.hom_zero, LinearMap.zero_apply] at h
      exact h
    have hcyc : (C.toCycles ((ComplexShape.up ℕ).prev 0) 0).hom x = 0 :=
      (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance (by simpa using hzero)
    rw [hcyc, map_zero]
  have hdesc : ((C.sc 0).descHomology (ModuleCat.ofHom cycMap) hk).hom ((C.homologyπ 0).hom z) =
      (D.homologyπ 0).hom (D.cyclesMk (φ 0 ((1 : S) ⊗ₜ[R] (C.iCycles 0).hom z)) 1 (by simp)
        (hsc _ (h0' z))) := by
    erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.π_descHomology]; rfl
  change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso S (OGL2 S) (gl2BaseChange S V)).hom.hom
    (s • (((C.sc 0).descHomology (ModuleCat.ofHom cycMap) hk).hom ((C.homologyπ 0).hom z)))).1 = _
  rw [LinearMap.map_smul, hdesc]
  erw [Submodule.coe_smul, TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ,
    D.i_cyclesMk, hφ0]
  exact TensorProduct.smul_tmul' s 1 v.1 |>.trans (by rw [smul_eq_mul, mul_one])

lemma infinite_of_isAlgClosed (K : Type) [Field K] [IsAlgClosed K] : Infinite K := by
  refine ⟨fun hfin ↦ ?_⟩
  have : Fintype K := Fintype.ofFinite K
  let P : Polynomial K := (∏ a : K, (Polynomial.X - Polynomial.C a)) + 1
  have hdeg0 : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_prod _ _ fun a _ ↦ Polynomial.X_sub_C_ne_zero a]
    simp
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hdegP : P.natDegree = Fintype.card K := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg0
    · rw [Polynomial.natDegree_one, hdeg0]; exact Nat.zero_lt_of_lt hcard
  have hne0 : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hne0
  have hprod : (∏ a : K, (Polynomial.X - Polynomial.C a)).eval r = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have h1 : (1 : K) = 0 := by simp [P, hprod] at hr
  exact one_ne_zero h1

end DonkinFFTHelper

end RationalGL2
