module

public import Lib.General.Groups.RationalGL2.RationalModules
import Mathlib.Tactic.Lemma

/-!
# Cochain-level base change maps for rational `GL₂` and `B` cohomology

This module constructs the canonical `S`-linear cochain equivalences and induced homology
base-change maps:
* `cochainsBaseChangeEquiv : S ⊗[R] Cⁿ(H, M) ≃ₗ[S] Cⁿ(S ⊗[R] H, S ⊗[R] M)`
* `cochainsCorestrictMap : Cⁿ(H₁, M₁) →ₗ[S] Cⁿ(H₂, M₂)`
* `homologyBaseChangeOfCochains : S ⊗[R] Hⁱ(C) →ₗ[S] Hⁱ(D)`
* `gl2CohomologyBaseChangeMap : S ⊗[R] Hⁱ(GL₂, V) →ₗ[S] Hⁱ(GL₂_S, V_S)`
* `borelCohomologyBaseChangeMap : S ⊗[R] Hⁱ(B, M) →ₗ[S] Hⁱ(B_S, M_S)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section CochainBaseChange

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Degreewise linear equivalence `S ⊗[R] Cⁿ(H, M) ≃ₗ[S] Cⁿ(S ⊗[R] H, S ⊗[R] M)` on Hochschild
cochains for any bialgebra `H` over `R`. -/
noncomputable def cochainsBaseChangeEquiv
    (H : Type u) [Ring H] [Bialgebra R H]
    (M : Type u) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M] :
    (n : ℕ) →
      letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) :=
        TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S
      (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R H M n) ≃ₗ[S]
        TauCeti.Comodule.Cohomology.cochains S (S ⊗[R] H) (S ⊗[R] M) n
  | 0 => LinearEquiv.refl S (S ⊗[R] M)
  | n + 1 =>
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S
      (TauCeti.Comodule.Cohomology.cochains R H M n) H).trans
      (TensorProduct.congr (cochainsBaseChangeEquiv H M n) (LinearEquiv.refl S (S ⊗[R] H)))

/-- Cochain map `Cⁿ(H₁, M₁) →ₗ[S] Cⁿ(H₂, M₂)` induced by a bialgebra hom `φ : H₁ →ₐc[S] H₂` and a
linear map `ψ : M₁ →ₗ[S] M₂` intertwining the coactions. -/
noncomputable def cochainsCorestrictMap
    {H₁ H₂ : Type u} [Ring H₁] [Bialgebra S H₁] [Ring H₂] [Bialgebra S H₂]
    (φ : H₁ →ₐc[S] H₂)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module S M₁] [TauCeti.Comodule S H₁ M₁]
    [AddCommGroup M₂] [Module S M₂] [TauCeti.Comodule S H₂ M₂]
    (ψ : M₁ →ₗ[S] M₂) :
    (n : ℕ) →
      TauCeti.Comodule.Cohomology.cochains S H₁ M₁ n →ₗ[S]
        TauCeti.Comodule.Cohomology.cochains S H₂ M₂ n
  | 0 => ψ
  | n + 1 => TensorProduct.map (cochainsCorestrictMap φ ψ n) φ.toLinearMap

private lemma cochainsBaseChangeEquiv_tmul_succ
    (H : Type u) [Ring H] [Bialgebra R H]
    (M : Type u) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M]
    (n : ℕ) (s : S) (x : TauCeti.Comodule.Cohomology.cochains R H M n) (h : H) :
    letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) :=
      TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S
    cochainsBaseChangeEquiv S H M (n + 1) (s ⊗ₜ[R] (x ⊗ₜ[R] h)) =
      (cochainsBaseChangeEquiv S H M n (s ⊗ₜ[R] x) ⊗ₜ[S] (1 ⊗ₜ[R] h) :
        TauCeti.Comodule.Cohomology.cochains S (S ⊗[R] H) (S ⊗[R] M) (n + 1)) := by
  simp [cochainsBaseChangeEquiv]

private lemma baseChange_lhom_ext {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module S B] {f g : (S ⊗[R] A) →ₗ[S] B}
    (h : ∀ (s : S) (a : A), f (s ⊗ₜ[R] a) = g (s ⊗ₜ[R] a)) : f = g := by
  let _ : Module R B := Module.compHom B (algebraMap R S)
  let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext h

/-- `cochainsBaseChangeEquiv` intertwines `S ⊗[R] d` with the Hochschild differential over `S`. -/
theorem d_comp_cochainsBaseChangeEquiv
    (H : Type u) [CommRing H] [Bialgebra R H]
    (M : Type u) [AddCommGroup M] [Module R M] [TauCeti.Comodule R H M] (n : ℕ) :
    letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) :=
      TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S
    TauCeti.Comodule.Cohomology.d S (S ⊗[R] H) (S ⊗[R] M) n ∘ₗ
        (cochainsBaseChangeEquiv S H M n).toLinearMap =
      (cochainsBaseChangeEquiv S H M (n + 1)).toLinearMap ∘ₗ
        (TauCeti.Comodule.Cohomology.d R H M n).baseChange S := by
  let _ : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) :=
    TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S
  induction n with
  | zero =>
    refine baseChange_lhom_ext S fun s m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cochainsBaseChangeEquiv,
      LinearEquiv.refl_apply, LinearMap.baseChange_tmul]
    rw [TauCeti.Comodule.Cohomology.d_zero_apply, TauCeti.Comodule.Cohomology.d_zero_apply,
      TensorProduct.tmul_sub, map_sub]
    simp only [TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul,
      LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    have h1 : ((1 : S) ⊗ₜ[R] (1 : H)) = (1 : S ⊗[R] H) := rfl
    rw [h1]
    congr 1
    generalize TauCeti.Comodule.coact (R := R) (C := H) m = z
    induction z using TensorProduct.inductionOn with
    | tmul m' h =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, map_add, map_add, ← ha, ← hb]
  | succ n ih =>
    refine baseChange_lhom_ext S fun s z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at ha hb ⊢
      rw [ha, hb]
    | tmul x h =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
      rw [cochainsBaseChangeEquiv_tmul_succ, TauCeti.Comodule.Cohomology.d_succ_tmul,
        TauCeti.Comodule.Cohomology.d_succ_tmul]
      have hih : TauCeti.Comodule.Cohomology.d S (S ⊗[R] H) (S ⊗[R] M) n
          (cochainsBaseChangeEquiv S H M n (s ⊗ₜ[R] x)) =
          cochainsBaseChangeEquiv S H M (n + 1)
            (s ⊗ₜ[R] TauCeti.Comodule.Cohomology.d R H M n x) := by
        simpa [LinearMap.comp_apply, LinearMap.baseChange_tmul] using
          LinearMap.congr_fun ih (s ⊗ₜ[R] x)
      rw [hih, TensorProduct.tmul_add, map_add, cochainsBaseChangeEquiv_tmul_succ]
      congr 1
      set w : TauCeti.Comodule.Cohomology.cochains R H M (n + 2) :=
        (TensorProduct.assoc R (TauCeti.Comodule.Cohomology.cochains R H M n) H H).symm
          (x ⊗ₜ[R] Coalgebra.comul (R := R) h) -
          (x ⊗ₜ[R] (1 : H)) ⊗ₜ[R] h - (x ⊗ₜ[R] h) ⊗ₜ[R] (1 : H)
      have hsmul : s ⊗ₜ[R] (((-1 : R) ^ (n + 1)) • w) =
          ((-1 : S) ^ (n + 1)) • (s ⊗ₜ[R] w) := by
        calc s ⊗ₜ[R] (((-1 : R) ^ (n + 1)) • w)
            = (((-1 : R) ^ (n + 1)) • s) ⊗ₜ[R] w := (TensorProduct.smul_tmul _ s w).symm
          _ = (((-1 : S) ^ (n + 1)) • s) ⊗ₜ[R] w := by simp [Algebra.smul_def]
          _ = ((-1 : S) ^ (n + 1)) • (s ⊗ₜ[R] w) := rfl
      rw [hsmul, map_smul]
      congr 1
      dsimp only [w]
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub, map_sub, map_sub,
        cochainsBaseChangeEquiv_tmul_succ, cochainsBaseChangeEquiv_tmul_succ,
        cochainsBaseChangeEquiv_tmul_succ]
      have h1 : ((1 : S) ⊗ₜ[R] (1 : H)) = (1 : S ⊗[R] H) := rfl
      rw [h1]
      congr 2
      have hcomul : Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] h) =
          TensorProduct.AlgebraTensorModule.distribBaseChange R S H H
            ((1 : S) ⊗ₜ[R] Coalgebra.comul (R := R) h) := by
        simpa using TauCeti.Coalgebra.baseChange_comul_tmul (R := R) (A := S) (H := H) 1 h
      rw [hcomul]
      generalize Coalgebra.comul (R := R) h = u
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
        simp [cochainsBaseChangeEquiv]
      | add p q hp hq =>
        rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add,
          map_add, TensorProduct.tmul_add, map_add, hp, hq]

/-- `cochainsCorestrictMap` commutes with the Hochschild differential whenever `ψ` intertwines the
coactions along `φ`. -/
theorem d_comp_cochainsCorestrictMap
    {H₁ H₂ : Type u} [Ring H₁] [Bialgebra S H₁] [Ring H₂] [Bialgebra S H₂]
    (φ : H₁ →ₐc[S] H₂)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module S M₁] [TauCeti.Comodule S H₁ M₁]
    [AddCommGroup M₂] [Module S M₂] [TauCeti.Comodule S H₂ M₂]
    (ψ : M₁ →ₗ[S] M₂)
    (hψ : ∀ m : M₁, TauCeti.Comodule.coact (R := S) (C := H₂) (ψ m) =
      TensorProduct.map ψ φ.toLinearMap (TauCeti.Comodule.coact (R := S) (C := H₁) m))
    (n : ℕ) :
    TauCeti.Comodule.Cohomology.d S H₂ M₂ n ∘ₗ cochainsCorestrictMap S φ ψ n =
      cochainsCorestrictMap S φ ψ (n + 1) ∘ₗ TauCeti.Comodule.Cohomology.d S H₁ M₁ n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun m ↦ ?_
    change TauCeti.Comodule.Cohomology.d S H₂ M₂ 0 (ψ m) =
      TensorProduct.map ψ φ.toLinearMap (TauCeti.Comodule.Cohomology.d S H₁ M₁ 0 m)
    rw [TauCeti.Comodule.Cohomology.d_zero_apply, TauCeti.Comodule.Cohomology.d_zero_apply,
      map_sub, TensorProduct.map_tmul]
    have h1 : φ.toLinearMap (1 : H₁) = (1 : H₂) := map_one φ
    rw [h1, hψ]
  | succ n ih =>
    refine TensorProduct.ext' fun x h ↦ ?_
    change TauCeti.Comodule.Cohomology.d S H₂ M₂ (n + 1) (cochainsCorestrictMap S φ ψ n x ⊗ₜ[S] φ h) =
      TensorProduct.map (cochainsCorestrictMap S φ ψ (n + 1)) φ.toLinearMap
        (TauCeti.Comodule.Cohomology.d S H₁ M₁ (n + 1) (x ⊗ₜ[S] h))
    rw [TauCeti.Comodule.Cohomology.d_succ_tmul, TauCeti.Comodule.Cohomology.d_succ_tmul,
      map_add, map_smul, map_sub, map_sub]
    have hih : TauCeti.Comodule.Cohomology.d S H₂ M₂ n (cochainsCorestrictMap S φ ψ n x) =
        cochainsCorestrictMap S φ ψ (n + 1) (TauCeti.Comodule.Cohomology.d S H₁ M₁ n x) :=
      LinearMap.congr_fun ih x
    rw [hih, TensorProduct.map_tmul]
    simp only [cochainsCorestrictMap, TensorProduct.map_tmul]
    have h1 : φ.toLinearMap (1 : H₁) = (1 : H₂) := map_one φ
    have hh : φ.toLinearMap h = φ h := rfl
    rw [h1, hh]
    congr 2
    congr 2
    have hcomul : Coalgebra.comul (R := S) (φ h) =
        TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := S) h) :=
      (LinearMap.congr_fun φ.toCoalgHom.map_comp_comul h).symm
    rw [hcomul]
    generalize Coalgebra.comul (R := S) h = z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add s t hs ht =>
      rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
        hs, ht]

private lemma d_eqToHom {C : CochainComplex (ModuleCat.{u} R) ℕ} {p k m : ℕ} (h : p = k)
    (x : C.X p) : (C.d p m).hom x = (C.d k m).hom ((eqToHom (congrArg C.X h)).hom x) := by
  subst h
  rfl

/-- Helper turning a family of `S`-linear cochain maps `S ⊗[R] Cⁿ →ₗ[S] Dⁿ` into an `S`-linear map
`S ⊗[R] Hⁱ(C) →ₗ[S] Hⁱ(D)`. -/
noncomputable def homologyBaseChangeOfCochains
    {C : CochainComplex (ModuleCat.{u} R) ℕ} {D : CochainComplex (ModuleCat.{u} S) ℕ}
    (φ : ∀ n : ℕ, (S ⊗[R] C.X n) →ₗ[S] D.X n)
    (hφ : ∀ n : ℕ, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange S)
    (i : ℕ) : (S ⊗[R] C.homology i) →ₗ[S] D.homology i := by
  letI : Module R (D.homology i) := Module.compHom (D.homology i) (algebraMap R S)
  letI : IsScalarTower R S (D.homology i) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let mkCycle : C.cycles i → D.cycles i := fun z ↦
    D.cyclesMk (φ i (1 ⊗ₜ[R] (C.iCycles i).hom z)) (i + 1) (by simp) (by
      have hz : (C.d i (i + 1)).hom ((C.iCycles i).hom z) = 0 := by
        have h := congr(ModuleCat.Hom.hom $(C.iCycles_d i (i + 1)) z)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at h
        exact h
      have h := LinearMap.congr_fun (hφ i) (1 ⊗ₜ[R] (C.iCycles i).hom z)
      simpa [hz] using h)
  have hmk : ∀ z : C.cycles i, (D.iCycles i).hom (mkCycle z) =
      φ i (1 ⊗ₜ[R] (C.iCycles i).hom z) := fun z ↦
    D.i_cyclesMk _ (i + 1) (by simp) _
  let cycMap : C.cycles i →ₗ[R] D.homology i :=
    { toFun := fun z ↦ (D.homologyπ i).hom (mkCycle z)
      map_add' := fun z₁ z₂ ↦ by
        rw [← map_add]
        congr 1
        apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
        change (D.iCycles i).hom (mkCycle (z₁ + z₂)) = (D.iCycles i).hom (mkCycle z₁ + mkCycle z₂)
        rw [map_add, hmk, hmk, hmk, map_add, TensorProduct.tmul_add, map_add]
      map_smul' := fun r z ↦ by
        change (D.homologyπ i).hom (mkCycle (r • z)) =
          algebraMap R S r • (D.homologyπ i).hom (mkCycle z)
        rw [← map_smul]
        congr 1
        apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
        change (D.iCycles i).hom (mkCycle (r • z)) =
          (D.iCycles i).hom (algebraMap R S r • mkCycle z)
        rw [map_smul, hmk, hmk, map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
          ← smul_eq_mul, ← TensorProduct.smul_tmul' (algebraMap R S r) (1 : S), map_smul] }
  let homMap : C.homology i →ₗ[R] D.homology i :=
    ((C.sc i).descHomology (ModuleCat.ofHom cycMap) (by
      apply ModuleCat.hom_ext
      ext x
      change cycMap ((C.toCycles ((ComplexShape.up ℕ).prev i) i).hom x) = 0
      cases i with
      | zero =>
        have hzero : (C.iCycles 0).hom ((C.toCycles ((ComplexShape.up ℕ).prev 0) 0).hom x) = 0 := by
          have h := congr(ModuleCat.Hom.hom $(C.toCycles_i ((ComplexShape.up ℕ).prev 0) 0) x)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, C.shape _ 0 (by simp),
            ModuleCat.hom_zero, LinearMap.zero_apply] at h
          exact h
        have hcyc : (C.toCycles ((ComplexShape.up ℕ).prev 0) 0).hom x = 0 :=
          (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
            (by change (C.iCycles 0).hom _ = (C.iCycles 0).hom 0; rw [map_zero]; exact hzero)
        rw [hcyc, map_zero]
      | succ k =>
        have hprev : (ComplexShape.up ℕ).prev (k + 1) = k := by simp
        let x' : C.X k := (eqToHom (congrArg C.X hprev)).hom x
        have hval : (C.iCycles (k + 1)).hom
            ((C.toCycles ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom x) =
            (C.d k (k + 1)).hom x' := by
          have h1 := congr(ModuleCat.Hom.hom
            $(C.toCycles_i ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)) x)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
          exact h1.trans (d_eqToHom hprev x)
        have hbd : mkCycle ((C.toCycles ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom x) =
            (D.toCycles k (k + 1)).hom (φ k (1 ⊗ₜ[R] x')) := by
          apply (ModuleCat.mono_iff_injective (D.iCycles (k + 1))).mp inferInstance
          change (D.iCycles (k + 1)).hom (mkCycle _) = (D.iCycles (k + 1)).hom _
          have h2 := congr(ModuleCat.Hom.hom $(D.toCycles_i k (k + 1)) (φ k (1 ⊗ₜ[R] x')))
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
          have h3 := LinearMap.congr_fun (hφ k) (1 ⊗ₜ[R] x')
          simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at h3
          rw [hmk, hval]
          exact (h3.symm.trans h2.symm)
        change (D.homologyπ (k + 1)).hom (mkCycle _) = 0
        rw [hbd]
        have h4 := congr(ModuleCat.Hom.hom $(D.toCycles_comp_homologyπ k (k + 1)) (φ k (1 ⊗ₜ[R] x')))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at h4
        exact h4)).hom
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ s • homMap
      map_add' := fun s₁ s₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun r s ↦ by
        ext x
        simp only [LinearMap.smul_apply, RingHom.id_apply, Algebra.smul_def, mul_smul]
        rfl }

/-- Canonical `S`-linear base-change map `S ⊗[R] Hⁱ(GL₂, V) →ₗ[S] Hⁱ(GL₂_S, V_S)`. -/
noncomputable def gl2CohomologyBaseChangeMap (V : GL2Mod R) (i : ℕ) :
    (S ⊗[R] gl2Cohomology R V i) →ₗ[S] gl2Cohomology S (gl2BaseChange S V) i :=
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S
  let ψ : (S ⊗[R] V) →ₗ[S] gl2BaseChange S V :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : ∀ n : ℕ,
      (S ⊗[R] (TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V).X n) →ₗ[S]
        (TauCeti.Comodule.Cohomology.cochainComplex S (OGL2 S) (gl2BaseChange S V)).X n :=
    fun n ↦
      cochainsCorestrictMap S (H₁ := S ⊗[R] OGL2 R) (H₂ := OGL2 S)
        (ogl2BaseChangeIso (R := R) S).hom.hom ψ n ∘ₗ
        (cochainsBaseChangeEquiv S (OGL2 R) V n).toLinearMap
  homologyBaseChangeOfCochains S φ
    (fun n ↦ by
      dsimp only [φ]
      rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ,
        TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
      change TauCeti.Comodule.Cohomology.d S (OGL2 S) (gl2BaseChange S V) n ∘ₗ
          (cochainsCorestrictMap S (H₁ := S ⊗[R] OGL2 R) (H₂ := OGL2 S)
            (ogl2BaseChangeIso (R := R) S).hom.hom ψ n ∘ₗ
            (cochainsBaseChangeEquiv S (OGL2 R) V n).toLinearMap) = _
      rw [← LinearMap.comp_assoc,
        d_comp_cochainsCorestrictMap S (ogl2BaseChangeIso (R := R) S).hom.hom ψ (fun _ ↦ rfl),
        LinearMap.comp_assoc, d_comp_cochainsBaseChangeEquiv, ← LinearMap.comp_assoc]
      rfl)
    i

/-- Canonical `S`-linear base-change map `S ⊗[R] Hⁱ(B, M) →ₗ[S] Hⁱ(B_S, M_S)`. -/
noncomputable def borelCohomologyBaseChangeMap (M : BMod R) (i : ℕ) :
    (S ⊗[R] borelCohomology R M i) →ₗ[S] borelCohomology S (borelBaseChange S M) i :=
  letI : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) :=
    TauCeti.Comodule.baseChange (R := R) (H := OB R) (M := M) S
  let ψ : (S ⊗[R] M) →ₗ[S] borelBaseChange S M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : ∀ n : ℕ,
      (S ⊗[R] (TauCeti.Comodule.Cohomology.cochainComplex R (OB R) M).X n) →ₗ[S]
        (TauCeti.Comodule.Cohomology.cochainComplex S (OB S) (borelBaseChange S M)).X n :=
    fun n ↦
      cochainsCorestrictMap S (H₁ := S ⊗[R] OB R) (H₂ := OB S)
        (obBaseChangeIso (R := R) S).hom.hom ψ n ∘ₗ
        (cochainsBaseChangeEquiv S (OB R) M n).toLinearMap
  homologyBaseChangeOfCochains S φ
    (fun n ↦ by
      dsimp only [φ]
      rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ,
        TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
      change TauCeti.Comodule.Cohomology.d S (OB S) (borelBaseChange S M) n ∘ₗ
          (cochainsCorestrictMap S (H₁ := S ⊗[R] OB R) (H₂ := OB S)
            (obBaseChangeIso (R := R) S).hom.hom ψ n ∘ₗ
            (cochainsBaseChangeEquiv S (OB R) M n).toLinearMap) = _
      rw [← LinearMap.comp_assoc,
        d_comp_cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψ (fun _ ↦ rfl),
        LinearMap.comp_assoc, d_comp_cochainsBaseChangeEquiv, ← LinearMap.comp_assoc]
      rfl)
    i

end CochainBaseChange

end RationalGL2
