module

public import Lib.General.Groups.RationalGL2.BorelTwistBaseChange
public import Lib.General.Groups.RationalGL2.NormalizedUnipotentComplex
import Mathlib.Tactic.Lemma

/-!
# Base change of `U`-cochains and `T`-invariants (helpers for `BorelFiniteGen`)

Split off from `BorelFiniteGen` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace BorelFiniteGenHelper

section Helpers
variable {S : Type u} [CommRing S] [Algebra R S]

lemma d_iCycles_zero' {R' : Type u} [CommRing R']
    {C : CochainComplex (ModuleCat.{u} R') ℕ} (i : ℕ) (z : C.cycles i) :
    (C.d i (i + 1)).hom ((C.iCycles i).hom z) = 0 :=
  congr(ModuleCat.Hom.hom $(C.iCycles_d i (i + 1)) z)

lemma baseChange_lhom_ext'' {R' : Type u} [CommRing R'] {S' : Type u} [CommRing S'] [Algebra R' S']
    {A B : Type u} [AddCommGroup A] [Module R' A] [AddCommGroup B] [Module S' B]
    {f g : (S' ⊗[R'] A) →ₗ[S'] B} (h : ∀ s a, f (s ⊗ₜ[R'] a) = g (s ⊗ₜ[R'] a)) : f = g := by
  let _ : Module R' B := Module.compHom B (algebraMap R' S')
  let _ : IsScalarTower R' S' B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext h

lemma homologyBaseChange_tmul' {C : CochainComplex (ModuleCat.{u} R) ℕ}
    {D : CochainComplex (ModuleCat.{u} S) ℕ}
    (φ : ∀ n, (S ⊗[R] C.X n) →ₗ[S] D.X n)
    (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange S)
    (i : ℕ) (s : S) (z : C.cycles i) :
    homologyBaseChangeOfCochains S φ hφ i (s ⊗ₜ[R] (C.homologyπ i).hom z) =
      s • (D.homologyπ i).hom (D.cyclesMk (φ i (1 ⊗ₜ[R] (C.iCycles i).hom z)) (i + 1) (by simp)
        (by simpa [d_iCycles_zero' i z] using
          LinearMap.congr_fun (hφ i) (1 ⊗ₜ[R] (C.iCycles i).hom z))) := by
  let _ : Module R (D.homology i) := Module.compHom (D.homology i) (algebraMap R S)
  let _ : IsScalarTower R S (D.homology i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [homologyBaseChangeOfCochains]
  rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
  change s • (_ : D.homology i) = _
  congr 1
  erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.π_descHomology]
  rfl

lemma homologyBaseChange_nat'
    {C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℕ} {D₁ D₂ : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : C₁ ⟶ C₂) (g : D₁ ⟶ D₂) (φ₁ φ₂ hφ₁ hφ₂)
    (hcomm : ∀ n, (g.f n).hom ∘ₗ φ₁ n = φ₂ n ∘ₗ (f.f n).hom.baseChange S) (i : ℕ) :
    homologyBaseChangeOfCochains S φ₂ hφ₂ i ∘ₗ (HomologicalComplex.homologyMap f i).hom.baseChange S =
      (HomologicalComplex.homologyMap g i).hom ∘ₗ homologyBaseChangeOfCochains S φ₁ hφ₁ i := by
  refine baseChange_lhom_ext'' fun s x ↦ ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C₁.homologyπ i)).mp inferInstance x
  have hfπ : (HomologicalComplex.homologyMap f i).hom ((C₁.homologyπ i).hom z) =
      (C₂.homologyπ i).hom ((HomologicalComplex.cyclesMap f i).hom z) :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.homologyπ_naturality f i) z)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  rw [hfπ, homologyBaseChange_tmul', homologyBaseChange_tmul', map_smul]
  let c₁ := D₁.cyclesMk (φ₁ i (1 ⊗ₜ[R] (C₁.iCycles i).hom z)) (i + 1) (by simp)
    (by simpa [d_iCycles_zero' i z] using LinearMap.congr_fun (hφ₁ i) (1 ⊗ₜ[R] (C₁.iCycles i).hom z))
  have hgπ : (HomologicalComplex.homologyMap g i).hom ((D₁.homologyπ i).hom c₁) =
      (D₂.homologyπ i).hom ((HomologicalComplex.cyclesMap g i).hom c₁) :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.homologyπ_naturality g i) c₁)
  change s • (D₂.homologyπ i).hom _ =
    s • (HomologicalComplex.homologyMap g i).hom ((D₁.homologyπ i).hom c₁)
  rw [hgπ]; congr 2
  apply (ModuleCat.mono_iff_injective (D₂.iCycles i)).mp inferInstance
  have hfi : (C₂.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom z) =
      (f.f i).hom ((C₁.iCycles i).hom z) :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i f i) z)
  have hgi : (D₂.iCycles i).hom ((HomologicalComplex.cyclesMap g i).hom c₁) =
      (g.f i).hom ((D₁.iCycles i).hom c₁) :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i g i) c₁)
  erw [D₂.i_cyclesMk, hgi, D₁.i_cyclesMk, hfi]
  simpa [LinearMap.comp_apply, LinearMap.baseChange_tmul] using
    (LinearMap.congr_fun (hcomm i) (1 ⊗ₜ[R] (C₁.iCycles i).hom z)).symm

lemma corestrict_baseChange_coact
    {H₂ : _root_.CommHopfAlgCat.{u} R} {H₂' : _root_.CommHopfAlgCat.{u} S}
    (e₂ : TauCeti.CommHopfAlgCat.baseChange (K := S) H₂ ⟶ H₂')
    (f₁ : OB R ⟶ H₂) (f₂ : OB S ⟶ H₂')
    (hcomm : TauCeti.CommHopfAlgCat.baseChangeMap (K := S) f₁ ≫ e₂ =
      (obBaseChangeIso (R := R) S).hom ≫ f₂)
    (M : BMod R) (s : S) (m : M) :
    letI : TauCeti.Comodule S (S ⊗[R] H₂)
      (S ⊗[R] ((TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M)) :=
      TauCeti.Comodule.baseChange S
    TauCeti.Comodule.coact (R := S) (C := H₂')
        (M := (TauCeti.ComoduleCat.corestrict f₂.hom.toCoalgHom).obj (borelBaseChange S M))
        ((s ⊗ₜ[R] m : S ⊗[R] M) :
          (TauCeti.ComoduleCat.corestrict f₂.hom.toCoalgHom).obj (borelBaseChange S M)) =
      TensorProduct.map LinearMap.id e₂.hom.toLinearMap
        (TauCeti.Comodule.coact (R := S) (C := S ⊗[R] H₂)
          (M := S ⊗[R] ((TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M))
          (s ⊗ₜ[R] (m : (TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M))) := by
  let _ : TauCeti.Comodule S (S ⊗[R] H₂)
    (S ⊗[R] ((TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M)) := TauCeti.Comodule.baseChange S
  let _ : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
  let xB : (TauCeti.ComoduleCat.corestrict f₂.hom.toCoalgHom).obj (borelBaseChange S M) :=
    (s ⊗ₜ[R] m : S ⊗[R] M)
  let m1 : (TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M := m
  let xB1 : borelBaseChange S M := (s ⊗ₜ[R] m : S ⊗[R] M)
  let toB : (S ⊗[R] M) →ₗ[S] borelBaseChange S M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toC : M →ₗ[R] (TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1 : TauCeti.Comodule.coact (R := S) (C := H₂')
      (M := (TauCeti.ComoduleCat.corestrict f₂.hom.toCoalgHom).obj (borelBaseChange S M)) xB =
      TensorProduct.map LinearMap.id f₂.hom.toLinearMap
        (TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S M) xB1) := rfl
  have h2 : TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S M) xB1 =
      (TensorProduct.map toB (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R S M (OB R))
          (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m)) := by
    change TauCeti.Comodule.corestrictCoact (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
        (M := S ⊗[R] M) (s ⊗ₜ[R] m) = _
    rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.baseChange_coact,
      TauCeti.Comodule.baseChangeCoact_tmul]
    rfl
  have h3 : TauCeti.Comodule.coact (R := S) (C := S ⊗[R] H₂)
      (M := S ⊗[R] ((TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M)) (s ⊗ₜ[R] m1) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S
        ((TauCeti.ComoduleCat.corestrict f₁.hom.toCoalgHom).obj M) H₂)
        (s ⊗ₜ[R] TensorProduct.map toC f₁.hom.toLinearMap
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m)) := by
    rw [TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]
    rfl
  refine (h1.trans (congrArg (TensorProduct.map LinearMap.id f₂.hom.toLinearMap) h2)).trans ?_
  refine Eq.trans ?_ (congrArg (TensorProduct.map LinearMap.id e₂.hom.toLinearMap) h3).symm
  generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m = cm
  induction cm using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    simp only [TensorProduct.tmul_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  | tmul m' b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    rw [show s ⊗ₜ[R] toC m' = toB (s ⊗ₜ[R] m') from rfl]
    congr 1
    exact (congrArg (fun φ ↦ φ.hom ((1 : S) ⊗ₜ[R] b)) hcomm).symm

noncomputable def uCochainsBCMap (M : BMod R) (n : ℕ) :
    (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) →ₗ[S]
      TauCeti.Comodule.Cohomology.cochains S (OU S) ((resU S).obj (borelBaseChange S M)) n :=
  letI : TauCeti.Comodule S (S ⊗[R] OU R) (S ⊗[R] ((resU R).obj M)) := TauCeti.Comodule.baseChange S
  cochainsCorestrictMap S (H₁ := S ⊗[R] OU R) (H₂ := OU S) (ouBaseChangeHom R S).hom
    ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (S ⊗[R] ((resU R).obj M)) →ₗ[S] (resU S).obj (borelBaseChange S M)) n ∘ₗ
    (cochainsBaseChangeEquiv S (OU R) ((resU R).obj M) n).toLinearMap

lemma d_comp_uCochainsBCMap (M : BMod R) (n : ℕ) :
    TauCeti.Comodule.Cohomology.d S (OU S) ((resU S).obj (borelBaseChange S M)) n ∘ₗ
        uCochainsBCMap R M n =
      uCochainsBCMap R M (n + 1) ∘ₗ
        (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n).baseChange S := by
  let _ : TauCeti.Comodule S (S ⊗[R] OU R) (S ⊗[R] ((resU R).obj M)) := TauCeti.Comodule.baseChange S
  let ψ : (S ⊗[R] ((resU R).obj M)) →ₗ[S] (resU S).obj (borelBaseChange S M) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hψ : ∀ z : S ⊗[R] ((resU R).obj M),
      TauCeti.Comodule.coact (R := S) (C := OU S) (M := (resU S).obj (borelBaseChange S M)) (ψ z) =
        TensorProduct.map ψ (ouBaseChangeHom R S).hom.toLinearMap
          (TauCeti.Comodule.coact (R := S) (C := S ⊗[R] OU R) (M := S ⊗[R] ((resU R).obj M)) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul s m =>
      exact corestrict_baseChange_coact R (ouBaseChangeHom R S) (bToU R) (bToU S)
        (baseChangeMap_bToU R (S := S)) M s m
  dsimp only [uCochainsBCMap]
  rw [← LinearMap.comp_assoc, d_comp_cochainsCorestrictMap S (ouBaseChangeHom R S).hom ψ hψ,
    LinearMap.comp_assoc, d_comp_cochainsBaseChangeEquiv, ← LinearMap.comp_assoc]

lemma ouBaseChangeHom_one_tmul_ouBasis (k : ℕ) :
    (ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] ouBasis R k) = ouBasis S k := by
  rw [ouBasis_apply, ouBasis_apply]
  have h1 : (1 : S) ⊗ₜ[R] (uGen R ^ k) = ((1 : S) ⊗ₜ[R] uGen R) ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h1, map_pow, ouBaseChangeHom_one_tmul_uGen]

lemma ouConjCoact_ouBaseChange (u : OU R) :
    ouConjCoact S ((ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] u)) =
      (TensorProduct.map (ouBaseChangeHom R S).hom.toLinearMap (otBaseChangeHom R S).hom.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (OU R) (OT R)) ((1 : S) ⊗ₜ[R] ouConjCoact R u)) := by
  let _ : Module R (OU S ⊗[S] OT S) := Module.compHom _ (algebraMap R S)
  let _ : IsScalarTower R S (OU S ⊗[S] OT S) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f1 : OU R →ₗ[R] OU S ⊗[S] OT S :=
    { toFun := fun x ↦ ouConjCoact S ((ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] x))
      map_add' := fun a b ↦ by simp only [TensorProduct.tmul_add, map_add]
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul] }
  let f2 : OU R →ₗ[R] OU S ⊗[S] OT S :=
    { toFun := fun x ↦ (TensorProduct.map (ouBaseChangeHom R S).hom.toLinearMap (otBaseChangeHom R S).hom.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (OU R) (OT R)) ((1 : S) ⊗ₜ[R] ouConjCoact R x))
      map_add' := fun a b ↦ by simp only [map_add, TensorProduct.tmul_add]
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, map_smul, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r] }
  exact LinearMap.congr_fun ((ouBasis R).ext (f₁ := f1) (f₂ := f2) fun k ↦ by
    change ouConjCoact S ((ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] ouBasis R k)) =
      (TensorProduct.map (ouBaseChangeHom R S).hom.toLinearMap (otBaseChangeHom R S).hom.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (OU R) (OT R))
          ((1 : S) ⊗ₜ[R] ouConjCoact R (ouBasis R k)))
    rw [ouBaseChangeHom_one_tmul_ouBasis]
    simp only [ouConjCoact, Module.Basis.constr_basis, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.map_tmul]
    change ouBasis S k ⊗ₜ[S] MonoidAlgebra.single (torusWeight (-↑k) ↑k) (1 : S) =
      (ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] ouBasis R k) ⊗ₜ[S]
        (otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] MonoidAlgebra.single (torusWeight (-↑k) ↑k) (1 : R))
    rw [ouBaseChangeHom_one_tmul_ouBasis, otBaseChangeHom_one_tmul_single]) u

lemma uCochainsBCMap_coact_T (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n
    letI : TauCeti.Comodule S (S ⊗[R] OT R)
      (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) := TauCeti.Comodule.baseChange S
    letI := uCochainsTComodule S (borelBaseChange S M) n
    ∀ z : S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n,
      TauCeti.Comodule.coact (R := S) (C := OT S) (uCochainsBCMap R M n z) =
        TensorProduct.map (uCochainsBCMap R M n) (otBaseChangeHom R S).hom.toLinearMap
          (TauCeti.Comodule.coact (R := S) (C := S ⊗[R] OT R) z) := by
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule S (borelBaseChange S M) n
  let _ : TauCeti.Comodule S (S ⊗[R] OT R)
    (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) := TauCeti.Comodule.baseChange S
  induction n with
  | zero =>
    intro z; induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul s m =>
      exact corestrict_baseChange_coact R (otBaseChangeHom R S) (bToT R) (bToT S)
        (baseChangeMap_bToT R (S := S)) M s m
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule S (borelBaseChange S M) n
    let _ : TauCeti.Comodule S (S ⊗[R] OT R)
      (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) := TauCeti.Comodule.baseChange S
    let _ := ouConjComodule R; let _ := ouConjComodule S
    intro z; induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul s xu => induction xu using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul x u =>
        have hbc (x0 : TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) (u0 : OU R) :
            uCochainsBCMap R M (n + 1) (s ⊗ₜ[R] (x0 ⊗ₜ[R] u0)) =
              uCochainsBCMap R M n (s ⊗ₜ[R] x0) ⊗ₜ[S] (ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] u0) := by
          simp only [uCochainsBCMap, LinearMap.comp_apply, LinearEquiv.coe_coe, cochainsBaseChangeEquiv,
            LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            TensorProduct.congr_tmul, LinearEquiv.refl_apply, cochainsCorestrictMap, TensorProduct.map_tmul]
          rfl
        have ihx := ih (s ⊗ₜ[R] x)
        rw [TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul] at ihx
        rw [hbc, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
          TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul,
          TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        change TauCeti.Comodule.tensorCombine (R := S) (C := OT S)
            (TauCeti.Comodule.coact (R := S) (C := OT S) (uCochainsBCMap R M n (s ⊗ₜ[R] x)) ⊗ₜ[S]
              ouConjCoact S ((ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] u))) = _
        rw [ihx, ouConjCoact_ouBaseChange]
        generalize TauCeti.Comodule.coact (R := R) (C := OT R) x = cx; generalize ouConjCoact R u = cu
        induction cx using TensorProduct.inductionOn with
        | add _ _ ha hb =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
          rw [ha, hb]
        | tmul x' t₁ => induction cu using TensorProduct.inductionOn with
          | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
          | tmul u' t₂ =>
            simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
              TensorProduct.map_tmul]
            have hm : (otBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] t₁) *
                (otBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] t₂) =
                (otBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] (t₁ * t₂)) := by
              change (otBaseChangeHom R S).hom (1 ⊗ₜ[R] t₁) * (otBaseChangeHom R S).hom (1 ⊗ₜ[R] t₂) =
                (otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] (t₁ * t₂))
              rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            have hbc' : uCochainsBCMap R M n (s ⊗ₜ[R] x') ⊗ₜ[S]
                  (ouBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] u') =
                uCochainsBCMap R M (n + 1) (s ⊗ₜ[R] (x' ⊗ₜ[R] u')) := (hbc x' u').symm
            change (uCochainsBCMap R M n (s ⊗ₜ[R] x') ⊗ₜ[S]
                  (ouBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] u')) ⊗ₜ[S]
                ((otBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] t₁) *
                  (otBaseChangeHom R S).hom.toLinearMap (1 ⊗ₜ[R] t₂)) = _
            rw [hm, hbc']

lemma uCochainsBCMap_mapsTo_tFixed (M : BMod R) (n : ℕ) (z : S ⊗[R] uCochainsTInv R M n) :
    letI := uCochainsTComodule S (borelBaseChange S M) n; letI := uCochainsTComodule R M n
    uCochainsBCMap R M n (((TauCeti.Comodule.fixedSubcomodule R (OT R) _).toSubmodule.subtype.baseChange S) z) ∈
      (TauCeti.Comodule.fixedSubcomodule S (OT S)
        (TauCeti.Comodule.Cohomology.cochains S (OU S) ((resU S).obj (borelBaseChange S M)) n)).toSubmodule := by
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule S (borelBaseChange S M) n
  let _ : TauCeti.Comodule S (S ⊗[R] OT R)
      (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) := TauCeti.Comodule.baseChange S
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul s x =>
    change uCochainsBCMap R M n (s ⊗ₜ[R] x.1) ∈ TauCeti.Comodule.fixedSubcomodule S (OT S) _
    rw [TauCeti.Comodule.mem_fixedSubcomodule, uCochainsBCMap_coact_T, TauCeti.Comodule.baseChange_coact,
      TauCeti.Comodule.baseChangeCoact_tmul, TauCeti.Comodule.mem_fixedSubcomodule.mp x.2,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul]
    congr 1; exact map_one (otBaseChangeHom R S).hom

noncomputable def uCochainsTInvBCMap (M : BMod R) (n : ℕ) :
    (S ⊗[R] uCochainsTInv R M n) →ₗ[S] uCochainsTInv S (borelBaseChange S M) n :=
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule S (borelBaseChange S M) n
  LinearMap.codRestrict (TauCeti.Comodule.fixedSubcomodule S (OT S) _).toSubmodule
    (uCochainsBCMap R M n ∘ₗ
      (TauCeti.Comodule.fixedSubcomodule R (OT R) _).toSubmodule.subtype.baseChange S)
    (uCochainsBCMap_mapsTo_tFixed R M n)

lemma uCochainsTInvBCMap_comm_d (M : BMod R) (n : ℕ) :
    ((uCochainComplexTInv S (borelBaseChange S M)).d n (n + 1)).hom ∘ₗ uCochainsTInvBCMap R M n =
      uCochainsTInvBCMap R M (n + 1) ∘ₗ ((uCochainComplexTInv R M).d n (n + 1)).hom.baseChange S :=
  baseChange_lhom_ext'' fun s x ↦ Subtype.ext <| by
    simp only [uCochainsTInvBCMap, uCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact LinearMap.congr_fun (d_comp_uCochainsBCMap R M n) (s ⊗ₜ[R] x.1)

end Helpers

end BorelFiniteGenHelper

end RationalGL2
