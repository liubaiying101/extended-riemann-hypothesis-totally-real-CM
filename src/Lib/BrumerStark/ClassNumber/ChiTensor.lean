module

public import Lib.BrumerStark.ClassNumber.ChiComponent
public import Lib.BrumerStark.ClassNumber.ChiProj
public import Lib.BrumerStark.ClassNumber.Lemma55
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Component
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Tensor identifications for `χ`-components (DK Lemma 5.6 helpers)

`O[G] ⊗_{ℤ[G]} M ≃ O ⊗_ℤ M`, quotients by principal ideals, and the identification of
`O[G]_χ ⊗_{ℤ[G]} M` with the range of the `χ`-projector.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section Lemma56

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

section AlgebraicHelpers

open scoped TensorProduct

lemma chiAct_mapRingHom_tmul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (a : MonoidAlgebra ℤ G) (m : M) :
    chiAct (ℓ := ℓ) O M (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a) (1 ⊗ₜ[ℤ] m) =
      1 ⊗ₜ[ℤ] (a • m) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add]
    change (chiAct (ℓ := ℓ) O M _) (1 ⊗ₜ[ℤ] m) + (chiAct (ℓ := ℓ) O M _) (1 ⊗ₜ[ℤ] m) = _
    rw [ha, hb, add_smul, TensorProduct.tmul_add]
  | single g n =>
    have hs : MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (MonoidAlgebra.single g n) =
        MonoidAlgebra.single g (n : O) := by
      ext x; simp
    rw [hs, chiAct, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, gSMul_apply,
      Int.cast_smul_eq_zsmul O n, ← TensorProduct.tmul_smul, ← smul_assoc,
      MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]

noncomputable def monoidAlgebraTensorFwd (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    (MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M) →+ (O ⊗[ℤ] M) := by
  let actZ : MonoidAlgebra ℤ G →+* Module.End ℤ (O ⊗[ℤ] M) :=
    { toFun := fun a =>
        ((chiAct (ℓ := ℓ) O M) (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a)).restrictScalars ℤ
      map_one' := LinearMap.ext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp }
  letI : Module (MonoidAlgebra ℤ G) (O ⊗[ℤ] M) := Module.compHom (O ⊗[ℤ] M) actZ
  let fwdBilin : MonoidAlgebra O G →ₗ[MonoidAlgebra ℤ G] (M →ₗ[MonoidAlgebra ℤ G] (O ⊗[ℤ] M)) :=
    { toFun := fun r =>
        { toFun := fun m => chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] m)
          map_add' := fun _ _ => by simp [TensorProduct.tmul_add]
          map_smul' := fun a m => by
            change chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] (a • m)) =
              chiAct (ℓ := ℓ) O M (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a)
                (chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] m))
            rw [← chiAct_mapRingHom_tmul (ℓ := ℓ) O M a m, ← mul_apply_eq_comp, ← map_mul,
              mul_comm r, map_mul, mul_apply_eq_comp] }
      map_add' := fun _ _ => by ext m; simp
      map_smul' := fun a r => by
        ext m
        change chiAct (ℓ := ℓ) O M (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a * r) (1 ⊗ₜ[ℤ] m) =
          chiAct (ℓ := ℓ) O M (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a)
            (chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] m))
        rw [map_mul, mul_apply_eq_comp] }
  exact (TensorProduct.lift fwdBilin).toAddMonoidHom

noncomputable def monoidAlgebraTensorBwd (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    (O ⊗[ℤ] M) →+ (MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M) :=
  (TensorProduct.lift
    { toFun := fun o =>
        { toFun := fun m => algebraMap O (MonoidAlgebra O G) o ⊗ₜ[MonoidAlgebra ℤ G] m
          map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
          map_smul' := fun (n : ℤ) m =>
            map_zsmul (TensorProduct.mk (MonoidAlgebra ℤ G) (MonoidAlgebra O G) M
              (algebraMap O (MonoidAlgebra O G) o)).toAddMonoidHom n m }
      map_add' := fun _ _ => by ext m; simp [TensorProduct.add_tmul]
      map_smul' := fun (n : ℤ) o => by
        ext m
        change algebraMap O (MonoidAlgebra O G) (n • o) ⊗ₜ[MonoidAlgebra ℤ G] m =
          n • (algebraMap O (MonoidAlgebra O G) o ⊗ₜ[MonoidAlgebra ℤ G] m)
        rw [map_zsmul, TensorProduct.smul_tmul'] } :
    (O ⊗[ℤ] M) →ₗ[ℤ] (MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M)).toAddMonoidHom

noncomputable def monoidAlgebraTensorEquiv (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    (MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M) ≃+ (O ⊗[ℤ] M) :=
  let fwd := monoidAlgebraTensorFwd (ℓ := ℓ) (G := G) O M
  let bwd := monoidAlgebraTensorBwd (ℓ := ℓ) (G := G) O M
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    left_inv := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul r m =>
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp [fwd, bwd]
        | add r₁ r₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
        | single g o =>
          change bwd (chiAct (ℓ := ℓ) O M (MonoidAlgebra.single g o) (1 ⊗ₜ[ℤ] m)) =
            MonoidAlgebra.single g o ⊗ₜ[MonoidAlgebra ℤ G] m
          rw [chiAct, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearMap.smul_apply, LinearMap.baseChange_tmul, gSMul_apply,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          change algebraMap O (MonoidAlgebra O G) o ⊗ₜ[MonoidAlgebra ℤ G] (MonoidAlgebra.of ℤ G g • m) = _
          rw [← TensorProduct.smul_tmul, Algebra.smul_def]
          congr 1
          change MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (MonoidAlgebra.of ℤ G g) *
              algebraMap O (MonoidAlgebra O G) o = MonoidAlgebra.single g o
          rw [MonoidAlgebra.of_apply, show MonoidAlgebra.mapRingHom G (algebraMap ℤ O)
              (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single g (1 : O) from by ext x; simp,
            show algebraMap O (MonoidAlgebra O G) o = MonoidAlgebra.single (1 : G) o from rfl,
            MonoidAlgebra.single_mul_single, mul_one, one_mul]
      | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    right_inv := fun y => by
      induction y using TensorProduct.inductionOn with
      | tmul o m =>
        change chiAct (ℓ := ℓ) O M (algebraMap O (MonoidAlgebra O G) o) (1 ⊗ₜ[ℤ] m) = o ⊗ₜ[ℤ] m
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
        simp [TensorProduct.smul_tmul']
      | add _ _ ha hb => rw [map_add, map_add, ha, hb] }

lemma monoidAlgebraTensorEquiv_tmul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (r : MonoidAlgebra O G) (m : M) :
    monoidAlgebraTensorEquiv (ℓ := ℓ) (G := G) O M (r ⊗ₜ[MonoidAlgebra ℤ G] m) =
      chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] m) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single g o =>
    have hb : (monoidAlgebraTensorEquiv (ℓ := ℓ) (G := G) O M).symm
        (o ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ G g • m)) =
        MonoidAlgebra.single g o ⊗ₜ[MonoidAlgebra ℤ G] m := by
      change monoidAlgebraTensorBwd (ℓ := ℓ) (G := G) O M (o ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ G g • m)) = _
      dsimp only [monoidAlgebraTensorBwd]
      rw [LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul]
      change algebraMap O (MonoidAlgebra O G) o ⊗ₜ[MonoidAlgebra ℤ G] (MonoidAlgebra.of ℤ G g • m) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      congr 1
      rw [show algebraMap (MonoidAlgebra ℤ G) (MonoidAlgebra O G) (MonoidAlgebra.of ℤ G g) =
          MonoidAlgebra.single g (1 : O) from by ext x; simp [MonoidAlgebra.of_apply],
        show algebraMap O (MonoidAlgebra O G) o = MonoidAlgebra.single (1 : G) o from rfl,
        MonoidAlgebra.single_mul_single, mul_one, one_mul]
    rw [← hb, (monoidAlgebraTensorEquiv (ℓ := ℓ) (G := G) O M).apply_symm_apply]
    change o ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ G g • m) =
      (chiAct (ℓ := ℓ) O M (MonoidAlgebra.single g o)) (1 ⊗ₜ[ℤ] m)
    rw [chiAct, MonoidAlgebra.lift_single]
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, gSMul_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

noncomputable def quotSpanTensorEquiv {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (a : R) (M : Type*) [AddCommGroup M] [Module A M] :
    ((R ⧸ Ideal.span {a}) ⊗[A] M) ≃+
      ((R ⊗[A] M) ⧸ LinearMap.range (LinearMap.rTensor M (LinearMap.mulLeft A a))) := by
  let f := LinearMap.rTensor M (LinearMap.mulLeft A a)
  let Q := (R ⊗[A] M) ⧸ LinearMap.range f
  let fwdRaw : R →+ (M →ₗ[A] Q) :=
    { toFun := fun r =>
        { toFun := fun m => Submodule.Quotient.mk (r ⊗ₜ[A] m)
          map_add' := fun _ _ => by simp [TensorProduct.tmul_add]
          map_smul' := fun c m => by
            dsimp; rw [TensorProduct.tmul_smul, Submodule.Quotient.mk_smul] }
      map_zero' := by ext m; simp
      map_add' := fun _ _ => by ext m; simp [TensorProduct.add_tmul] }
  let fwdBilin : (R ⧸ Ideal.span {a}) →ₗ[A] (M →ₗ[A] Q) :=
    { toFun := QuotientAddGroup.lift (Ideal.span {a}).toAddSubgroup fwdRaw fun r hr => by
        rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
        ext m
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨s ⊗ₜ[A] m, by simp [f, mul_comm a s]⟩
      map_add' := fun r₁ r₂ => map_add (QuotientAddGroup.lift _ fwdRaw _) r₁ r₂
      map_smul' := fun c r => by
        induction r using Quotient.inductionOn with
        | _ r =>
          rw [Algebra.smul_def]
          change (QuotientAddGroup.lift (Ideal.span {a}).toAddSubgroup fwdRaw _)
              (Ideal.Quotient.mk (Ideal.span {a}) (algebraMap A R c * r)) = _
          ext m
          change (Submodule.Quotient.mk ((algebraMap A R c * r) ⊗ₜ[A] m) : Q) =
            c • (Submodule.Quotient.mk (r ⊗ₜ[A] m) : Q)
          rw [show (algebraMap A R c * r) ⊗ₜ[A] m = c • (r ⊗ₜ[A] m) by
            rw [← Algebra.smul_def]; exact TensorProduct.smul_tmul' c r m]
          rfl }
  let fwd : ((R ⧸ Ideal.span {a}) ⊗[A] M) →+ Q := (TensorProduct.lift fwdBilin).toAddMonoidHom
  let bwd : Q →+ ((R ⧸ Ideal.span {a}) ⊗[A] M) :=
    (Submodule.liftQ _ (LinearMap.rTensor M (Ideal.Quotient.mkₐ A (Ideal.span {a})).toLinearMap)
      (by
        rintro _ ⟨x, rfl⟩
        induction x using TensorProduct.inductionOn with
        | tmul r m =>
          simp only [f, LinearMap.mem_ker, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
            AlgHom.toLinearMap_apply]
          rw [show (Ideal.Quotient.mkₐ A (Ideal.span {a})) (a * r) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl)),
            TensorProduct.zero_tmul]
        | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy)).toAddMonoidHom
  exact
    { toFun := fwd
      invFun := bwd
      map_add' := fwd.map_add
      left_inv := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul r m => induction r using Quotient.inductionOn; rfl
        | add _ _ ha hb => rw [map_add, map_add, ha, hb]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        induction x using TensorProduct.inductionOn with
        | tmul r m => rfl
        | add a b ha hb =>
          rw [show Submodule.Quotient.mk (a + b) =
              (Submodule.Quotient.mk a + Submodule.Quotient.mk b : Q) from
                Submodule.Quotient.mk_add (LinearMap.range f),
            map_add, map_add, ha, hb] }

lemma quotSpanTensorEquiv_mk_tmul {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (a : R) (M : Type*) [AddCommGroup M] [Module A M] (r : R) (m : M) :
    quotSpanTensorEquiv a M (Ideal.Quotient.mk (Ideal.span {a}) r ⊗ₜ[A] m) =
      Submodule.Quotient.mk (r ⊗ₜ[A] m) :=
  (quotSpanTensorEquiv (A := A) a M).apply_symm_apply (Submodule.Quotient.mk (r ⊗ₜ[A] m))

noncomputable def chiComponentTensorEquiv (O : Type) [CommRing O] [IsDomain O]
    [Algebra ℤ_[ℓ] O] {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    (chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) ≃+
      LinearMap.range (chiProj (ℓ := ℓ) O G' hG' χ M) := by
  let e_χ := (MonoidAlgebra.mapDomainAlgHom O O G'.subtype) (TauCeti.charIdempotent χ)
  have hI : chiComponentIdeal O G G' χ = Ideal.span {1 - e_χ} :=
    chiComponentIdeal_eq_span_one_sub_charIdempotent G' (isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) hG') χ
  let eRing : chiComponent O G G' χ ≃ₗ[MonoidAlgebra ℤ G] (MonoidAlgebra O G ⧸ Ideal.span {1 - e_χ}) :=
    { Ideal.quotEquivOfEq hI with
      map_smul' := fun a r => by induction r using Quotient.inductionOn; rfl }
  let e1 := monoidAlgebraTensorEquiv (ℓ := ℓ) (G := G) O M
  let p := chiProj (ℓ := ℓ) O G' hG' χ M
  let P := LinearMap.range p
  let f := LinearMap.rTensor (R := MonoidAlgebra ℤ G) M
    (LinearMap.mulLeft (MonoidAlgebra ℤ G) (1 - e_χ))
  have hf_map (z : MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M) :
      e1 (f z) = e1 z - p (e1 z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      change e1 (((1 - e_χ) * r) ⊗ₜ[MonoidAlgebra ℤ G] m) =
        e1 (r ⊗ₜ[MonoidAlgebra ℤ G] m) - p (e1 (r ⊗ₜ[MonoidAlgebra ℤ G] m))
      rw [monoidAlgebraTensorEquiv_tmul, monoidAlgebraTensorEquiv_tmul, map_mul, mul_apply_eq_comp,
        map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, chiAct_charIdempotent]
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]; abel
  let qToP : ((MonoidAlgebra O G ⊗[MonoidAlgebra ℤ G] M) ⧸ LinearMap.range f) ≃+ P :=
    { toFun := Quotient.lift (fun z => (⟨p (e1 z), ⟨e1 z, rfl⟩⟩ : P))
        fun a b hab => by
          rcases (Submodule.quotientRel_def _).mp hab with ⟨z, hz⟩
          ext
          have hsub : e1 (a - b) = e1 (f z) := congrArg e1 hz.symm
          rw [map_sub, hf_map] at hsub
          have hpz : p (e1 (a - b)) = 0 := by
            rw [map_sub e1 a b, hsub, map_sub, chiProj_comp_chiProj, sub_self]
          have hpe : p (e1 (a - b)) = p (e1 a) - p (e1 b) :=
            (congrArg p (map_sub e1 a b)).trans (p.map_sub _ _)
          rw [hpe, sub_eq_zero] at hpz
          exact hpz
      invFun := fun ⟨y, _⟩ => Submodule.Quotient.mk (e1.symm y)
      map_add' := fun q₁ q₂ => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        change Quotient.lift _ _ (Submodule.Quotient.mk (a + b)) =
          Quotient.lift _ _ (Submodule.Quotient.mk a) + Quotient.lift _ _ (Submodule.Quotient.mk b)
        exact Subtype.ext (map_add (p.toAddMonoidHom.comp e1.toAddMonoidHom) a b)
      left_inv := fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        dsimp only
        refine (Submodule.Quotient.eq (LinearMap.range f)).mpr ⟨-z, ?_⟩
        apply e1.injective
        rw [LinearMap.map_neg, e1.map_neg, map_sub, e1.apply_symm_apply, hf_map]
        change -(e1 z - p (e1 z)) = p (e1 z) - e1 z
        abel
      right_inv := fun ⟨y, x, hx⟩ => by
        ext
        change p (e1 (e1.symm y)) = y
        rw [e1.apply_symm_apply, ← hx, chiProj_comp_chiProj] }
  exact ((eRing.rTensor M).toAddEquiv.trans (quotSpanTensorEquiv (1 - e_χ) M)).trans qToP

lemma chiComponentTensorEquiv_mk_tmul (O : Type) [CommRing O] [IsDomain O]
    [Algebra ℤ_[ℓ] O] {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (r : MonoidAlgebra O G) (m : M) :
    (chiComponentTensorEquiv (ℓ := ℓ) O G' hG' χ M
      (Ideal.Quotient.mk (chiComponentIdeal O G G' χ) r ⊗ₜ[MonoidAlgebra ℤ G] m) : O ⊗[ℤ] M) =
      chiProj (ℓ := ℓ) O G' hG' χ M (chiAct (ℓ := ℓ) O M r (1 ⊗ₜ[ℤ] m)) := by
  dsimp only [chiComponentTensorEquiv]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply,
    show ((_ : _ ≃+ _) (Ideal.Quotient.mk (chiComponentIdeal O G G' χ) r ⊗ₜ[MonoidAlgebra ℤ G] m)) =
      Ideal.Quotient.mk _ r ⊗ₜ[MonoidAlgebra ℤ G] m from rfl,
    quotSpanTensorEquiv_mk_tmul]
  exact congrArg (chiProj (ℓ := ℓ) O G' hG' χ M)
    (monoidAlgebraTensorEquiv_tmul (ℓ := ℓ) (G := G) O M r m)

end AlgebraicHelpers

end Lemma56

end Lib.BrumerStark.ClassNumber
