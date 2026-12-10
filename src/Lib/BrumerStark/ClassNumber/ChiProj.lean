module

public import Lib.BrumerStark.ClassNumber.Lemma55
public import Lib.BrumerStark.ClassNumber.Lemma56Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import Lib.BrumerStark.ClassNumber.PadicDVR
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
# `χ`-projectors on `O ⊗ M` (DK Lemma 5.6 helpers)

The idempotent `χ`-projector `chiProj` on `O ⊗[ℤ] M` for a prime-to-`ℓ` subgroup `G'` and its
basic properties, including vanishing on duals.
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

lemma isUnit_natCast_of_coprime_padicAlg {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    {n : ℕ} (hn : Nat.Coprime n ℓ) : IsUnit (n : O) := by
  have hℓ : (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have h0 : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0 := by simp [ZMod.natCast_self]
    have h1 := congrArg (PadicInt.toZMod ·) (hu.unit.mul_inv)
    rw [map_mul, map_one] at h1
    change PadicInt.toZMod (ℓ : ℤ_[ℓ]) * _ = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hu : IsUnit (n : ℤ_[ℓ]) := by
    by_contra hnu
    have hn_mem : (n : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr hn : IsCoprime (n : ℤ) ℓ)
    have h1 : (1 : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      have hcast : ((a : ℤ_[ℓ]) * n + b * ℓ : ℤ_[ℓ]) = 1 := by exact_mod_cast hab
      rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn_mem) (Ideal.mul_mem_left _ _ hℓ)
    exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  simpa using hu.map (algebraMap ℤ_[ℓ] O)

noncomputable def invCardG' (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type*} [Group G] (G' : Subgroup G) (hG' : Nat.Coprime (Nat.card G') ℓ) : O :=
  ((isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) hG').unit⁻¹ : Oˣ)

lemma invCardG'_mul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type*} [Group G] (G' : Subgroup G) (hG' : Nat.Coprime (Nat.card G') ℓ) :
    invCardG' (ℓ := ℓ) O G' hG' * (Nat.card G' : O) = 1 :=
  (isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) hG').unit.inv_mul

noncomputable def gSMul {G : Type} [Group G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) : M →ₗ[ℤ] M :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun m => MonoidAlgebra.of ℤ G g • m
      map_zero' := smul_zero _
      map_add' := fun _ _ => smul_add _ _ _ }

@[simp] lemma gSMul_apply {G : Type} [Group G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) (m : M) :
    gSMul M g m = MonoidAlgebra.of ℤ G g • m := rfl

noncomputable def chiProj (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    (O ⊗[ℤ] M) →ₗ[O] (O ⊗[ℤ] M) :=
  ∑ g : G', (invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) •
    (gSMul M (g : G)).baseChange O

lemma chiProj_tmul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] (o : O) (m : M) :
    chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) =
      ∑ g : G', ((invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) * o) ⊗ₜ[ℤ]
        (MonoidAlgebra.of ℤ G (g : G) • m) := by
  simp [chiProj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul']

lemma chiProj_g_smul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (g₀ : G') (o : O) (m : M) :
    chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ G (g₀ : G) • m)) =
      ((χ g₀ : Oˣ) : O) • chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) := by
  rw [chiProj_tmul, chiProj_tmul, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g₀)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hgm : MonoidAlgebra.of ℤ G (g : G) • (MonoidAlgebra.of ℤ G (g₀ : G) • m) =
      MonoidAlgebra.of ℤ G ((g * g₀ : G') : G) • m := by
    rw [← mul_smul, Subgroup.coe_mul, map_mul (MonoidAlgebra.of ℤ G)]
  rw [Equiv.coe_mulRight, hgm, TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  have hc : ((χ g⁻¹ : Oˣ) : O) = (χ g₀ : Oˣ) * (χ (g * g₀)⁻¹ : Oˣ) := by
    rw [← Units.val_mul, ← map_mul]; congr 2; group
  rw [hc]; ring

lemma chiProj_comp_chiProj (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] (x : O ⊗[ℤ] M) :
    chiProj (ℓ := ℓ) O G' hG' χ M (chiProj (ℓ := ℓ) O G' hG' χ M x) =
      chiProj (ℓ := ℓ) O G' hG' χ M x := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    rw [chiProj_tmul, map_sum]
    have hstep (g : G') :
        chiProj (ℓ := ℓ) O G' hG' χ M
          (((invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) * o) ⊗ₜ[ℤ]
            (MonoidAlgebra.of ℤ G (g : G) • m)) =
        invCardG' (ℓ := ℓ) O G' hG' • chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) := by
      rw [chiProj_g_smul, show ((invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) * o) ⊗ₜ[ℤ] m =
        (invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) • (o ⊗ₜ[ℤ] m) from
          (TensorProduct.smul_tmul' (R := ℤ) (invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) o m).symm,
        LinearMap.map_smul, smul_smul, mul_left_comm ((χ g : Oˣ) : O)]
      have h1 : ((χ g : Oˣ) : O) * (χ g⁻¹ : Oˣ) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [h1, mul_one]
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul O, smul_smul, mul_comm (Nat.card G' : O), invCardG'_mul, one_smul,
      ← chiProj_tmul]
  | add a b ha hb => simp [map_add, ha, hb]

lemma chiProj_eq_zero_of_smul_eq_self (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    (hℓ2 : ℓ ≠ 2) {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (g₀ : G') (hχ0 : χ g₀ = -1) (o : O) {m : M} (hm : MonoidAlgebra.of ℤ G (g₀ : G) • m = m) :
    chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) = 0 := by
  have hneg := chiProj_g_smul (ℓ := ℓ) O G' hG' χ g₀ o m
  rw [hm, hχ0, Units.val_neg, Units.val_one, neg_one_smul] at hneg
  have h2 : (2 : O) • chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  have h2cop : Nat.Coprime 2 ℓ := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
    hℓ2 (((Nat.dvd_prime (Fact.out : Nat.Prime ℓ)).mp hd).resolve_left (by decide)).symm
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) h2cop : IsUnit (2 : O))
  have h3 : ((u⁻¹ : Oˣ) : O) • ((u : Oˣ) : O) • chiProj (ℓ := ℓ) O G' hG' χ M (o ⊗ₜ[ℤ] m) = 0 := by
    simpa [hu] using congrArg (((u⁻¹ : Oˣ) : O) • ·) h2
  simpa [smul_smul] using h3

noncomputable def chiAct (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G]
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    MonoidAlgebra O G →ₐ[O] Module.End O (O ⊗[ℤ] M) :=
  MonoidAlgebra.lift O (O ⊗[ℤ] M →ₗ[O] O ⊗[ℤ] M) G
    { toFun := fun g => (gSMul M g).baseChange O
      map_one' := by ext m; simp [gSMul, ← MonoidAlgebra.one_def]
      map_mul' := fun g h => by ext m; simp [gSMul, ← mul_smul] }

lemma chiAct_charIdempotent (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    chiAct (ℓ := ℓ) O M ((MonoidAlgebra.mapDomainAlgHom O O G'.subtype) (TauCeti.charIdempotent χ)) =
      chiProj (ℓ := ℓ) O G' hG' χ M := by
  rw [TauCeti.charIdempotent_eq_sum]
  have hu := isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) (O := O) hG'
  have hinv : Ring.inverse (Nat.card G' : O) = invCardG' (ℓ := ℓ) O G' hG' := by
    rw [← hu.unit_spec, Ring.inverse_unit]; rfl
  rw [hinv]
  change (chiAct (ℓ := ℓ) O M) ((MonoidAlgebra.mapDomainAlgHom O O G'.subtype)
    (invCardG' (ℓ := ℓ) O G' hG' • ∑ a : G', (((χ a)⁻¹ : Oˣ) : O) • MonoidAlgebra.of O G' a)) = _
  rw [map_smul, map_sum, map_smul, map_sum, chiProj, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, map_smul, smul_smul, MonoidAlgebra.of_apply]
  change (invCardG' (ℓ := ℓ) O G' hG' * ((χ g)⁻¹ : Oˣ)) •
      (chiAct (ℓ := ℓ) O M) (MonoidAlgebra.mapDomain G'.subtype (MonoidAlgebra.single g 1)) =
    (invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ)) • LinearMap.baseChange O (gSMul M (g : G))
  rw [MonoidAlgebra.mapDomain_single, chiAct, MonoidAlgebra.lift_single]
  simp

lemma finite_O_tensor (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (M : Type*) [AddCommGroup M] [Finite M] :
    Finite (O ⊗[ℤ] M) := by
  let N := Nat.card M
  have : Finite (O ⧸ Ideal.span {(N : O)}) :=
    finite_quotient_span_natCast_of_isDVR_padicInt ℓ O Nat.card_pos.ne'
  let Λ := O ⧸ Ideal.span {(N : O)}
  have : Module.Finite ℤ M := Module.Finite.of_finite
  have : Finite (Λ ⊗[ℤ] M) := Module.finite_of_finite Λ
  let q : Λ →ₗ[ℤ] (M →ₗ[ℤ] O ⊗[ℤ] M) :=
    AddMonoidHom.toIntLinearMap <| QuotientAddGroup.lift (Ideal.span {(N : O)}).toAddSubgroup
      { toFun := fun o =>
          { toFun := fun m => o ⊗ₜ[ℤ] m
            map_add' := fun _ _ => TensorProduct.tmul_add o _ _
            map_smul' := fun n m => TensorProduct.tmul_smul n o m }
        map_zero' := by ext m; simp
        map_add' := fun _ _ => by ext m; simp [TensorProduct.add_tmul] }
      fun o ho => by
        rcases Ideal.mem_span_singleton.mp ho with ⟨r, rfl⟩
        ext m; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rw [← nsmul_eq_mul (n := N), TensorProduct.smul_tmul,
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard m), TensorProduct.tmul_zero]
  refine Finite.of_surjective (TensorProduct.lift q) fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul o m => exact ⟨Ideal.Quotient.mk _ o ⊗ₜ[ℤ] m, rfl⟩
  | add _ _ ha hb => rcases ha with ⟨xa, rfl⟩; rcases hb with ⟨xb, rfl⟩; exact ⟨xa + xb, map_add _ _ _⟩

noncomputable def zmodSmul (q : ℕ) (X : Type*) [AddCommGroup X]
    (hX : ∀ x : X, q • x = 0) : ZMod q →+ (X →+ X) :=
  ZMod.lift q ⟨{
    toFun := fun n : ℤ => n • AddMonoidHom.id X
    map_zero' := zero_zsmul _
    map_add' := fun a b => by rw [add_zsmul] }, by
    ext x; simp [hX x]⟩

noncomputable def oTensorToPi (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {ι : Type} (b : Module.Basis ι ℤ_[ℓ] O)
    (p : ℕ) (X : Type*) [AddCommGroup X] (hX : ∀ x : X, (ℓ ^ p) • x = 0) :
    (O ⊗[ℤ] X) →+ (ι → X) :=
  (TensorProduct.lift
    { toFun := fun o' =>
        { toFun := fun x i => zmodSmul (ℓ ^ p) X hX (PadicInt.toZModPow p (b.repr o' i)) x
          map_add' := fun _ _ => by ext i; simp [map_add]
          map_smul' := fun (n : ℤ) _ => by ext i; simp [map_zsmul] }
      map_add' := fun _ _ => by ext x i; simp [map_add]
      map_smul' := fun (n : ℤ) o' => by
        ext x i
        change zmodSmul (ℓ ^ p) X hX (PadicInt.toZModPow p (b.repr (n • o') i)) x = _
        rw [show n • o' = (n : ℤ_[ℓ]) • o' from by simp [Algebra.smul_def],
          map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          show (n : ℤ_[ℓ]) * b.repr o' i = n • b.repr o' i from by simp [zsmul_eq_mul],
          map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]
        simp } : (O ⊗[ℤ] X) →ₗ[ℤ] (ι → X)).toAddMonoidHom

lemma chiProj_dual_eq_zero_of_eq_zero (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (K : Type) [AddCommGroup K] [Finite K] [Module (MonoidAlgebra ℤ G) K]
    (Kdual : Type) [AddCommGroup Kdual] [Module (MonoidAlgebra ℤ G) Kdual]
    (eDual : Kdual ≃+ (K →+ AddCircle (1 : ℚ)))
    (heDual : ∀ (g : G) (φ : Kdual) (k : K),
      eDual (MonoidAlgebra.of ℤ G g • φ) k = eDual φ (MonoidAlgebra.of ℤ G g⁻¹ • k))
    (hzero : ∀ k : K, chiProj (ℓ := ℓ) O G' hG' χ⁻¹ K (1 ⊗ₜ[ℤ] k) = 0)
    (o : O) (φ : Kdual) :
    chiProj (ℓ := ℓ) O G' hG' χ Kdual (o ⊗ₜ[ℤ] φ) = 0 := by
  classical
  let N := Nat.card K
  have hN : N ≠ 0 := Nat.card_pos.ne'
  let p := multiplicity ℓ N
  let q := ℓ ^ p
  let m := N / q
  have hq : 0 < q := pow_pos (Fact.out : Nat.Prime ℓ).pos p
  have : NeZero q := ⟨hq.ne'⟩
  have hqm : q * m = N := Nat.mul_div_cancel' (pow_multiplicity_dvd ℓ N)
  have hm_cop : Nat.Coprime m ℓ := ((Fact.out : Nat.Prime ℓ).coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ =>
    absurd ((multiplicity_dvd_iff_le hN).mp ⟨t, by rw [← hqm, ht, pow_succ']; ring⟩)
      (Nat.not_succ_le_self p)).symm
  have hum : IsUnit (m : O) := isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) hm_cop
  let o₁ : O := (hum.unit⁻¹ : Oˣ) * o
  let φ₁ : Kdual := m • φ
  rw [show o ⊗ₜ[ℤ] φ = o₁ ⊗ₜ[ℤ] φ₁ from by
    rw [show o₁ ⊗ₜ[ℤ] φ₁ = ((m : ℕ) • o₁) ⊗ₜ[ℤ] φ from (TensorProduct.smul_tmul m o₁ φ).symm]
    simp [o₁, nsmul_eq_mul, ← mul_assoc]]
  have hqφ₁ : ∀ k : K, q • eDual φ₁ k = 0 := fun k => by
    change q • eDual (m • φ) k = 0
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← mul_nsmul', hqm, ← map_nsmul (eDual φ) N k,
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard k), map_zero]
  choose ψZ_fun hψZ using fun k => ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero q (hqφ₁ k)
  let ψZ : K →+ ZMod q :=
    AddMonoidHom.mk' ψZ_fun fun a b => ZMod.toRatAddCircle_injective q (by simp [map_add, hψZ])
  have : Module.Free ℤ_[ℓ] O := moduleFree_padicInt_of_isDVR O
  let b := Module.Free.chooseBasis ℤ_[ℓ] O
  let ι := Module.Free.ChooseBasisIndex ℤ_[ℓ] O
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ_[ℓ] O
  have hfwd_inj (X : Type) [AddCommGroup X] (hX : ∀ x : X, q • x = 0) :
      Function.Injective (oTensorToPi (ℓ := ℓ) O b p X hX) := by
    let inv : (ι → X) →+ (O ⊗[ℤ] X) :=
      { toFun := fun f => ∑ i : ι, b i ⊗ₜ[ℤ] f i
        map_zero' := by simp
        map_add' := fun _ _ => by simp [TensorProduct.tmul_add, Finset.sum_add_distrib] }
    refine Function.HasLeftInverse.injective ⟨inv, fun z => ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul o' x =>
      simp only [inv, oTensorToPi, LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      conv_rhs => rw [← b.sum_repr o', TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      let c := PadicInt.toZModPow p (b.repr o' i)
      have hc : (c.val : ℤ_[ℓ]) - b.repr o' i ∈ RingHom.ker (PadicInt.toZModPow p) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero, ZMod.natCast_zmod_val]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hc
      rcases hc with ⟨r, hr⟩
      have hrep : b.repr o' i = (c.val : ℤ_[ℓ]) - (q : ℤ_[ℓ]) * r := by
        simp only [q, Nat.cast_pow]; linear_combination -hr
      have hsmul : zmodSmul q X hX c x = c.val • x := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c, show ((c.val : ℕ) : ZMod q) = ((c.val : ℤ) : ZMod q) from by simp]
        unfold zmodSmul; rw [ZMod.lift_coe]
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, natCast_zsmul]; rfl
      have hqzero : (((q : ℤ_[ℓ]) * r) • b i) ⊗ₜ[ℤ] x = 0 := by
        rw [show ((q : ℤ_[ℓ]) * r) • b i = q • (r • b i) from by simp [← nsmul_eq_mul],
          TensorProduct.smul_tmul, hX x, TensorProduct.tmul_zero]
      have hcz : (c.val : ℤ_[ℓ]) • b i = (c.val : ℤ) • b i := by
        simp only [Algebra.smul_def, map_natCast]
      rw [hsmul, hrep, sub_smul, TensorProduct.sub_tmul, hqzero, sub_zero, hcz,
        TensorProduct.smul_tmul, natCast_zsmul]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  have hqZMod : ∀ z : ZMod q, q • z = 0 := fun z => by simp [nsmul_eq_mul, ZMod.natCast_self]
  have hqK : ∀ α : K →+ ZMod q, q • α = 0 := fun α => by ext k; exact hqZMod (α k)
  let liftK : (K →+ ZMod q) →+ Kdual :=
    { toFun := fun α => eDual.symm ((ZMod.toRatAddCircle q).comp α)
      map_zero' := by simp [map_zero]
      map_add' := fun _ _ => by rw [← map_add]; congr 1; ext k; simp [map_add] }
  let S : O ⊗[ℤ] (K →+ ZMod q) :=
    ∑ g : G', (invCardG' (ℓ := ℓ) O G' hG' * (χ g⁻¹ : Oˣ) * o₁) ⊗ₜ[ℤ]
      (ψZ.comp (gSMul K (g : G)⁻¹).toAddMonoidHom)
  have hmapS : LinearMap.baseChange O (liftK.toIntLinearMap) S =
      chiProj (ℓ := ℓ) O G' hG' χ Kdual (o₁ ⊗ₜ[ℤ] φ₁) := by
    rw [chiProj_tmul, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, liftK,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1; apply eDual.injective; rw [eDual.apply_symm_apply]; ext k
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, gSMul_apply,
      show ZMod.toRatAddCircle q (ψZ _) = eDual φ₁ _ from hψZ _]
    exact (heDual (g : G) φ₁ k).symm
  have hfwdS : oTensorToPi (ℓ := ℓ) O b p (K →+ ZMod q) hqK S = 0 := by
    ext i k
    simp only [S, map_sum, Finset.sum_apply, oTensorToPi, LinearMap.toAddMonoidHom_coe,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      AddMonoidHom.zero_apply]
    have hsum_k : ∀ (f : G' → K →+ ZMod q), (∑ g : G', f g) k = ∑ g : G', f g k := fun f => by
      induction Finset.univ (α := G') using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_k]
    have hk1 := congrArg (fun z => oTensorToPi (ℓ := ℓ) O b p (ZMod q) hqZMod z i)
      (by rw [hzero k, smul_zero, map_zero] :
        LinearMap.baseChange O (ψZ.toIntLinearMap)
          (o₁ • chiProj (ℓ := ℓ) O G' hG' χ⁻¹ K (1 ⊗ₜ[ℤ] k)) = 0)
    rw [map_zero, chiProj_tmul, Finset.smul_sum, map_sum, map_sum] at hk1
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.baseChange_tmul,
      AddMonoidHom.coe_toIntLinearMap, Finset.sum_apply, oTensorToPi, LinearMap.toAddMonoidHom_coe,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk1
    rw [← hk1]
    refine Fintype.sum_equiv (Equiv.inv G') _ _ fun g => ?_
    have hz (c : ZMod q) (α : K →+ ZMod q) :
        (zmodSmul q (K →+ ZMod q) hqK c α) k = zmodSmul q (ZMod q) hqZMod c (α k) := by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c; simp [zmodSmul, ZMod.lift_coe]
    rw [hz]; congr 2; simp [mul_comm o₁, mul_assoc]
  have hS0 : S = 0 := hfwd_inj (K →+ ZMod q) hqK (by simpa using hfwdS)
  rw [← hmapS, hS0, map_zero]

end AlgebraicHelpers

end Lemma56

end Lib.BrumerStark.ClassNumber
