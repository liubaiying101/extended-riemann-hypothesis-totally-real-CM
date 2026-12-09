module

public import Lib.BrumerStark.ClassNumber.MinusFormula
import Lib.BrumerStark.ClassNumber.PadicDVR
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Module.CharacterModule

/-!
# Order of the minus part of `Cl^T(H)^∨ ⊗ O` (DK Lemma 5.3, eq. (64))

For a CM abelian extension `H / K`, an odd prime `ℓ` and a finite `ℤ_[ℓ]`-DVR `O` of rank `d`,
`#(O[G]⁻ ⊗_{ℤ[G]} Cl^T(H)^∨) = (#Cl^T(H)_ℓ⁻)^d`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

private lemma exists_bezout {a b : ℕ} (h : Nat.Coprime a b) : ∃ u v : ℤ, u * (a : ℤ) + v * (b : ℤ) = 1 :=
  ⟨Nat.gcdA a b, Nat.gcdB a b, by have := Nat.gcd_eq_gcd_ab a b; rw [h, Nat.cast_one] at this; linarith⟩

private lemma eq_zero_of_coprime_smul {A : Type*} [AddCommGroup A] {a b : ℕ}
    (h : Nat.Coprime a b) {x : A} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  obtain ⟨u, v, huv⟩ := exists_bezout h
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = (u * (a : ℤ) + v * (b : ℤ)) • x := by rw [huv]
    _ = u • (a • x) + v • (b • x) := by rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
    _ = 0 := by rw [ha, hb, zsmul_zero, zsmul_zero, add_zero]

private lemma exists_ell_factorization (ℓ N : ℕ) [Fact ℓ.Prime] (hN : 0 < N) :
    ∃ a m : ℕ, ℓ ^ a * m = N ∧ Nat.Coprime m ℓ :=
  ⟨N.factorization ℓ, N / ℓ ^ (N.factorization ℓ),
    Nat.mul_div_cancel' (Nat.ordProj_dvd N ℓ), (Nat.coprime_ordCompl Fact.out hN.ne').symm⟩

private lemma coprime_two_pow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (n : ℕ) : Nat.Coprime 2 (ℓ ^ n) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
    hℓ (((Nat.dvd_prime Fact.out).mp h).resolve_left (by norm_num)).symm).pow_right n

private lemma nsmul_zsmul_comm {A : Type*} [AddCommGroup A] (k : ℕ) (z : ℤ) (x : A) :
    k • (z • x) = z • (k • x) := by rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul]

private lemma card_minusGroupRing_tensor_eq {O G : Type} [CommRing O] [CommGroup G] (c : G)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    let φ : M →ₗ[MonoidAlgebra ℤ G] M :=
      LinearMap.lsmul (MonoidAlgebra ℤ G) M (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1)
    Nat.card (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] M) = Nat.card (O ⊗[ℤ] (M ⧸ LinearMap.range φ)) := by
  intro φ; let R := minusGroupRing O G c; let K := LinearMap.range φ; let Q := M ⧸ K; let N := O ⊗[ℤ] Q
  let actQ (g : G) : Q →ₗ[ℤ] Q :=
    (LinearMap.lsmul (MonoidAlgebra ℤ G) Q (MonoidAlgebra.single g (1 : ℤ))).toAddMonoidHom.toIntLinearMap
  let actG : G →* Module.End O N :=
    { toFun := fun g ↦ TensorProduct.AlgebraTensorModule.map LinearMap.id (actQ g)
      map_one' := LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul o q => change o ⊗ₜ[ℤ] (MonoidAlgebra.single (1 : G) (1 : ℤ) • q) = o ⊗ₜ[ℤ] q; rw [← MonoidAlgebra.one_def, one_smul]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul o q =>
          change o ⊗ₜ[ℤ] (MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) • q) =
            o ⊗ₜ[ℤ] (MonoidAlgebra.single g₁ (1 : ℤ) • (MonoidAlgebra.single g₂ (1 : ℤ) • q))
          rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂] }
  let actOG : MonoidAlgebra O G →ₐ[O] Module.End O N :=
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId O (Module.End O N)) actG fun o g ↦ LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul o' q => simp [actG, Algebra.ofId_apply]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hactOG : ∀ (g : G) (o o' : O) (q : Q),
      actOG (MonoidAlgebra.single g o) (o' ⊗ₜ[ℤ] q) = (o * o') ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • q) :=
    fun g o o' q ↦ by
      change (MonoidAlgebra.liftNC (Algebra.ofId O (Module.End O N) : O →+* Module.End O N) actG
        (MonoidAlgebra.single g o)) _ = _; rw [MonoidAlgebra.liftNC_single]; rfl
  have hker : Ideal.span {MonoidAlgebra.single (1 : G) (1 : O) + MonoidAlgebra.single c 1} ≤
      RingHom.ker actOG.toRingHom := Ideal.span_le.mpr <| by
    rintro _ rfl; rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add]
    refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul o q =>
      obtain ⟨m, rfl⟩ := K.mkQ_surjective q
      simp only [LinearMap.add_apply, hactOG, one_mul, LinearMap.zero_apply]; rw [← TensorProduct.tmul_add, ← add_smul]
      have h0 : (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1) • K.mkQ m = 0 := by
        rw [← K.mkQ.map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨m, rfl⟩
      rw [h0, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => simp only [LinearMap.add_apply, LinearMap.zero_apply] at h₁ h₂ ⊢; rw [map_add, map_add, add_add_add_comm, h₁, h₂, add_zero]
  let mkR : MonoidAlgebra O G →+* R := Ideal.Quotient.mk _
  let actR : R →+* Module.End O N := Ideal.Quotient.lift _ actOG.toRingHom fun _ h ↦ RingHom.mem_ker.mp (hker h)
  have hactR : ∀ (g : G) (o o' : O) (q : Q),
      actR (mkR (MonoidAlgebra.single g o)) (o' ⊗ₜ[ℤ] q) = (o * o') ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • q) :=
    fun g o o' q ↦ by change (Ideal.Quotient.lift _ actOG.toRingHom _ (Ideal.Quotient.mk _ _)) _ = _; rw [Ideal.Quotient.lift_mk]; exact hactOG g o o' q
  let _ : Module R N :=
    { smul := fun r x ↦ actR r x, one_smul := fun x ↦ by change actR 1 x = x; rw [map_one]; rfl
      mul_smul := fun r s x ↦ by change actR (r * s) x = actR r (actR s x); rw [map_mul]; rfl
      smul_zero := fun r ↦ map_zero (actR r), smul_add := fun r ↦ map_add (actR r)
      add_smul := fun r s x ↦ by change actR (r + s) x = actR r x + actR s x; rw [map_add]; rfl
      zero_smul := fun x ↦ by change actR 0 x = 0; rw [map_zero]; rfl }
  let _ : Module (MonoidAlgebra ℤ G) N := Module.compHom N (algebraMap ℤ[G] R)
  have hact_tmul : ∀ (z : ℤ[G]) (m : M), z • ((1 : O) ⊗ₜ[ℤ] K.mkQ m) = (1 : O) ⊗ₜ[ℤ] K.mkQ (z • m) := fun z m ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [add_smul, add_smul, map_add, TensorProduct.tmul_add, ha, hb]
    | single g a =>
      have h1 : MonoidAlgebra.single g a • ((1 : O) ⊗ₜ[ℤ] K.mkQ m) = (a : O) ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • K.mkQ m) := by
        change actR (algebraMap ℤ[G] R (MonoidAlgebra.single g a)) ((1 : O) ⊗ₜ[ℤ] K.mkQ m) = _
        rw [IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def,
          MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq]
        exact (hactR g (a : O) 1 (K.mkQ m)).trans (by rw [mul_one])
      rw [h1, show (a : O) ⊗ₜ[ℤ] (MonoidAlgebra.single g (1 : ℤ) • K.mkQ m) = (1 : O) ⊗ₜ[ℤ] (a • (MonoidAlgebra.single g (1 : ℤ) • K.mkQ m)) by
        rw [← zsmul_one a, TensorProduct.smul_tmul]]
      congr 1; change a • K.mkQ (MonoidAlgebra.single g (1 : ℤ) • m) = K.mkQ (MonoidAlgebra.single g a • m)
      rw [← map_zsmul K.mkQ, show MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℤ) by simp [MonoidAlgebra.smul_single]]
      exact congrArg K.mkQ ((AddMonoidHom.mk' (fun r : ℤ[G] ↦ r • m) (fun _ _ ↦ add_smul _ _ _)).map_zsmul a (MonoidAlgebra.single g 1)).symm
  let fwd : (R ⊗[ℤ[G]] M) →+ N := (TensorProduct.lift
    { toFun := fun r : R ↦
        { toFun := fun m : M ↦ r • ((1 : O) ⊗ₜ[ℤ] K.mkQ m)
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add, smul_add]
          map_smul' := fun z m ↦ by
            change r • ((1 : O) ⊗ₜ[ℤ] K.mkQ (z • m)) = (algebraMap ℤ[G] R z) • (r • ((1 : O) ⊗ₜ[ℤ] K.mkQ m))
            rw [← hact_tmul z m]; change r • ((algebraMap ℤ[G] R z) • ((1 : O) ⊗ₜ[ℤ] K.mkQ m)) = _; rw [← mul_smul, mul_comm, mul_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun z r ↦ LinearMap.ext fun m ↦ by
        change ((algebraMap ℤ[G] R z * r) • ((1 : O) ⊗ₜ[ℤ] K.mkQ m)) = (algebraMap ℤ[G] R z) • (r • ((1 : O) ⊗ₜ[ℤ] K.mkQ m)); rw [mul_smul] }).toAddMonoidHom
  let bwdM (o : O) : M →ₗ[ℤ] (R ⊗[ℤ[G]] M) :=
    (AddMonoidHom.mk' (fun m : M ↦ mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] m) (fun _ _ ↦ TensorProduct.tmul_add _ _ _)).toIntLinearMap
  let bwdQ (o : O) : Q →ₗ[ℤ] (R ⊗[ℤ[G]] M) := (K.restrictScalars ℤ).liftQ (bwdM o) <| by
    rintro _ ⟨m, rfl⟩; rw [LinearMap.mem_ker]; change mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] ((MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1) • m) = 0
    rw [← TensorProduct.smul_tmul]
    have hzero : (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1) • mkR (MonoidAlgebra.single 1 o) = 0 := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def,
        map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq, map_one]
      change mkR (MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1) * mkR (MonoidAlgebra.single 1 o) = 0
      rw [show mkR (MonoidAlgebra.single 1 (1 : O) + MonoidAlgebra.single c 1) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
    rw [hzero, TensorProduct.zero_tmul]
  let bwd : N →+ (R ⊗[ℤ[G]] M) := (TensorProduct.lift
    (AddMonoidHom.mk' bwdQ fun o₁ o₂ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨m, rfl⟩ := K.mkQ_surjective q
      change mkR (MonoidAlgebra.single 1 (o₁ + o₂)) ⊗ₜ[ℤ[G]] m = mkR (MonoidAlgebra.single 1 o₁) ⊗ₜ[ℤ[G]] m + mkR (MonoidAlgebra.single 1 o₂) ⊗ₜ[ℤ[G]] m
      simp [MonoidAlgebra.single_add, TensorProduct.add_tmul]).toIntLinearMap).toAddMonoidHom
  have hleft : ∀ t, bwd (fwd t) = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
      obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction r₀ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
      | single g o =>
        change bwd (actR (mkR (MonoidAlgebra.single g o)) ((1 : O) ⊗ₜ[ℤ] K.mkQ m)) = _; rw [hactR, mul_one]
        change mkR (MonoidAlgebra.single 1 o) ⊗ₜ[ℤ[G]] (MonoidAlgebra.single g (1 : ℤ) • m) = _; rw [← TensorProduct.smul_tmul]; congr 1
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ[G] (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def,
          MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq, map_one]
        change mkR (MonoidAlgebra.single g (1 : O)) * mkR (MonoidAlgebra.single 1 o) = _; rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hright : ∀ t, fwd (bwd t) = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul o q => obtain ⟨m, rfl⟩ := K.mkQ_surjective q; change actR (mkR (MonoidAlgebra.single 1 o)) ((1 : O) ⊗ₜ[ℤ] K.mkQ m) = _; rw [hactR, mul_one, ← MonoidAlgebra.one_def, one_smul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact Nat.card_congr ⟨fwd, bwd, hleft, hright⟩

private def pPrimarySubgroup (ℓ : ℕ) (Q : Type*) [AddCommGroup Q] : AddSubgroup Q where
  carrier := {q | ∃ n : ℕ, (ℓ ^ n) • q = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro x y ⟨m, hm⟩ ⟨n, hn⟩; refine ⟨m + n, ?_⟩; rw [nsmul_add, pow_add, mul_nsmul, hm, nsmul_zero, zero_add, mul_comm (ℓ ^ m), mul_nsmul, hn, nsmul_zero]
  neg_mem' := by rintro x ⟨n, hn⟩; exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

private lemma card_padicInt_tensor_eq (ℓ : ℕ) [Fact ℓ.Prime] (Q : Type*) [AddCommGroup Q] [Finite Q] :
    Nat.card (ℤ_[ℓ] ⊗[ℤ] Q) = Nat.card (pPrimarySubgroup ℓ Q) := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨a, m, hN_eq, hcop_m⟩ := exists_ell_factorization ℓ (Nat.card Q) Nat.card_pos
  obtain ⟨u, v, huv⟩ := exists_bezout (hcop_m.pow_right a)
  have hQ_ann : ∀ x : pPrimarySubgroup ℓ Q, (ℓ ^ a) • x = 0 := fun ⟨x, n, hx⟩ ↦ by
    ext; change ℓ ^ a • x = 0
    exact eq_zero_of_coprime_smul (hcop_m.pow_right n)
      (by rw [← mul_nsmul, hN_eq, card_nsmul_eq_zero']) (by rw [← mul_nsmul, mul_comm (ℓ ^ a), mul_nsmul, hx, nsmul_zero])
  let π : Q →+ pPrimarySubgroup ℓ Q :=
    { toFun := fun q ↦ ⟨(u * (m : ℤ)) • q, a, by rw [nsmul_zsmul_comm, mul_zsmul, natCast_zsmul, ← mul_nsmul, hN_eq, card_nsmul_eq_zero', zsmul_zero]⟩
      map_zero' := Subtype.ext (zsmul_zero _), map_add' := fun _ _ ↦ Subtype.ext (zsmul_add _ _ _) }
  let zsmulEnd : ℤ →+ AddMonoid.End (pPrimarySubgroup ℓ Q) :=
    { toFun := fun k ↦ { toFun := fun x ↦ k • x, map_zero' := zsmul_zero k, map_add' := smul_add k }
      map_zero' := AddMonoidHom.ext fun x ↦ zero_zsmul x, map_add' := fun a b ↦ AddMonoidHom.ext fun x ↦ add_zsmul x a b }
  let zmodToEnd : ZMod (ℓ ^ a) →+ AddMonoid.End (pPrimarySubgroup ℓ Q) :=
    ZMod.lift (ℓ ^ a) ⟨zsmulEnd, AddMonoidHom.ext fun x ↦ by change ((ℓ ^ a : ℕ) : ℤ) • x = 0; rw [natCast_zsmul, hQ_ann x]⟩
  have hzmodToEnd_int : ∀ (k : ℤ) (x : pPrimarySubgroup ℓ Q), zmodToEnd (k : ZMod (ℓ ^ a)) x = k • x :=
    fun k x ↦ by dsimp only [zmodToEnd]; rw [ZMod.lift_coe]; rfl
  let fwd : (ℤ_[ℓ] ⊗[ℤ] Q) →+ pPrimarySubgroup ℓ Q := (TensorProduct.lift
    { toFun := fun r : ℤ_[ℓ] ↦
        { toFun := fun q : Q ↦ zmodToEnd (PadicInt.toZModPow a r) (π q)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun k q ↦ by change zmodToEnd _ (π (k • q)) = (RingHom.id ℤ k) • zmodToEnd _ (π q); rw [RingHom.id_apply, map_zsmul, map_zsmul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun k r ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; rw [map_zsmul (PadicInt.toZModPow a), map_zsmul zmodToEnd]; rfl }).toAddMonoidHom
  let bwd : pPrimarySubgroup ℓ Q →+ (ℤ_[ℓ] ⊗[ℤ] Q) :=
    { toFun := fun x ↦ (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] x.1, map_zero' := TensorProduct.tmul_zero _ _, map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
  have hm_unit : IsUnit (m : ℤ_[ℓ]) := by
    by_contra hnu; rw [← Int.cast_natCast m, PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd, Int.natCast_dvd_natCast] at hnu
    exact hp.not_dvd_one (hcop_m.gcd_eq_one ▸ Nat.dvd_gcd hnu dvd_rfl)
  obtain ⟨mu, hmu⟩ := hm_unit
  have hleft : ∀ t, bwd (fwd t) = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul r q =>
      have hm_kill : (m : ℤ) • (q - (π q).1) = 0 := by
        have h1 : q - (π q).1 = (v * ((ℓ ^ a : ℕ) : ℤ)) • q := by
          change q - (u * (m : ℤ)) • q = _; nth_rw 1 [← one_zsmul q, ← huv]; rw [add_zsmul, add_sub_cancel_left]
        rw [h1, ← mul_zsmul, mul_comm (m : ℤ), mul_assoc, mul_zsmul, ← Nat.cast_mul, hN_eq, natCast_zsmul, card_nsmul_eq_zero', zsmul_zero]
      have hq_diff : r ⊗ₜ[ℤ] (q - (π q).1) = 0 := calc
        r ⊗ₜ[ℤ] (q - (π q).1) = (r * ((mu⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((mu : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) ⊗ₜ[ℤ] (q - (π q).1) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = ((m : ℤ) • (r * ((mu⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))) ⊗ₜ[ℤ] (q - (π q).1) := by rw [hmu, ← Int.cast_natCast m, zsmul_eq_mul, mul_comm ((m : ℤ) : ℤ_[ℓ])]
        _ = (r * ((mu⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) ⊗ₜ[ℤ] ((m : ℤ) • (q - (π q).1)) := TensorProduct.smul_tmul _ _ _
        _ = 0 := by rw [hm_kill, TensorProduct.tmul_zero]
      have hrq_eq : r ⊗ₜ[ℤ] q = r ⊗ₜ[ℤ] (π q).1 := by rw [← sub_eq_zero, ← TensorProduct.tmul_sub, hq_diff]
      let k : ℕ := (PadicInt.toZModPow a r).val
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (show r - (k : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ a} by
        rw [← PadicInt.ker_toZModPow a, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
      have h_fwd : fwd (r ⊗ₜ[ℤ] q) = (k : ℤ) • π q := by
        change zmodToEnd (PadicInt.toZModPow a r) (π q) = _; rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow a r), ← Int.cast_natCast k, hzmodToEnd_int]
      change bwd (fwd (r ⊗ₜ[ℤ] q)) = r ⊗ₜ[ℤ] q; rw [h_fwd, hrq_eq]; change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] ((k : ℤ) • (π q).1) = _
      rw [eq_add_of_sub_eq' hs, TensorProduct.add_tmul, ← TensorProduct.smul_tmul, zsmul_one, Int.cast_natCast]
      have hqa : (ℓ ^ a) • (π q).1 = 0 := by simpa using congrArg Subtype.val (hQ_ann (π q))
      have hkill : (((ℓ : ℤ_[ℓ]) ^ a) * s) ⊗ₜ[ℤ] (π q).1 = 0 := by
        rw [show ((ℓ : ℤ_[ℓ]) ^ a) * s = ((ℓ ^ a : ℕ) : ℤ_[ℓ]) * s by push_cast; rfl, ← Int.cast_natCast (ℓ ^ a),
          ← zsmul_eq_mul, TensorProduct.smul_tmul, natCast_zsmul, hqa, TensorProduct.tmul_zero]
      rw [hkill, add_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hright : ∀ x, fwd (bwd x) = x := fun x ↦ by
    change zmodToEnd (PadicInt.toZModPow a 1) (π x.1) = x; rw [map_one, ← Int.cast_one, hzmodToEnd_int, one_zsmul]; ext
    change (u * (m : ℤ)) • x.1 = x.1
    have hxa : (ℓ ^ a) • x.1 = 0 := by simpa using congrArg Subtype.val (hQ_ann x)
    nth_rw 2 [← one_zsmul x.1]; rw [← huv, add_zsmul, mul_zsmul x.1 v ((ℓ ^ a : ℕ) : ℤ), natCast_zsmul, hxa, zsmul_zero, add_zero]
  exact Nat.card_congr ⟨fwd, bwd, hleft, hright⟩

private lemma card_pPrimary_quot_eq_rayClassMinusP {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (T : Finset (HeightOneSpectrum (𝓞 K))) :
    let G := H ≃ₐ[K] H; let c := cmConjAut K H; let M := tauCetiRayDualModuleT K H T
    let φ : M →ₗ[MonoidAlgebra ℤ G] M :=
      LinearMap.lsmul (MonoidAlgebra ℤ G) M (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1)
    Nat.card (pPrimarySubgroup ℓ (M ⧸ LinearMap.range φ)) = Nat.card (rayClassMinusP K H T ℓ) := by
  intro G c M φ
  let R := RayClassGroup (smoothingModulusT K H T); let cR := rayClassAutT T c
  have hcR : ∀ x : R, cR (cR x) = x := fun x ↦ by
    dsimp only [cR]; rw [← MonoidHom.comp_apply, ← rayClassAutT_mul, cmConjAut_mul_self, rayClassAutT_one]; rfl
  let eM := (tauCetiRayDualRepT K H T).asModuleEquiv
  have heM_c : ∀ (f : M) (x : R),
      eM (MonoidAlgebra.single c (1 : ℤ) • f) (Additive.ofMul x) = eM f (Additive.ofMul (cR x)) := fun f x ↦ by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
    change (eM f) (Additive.ofMul (rayClassAutT T c⁻¹ x)) = _; rw [inv_eq_of_mul_eq_one_right (cmConjAut_mul_self K H)]
  let M_ell_minus : AddSubgroup M :=
    { carrier := {f | (∃ n : ℕ, (ℓ ^ n) • f = 0) ∧ MonoidAlgebra.single c (1 : ℤ) • f = -f}
      zero_mem' := ⟨⟨0, nsmul_zero _⟩, by rw [smul_zero, neg_zero]⟩
      add_mem' := by rintro f g ⟨hf, hfc⟩ ⟨hg, hgc⟩; exact ⟨(pPrimarySubgroup ℓ M).add_mem hf hg, by rw [smul_add, hfc, hgc, neg_add]⟩
      neg_mem' := by rintro f ⟨hf, hfc⟩; exact ⟨(pPrimarySubgroup ℓ M).neg_mem hf, by rw [smul_neg, hfc, neg_neg]⟩ }
  let Q_ell := pPrimarySubgroup ℓ (M ⧸ LinearMap.range φ)
  let toQ : M_ell_minus →+ Q_ell :=
    { toFun := fun f ↦ ⟨(LinearMap.range φ).mkQ f.1, by obtain ⟨n, hn⟩ := f.2.1; exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have htoQ_bij : Function.Bijective toQ := by
    refine ⟨(injective_iff_map_eq_zero toQ).mpr fun f hf ↦ ?_, fun ⟨q, n, hqn⟩ ↦ ?_⟩
    · obtain ⟨g, hg⟩ := show f.1 ∈ LinearMap.range φ by rw [← (LinearMap.range φ).ker_mkQ, LinearMap.mem_ker]; exact congrArg Subtype.val hf
      have hcf : MonoidAlgebra.single c (1 : ℤ) • f.1 = f.1 := by
        rw [← hg]; change MonoidAlgebra.single c (1 : ℤ) • ((MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1) • g) = _
        rw [← mul_smul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one, cmConjAut_mul_self, add_comm]; rfl
      have h2f : (2 : ℕ) • f.1 = 0 := by rw [two_nsmul, ← neg_eq_iff_add_eq_zero, ← f.2.2, hcf]
      obtain ⟨m, hm⟩ := f.2.1; exact Subtype.ext (eq_zero_of_coprime_smul (coprime_two_pow hℓ m) h2f hm)
    · obtain ⟨f, rfl⟩ := (LinearMap.range φ).mkQ_surjective q
      obtain ⟨a, m, hNM_eq, hcop_m⟩ := exists_ell_factorization ℓ (Nat.card M) Nat.card_pos
      obtain ⟨x, y, hxy⟩ := exists_bezout (hcop_m.pow_right n)
      let f₁ := (x * (m : ℤ)) • f
      have hf₁_ell : (ℓ ^ a) • f₁ = 0 := by
        change (ℓ ^ a) • ((x * (m : ℤ)) • f) = 0
        rw [nsmul_zsmul_comm, mul_zsmul, natCast_zsmul, ← mul_nsmul, hNM_eq, card_nsmul_eq_zero', zsmul_zero]
      obtain ⟨s, t, hst⟩ := exists_bezout (coprime_two_pow hℓ a)
      have hst' : s * (2 : ℤ) + t * ((ℓ ^ a : ℕ) : ℤ) = 1 := by norm_num at hst; exact hst
      let h := s • (f₁ - MonoidAlgebra.single c (1 : ℤ) • f₁)
      have hh_ell : (ℓ ^ a) • h = 0 := by
        dsimp only [h]; rw [nsmul_zsmul_comm, nsmul_sub, hf₁_ell, zero_sub, smul_neg, neg_eq_zero]
        change s • (ℓ ^ a) • (LinearMap.lsmul (MonoidAlgebra ℤ G) M (MonoidAlgebra.single c 1)) f₁ = 0
        rw [← map_nsmul, hf₁_ell, map_zero, smul_zero]
      have hh_c : MonoidAlgebra.single c (1 : ℤ) • h = -h := by
        dsimp only [h]; rw [smul_comm, smul_sub, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, cmConjAut_mul_self, ← MonoidAlgebra.one_def, one_smul, ← neg_sub, smul_neg]
      refine ⟨⟨h, ⟨a, hh_ell⟩, hh_c⟩, Subtype.ext ?_⟩; change (LinearMap.range φ).mkQ h = (LinearMap.range φ).mkQ f
      have h1 : (LinearMap.range φ).mkQ f₁ = (LinearMap.range φ).mkQ f := by
        dsimp only [f₁]; rw [map_zsmul, ← sub_eq_zero]; nth_rw 2 [← one_zsmul ((LinearMap.range φ).mkQ f)]
        rw [← sub_smul, show x * (m : ℤ) - 1 = (-y) * ((ℓ ^ n : ℕ) : ℤ) by linarith, mul_zsmul, natCast_zsmul, hqn, zsmul_zero]
      have h2 : f₁ - h ∈ LinearMap.range φ := by
        refine ⟨s • f₁, ?_⟩; change (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1) • (s • f₁) = f₁ - h
        rw [smul_comm, add_smul, ← MonoidAlgebra.one_def, one_smul]; dsimp only [h]
        have h3 : (s * (2 : ℤ)) • f₁ = f₁ := by
          rw [show s * (2 : ℤ) = 1 - t * ((ℓ ^ a : ℕ) : ℤ) by linarith [hst'], sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hf₁_ell, zsmul_zero]; simp
        calc s • (f₁ + MonoidAlgebra.single c (1 : ℤ) • f₁)
            = (2 : ℤ) • (s • f₁) - s • (f₁ - MonoidAlgebra.single c (1 : ℤ) • f₁) := by rw [smul_add, smul_sub, two_zsmul]; abel
          _ = f₁ - s • (f₁ - MonoidAlgebra.single c (1 : ℤ) • f₁) := by rw [← mul_zsmul, mul_comm (2 : ℤ) s, h3]
      rw [← h1, eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]; exact h2
  let B := Additive (rayClassMinusP K H T ℓ)
  obtain ⟨aR, mR, hNR_eq, hcop_mR⟩ := exists_ell_factorization ℓ (Nat.card R) Nat.card_pos
  have hcop2 : Nat.Coprime 2 ℓ := by simpa only [pow_one] using coprime_two_pow hℓ 1
  obtain ⟨uR, vR, huvR⟩ := exists_bezout ((Nat.Coprime.mul_left hcop2 hcop_mR).pow_right aR)
  have huvR' : uR * (2 * (mR : ℤ)) + vR * ((ℓ ^ aR : ℕ) : ℤ) = 1 := by norm_num [Nat.cast_mul] at huvR; exact huvR
  have hπ_pow : ∀ x : R, (x ^ (uR * (mR : ℤ)) * (cR (x ^ (uR * (mR : ℤ))))⁻¹) ^ (ℓ ^ aR) = 1 := fun x ↦ by
    have hz : (x ^ (uR * (mR : ℤ))) ^ (ℓ ^ aR) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc uR, ← Nat.cast_mul, mul_comm mR, hNR_eq, zpow_mul, zpow_natCast, pow_card_eq_one']
    rw [mul_pow, inv_pow, ← map_pow, hz, map_one, inv_one, mul_one]
  let π : R →* rayClassMinusP K H T ℓ :=
    { toFun := fun x ↦ let z := x ^ (uR * (mR : ℤ)); ⟨z * (cR z)⁻¹, ⟨aR, hπ_pow x⟩, by dsimp only [cR]; rw [map_mul, map_inv, hcR, mul_inv_rev, inv_inv, mul_comm]⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext <| by simp only [mul_zpow, map_mul, mul_inv_rev, Subgroup.coe_mul]; ac_rfl }
  have hπ_ret : ∀ y : rayClassMinusP K H T ℓ, π y.1 = y := fun y ↦ Subtype.ext <| by
    obtain ⟨n, hn⟩ := y.2.1
    have hya : y.1 ^ (ℓ ^ aR) = 1 := eq_zero_of_coprime_smul (hcop_mR.pow_right n)
      (by change Additive.ofMul ((y.1 ^ (ℓ ^ aR)) ^ mR) = 0; rw [← pow_mul, hNR_eq, pow_card_eq_one', ofMul_one])
      (by change Additive.ofMul ((y.1 ^ (ℓ ^ aR)) ^ (ℓ ^ n)) = 0; rw [← pow_mul, mul_comm, pow_mul, hn, one_pow, ofMul_one])
    let z := y.1 ^ (uR * (mR : ℤ))
    have hcz : cR z = z⁻¹ := by dsimp only [z]; rw [map_zpow, y.2.2, inv_zpow]
    change z * (cR z)⁻¹ = y.1
    rw [hcz, inv_inv, ← pow_two, show z = y.1 ^ (uR * (mR : ℤ)) from rfl, ← zpow_natCast, ← zpow_mul,
      show (uR * (mR : ℤ)) * ((2 : ℕ) : ℤ) = uR * (2 * (mR : ℤ)) by push_cast; ring,
      show uR * (2 * (mR : ℤ)) = 1 - vR * ((ℓ ^ aR : ℕ) : ℤ) by linarith [huvR'],
      sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, mul_comm vR, zpow_mul, zpow_natCast, hya, one_zpow, inv_one, mul_one]
  have hπ_c : ∀ x : R, π (cR x) = (π x)⁻¹ := fun x ↦ Subtype.ext <| by
    change (cR x ^ (uR * (mR : ℤ))) * (cR (cR x ^ (uR * (mR : ℤ))))⁻¹ = (x ^ (uR * (mR : ℤ)) * (cR (x ^ (uR * (mR : ℤ))))⁻¹)⁻¹
    rw [← map_zpow, hcR, mul_inv_rev, inv_inv]
  let res : M_ell_minus →+ CharacterModule B :=
    { toFun := fun f ↦ (eM f.1).comp (Subgroup.subtype (rayClassMinusP K H T ℓ)).toAdditive
      map_zero' := AddMonoidHom.ext fun _ ↦ rfl, map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  let ext : CharacterModule B →+ M_ell_minus :=
    { toFun := fun g ↦ ⟨eM.symm (g.comp π.toAdditive), ⟨aR, by
        apply eM.injective; refine AddMonoidHom.ext fun x ↦ ?_; rw [map_nsmul, eM.apply_symm_apply, map_zero]
        change (ℓ ^ aR) • g (Additive.ofMul (π x.toMul)) = 0; rw [← map_nsmul]; change g (Additive.ofMul (π x.toMul ^ (ℓ ^ aR))) = 0
        have hpi : π x.toMul ^ (ℓ ^ aR) = 1 := Subtype.ext (hπ_pow x.toMul); rw [hpi, ofMul_one, map_zero]⟩, by
        apply eM.injective; refine AddMonoidHom.ext fun x ↦ ?_
        change (eM (MonoidAlgebra.single c (1 : ℤ) • eM.symm (g.comp π.toAdditive))) (Additive.ofMul x.toMul) =
          (eM (-eM.symm (g.comp π.toAdditive))) (Additive.ofMul x.toMul)
        rw [heM_c, map_neg, eM.apply_symm_apply]; change g (Additive.ofMul (π (cR x.toMul))) = -g (Additive.ofMul (π x.toMul)); rw [hπ_c, ofMul_inv, map_neg]⟩
      map_zero' := Subtype.ext <| eM.injective <| AddMonoidHom.ext fun _ ↦ by change eM (eM.symm ((0 : CharacterModule B).comp π.toAdditive)) _ = _; rw [eM.apply_symm_apply]; rfl
      map_add' := fun _ _ ↦ Subtype.ext <| eM.injective <| AddMonoidHom.ext fun _ ↦ rfl }
  have hres_bij : Function.Bijective res := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ext, fun f ↦ ?_, fun g ↦ ?_⟩
    · ext1; apply eM.injective; refine AddMonoidHom.ext fun x ↦ ?_
      dsimp only [ext, res, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [eM.apply_symm_apply]; change (eM f.1) (Additive.ofMul (π x.toMul : R)) = (eM f.1) x
      let f' := eM f.1; obtain ⟨n, hn⟩ := f.2.1
      have hfn : ∀ y : R, (ℓ ^ n) • f' (Additive.ofMul y) = 0 := fun y ↦ by simpa [f'] using congrArg (fun z ↦ eM z (Additive.ofMul y)) hn
      have hfc : ∀ y : R, f' (Additive.ofMul (cR y)) = - f' (Additive.ofMul y) := fun y ↦ by
        have := congrArg (fun z ↦ eM z (Additive.ofMul y)) f.2.2; rwa [heM_c, map_neg] at this
      have hxa : f' (Additive.ofMul (x.toMul ^ (ℓ ^ aR))) = 0 := by
        rw [ofMul_pow, map_nsmul f']
        exact eq_zero_of_coprime_smul (hcop_mR.pow_right n)
          (by rw [← mul_nsmul, hNR_eq, ← map_nsmul f']; change f' (Additive.ofMul (x.toMul ^ Nat.card R)) = 0; rw [pow_card_eq_one', ofMul_one, map_zero])
          (by rw [← mul_nsmul, mul_comm (ℓ ^ aR), mul_nsmul, hfn, nsmul_zero])
      let z := x.toMul ^ (uR * (mR : ℤ))
      calc f' (Additive.ofMul (π x.toMul : R)) = f' (Additive.ofMul (z * (cR z)⁻¹)) := rfl
        _ = (2 : ℤ) • f' (Additive.ofMul z) := by rw [ofMul_mul, ofMul_inv, map_add, map_neg, hfc, neg_neg, ← two_zsmul]
        _ = f' (Additive.ofMul (x.toMul ^ (uR * (2 * (mR : ℤ))))) := by
          dsimp only [z]; rw [← map_zsmul]; change f' (Additive.ofMul ((x.toMul ^ (uR * (mR : ℤ))) ^ (2 : ℤ))) = _; rw [← zpow_mul]; congr 2; ring_nf
        _ = f' (Additive.ofMul (x.toMul * ((x.toMul ^ (ℓ ^ aR)) ^ vR)⁻¹)) := by
          rw [show uR * (2 * (mR : ℤ)) = 1 - vR * ((ℓ ^ aR : ℕ) : ℤ) by linarith [huvR'],
            sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, mul_comm vR, zpow_mul, zpow_natCast]
        _ = f' x := by rw [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_zpow, map_zsmul, hxa, zsmul_zero, neg_zero, add_zero]; rfl
    · refine AddMonoidHom.ext fun y ↦ ?_; change (eM (eM.symm (g.comp π.toAdditive))) (Additive.ofMul y.toMul.1) = g y
      rw [eM.apply_symm_apply]; change g (Additive.ofMul (π y.toMul.1)) = g y; rw [hπ_ret y.toMul]; rfl
  rw [← Nat.card_congr (Equiv.ofBijective toQ htoQ_bij), Nat.card_congr (Equiv.ofBijective res hres_bij), TauCeti.natCard_characterModule]
  exact Nat.card_congr Additive.toMul

/-- **`#(O[G]⁻ ⊗ Cl^T(H)^∨) = (#Cl^T(H)_ℓ⁻)^{rank O}`.**

Proof sketch: with `M := tauCetiRayDualModuleT K H T` (finite), `O[G]⁻ ⊗_{ℤ[G]} M ≃
O ⊗_ℤ M / (1 + c)` and `O ⊗_ℤ M ≃ O ⊗_{ℤ_ℓ} (ℤ_ℓ ⊗_ℤ M)`; right exactness gives
`O ⊗_{ℤ_ℓ} (M_ℓ / (1 + c) M_ℓ)`, so `card_tensor_padicInt` reduces to
`#(M_ℓ / (1 + c) M_ℓ) = #Cl^T(H)_ℓ⁻`. For `ℓ` odd, `M_ℓ = M_ℓ⁺ ⊕ M_ℓ⁻` and
`M_ℓ / (1 + c) M_ℓ ≃ M_ℓ⁻ = Hom(Cl^T(H)_ℓ⁻, ℚ/ℤ)` (contragredient action), of order
`#(rayClassMinusP K H T ℓ)` (Pontryagin duality for finite abelian groups, e.g. via
`AddCircle`-valued characters). -/
theorem card_minusGroupRing_tensor_rayDual
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] :
    Nat.card (minusGroupRing O (H ≃ₐ[K] H) (cmConjAut K H) ⊗[MonoidAlgebra ℤ (H ≃ₐ[K] H)]
        tauCetiRayDualModuleT K H T) =
      Nat.card (rayClassMinusP K H T ℓ) ^ Module.finrank ℤ_[ℓ] O := by
  let G := H ≃ₐ[K] H; let c := cmConjAut K H; let M := tauCetiRayDualModuleT K H T
  let φ : M →ₗ[MonoidAlgebra ℤ G] M :=
    LinearMap.lsmul (MonoidAlgebra ℤ G) M (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c 1)
  let Q := M ⧸ LinearMap.range φ
  have _ : Finite Q := Finite.of_surjective _ (LinearMap.range φ).mkQ_surjective
  have _ : IsScalarTower ℤ ℤ_[ℓ] O := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  calc Nat.card (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] M)
      = Nat.card (O ⊗[ℤ] Q) := card_minusGroupRing_tensor_eq c M
    _ = Nat.card (O ⊗[ℤ_[ℓ]] (ℤ_[ℓ] ⊗[ℤ] Q)) :=
      Nat.card_congr (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] O O Q).symm.toEquiv
    _ = Nat.card (ℤ_[ℓ] ⊗[ℤ] Q) ^ Module.finrank ℤ_[ℓ] O := card_tensor_padicInt O (ℤ_[ℓ] ⊗[ℤ] Q)
    _ = Nat.card (pPrimarySubgroup ℓ Q) ^ Module.finrank ℤ_[ℓ] O := by rw [card_padicInt_tensor_eq ℓ Q]
    _ = Nat.card (rayClassMinusP K H T ℓ) ^ Module.finrank ℤ_[ℓ] O := by rw [card_pPrimary_quot_eq_rayClassMinusP hℓ K H T]

end Lib.BrumerStark.ClassNumber
