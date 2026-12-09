module

public import Lib.BrumerStark.DyadicRW.ConeCompare
public import Lib.BrumerStark.DyadicRW.ConeCompareProof
public import Lib.BrumerStark.DyadicRW.DyadicPresentationPlus
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.DyadicRW.UnitRank
import Lib.BrumerStark.RitterWeiss.GlobalPlaceLattice
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Quadratic Presentation of `∇_S^T(H)_{2,-}` over `ℤ_2[G]⁻` (DKSW Prop. 4.13(2))

Derives the quadratic presentation of `ℤ_2[G]⁻ ⊗_{ℤ[G]} DyadicCone F H S T C` over
`ℤ_2[G]⁻ = twoMinusGroupRing F H` (without inverting `2`):

1. `exists_schanuel_Bθ₁_twoMinus`: applying Schanuel's lemma to `0 → B^θ₁ → B^θ → Y_{H, S_∞} → 0`
   vs `0 → (ℤ[G]^-)^{S_∞} → ℤ[G]^{S_∞} → Y_{H, S_∞} → 0` and base-changing to `ℤ_2[G]⁻` gives
   `(B^θ₁)_{2,-} ⊕ (ℤ_2[G]⁻)^{S_∞} ≃ (B^θ)_{2,-} ⊕ (ℤ_2[G]⁻)^{S_∞}`.
2. `finite_projective_rankAtStalk_twoMinus_Bθ₁`: `(B^θ₁)_{2,-}` is finite projective of constant
   stalk rank `P.rank` at every maximal ideal of `ℤ_2[G]⁻`.
3. `isQuadraticallyPresented_dyadicCone`: applying
   `TauCeti.isQuadraticallyPresented_of_finite_maximalSpectrum` to
   `(V^θ)_{2,-} → (B^θ₁)_{2,-} → (DyadicCone)_{2,-} → 0` yields a quadratic presentation over
   `ℤ_2[G]⁻` (Dasgupta–Kakde–Silliman–Wang, Thm 2.2(2) and Prop. 4.13(2)).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section QuadraticPresentation

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

private lemma ker_mulLeft_oneSub_cmConj :
    let G := GalG F H; let R := MonoidAlgebra ℤ G; let c := cmConjAut F H
    let f : R →ₗ[R] R :=
      LinearMap.mulLeft R (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ))
    LinearMap.ker f = Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)} ∧
    LinearMap.range f = Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)} := by
  intro G R c f
  classical
  have hc2 : c * c = 1 := cmConjAut_mul_self F H
  have hc_ne : c ≠ 1 := dyp_cmConjAut_ne_one F H
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  constructor
  · apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) * x = 0 at hx
      rw [sub_mul, ← MonoidAlgebra.one_def, one_mul, sub_eq_zero] at hx
      have hcoeff (g : G) : x.coeff (c * g) = x.coeff g := by
        have h1 := congrArg (fun r : R ↦ r.coeff (c * g)) hx.symm
        rw [MonoidAlgebra.coeff_single_mul_apply, hc_inv, ← mul_assoc, hc2, one_mul, one_mul] at h1
        exact h1.symm
      let K : Subgroup G := Subgroup.zpowers c
      let y : R := ∑ q : G ⧸ K, MonoidAlgebra.single q.out (x.coeff q.out)
      have hxy : x = y * (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)) := by
        ext h
        rw [mul_add, ← MonoidAlgebra.one_def, mul_one, MonoidAlgebra.coeff_add]
        change x.coeff h = y.coeff h + (y * MonoidAlgebra.single c (1 : ℤ)).coeff h
        rw [MonoidAlgebra.coeff_mul_single_apply, hc_inv, mul_one]
        have hy_coeff (g : G) : y.coeff g =
            if g = (QuotientGroup.mk g : G ⧸ K).out then x.coeff g else 0 := by
          have hsum : y.coeff g = ∑ q : G ⧸ K, (MonoidAlgebra.single q.out (x.coeff q.out)).coeff g :=
            map_sum (AddMonoidHom.mk' (fun r : R ↦ r.coeff g) (fun _ _ ↦ rfl)) _ _
          rw [hsum, Finset.sum_eq_single (QuotientGroup.mk g)]
          · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
            by_cases h1 : (QuotientGroup.mk g : G ⧸ K).out = g
            · simp [h1]
            · simp [h1, Ne.symm h1]
          · intro q _ hq
            rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
            intro h1
            exact False.elim (hq (by rw [← h1, QuotientGroup.out_eq']))
          · intro hm; exact absurd (Finset.mem_univ _) hm
        let q₀ : G ⧸ K := QuotientGroup.mk h
        have hrel : q₀.out⁻¹ * h ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hrel
        have hcases : c ^ n = 1 ∨ c ^ n = c := by
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left; rw [← two_mul, zpow_mul, show c ^ (2 : ℤ) = c * c from zpow_two c, hc2, one_zpow]
          · right; rw [zpow_add, zpow_mul, show c ^ (2 : ℤ) = c * c from zpow_two c, hc2, one_zpow,
              one_mul, zpow_one]
        have hq_c : (QuotientGroup.mk (h * c) : G ⧸ K) = q₀ := by
          apply QuotientGroup.eq.mpr
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hc_inv]
          exact Subgroup.mem_zpowers c
        have hq_h : (QuotientGroup.mk h : G ⧸ K) = q₀ := rfl
        rw [hy_coeff h, hy_coeff (h * c), hq_h, hq_c]
        rcases hcases with h1 | hc1
        · have hh : h = q₀.out := by rw [← mul_one q₀.out, ← h1, hn, mul_inv_cancel_left]
          have hhc : h * c ≠ q₀.out := fun hbad ↦ hc_ne <|
            mul_left_cancel (a := q₀.out) (b := c) (c := 1) (by simpa [hh] using hbad)
          have hA : (if h = q₀.out then x.coeff h else 0) = x.coeff h :=
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hh)
          have hB : (if h * c = q₀.out then x.coeff (h * c) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hhc hbad)
          rw [hA, hB, add_zero]
        · have hhc : h = q₀.out * c := by rw [← hc1, hn, mul_inv_cancel_left]
          have hh_ne : h ≠ q₀.out := fun hbad ↦ hc_ne <|
            (mul_left_cancel (a := q₀.out) (b := 1) (c := c) (by simpa [hbad] using hhc.symm)).symm
          have hhc_eq : h * c = q₀.out := by rw [hhc, mul_assoc, hc2, mul_one]
          have hA : (if h = q₀.out then x.coeff h else 0) = 0 :=
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hh_ne hbad)
          have hB : (if h * c = q₀.out then x.coeff (h * c) else 0) = x.coeff (h * c) :=
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hhc_eq)
          rw [hA, hB, zero_add, hhc_eq, hhc,
            ← show c * q₀.out = q₀.out * c from mul_comm _ _, hcoeff q₀.out]
      rw [hxy]
      exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton _))
    · intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [LinearMap.mem_ker]
      change (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) *
        ((MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)) * y) = 0
      rw [← mul_assoc, ← MonoidAlgebra.one_def, mul_comm (1 - MonoidAlgebra.single c (1 : ℤ)),
        ← sq_sub_sq, one_pow, pow_two, MonoidAlgebra.single_mul_single, one_mul, hc2,
        ← MonoidAlgebra.one_def, sub_self, zero_mul]
  · ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    change (∃ y, (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)) * y = x) ↔ _
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, mul_comm]⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by rw [hy, mul_comm]⟩⟩

private def twoMinusTensorQuotientOneAdd :
    (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)]
      (MonoidAlgebra ℤ (GalG F H) ⧸ Ideal.span {MonoidAlgebra.single (1 : GalG F H) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)})) ≃ₗ[twoMinusGroupRing F H]
      twoMinusGroupRing F H := by
  let G := GalG F H; let R := MonoidAlgebra ℤ G; let R₂ := twoMinusGroupRing F H
  let I : Ideal R := Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)}
  have hI0 : algebraMap R R₂
      (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
    change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℤ_[2]) _) = 0
    rw [map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let alg : R ⧸ I →ₗ[R] R₂ := Submodule.liftQ I (Algebra.linearMap R R₂) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker, Algebra.linearMap_apply, map_mul, hI0, zero_mul]
  let toFun : R₂ ⊗[R] (R ⧸ I) →ₗ[R₂] R₂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r₂ ↦ (LinearMap.mulLeft R₂ r₂).restrictScalars R ∘ₗ alg
        map_add' := fun a b ↦ LinearMap.ext fun x ↦ by simp [add_mul]
        map_smul' := fun r a ↦ LinearMap.ext fun x ↦ by exact mul_assoc r a (alg x) }
  let invFun : R₂ →ₗ[R₂] R₂ ⊗[R] (R ⧸ I) :=
    { toFun := fun r₂ ↦ r₂ ⊗ₜ (1 : R ⧸ I)
      map_add' := fun a b ↦ TensorProduct.add_tmul a b 1
      map_smul' := fun a b ↦ by simp [TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext fun r₂ ↦ by
    change r₂ * Submodule.liftQ I (Algebra.linearMap R R₂) _ (Submodule.Quotient.mk (1 : R)) = r₂
    rw [Submodule.liftQ_apply, Algebra.linearMap_apply, map_one, mul_one])
    (TensorProduct.AlgebraTensorModule.ext fun r₂ q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
  change (r₂ * algebraMap R R₂ x) ⊗ₜ[R] (1 : R ⧸ I) = r₂ ⊗ₜ[R] (Ideal.Quotient.mk I x)
  rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
  congr 1; change x • (1 : R ⧸ I) = Ideal.Quotient.mk I x; rw [Algebra.smul_def, mul_one]; rfl

/-- Schanuel stabilization for `B^θ₁` after base change to `R₂ = twoMinusGroupRing F H`:
`(R₂ ⊗ B^θ₁) × R₂^{S_∞} ≃ (R₂ ⊗ B^θ) × R₂^{S_∞}`. -/
theorem exists_schanuel_Bθ₁_twoMinus (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C) :
    Nonempty
      (((twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ₁) ×
          (InfinitePlace F → twoMinusGroupRing F H)) ≃ₗ[twoMinusGroupRing F H]
        ((twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ.ρ.asModule) ×
          (InfinitePlace F → twoMinusGroupRing F H))) := by
  let G := GalG F H; let R := MonoidAlgebra ℤ G; let R₂ := twoMinusGroupRing F H; let c := cmConjAut F H
  let I_plus : Ideal R := Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)}
  let I_minus : Ideal R := Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ)}
  obtain ⟨e_inf⟩ := infPlacesModule_equiv_pi_plus F H
  have hprojB : Module.Projective R P.Bθ.ρ.asModule :=
    have : Module.Projective R (P.Bθ.ρ.asModule × R) :=
      Module.Projective.of_equiv' P.Bθ_stablyFree.symm
    Module.Projective.of_split (LinearMap.inl R P.Bθ.ρ.asModule R) (LinearMap.fst R P.Bθ.ρ.asModule R) rfl
  let piQ : (InfinitePlace F → R) →ₗ[R] (InfinitePlace F → R ⧸ I_plus) :=
    LinearMap.pi fun v ↦ I_plus.mkQ ∘ₗ LinearMap.proj v
  have hpiQ : Function.Surjective piQ := fun y ↦ by
    choose f hf using fun v ↦ Submodule.Quotient.mk_surjective I_plus (y v); exact ⟨f, funext hf⟩
  let bMap : (InfinitePlace F → R) →ₗ[R] infPlacesModule F H := e_inf.symm.toLinearMap ∘ₗ piQ
  have hbMap : Function.Surjective bMap :=
    LinearEquiv.surjective e_inf.symm |>.comp hpiQ
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := P.bToInf) (b := bMap)
    (by rw [LinearMap.range_eq_top.mpr P.bToInf_surjective, LinearMap.range_eq_top.mpr hbMap])
  have he' (x : P.Bθ.ρ.asModule × (InfinitePlace F → R)) : P.bToInf x.1 = bMap (e x).2 :=
    LinearMap.congr_fun he x
  let eB1 : P.Bθ₁ ≃ₗ[R] LinearMap.ker P.bToInf :=
    (LinearEquiv.ofInjective P.b1ToB P.b1ToB_injective).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp P.exact_b1_b_inf).symm)
  let mul1c : R →ₗ[R] R :=
    LinearMap.mulLeft R (MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ))
  have hkr := ker_mulLeft_oneSub_cmConj F H
  let eI : (R ⧸ I_minus) ≃ₗ[R] I_plus :=
    (Submodule.quotEquivOfEq _ _ hkr.1.symm).trans
      ((LinearMap.quotKerEquivRange mul1c).trans (LinearEquiv.ofEq _ _ hkr.2))
  let eKerPi : LinearMap.ker bMap ≃ₗ[R] (InfinitePlace F → R ⧸ I_minus) :=
    { toFun := fun f v ↦ eI.symm ⟨f.1 v, by
        have hpi : piQ f.1 = 0 := e_inf.symm.injective
          ((LinearMap.mem_ker.mp f.2).trans (map_zero _).symm)
        exact (Submodule.Quotient.mk_eq_zero I_plus).mp (congrFun hpi v)⟩
      invFun := fun g ↦ ⟨fun v ↦ (eI (g v)).1, by
        rw [LinearMap.mem_ker]; change e_inf.symm (piQ fun v ↦ (eI (g v)).1) = 0
        rw [show (piQ fun v ↦ (eI (g v)).1) = 0 from funext fun v ↦
          (Submodule.Quotient.mk_eq_zero I_plus).mpr (eI (g v)).2, map_zero]⟩
      map_add' := fun x y ↦ funext fun v ↦ by
        rw [Pi.add_apply]; exact eI.symm.map_add ⟨x.1 v, _⟩ ⟨y.1 v, _⟩
      map_smul' := fun r x ↦ funext fun v ↦ by
        rw [Pi.smul_apply]; exact eI.symm.map_smul r ⟨x.1 v, _⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun v ↦ congrArg Subtype.val (eI.apply_symm_apply _)
      right_inv := fun g ↦ funext fun v ↦ eI.symm_apply_apply _ }
  let eSchanuel : (LinearMap.ker P.bToInf × (InfinitePlace F → R)) ≃ₗ[R]
      (P.Bθ.ρ.asModule × LinearMap.ker bMap) :=
    { toFun := fun x ↦ ⟨(e (x.1.1, x.2)).1, ⟨(e (x.1.1, x.2)).2, by
        rw [LinearMap.mem_ker, ← he', LinearMap.mem_ker.mp x.1.2]⟩⟩
      invFun := fun y ↦ ⟨⟨(e.symm (y.1, y.2.1)).1, by
        rw [LinearMap.mem_ker, he', e.apply_symm_apply, LinearMap.mem_ker.mp y.2.2]⟩,
        (e.symm (y.1, y.2.1)).2⟩
      map_add' := fun x y ↦ Prod.ext
        (by change (e ((x.1.1, x.2) + (y.1.1, y.2))).1 = _; rw [e.map_add]; rfl)
        (Subtype.ext (by change (e ((x.1.1, x.2) + (y.1.1, y.2))).2 = _; rw [e.map_add]; rfl))
      map_smul' := fun r x ↦ Prod.ext
        (by change (e (r • (x.1.1, x.2))).1 = _; rw [e.map_smul]; rfl)
        (Subtype.ext (by change (e (r • (x.1.1, x.2))).2 = _; rw [e.map_smul]; rfl))
      left_inv := fun x ↦ by
        refine Prod.ext (Subtype.ext ?_) ?_
        · show (e.symm ((e (x.1.1, x.2)).1, (e (x.1.1, x.2)).2)).1 = x.1.1
          exact congrArg Prod.fst (e.symm_apply_apply (x.1.1, x.2))
        · show (e.symm ((e (x.1.1, x.2)).1, (e (x.1.1, x.2)).2)).2 = x.2
          exact congrArg Prod.snd (e.symm_apply_apply (x.1.1, x.2))
      right_inv := fun y ↦ by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show (e ((e.symm (y.1, y.2.1)).1, (e.symm (y.1, y.2.1)).2)).1 = y.1
          exact congrArg Prod.fst (e.apply_symm_apply (y.1, y.2.1))
        · show (e ((e.symm (y.1, y.2.1)).1, (e.symm (y.1, y.2.1)).2)).2 = y.2.1
          exact congrArg Prod.snd (e.apply_symm_apply (y.1, y.2.1)) }
  let eR : (P.Bθ₁ × (InfinitePlace F → R)) ≃ₗ[R]
      (P.Bθ.ρ.asModule × (InfinitePlace F → R ⧸ I_minus)) :=
    (eB1.prodCongr (LinearEquiv.refl R _)).trans
      (eSchanuel.trans ((LinearEquiv.refl R _).prodCongr eKerPi))
  let lhsEquiv : (R₂ ⊗[R] (P.Bθ₁ × (InfinitePlace F → R))) ≃ₗ[R₂]
      ((R₂ ⊗[R] P.Bθ₁) × (InfinitePlace F → R₂)) :=
    (TensorProduct.prodRight R R₂ R₂ P.Bθ₁ (InfinitePlace F → R)).trans
      ((LinearEquiv.refl R₂ _).prodCongr (TensorProduct.piScalarRight R R₂ R₂ (InfinitePlace F)))
  let rhsEquiv : (R₂ ⊗[R] (P.Bθ.ρ.asModule × (InfinitePlace F → R ⧸ I_minus))) ≃ₗ[R₂]
      ((R₂ ⊗[R] P.Bθ.ρ.asModule) × (InfinitePlace F → R₂)) :=
    (TensorProduct.prodRight R R₂ R₂ P.Bθ.ρ.asModule (InfinitePlace F → R ⧸ I_minus)).trans
      ((LinearEquiv.refl R₂ _).prodCongr
        ((TensorProduct.piRight R R₂ R₂ (fun _ : InfinitePlace F ↦ R ⧸ I_minus)).trans
          (LinearEquiv.piCongrRight fun _ ↦ twoMinusTensorQuotientOneAdd F H)))
  exact ⟨lhsEquiv.symm.trans ((eR.baseChange R R₂ _ _).trans rhsEquiv)⟩

/-- `(B^θ₁)_{2,-}` is finite projective over `ℤ_2[G]⁻` of constant stalk rank `P.rank` at every
maximal ideal of `ℤ_2[G]⁻`. -/
theorem finite_projective_rankAtStalk_twoMinus_Bθ₁ (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C) :
    Module.Finite (twoMinusGroupRing F H)
        (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ₁) ∧
      Module.Projective (twoMinusGroupRing F H)
        (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ₁) ∧
      ∀ 𝔪 : MaximalSpectrum (twoMinusGroupRing F H),
        Module.rankAtStalk
            (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ₁)
            𝔪.toPrimeSpectrum =
          P.rank := by
  let R := MonoidAlgebra ℤ (GalG F H); let R₂ := twoMinusGroupRing F H
  let B₁ := R₂ ⊗[R] P.Bθ₁; let B₀ := R₂ ⊗[R] P.Bθ.ρ.asModule; let F_inf := InfinitePlace F → R₂
  let eB0_1 : (B₀ × R₂) ≃ₗ[R₂] (R₂ ⊗[R] (P.Bθ.ρ.asModule × R)) :=
    ((LinearEquiv.refl R₂ B₀).prodCongr (TensorProduct.AlgebraTensorModule.rid R R₂ R₂).symm).trans
      (TensorProduct.prodRight R R₂ R₂ P.Bθ.ρ.asModule R).symm
  let eB0_2 : (R₂ ⊗[R] (P.Bθ.ρ.asModule × R)) ≃ₗ[R₂] (R₂ ⊗[R] (Fin (P.rank + 1) → R)) :=
    P.Bθ_stablyFree.baseChange R R₂ _ _
  let eB0_3 : (R₂ ⊗[R] (Fin (P.rank + 1) → R)) ≃ₗ[R₂] (Fin (P.rank + 1) → R₂) :=
    TensorProduct.piScalarRight R R₂ R₂ (Fin (P.rank + 1))
  have eB₀ : (B₀ × R₂) ≃ₗ[R₂] (Fin (P.rank + 1) → R₂) := eB0_1.trans (eB0_2.trans eB0_3)
  have hfin_B₀ : Module.Finite R₂ B₀ :=
    Module.Finite.of_surjective (LinearMap.fst R₂ B₀ R₂ ∘ₗ eB₀.symm.toLinearMap)
      ((LinearMap.fst_surjective (R := R₂) (M := B₀) (M₂ := R₂)).comp eB₀.symm.surjective)
  have hproj_B₀ : Module.Projective R₂ B₀ :=
    have : Module.Projective R₂ (B₀ × R₂) := Module.Projective.of_equiv' eB₀.symm
    Module.Projective.of_split (LinearMap.inl R₂ B₀ R₂) (LinearMap.fst R₂ B₀ R₂) rfl
  have hflat_B₀ : Module.Flat R₂ B₀ := Module.Flat.of_projective
  obtain ⟨eSch⟩ := exists_schanuel_Bθ₁_twoMinus F H S T C P
  have hfin_B1_prod : Module.Finite R₂ (B₁ × F_inf) := Module.Finite.equiv eSch.symm
  have hproj_B1_prod : Module.Projective R₂ (B₁ × F_inf) := Module.Projective.of_equiv' eSch.symm
  have hfin_B1 : Module.Finite R₂ B₁ :=
    Module.Finite.of_surjective (LinearMap.fst R₂ B₁ F_inf) LinearMap.fst_surjective
  have hproj_B1 : Module.Projective R₂ B₁ :=
    Module.Projective.of_split (LinearMap.inl R₂ B₁ F_inf) (LinearMap.fst R₂ B₁ F_inf) rfl
  have hflat_B1 : Module.Flat R₂ B₁ := Module.Flat.of_projective
  refine ⟨hfin_B1, hproj_B1, fun 𝔪 ↦ ?_⟩
  let _ : Nontrivial R₂ := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨𝔪.toPrimeSpectrum⟩
  have hrank_B0 : Module.rankAtStalk B₀ 𝔪.toPrimeSpectrum = P.rank := by
    have h1 := congrFun (Module.rankAtStalk_prod (R := R₂) B₀ R₂) 𝔪.toPrimeSpectrum
    have h2 : Module.rankAtStalk (B₀ × R₂) 𝔪.toPrimeSpectrum = P.rank + 1 := by
      rw [Module.rankAtStalk_eq_of_equiv eB₀, Module.rankAtStalk_fin_fun]
    rw [h2, Pi.add_apply, Module.rankAtStalk_self, Pi.one_apply] at h1
    omega
  have h3 := congrFun (Module.rankAtStalk_prod (R := R₂) B₁ F_inf) 𝔪.toPrimeSpectrum
  have h4 := congrFun (Module.rankAtStalk_prod (R := R₂) B₀ F_inf) 𝔪.toPrimeSpectrum
  have h5 : Module.rankAtStalk (B₁ × F_inf) 𝔪.toPrimeSpectrum =
      Module.rankAtStalk (B₀ × F_inf) 𝔪.toPrimeSpectrum :=
    congrFun (Module.rankAtStalk_eq_of_equiv eSch) 𝔪.toPrimeSpectrum
  rw [h3, h4, Pi.add_apply, Pi.add_apply, hrank_B0] at h5
  change Module.rankAtStalk B₁ 𝔪.toPrimeSpectrum = P.rank
  omega

/-- **DKSW Thm 2.2(2) / Prop. 4.13(2) / BS2 Prop. 2.6**: `∇_S^T(H)_{2,-}` is quadratically
presented over `ℤ_2[G]⁻`. -/
theorem isQuadraticallyPresented_dyadicCone (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hC : NoRootsOfUnityCongOne F H T) (hS : S.Nonempty) (C : DyadicPlaceChoice F H) :
    Nonempty (TauCeti.QuadraticPresentation (twoMinusGroupRing F H)
      (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C)) := by
  classical
  obtain ⟨P⟩ := exists_dyadicPresentationData F H S T hST hS_ram hS C
  have hmax : Finite (MaximalSpectrum (twoMinusGroupRing F H)) :=
    finite_maximalSpectrum_twoMinusGroupRing F H
  have hfin_V : Module.Finite (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule := by
    let _ : Module ℤ P.Vθ.V := P.Vθ.hV2
    obtain ⟨s, hs⟩ := P.fg_Vθ.fg_top
    refine ⟨⟨Finset.image P.Vθ.ρ.asModuleEquiv.symm s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    have hx : P.Vθ.ρ.asModuleEquiv x ∈ Submodule.span ℤ (s : Set P.Vθ.V) := hs.symm ▸ trivial
    rw [← LinearEquiv.symm_apply_apply P.Vθ.ρ.asModuleEquiv x]
    generalize P.Vθ.ρ.asModuleEquiv x = v at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul a u _ hu =>
      have h0 := P.Vθ.hV2.zero_smul u
      have h1 := P.Vθ.hV2.one_smul u
      have hadd (k l : ℤ) := P.Vθ.hV2.add_smul k l u
      have hneg1 : (@HSMul.hSMul ℤ P.Vθ.V P.Vθ.V (@instHSMul ℤ P.Vθ.V P.Vθ.hV2.toSMul) (-1) u) = -u :=
        eq_neg_of_add_eq_zero_left (by have h := hadd (-1) 1; rw [neg_add_cancel, h0, h1] at h; exact h.symm)
      induction a using Int.induction_on with
      | zero => rw [h0, map_zero]; exact Submodule.zero_mem _
      | succ n hn => rw [hadd ↑n 1, h1, map_add]; exact Submodule.add_mem _ hn hu
      | pred n hn =>
        rw [sub_eq_add_neg, hadd (-↑n) (-1), hneg1, map_add, map_neg]
        exact Submodule.add_mem _ hn (Submodule.neg_mem _ hu)
  have hproj_V : Module.Projective (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule :=
    projective_Vθ_of_presentationData F H S T hC C P
  have hflat_V : Module.Flat (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule :=
    Module.Flat.of_projective
  obtain ⟨hfin_B1, hproj_B1, hrank_B1⟩ :=
    finite_projective_rankAtStalk_twoMinus_Bθ₁ F H S T C P
  have hflat_B1 : Module.Flat (twoMinusGroupRing F H)
      (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ₁) :=
    Module.Flat.of_projective
  obtain ⟨m, hm, A, ⟨e⟩⟩ := TauCeti.isQuadraticallyPresented_iff_exists_linearEquiv.mp <|
    TauCeti.isQuadraticallyPresented_of_finite_maximalSpectrum
      (f := P.vToB1.baseChange (twoMinusGroupRing F H))
      (π := P.b1ToCone.baseChange (twoMinusGroupRing F H))
      (lTensor_exact (twoMinusGroupRing F H) P.exact_v_b1_cone P.b1ToCone_surjective)
      (LinearMap.lTensor_surjective (twoMinusGroupRing F H) P.b1ToCone_surjective)
      hrank_B1 (rankAtStalk_twoMinus_Vθ_eq F H S T hST hC C P)
  exact ⟨(TauCeti.QuadraticPresentation.cokernel hm A).map e⟩

end QuadraticPresentation

end Lib.BrumerStark.DyadicRW
