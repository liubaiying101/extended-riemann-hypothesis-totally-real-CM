module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux1
import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Twisted conjugacy, Galois norm, and Skolem-Noether helpers for `QuatOrbitalClassMatching`
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section ClassMatchingAux3

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma classMatchingAux_globalTwistedNorm_mul_center {p : ℕ} (hdeg : Module.finrank F L = p)
    [IsGalois F L] (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (D : QuatAlg F)
    (c : Lˣ) (δ : (baseChangeQuat D L).Carrierˣ) :
    let sc := Units.map (algebraMap L (baseChangeQuat D L).Carrier).toMonoidHom
    globalTwistedNorm D σ p (sc c * δ) =
      sc (Units.map (algebraMap F L).toMonoidHom (c.map (Algebra.norm F : L →* F))) *
        globalTwistedNorm D σ p δ := by
  intro sc
  have hcomm (a : Lˣ) (y : (baseChangeQuat D L).Carrierˣ) : sc a * y = y * sc a :=
    Units.ext (Algebra.commutes a.val y.val)
  have hgal (a : Lˣ) : galoisCarrier D σ (sc a) = sc (Units.map σ.toMonoidHom a) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [sc, galoisCarrier])
      (by simp [sc, galoisCarrier]) (by simp [sc, galoisCarrier]))
  have hind : ∀ n : ℕ, globalTwistedNorm D σ n (sc c * δ) =
      sc (∏ i ∈ Finset.range n, Units.map (σ ^ i).toMonoidHom c) * globalTwistedNorm D σ n δ := by
    intro n; induction n with
    | zero => simp [globalTwistedNorm]
    | succ n ih =>
      have hcongr : (∏ i ∈ Finset.range n, Units.map σ.toMonoidHom (Units.map (σ ^ i).toMonoidHom c)) =
          ∏ i ∈ Finset.range n, Units.map (σ ^ (i + 1)).toMonoidHom c :=
        Finset.prod_congr rfl fun i _ ↦ Units.ext <| by
          change σ ((σ ^ i) c.val) = (σ ^ (i + 1)) c.val; rw [pow_succ', AlgEquiv.mul_apply]
      rw [globalTwistedNorm, ih, map_mul, hgal, map_prod, hcongr, Finset.prod_range_succ',
        show Units.map (σ ^ 0).toMonoidHom c = c from Units.ext rfl, globalTwistedNorm]
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc δ, ← hcomm _ δ, mul_assoc (sc _), ← mul_assoc (sc c), ← map_mul, mul_comm c, map_mul, mul_assoc]
  rw [hind]; congr 1; congr 1; apply Units.ext
  have hcard : Nat.card (L ≃ₐ[F] L) = p := by rw [IsGalois.card_aut_eq_finrank F L, hdeg]
  have : Finite (L ≃ₐ[F] L) := Nat.finite_of_card_ne_zero (hcard ▸ (hσ_ord ▸ orderOf_pos σ).ne')
  have hbij : Function.Bijective (fun i : Fin p ↦ σ ^ i.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext <|
      pow_injOn_Iio_orderOf (by simp [hσ_ord]) (by simp [hσ_ord]) hij,
      by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]⟩
  have hcoe : (∏ i ∈ Finset.range p, Units.map (σ ^ i).toMonoidHom c).val =
      ∏ i ∈ Finset.range p, (σ ^ i) c.val := by simp only [Units.coe_prod, Units.coe_map]; rfl
  rw [hcoe, ← Fin.prod_univ_eq_prod_range (fun i ↦ (σ ^ i) c.val) p,
    Fintype.prod_bijective _ hbij _ (fun τ : L ≃ₐ[F] L ↦ τ c.val) (fun _ ↦ rfl),
    ← Algebra.norm_eq_prod_automorphisms F c.val]
  rfl

lemma classMatchingAux_twistedConj_exact {E : Type} [Field E] (D : QuatAlg E)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) {x₁ x₂ : D.Carrierˣ}
    (h : Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk x₁) =
      Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk x₂)) :
    ∃ (u : D.Carrierˣ) (c : Eˣ),
      u⁻¹ * x₁ * τ_D u = Units.map (algebraMap E D.Carrier).toMonoidHom c * x₂ := by
  obtain ⟨u, hu⟩ := Quotient.exact h
  let sc := Units.map (algebraMap E D.Carrier).toMonoidHom
  have hcomm (z : Eˣ) (y : D.Carrierˣ) : sc z * y = y * sc z := Units.ext (Algebra.commutes z.val y.val)
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := quatCenterSubgroup D) x₁))
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hu
  refine ⟨u, c⁻¹ * b, ?_⟩
  have hb' : (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out⁻¹ * x₁ = sc b := hb.symm
  have hc' : (u⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * τ_D u)⁻¹ * x₂ = sc c := hc.symm
  have hx1 : x₁ = (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * sc b := by rw [← hb']; group
  have hu2 : u⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * τ_D u = x₂ * (sc c)⁻¹ := by
    rw [← hc']; group
  calc u⁻¹ * x₁ * τ_D u = u⁻¹ * ((QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * sc b) * τ_D u := by
        conv_lhs => rw [hx1]
    _ = (u⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * τ_D u) * sc b := by
        calc u⁻¹ * ((QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * sc b) * τ_D u
            = u⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * (sc b * τ_D u) := by group
          _ = u⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x₁).out * (τ_D u * sc b) := by rw [hcomm b]
          _ = _ := by group
    _ = (x₂ * (sc c)⁻¹) * sc b := by rw [hu2]
    _ = sc (c⁻¹ * b) * x₂ := by
        calc (x₂ * (sc c)⁻¹) * sc b = x₂ * (sc c⁻¹ * sc b) := by rw [map_inv]; group
          _ = x₂ * sc (c⁻¹ * b) := by rw [map_mul]
          _ = sc (c⁻¹ * b) * x₂ := (hcomm (c⁻¹ * b) x₂).symm

lemma classMatchingAux_twistedConj_mk_eq_of_conj {E : Type} [Field E] (D : QuatAlg E)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) {x y k : D.Carrierˣ} (hk : k⁻¹ * x * τ_D k = y) :
    Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk x) =
      Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk y) :=
  Quotient.sound ⟨k, by
    obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := quatCenterSubgroup D) x))
    let sc := Units.map (algebraMap E D.Carrier).toMonoidHom
    have hcomm (z : Eˣ) (w : D.Carrierˣ) : sc z * w = w * sc z := Units.ext (Algebra.commutes z.val w.val)
    have hb' : (QuotientGroup.mk (s := quatCenterSubgroup D) x).out⁻¹ * x = sc b := hb.symm
    have hout : (QuotientGroup.mk (s := quatCenterSubgroup D) x).out = x * sc b⁻¹ := by
      rw [map_inv, ← hb']; group
    have hrw : k⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x).out * τ_D k = y * sc b⁻¹ := by
      calc k⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) x).out * τ_D k
          = k⁻¹ * x * (sc b⁻¹ * τ_D k) := by rw [hout]; group
        _ = k⁻¹ * x * (τ_D k * sc b⁻¹) := by rw [hcomm]
        _ = (k⁻¹ * x * τ_D k) * sc b⁻¹ := by group
        _ = y * sc b⁻¹ := by rw [hk]
    rw [hrw]; exact QuotientGroup.mk_mul_of_mem y ⟨b⁻¹, rfl⟩⟩

lemma classMatchingAux_mk_central_mul {E : Type} [Field E] (D : QuatAlg E) (a : Eˣ) (γ : D.Carrierˣ) :
    (QuotientGroup.mk (Units.map (algebraMap E D.Carrier).toMonoidHom a * γ) :
      D.Carrierˣ ⧸ quatCenterSubgroup D) = QuotientGroup.mk γ := by
  have hcomm : Units.map (algebraMap E D.Carrier).toMonoidHom a * γ =
      γ * Units.map (algebraMap E D.Carrier).toMonoidHom a := Units.ext (Algebra.commutes a.val γ.val)
  rw [hcomm]; exact QuotientGroup.mk_mul_of_mem γ ⟨a, rfl⟩

lemma classMatchingAux_scL_map_mul_base {F L : Type} [Field F] [Field L] [Algebra F L]
    (D : QuatAlg F) (a : Fˣ) (x : D.Carrierˣ) :
    Units.map (algebraMap L (baseChangeQuat D L).Carrier).toMonoidHom
        (Units.map (algebraMap F L).toMonoidHom a) *
      @Units.map D.Carrier (baseChangeQuat D L).Carrier _ _
        (quatMap (algebraMap F L)).toMonoidHom x =
    Units.map (quatMap (algebraMap F L)).toMonoidHom
      (Units.map (algebraMap F D.Carrier).toMonoidHom a * x) := by
  apply Units.ext
  change algebraMap L ℍ[L, (algebraMap F L) D.a, (algebraMap F L) D.b] (algebraMap F L a.val) *
      quatMap (algebraMap F L) x.val =
    quatMap (algebraMap F L) (algebraMap F D.Carrier a.val * x.val)
  rw [map_mul (quatMap (algebraMap F L))]
  have h1 : quatMap (algebraMap F L) (algebraMap F D.Carrier a.val) =
      algebraMap L ℍ[L, (algebraMap F L) D.a, (algebraMap F L) D.b] (algebraMap F L a.val) :=
    QuaternionAlgebra.ext (by simp [quatMap]) (by simp [quatMap]) (by simp [quatMap]) (by simp [quatMap])
  rw [h1]

lemma classMatchingAux_quatMap_conj_units {F L : Type} [Field F] [Field L] [Algebra F L]
    (D : QuatAlg F) (u x y : D.Carrierˣ) (h : u⁻¹ * x * u = y) :
    (Units.map ((quatMap (algebraMap F L)).toMonoidHom :
        D.Carrier →* (baseChangeQuat D L).Carrier) u)⁻¹ *
      Units.map ((quatMap (algebraMap F L)).toMonoidHom :
        D.Carrier →* (baseChangeQuat D L).Carrier) x *
      Units.map ((quatMap (algebraMap F L)).toMonoidHom :
        D.Carrier →* (baseChangeQuat D L).Carrier) u =
    Units.map (quatMap (algebraMap F L)).toMonoidHom y := by
  rw [← map_inv, ← map_mul, ← map_mul, h]

omit [NumberField F] in
lemma classMatchingAux_galoisCarrier_iterate_p {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (D : QuatAlg F) (h : (baseChangeQuat D L).Carrierˣ) :
    (galoisCarrier D σ)^[p] h = h := by
  have hind : ∀ n : ℕ, (galoisCarrier D σ)^[n] h = galoisCarrier D (σ ^ n) h := fun n ↦ by
    induction n with
    | zero => exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; apply Units.ext
      ext <;> simp [galoisCarrier, pow_succ']
  rw [hind, ← hσ_ord, pow_orderOf_eq_one]; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)

omit [NumberField F] in
lemma classMatchingAux_globalTwistedNorm_conj (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ)
    (h δ : (baseChangeQuat D L).Carrierˣ) :
    globalTwistedNorm D σ n (h⁻¹ * δ * galoisCarrier D σ h) =
      h⁻¹ * globalTwistedNorm D σ n δ * (galoisCarrier D σ)^[n] h := by
  induction n with
  | zero => simp only [globalTwistedNorm.eq_def, Function.iterate_zero, id_eq]; group
  | succ n ih =>
    rw [globalTwistedNorm, ih, map_mul, map_mul, map_inv, globalTwistedNorm,
      Function.iterate_succ_apply']; group

omit [NumberField F] in
lemma classMatchingAux_norm_of_conj (D : QuatAlg F) {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (δ₀ : (baseChangeQuat D L).Carrierˣ) (γ : D.Carrierˣ) (h : (baseChangeQuat D L).Carrierˣ)
    (hh : h⁻¹ * globalTwistedNorm D σ p δ₀ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    globalTwistedNorm D σ p (h⁻¹ * δ₀ * galoisCarrier D σ h) =
      Units.map (quatMap (algebraMap F L)).toMonoidHom γ := by
  rw [classMatchingAux_globalTwistedNorm_conj, classMatchingAux_galoisCarrier_iterate_p σ hσ_ord, hh]

omit [NumberField F] in
lemma classMatchingAux_reg_of_conj (D : QuatAlg F) {p : ℕ} (σ : L ≃ₐ[F] L)
    (δ₀ : (baseChangeQuat D L).Carrierˣ) (γ : D.Carrierˣ) (h : (baseChangeQuat D L).Carrierˣ)
    (hh : h⁻¹ * globalTwistedNorm D σ p δ₀ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (hregN : (2 * (globalTwistedNorm D σ p δ₀).val.re) ^ 2 ≠ 4 * quatNrd (globalTwistedNorm D σ p δ₀).val) :
    (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val := fun hsing ↦ hregN <| by
  have hre1 : (h⁻¹ * globalTwistedNorm D σ p δ₀ * h).val.re =
      (globalTwistedNorm D σ p δ₀).val.re := classMatchingAux_re_conj_eq (baseChangeQuat D L) h _
  have hnrd1 : quatNrd (h⁻¹ * globalTwistedNorm D σ p δ₀ * h).val =
      quatNrd (globalTwistedNorm D σ p δ₀).val := classMatchingAux_quatNrd_conj_eq (baseChangeQuat D L) h _
  rw [hh] at hre1 hnrd1
  have hre2 : (globalTwistedNorm D σ p δ₀).val.re = algebraMap F L γ.val.re := by
    rw [← hre1]; rfl
  have hnrd2 : quatNrd (globalTwistedNorm D σ p δ₀).val = algebraMap F L (quatNrd γ.val) := by
    rw [← hnrd1]; change quatNrd (quatMap (algebraMap F L) γ.val) = _; simp [quatNrd, quatMap]
  rw [hre2, hnrd2, ← map_ofNat (algebraMap F L) 2, ← map_mul, ← map_pow, ← map_ofNat (algebraMap F L) 4,
    ← map_mul, hsing]

lemma classMatchingAux_exists_conj_of_re_eq_of_nrd_eq [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (x y : D.Carrierˣ) (hre : x.val.re = y.val.re) (hnrd : quatNrd x.val = quatNrd y.val)
    (hreg : (2 * x.val.re) ^ 2 ≠ 4 * quatNrd x.val) : ∃ h : D.Carrierˣ, h⁻¹ * x * h = y := by
  have hsplit_pos : ∀ (a b : ℝ), 0 < a → b ≠ 0 → Nonempty (ℍ[ℝ, a, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
    intro a b ha hb; let s : ℝ := Real.sqrt a; have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
    have hs : s ≠ 0 := fun h ↦ ha.ne' (by rw [← hs2, h, zero_pow two_ne_zero])
    exact ⟨{
      toFun z := !![z.re + s * z.imI, b * (z.imJ + s * z.imK); z.imJ - s * z.imK, z.re - s * z.imI]
      invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s), (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩
      left_inv z := by rcases z with ⟨_, _, _, _⟩; ext <;> dsimp <;> field_simp [hs, hb] <;> ring
      right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs, hb] <;> ring
      map_mul' z w := by rcases z with ⟨_, _, _, _⟩; rcases w with ⟨_, _, _, _⟩; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [← hs2]; ring)
      map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      commutes' _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }⟩
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  obtain ⟨τ⟩ := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos (R := ℚ) (M := F))
  let ψ := Lib.HilbertModularForms.realEmb τ
  have ha0 : ψ D.a ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr D.ha
  have hb0 : ψ D.b ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr D.hb
  have ha_neg : ψ D.a < 0 := lt_of_not_ge fun ha ↦ hD τ (hsplit_pos _ _ (lt_of_le_of_ne ha ha0.symm) hb0)
  have hb_neg : ψ D.b < 0 := lt_of_not_ge fun hb ↦ by
    obtain ⟨e⟩ := hsplit_pos (ψ D.b) (ψ D.a) (lt_of_le_of_ne hb hb0.symm) ha0
    exact hD τ ⟨({
      toFun z := ⟨z.re, z.imJ, z.imI, -z.imK⟩
      invFun w := ⟨w.re, w.imJ, w.imI, -w.imK⟩
      left_inv z := by rcases z with ⟨_, _, _, _⟩; ext <;> simp
      right_inv w := by rcases w with ⟨_, _, _, _⟩; ext <;> simp
      map_mul' z w := by rcases z with ⟨_, _, _, _⟩; rcases w with ⟨_, _, _, _⟩; ext <;> simp <;> ring
      map_add' _ _ := by ext <;> simp [add_comm]
      commutes' _ := by ext <;> simp } : ℍ[ℝ, ψ D.a, ψ D.b] ≃ₐ[ℝ] ℍ[ℝ, ψ D.b, ψ D.a]).trans e⟩
  have hisUnit : ∀ z : D.Carrier, z ≠ 0 → IsUnit z := fun z hz ↦ by
    have hn0 : quatNrd z ≠ 0 := fun hn ↦ by
      have h0 : ψ (quatNrd z) = 0 := by rw [hn, map_zero]
      rw [show ψ (quatNrd z) = ψ z.re ^ 2 + (-ψ D.a) * ψ z.imI ^ 2 + (-ψ D.b) * ψ z.imJ ^ 2 +
        ((-ψ D.a) * (-ψ D.b)) * ψ z.imK ^ 2 by simp [quatNrd]; ring] at h0
      have h1 : 0 ≤ ψ z.re ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (-ψ D.a) * ψ z.imI ^ 2 := mul_nonneg (neg_pos.mpr ha_neg).le (sq_nonneg _)
      have h3 : 0 ≤ (-ψ D.b) * ψ z.imJ ^ 2 := mul_nonneg (neg_pos.mpr hb_neg).le (sq_nonneg _)
      have h4 : 0 ≤ ((-ψ D.a) * (-ψ D.b)) * ψ z.imK ^ 2 :=
        mul_nonneg (mul_nonneg (neg_pos.mpr ha_neg).le (neg_pos.mpr hb_neg).le) (sq_nonneg _)
      have hz0 : ψ z.re ^ 2 = 0 := by linarith
      have hz1 : (-ψ D.a) * ψ z.imI ^ 2 = 0 := by linarith
      have hz2 : (-ψ D.b) * ψ z.imJ ^ 2 = 0 := by linarith
      have hz3 : ((-ψ D.a) * (-ψ D.b)) * ψ z.imK ^ 2 = 0 := by linarith
      exact hz (QuaternionAlgebra.ext
        (ψ.injective (by simpa using sq_eq_zero_iff.mp hz0))
        (ψ.injective (by simpa using sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (neg_pos.mpr ha_neg).ne')))
        (ψ.injective (by simpa using sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left (neg_pos.mpr hb_neg).ne')))
        (ψ.injective (by simpa using sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left (mul_pos (neg_pos.mpr ha_neg) (neg_pos.mpr hb_neg)).ne'))))
    have hzs : z * star z = ((quatNrd z : F) : D.Carrier) := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [quatNrd] <;> ring
    have hsz : star z * z = ((quatNrd z : F) : D.Carrier) := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [quatNrd] <;> ring
    exact ⟨⟨z, (quatNrd z)⁻¹ • star z, by rw [mul_smul_comm, hzs]; ext <;> simp [hn0],
      by rw [smul_mul_assoc, hsz]; ext <;> simp [hn0]⟩, rfl⟩
  let u : D.Carrier := ⟨0, x.val.imI, x.val.imJ, x.val.imK⟩
  let v : D.Carrier := ⟨0, y.val.imI, y.val.imJ, y.val.imK⟩
  have hu2 : u * u = ((x.val.re ^ 2 - quatNrd x.val : F) : D.Carrier) :=
    QuaternionAlgebra.ext (by change _ = x.val.re ^ 2 - quatNrd x.val; simp [u, quatNrd]; ring)
      (by change _ = (0 : F); simp [u]; ring)
      (by change _ = (0 : F); simp [u]; ring)
      (by change _ = (0 : F); simp [u]; ring)
  have hv2 : v * v = ((x.val.re ^ 2 - quatNrd x.val : F) : D.Carrier) := by
    rw [hre, hnrd]
    exact QuaternionAlgebra.ext (by change _ = y.val.re ^ 2 - quatNrd y.val; simp [v, quatNrd]; ring)
      (by change _ = (0 : F); simp [v]; ring)
      (by change _ = (0 : F); simp [v]; ring)
      (by change _ = (0 : F); simp [v]; ring)
  have hconj_of : ∀ h₀ : D.Carrier, h₀ ≠ 0 → u * h₀ = h₀ * v → ∃ h : D.Carrierˣ, h⁻¹ * x * h = y := fun h₀ hh0 huh ↦ by
    obtain ⟨h, rfl⟩ := hisUnit h₀ hh0; refine ⟨h, Units.ext ?_⟩
    have hmul : x.val * h.val = h.val * y.val := by
      rw [show x.val = (x.val.re : D.Carrier) + u by ext <;> simp [u],
        show y.val = (x.val.re : D.Carrier) + v by ext <;> simp [v, hre],
        add_mul, mul_add, huh, QuaternionAlgebra.coe_commutes]
    calc (h⁻¹ * x * h).val = (h⁻¹).val * (x.val * h.val) := by simp [mul_assoc]
      _ = (h⁻¹).val * (h.val * y.val) := by rw [hmul]
      _ = y.val := by simp [← mul_assoc]
  by_cases huv : u + v ≠ 0
  · exact hconj_of (u + v) huv (by rw [mul_add, hu2, add_comm, ← hv2, ← add_mul])
  · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right (not_not.mp huv)
    have hex_w : ∃ w : D.Carrier, u * w - w * u ≠ 0 := by
      by_cases hI : u * quatUnitI - quatUnitI * u ≠ 0
      · exact ⟨quatUnitI, hI⟩
      · by_cases hJ : u * quatUnitJ - quatUnitJ * u ≠ 0
        · exact ⟨quatUnitJ, hJ⟩
        · exfalso
          have h1 := congrArg QuaternionAlgebra.imK (sub_eq_zero.mp (not_not.mp hI))
          have h2 := congrArg QuaternionAlgebra.imK (sub_eq_zero.mp (not_not.mp hJ))
          have h3 := congrArg QuaternionAlgebra.imI (sub_eq_zero.mp (not_not.mp hJ))
          simp [u, quatUnitI, quatUnitJ] at h1 h2 h3
          have hj0 : x.val.imJ = 0 := mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0) (by linear_combination -h1)
          have hi0 : x.val.imI = 0 := mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0) (by linear_combination h2)
          have hk0 : x.val.imK = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero D.hb) (by linear_combination h3)
          exact hreg (by simp [quatNrd, hi0, hj0, hk0]; ring)
    obtain ⟨w, hw⟩ := hex_w
    refine hconj_of (u * w - w * u) hw ?_; rw [hv_eq, mul_neg]
    calc u * (u * w - w * u) = (u * u) * w - u * w * u := by rw [mul_sub, mul_assoc, mul_assoc]
      _ = w * (u * u) - u * w * u := by rw [hu2, QuaternionAlgebra.coe_commutes]
      _ = -((u * w - w * u) * u) := by rw [sub_mul, mul_assoc, mul_assoc]; abel

end ClassMatchingAux3
end Lib.HilbertGalois.BaseChange
