module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatGlobalNormEmbedding
import Lib.HilbertGalois.BaseChange.QuatGlobalNormTorus
import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Global regular norm correspondence for totally definite quaternion algebras

For a totally definite quaternion algebra `D` over a totally real field `F` and a totally real
cyclic prime-degree extension `L / F` (`[L : F] = p`, including `p = 2`!):
1. `global_regular_norm_iff_local_norm`: a regular `γ ∈ Dˣ(F)` is conjugate to `N(δ)` globally iff
   it is a local norm at every non-split finite place (via Hasse's cyclic norm theorem for the
   CM quadratic field `E = F[γ]`, since `L ⊈ E` even for `p = 2`!).
2. `global_twisted_conj_unique_of_regular_norm`: if `N(δ₁) ∼ γ` and `N(δ₂) ∼ γ` for regular `γ`,
   then `δ₁` and `δ₂` are globally `σ`-conjugate in `(D ⊗_F L)ˣ(L)` (Hilbert 90 for `E L / E`).
3. `exists_base_conj_of_globalTwistedNorm`: every twisted norm `N(δ)` descends up to conjugacy in
   `(D ⊗_F L)ˣ` to some `γ ∈ Dˣ` when `D` is split at every finite place.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section GlobalNormMatching

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

private lemma quatImSq_ne_zero_of_hreg {F : Type} [Field F] [CharZero F] {D : QuatAlg F}
    {γ : D.Carrier} (hreg : (2 * γ.re) ^ 2 ≠ 4 * quatNrd γ) : quatImSq γ ≠ 0 := fun h ↦
  hreg (by rw [quatNrd_eq_re_sq_sub_quatImSq, h, sub_zero]; ring)

private lemma galoisCarrier_iterate {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ)
    (x : (baseChangeQuat D L).Carrierˣ) :
    (galoisCarrier D σ)^[n] x = galoisCarrier D (σ ^ n) x := by
  induction n generalizing x with
  | zero => rw [Function.iterate_zero, id_eq, pow_zero]; ext <;> rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ext <;> rfl

private lemma galoisCarrier_iterate_orderOf {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) {p : ℕ}
    (hσ_ord : orderOf σ = p) (x : (baseChangeQuat D L).Carrierˣ) :
    (galoisCarrier D σ)^[p] x = x := by
  rw [galoisCarrier_iterate, ← hσ_ord, pow_orderOf_eq_one]; ext <;> rfl

private lemma galoisCarrier_base {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (γ : D.Carrierˣ) :
    galoisCarrier D σ (Units.map (quatMap (algebraMap F L)).toMonoidHom γ) =
      Units.map (quatMap (algebraMap F L)).toMonoidHom γ :=
  Units.ext <| QuaternionAlgebra.ext (σ.commutes _) (σ.commutes _) (σ.commutes _) (σ.commutes _)

private lemma torusEmb_inj {F L : Type} [Field F] [Field L] [Algebra F L]
    (D : QuatAlg F) {x : D.Carrier} (hx : quatImSq x ≠ 0) :
    Function.Injective (torusEmb D L x) := by
  intro z w hzw
  have hre : z.re = w.re := congrArg QuaternionAlgebra.re hzw
  have hi : (z.im - w.im) * algebraMap F L x.imI = 0 := by
    have := congrArg QuaternionAlgebra.imI hzw; dsimp [torusEmb] at this; linear_combination this
  have hj : (z.im - w.im) * algebraMap F L x.imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ hzw; dsimp [torusEmb] at this; linear_combination this
  have hk : (z.im - w.im) * algebraMap F L x.imK = 0 := by
    have := congrArg QuaternionAlgebra.imK hzw; dsimp [torusEmb] at this; linear_combination this
  have him : z.im = w.im := by
    by_contra hne
    have hsub : z.im - w.im ≠ 0 := sub_ne_zero.mpr hne
    have hI : x.imI = 0 := (algebraMap F L).injective (by simpa [map_zero] using (mul_eq_zero.mp hi).resolve_left hsub)
    have hJ : x.imJ = 0 := (algebraMap F L).injective (by simpa [map_zero] using (mul_eq_zero.mp hj).resolve_left hsub)
    have hK : x.imK = 0 := (algebraMap F L).injective (by simpa [map_zero] using (mul_eq_zero.mp hk).resolve_left hsub)
    exact hx (by simp [quatImSq, hI, hJ, hK])
  exact QuadraticAlgebra.ext hre him

private lemma galoisCarrier_torusEmb {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (γ : D.Carrier)
    (w : (QuadraticAlgebra L (algebraMap F L (quatImSq γ)) 0)ˣ) :
    galoisCarrier D σ (Units.map (torusEmb D L γ).toMonoidHom w) =
      Units.map (torusEmb D L γ).toMonoidHom
        (Units.map (quadGal (quatImSq γ) σ).toMonoidHom w) := by
  ext <;> simp [galoisCarrier, torusEmb, quadGal, σ.commutes]

private lemma exists_galois_descent {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {p : ℕ} (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (x : L) (hx : σ x = x) :
    ∃ y : F, algebraMap F L y = x := by
  have hcard : Nat.card (Subgroup.zpowers σ) = Nat.card (L ≃ₐ[F] L) := by
    rw [Nat.card_zpowers, hσ_ord, IsGalois.card_aut_eq_finrank F L, hdeg]
  let H : Subgroup (L ≃ₐ[F] L) :=
    { carrier := {g | g x = x}, one_mem' := rfl
      mul_mem' := fun ha hb ↦ by show _ = x; rw [AlgEquiv.mul_apply, hb, ha]
      inv_mem' := fun {a} ha ↦ a.injective (by
        change (a * a⁻¹) x = a x; rw [mul_inv_cancel, AlgEquiv.one_apply]; exact ha.symm) }
  exact IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr fun τ ↦
    Subgroup.zpowers_le.mpr (show σ ∈ H from hx)
      (Subgroup.eq_top_of_card_eq (Subgroup.zpowers σ) hcard ▸ Subgroup.mem_top τ))

/-- **Global-local norm correspondence (Hasse norm theorem on `E = F[γ]`)**: for totally definite
`D`, totally real cyclic prime-degree `L / F`, and regular `γ ∈ Dˣ(F)`, `γ` is globally a twisted
norm from `(D ⊗_F L)ˣ` iff it is a local norm at every `σ`-fixed finite place `w` of `L`. -/

theorem global_regular_norm_iff_local_norm (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    (∃ (δ : (baseChangeQuat D L).Carrierˣ) (h : (baseChangeQuat D L).Carrierˣ),
      h⁻¹ * globalTwistedNorm D σ p δ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) ↔
    (∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      ∃ δ_w : GL (Fin 2) (New.LocField w),
        IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
          (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)))) := by
  have hsq_ne : quatImSq γ.val ≠ 0 := quatImSq_ne_zero_of_hreg hreg
  constructor
  · rintro ⟨δ, h, hconj⟩ u w hw hw_fix
    let evalSplit : (baseChangeQuat D L).Carrierˣ →* GL (Fin 2) (New.LocField w) :=
      (Units.map (baseChangeFinSplit D hw (φ u)).toMonoidHom).comp
        (Units.map (quatMap (algebraMap L (New.LocField w))).toMonoidHom)
    have heval_gal (x : (baseChangeQuat D L).Carrierˣ) :
        evalSplit (galoisCarrier D σ x) =
          Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) (evalSplit x) := by
      apply Units.ext
      change (baseChangeFinSplit D hw (φ u))
          (quatMap (algebraMap L (New.LocField w)) (galoisCarrier D σ x).val) =
        ((baseChangeFinSplit D hw (φ u))
          (quatMap (algebraMap L (New.LocField w)) x.val)).map (New.locMap σ.toRingHom hw_fix)
      rw [baseChangeFinSplit_map_sigma]
      congr 1
      ext <;> simp [galoisCarrier, quatMap, New.locMap_algebraMap]
    have heval_norm (n : ℕ) (x : (baseChangeQuat D L).Carrierˣ) :
        evalSplit (globalTwistedNorm D σ n x) =
          locTwistedNorm (New.locMap σ.toRingHom hw_fix) n (evalSplit x) := by
      induction n with
      | zero => simp [globalTwistedNorm, locTwistedNorm]
      | succ n ih => simp [globalTwistedNorm, locTwistedNorm, map_mul, heval_gal, ih]
    refine ⟨evalSplit δ, evalSplit h, ?_⟩
    rw [← heval_norm, ← map_inv, ← map_mul, ← map_mul, hconj]
    apply Units.ext
    change (baseChangeFinSplit D hw (φ u))
        (quatMap (algebraMap L (New.LocField w)) (quatMap (algebraMap F L) γ.val)) =
      ((φ u) (quatMap (New.evalAt u) (quatMap (algebraMap F (New.𝔸f F)) γ.val))).map
        (New.locMap (algebraMap F L) hw)
    rw [baseChangeFinSplit_eval_base]
    rfl
  · intro hloc
    have hquad_loc : ∀ (w : New.FinPlace L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
        ∃ z_w : QuadraticAlgebra (New.LocField w)
            (algebraMap L (New.LocField w) (algebraMap F L (quatImSq γ.val))) 0,
          ∏ i ∈ Finset.range p, (quadGalLoc (quatImSq γ.val) σ hw_fix ^ i) z_w =
            ⟨algebraMap L (New.LocField w) (algebraMap F L γ.val.re),
             algebraMap L (New.LocField w) (algebraMap F L 1)⟩ := by
      intro w hw_fix
      obtain ⟨δ_w, hδ_w⟩ := hloc (w.below F) w rfl hw_fix
      simpa only [map_one] using exists_quadLoc_prod_eq_of_isLocalNormAt D rfl (φ (w.below F))
        σ hσ_ord hw_fix γ hsq_ne δ_w hδ_w
    have hd : ∀ ψ : F →+* ℝ, ψ (quatImSq γ.val) < 0 :=
      fun ψ ↦ map_quatImSq_neg D hD ψ γ.val hsq_ne
    obtain ⟨z, hz⟩ := exists_quadGal_prod_eq_of_local hp hdeg σ hσ_ord hd γ.val.re 1
      (Or.inr one_ne_zero) hquad_loc
    refine ⟨Units.map (torusEmb D L γ.val).toMonoidHom z, 1, ?_⟩
    rw [inv_one, one_mul, mul_one, torusEmb_globalTwistedNorm]
    apply Units.ext
    have hprod : (∏ i ∈ Finset.range p,
        Units.map (quadGal (quatImSq γ.val) σ ^ i).toMonoidHom z).val =
        ⟨algebraMap F L γ.val.re, algebraMap F L 1⟩ := by
      simpa [Units.coe_prod] using hz
    change (torusEmb D L γ.val)
        (∏ i ∈ Finset.range p, Units.map (quadGal (quatImSq γ.val) σ ^ i).toMonoidHom z).val =
      quatMap (algebraMap F L) γ.val
    rw [hprod]
    ext <;> simp [torusEmb, quatMap]

/-- **Uniqueness up to global `σ`-conjugacy (Hilbert 90 on `E L / E`)**: if `δ₁, δ₂ ∈ (D ⊗_F L)ˣ`
both have twisted norm conjugate to the same regular `γ ∈ Dˣ(F)`, then `δ₁` and `δ₂` are globally
`σ`-conjugate in `(D ⊗_F L)ˣ`. -/
theorem global_twisted_conj_unique_of_regular_norm (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ₁ δ₂ : (baseChangeQuat D L).Carrierˣ)
    (h₁ : ∃ h : (baseChangeQuat D L).Carrierˣ,
      h⁻¹ * globalTwistedNorm D σ p δ₁ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (h₂ : ∃ h : (baseChangeQuat D L).Carrierˣ,
      h⁻¹ * globalTwistedNorm D σ p δ₂ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    ∃ h : (baseChangeQuat D L).Carrierˣ, h⁻¹ * δ₁ * galoisCarrier D σ h = δ₂ := by
  have hsq_ne : quatImSq γ.val ≠ 0 := quatImSq_ne_zero_of_hreg hreg
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  let δ₁' := u₁⁻¹ * δ₁ * galoisCarrier D σ u₁
  let δ₂' := u₂⁻¹ * δ₂ * galoisCarrier D σ u₂
  have hnorm₁ : globalTwistedNorm D σ p δ₁' = Units.map (quatMap (algebraMap F L)).toMonoidHom γ := by
    rw [twistedNorm_conj (galoisCarrier D σ) (globalTwistedNorm D σ) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) p u₁ δ₁, galoisCarrier_iterate_orderOf D σ hσ_ord, hu₁]
  have hnorm₂ : globalTwistedNorm D σ p δ₂' = Units.map (quatMap (algebraMap F L)).toMonoidHom γ := by
    rw [twistedNorm_conj (galoisCarrier D σ) (globalTwistedNorm D σ) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) p u₂ δ₂, galoisCarrier_iterate_orderOf D σ hσ_ord, hu₂]
  let γ_L : (baseChangeQuat D L).Carrierˣ := Units.map (quatMap (algebraMap F L)).toMonoidHom γ
  have hcomm (δ : (baseChangeQuat D L).Carrierˣ)
      (hδ : globalTwistedNorm D σ p δ = γ_L) :
      δ.val * γ_L.val = γ_L.val * δ.val := by
    have hm := twistedNorm_map (galoisCarrier D σ) (globalTwistedNorm D σ) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) p δ
    rw [hδ, galoisCarrier_base, galoisCarrier_iterate_orderOf D σ hσ_ord] at hm
    have hunit : δ * γ_L = γ_L * δ := by
      calc δ * γ_L = δ * (δ⁻¹ * γ_L * δ) := by rw [← hm]
        _ = γ_L * δ := by group
    exact congrArg Units.val hunit
  have liftTorus (δ : (baseChangeQuat D L).Carrierˣ)
      (hδ : globalTwistedNorm D σ p δ = γ_L) :
      ∃ z : (QuadraticAlgebra L (algebraMap F L (quatImSq γ.val)) 0)ˣ,
        Units.map (torusEmb D L γ.val).toMonoidHom z = δ := by
    have himsq : quatImSq γ_L.val ≠ 0 := by
      change quatImSq (quatMap (algebraMap F L) γ.val) ≠ 0
      rw [quatImSq_quatMap]
      exact (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hsq_ne
    obtain ⟨β, hI, hJ, hK⟩ := exists_im_eq_mul_of_commute (by norm_num)
      (baseChangeQuat D L).ha (baseChangeQuat D L).hb γ_L.val δ.val himsq (hcomm δ hδ)
    let z₀ : QuadraticAlgebra L (algebraMap F L (quatImSq γ.val)) 0 := ⟨δ.val.re, β⟩
    have hz₀ : torusEmb D L γ.val z₀ = δ.val :=
      QuaternionAlgebra.ext rfl hI.symm hJ.symm hK.symm
    let n : L := quatNrd δ.val
    have hn_ne : n ≠ 0 := (δ.isUnit.map quatNrd).ne_zero
    have hn_eq : z₀.re ^ 2 - algebraMap F L (quatImSq γ.val) * z₀.im ^ 2 = n := by
      dsimp [n]
      rw [quatNrd_eq_re_sq_sub_quatImSq, ← hz₀]
      change z₀.re ^ 2 - algebraMap F L (quatImSq γ.val) * z₀.im ^ 2 =
        z₀.re ^ 2 - (algebraMap F L D.a * (z₀.im * algebraMap F L γ.val.imI) ^ 2 +
          algebraMap F L D.b * (z₀.im * algebraMap F L γ.val.imJ) ^ 2 -
          algebraMap F L D.a * algebraMap F L D.b * (z₀.im * algebraMap F L γ.val.imK) ^ 2)
      simp [quatImSq]; ring
    let z : (QuadraticAlgebra L (algebraMap F L (quatImSq γ.val)) 0)ˣ :=
      { val := z₀
        inv := ⟨z₀.re * n⁻¹, -z₀.im * n⁻¹⟩
        val_inv := QuadraticAlgebra.ext
          (by simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; field_simp; linear_combination hn_eq)
          (by simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; ring)
        inv_val := QuadraticAlgebra.ext
          (by simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; field_simp; linear_combination hn_eq)
          (by simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; ring) }
    exact ⟨z, Units.ext hz₀⟩
  obtain ⟨z₁, hz₁⟩ := liftTorus δ₁' hnorm₁
  obtain ⟨z₂, hz₂⟩ := liftTorus δ₂' hnorm₂
  have hprod_eq :
      ∏ i ∈ Finset.range p, (quadGal (quatImSq γ.val) σ ^ i) z₁.val =
        ∏ i ∈ Finset.range p, (quadGal (quatImSq γ.val) σ ^ i) z₂.val := by
    apply torusEmb_inj D hsq_ne
    have heq : globalTwistedNorm D σ p δ₁' = globalTwistedNorm D σ p δ₂' := hnorm₁.trans hnorm₂.symm
    rw [← hz₁, ← hz₂, torusEmb_globalTwistedNorm, torusEmb_globalTwistedNorm] at heq
    simpa [Units.coe_map, Units.coe_prod] using congrArg Units.val heq
  have hprod_one :
      ∏ i ∈ Finset.range p, (quadGal (quatImSq γ.val) σ ^ i) (z₁ * z₂⁻¹).val = 1 := by
    rw [Finset.prod_congr rfl fun i _ ↦ by rw [Units.val_mul, map_mul],
      Finset.prod_mul_distrib, hprod_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hd : ∀ ψ : F →+* ℝ, ψ (quatImSq γ.val) < 0 := fun ψ ↦ map_quatImSq_neg D hD ψ γ.val hsq_ne
  obtain ⟨w, hw⟩ := exists_div_quadGal_of_prod_eq_one hp hdeg σ hσ_ord hd (z₁ * z₂⁻¹) hprod_one
  have hw' : w⁻¹ * z₁ * Units.map (quadGal (quatImSq γ.val) σ).toMonoidHom w = z₂ := by
    calc w⁻¹ * z₁ * Units.map (quadGal (quatImSq γ.val) σ).toMonoidHom w
        = w⁻¹ * (z₁ * (z₂⁻¹ * (z₂ * Units.map (quadGal (quatImSq γ.val) σ).toMonoidHom w))) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = (w⁻¹ * (z₁ * z₂⁻¹) * Units.map (quadGal (quatImSq γ.val) σ).toMonoidHom w) * z₂ := by
          rw [mul_comm z₂]; simp only [mul_assoc]
      _ = z₂ := by rw [hw, one_mul]
  let h₀ := Units.map (torusEmb D L γ.val).toMonoidHom w
  have hh₀ : h₀⁻¹ * δ₁' * galoisCarrier D σ h₀ = δ₂' := by
    rw [← hz₁, ← hz₂, galoisCarrier_torusEmb, ← map_inv, ← map_mul, ← map_mul, hw']
  refine ⟨u₁ * h₀ * u₂⁻¹, ?_⟩
  calc (u₁ * h₀ * u₂⁻¹)⁻¹ * δ₁ * galoisCarrier D σ (u₁ * h₀ * u₂⁻¹)
      = u₂ * (h₀⁻¹ * (u₁⁻¹ * δ₁ * galoisCarrier D σ u₁) * galoisCarrier D σ h₀) *
          (galoisCarrier D σ u₂)⁻¹ := by
        simp only [map_mul, map_inv, mul_inv_rev]; group
    _ = u₂ * δ₂' * (galoisCarrier D σ u₂)⁻¹ := by rw [hh₀]
    _ = δ₂ := by dsimp [δ₂']; group

/-- **Descent of twisted norms**: for totally definite `D` split at every finite place, the twisted
norm of any `δ ∈ (D ⊗_F L)ˣ` is conjugate in `(D ⊗_F L)ˣ` to (the image of) some `γ ∈ Dˣ`. -/
theorem exists_base_conj_of_globalTwistedNorm (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (δ : (baseChangeQuat D L).Carrierˣ) :
    ∃ (γ : D.Carrierˣ) (h : (baseChangeQuat D L).Carrierˣ),
      h⁻¹ * globalTwistedNorm D σ p δ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ := by
  let N := globalTwistedNorm D σ p δ
  have hmap : galoisCarrier D σ N = δ⁻¹ * N * δ := by
    simpa [N, galoisCarrier_iterate_orderOf D σ hσ_ord] using
      twistedNorm_map (galoisCarrier D σ) (globalTwistedNorm D σ) (fun _ ↦ rfl)
        (fun _ _ ↦ rfl) p δ
  have hconj := re_quatImSq_conj δ N.val
  have hσ_re : σ N.val.re = N.val.re := by
    have h1 := congrArg (fun x : (baseChangeQuat D L).Carrierˣ ↦ x.val.re) hmap
    simpa [galoisCarrier] using h1.trans hconj.1
  have hσ_imsq : σ (quatImSq N.val) = quatImSq N.val := by
    have h1 := congrArg (fun x : (baseChangeQuat D L).Carrierˣ ↦ quatImSq x.val) hmap
    have h2 : quatImSq (galoisCarrier D σ N).val = σ (quatImSq N.val) := by
      have ha : σ (baseChangeQuat D L).a = (baseChangeQuat D L).a := σ.commutes D.a
      have hb : σ (baseChangeQuat D L).b = (baseChangeQuat D L).b := σ.commutes D.b
      simp [galoisCarrier, quatImSq, ha, hb]
    exact h2.symm.trans (h1.trans hconj.2)
  obtain ⟨r, hr⟩ := exists_galois_descent hdeg σ hσ_ord N.val.re hσ_re
  obtain ⟨d, hd_eq⟩ := exists_galois_descent hdeg σ hσ_ord (quatImSq N.val) hσ_imsq
  have hDL : (baseChangeQuat D L).IsDefiniteQuat := isDefiniteQuat_baseChange D hD
  by_cases hd0 : d = 0
  · have hN_sq0 : quatImSq N.val = 0 := by rw [← hd_eq, hd0, map_zero]
    obtain ⟨hI, hJ, hK⟩ := im_eq_zero_of_quatImSq_eq_zero (baseChangeQuat D L) hDL N.val hN_sq0
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply N.ne_zero
      exact QuaternionAlgebra.ext (by rw [← hr, hr0, map_zero]; rfl) hI hJ hK
    let γ₀ : D.Carrier := ⟨r, 0, 0, 0⟩
    have hγ₀_ne : γ₀ ≠ 0 := fun h ↦ hr_ne (congrArg QuaternionAlgebra.re h)
    let γ_u : D.Carrierˣ := (quatGlobalNorm_isUnit_of_ne_zero D hD γ₀ hγ₀_ne).unit
    refine ⟨γ_u, 1, ?_⟩
    rw [inv_one, one_mul, mul_one]
    apply Units.ext
    exact QuaternionAlgebra.ext (by simpa [γ_u, γ₀, quatMap] using hr.symm)
      (by simpa [γ_u, γ₀, quatMap] using hI)
      (by simpa [γ_u, γ₀, quatMap] using hJ)
      (by simpa [γ_u, γ₀, quatMap] using hK)
  · have hd_neg : ∀ ψ : F →+* ℝ, ψ d < 0 := by
      intro ψ
      let _ : Algebra F ℂ := (Complex.ofRealHom.comp ψ).toAlgebra
      have hcard : 0 < Fintype.card (L →ₐ[F] ℂ) := by
        rw [AlgHom.card F L ℂ, hdeg]
        exact hp.pos
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp hcard
      have hisReal := NumberField.IsTotallyReal.complexEmbedding_isReal e.toRingHom
      let τ : InfinitePlace L := InfinitePlace.mk e.toRingHom
      have hτ_emb : τ.embedding = e.toRingHom :=
        InfinitePlace.embedding_mk_eq_of_isReal hisReal
      have hN_sq_ne : quatImSq N.val ≠ 0 := by
        rw [← hd_eq]
        exact (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hd0
      have hlt := map_quatImSq_neg (baseChangeQuat D L) hDL (Lib.HilbertModularForms.realEmb τ)
        N.val hN_sq_ne
      rw [← hd_eq] at hlt
      have hreal_eq : Lib.HilbertModularForms.realEmb τ (algebraMap F L d) = ψ d := by
        apply Complex.ofReal_injective
        dsimp only [Lib.HilbertModularForms.realEmb]
        rw [InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ), hτ_emb]
        exact e.commutes d
      rwa [hreal_eq] at hlt
    obtain ⟨y, _, hy_sq⟩ := exists_pure_im_quatImSq_eq D hD φ hd_neg
    let γ₀ : D.Carrier := ⟨r, y.imI, y.imJ, y.imK⟩
    have hγ₀_sq : quatImSq γ₀ = d := by simpa [quatImSq, γ₀] using hy_sq
    have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ hd0 (by rw [← hγ₀_sq, h0]; simp [quatImSq])
    let γ_u : D.Carrierˣ := (quatGlobalNorm_isUnit_of_ne_zero D hD γ₀ hγ₀_ne).unit
    let γ_L := Units.map (quatMap (algebraMap F L)).toMonoidHom γ_u
    have hre_eq : N.val.re = γ_L.val.re := by simp [γ_L, γ_u, γ₀, quatMap, hr]
    have hsq_eq : quatImSq N.val = quatImSq γ_L.val := by
      change quatImSq N.val = quatImSq (quatMap (algebraMap F L) γ₀)
      rw [quatImSq_quatMap, hγ₀_sq, hd_eq]
    have hN_sq_ne : quatImSq N.val ≠ 0 := by
      rw [← hd_eq]; exact (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hd0
    exact ⟨γ_u, exists_conj_of_re_eq_of_quatImSq_eq (baseChangeQuat D L) hDL N γ_L
      hre_eq hsq_eq hN_sq_ne⟩

end GlobalNormMatching

end Lib.HilbertGalois.BaseChange
