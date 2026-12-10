module

public import Lib.HilbertGalois.BaseChange.QuatGlobalNormMatching
public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux3
import Lib.HilbertGalois.BaseChange.QuatOrbitalNormKernel
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Norm-criterion and bijection helpers for `QuatOrbitalClassMatching`
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section ClassMatchingAux5

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

lemma classMatchingAux_F_crit_core (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (η : (New.𝔸f F)ˣ →* ℂˣ) (hη_pow : ∀ z, η z ^ p = 1)
    (hη_ker : η.ker = New.principalIdele.range ⊔ (Units.map (New.adeleNorm F L)).range)
    (C : ℂ) (P₁ P₂ : New.FinPlace F → Prop)
    (termF : Fin p → Quotient (twistedConjSetoid D (MonoidHom.id _)) → ℂ) (orb0 : D.Carrierˣ → ℂ)
    (cl : Quotient (twistedConjSetoid D (MonoidHom.id _)))
    (hreg₀ : (2 * cl.out.out.val.re) ^ 2 ≠ 4 * quatNrd cl.out.out.val)
    (hsum_ne : (C / (p : ℂ)) * ∑ i : Fin p, termF i cl ≠ 0)
    (z : (New.𝔸f F)ˣ)
    (hz_fac : ∀ i : Fin p, termF i cl = ((η z : ℂˣ) : ℂ)⁻¹ ^ i.1 * termF ⟨0, hp.pos⟩ cl)
    (hz_crit : ∀ a : Fˣ, New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
      ((∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
          (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
          ∃ δ_w, IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * cl.out.out))))) ∧
        (∀ u : New.FinPlace F, P₁ u → P₂ u →
          (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
          (2 * (p : ℤ)) ∣ (Valued.v
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * cl.out.out)))).val.det).log)))
    (horb_congr : ∀ γ : D.Carrierˣ,
      Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ) = cl →
      termF ⟨0, hp.pos⟩ cl = orb0 γ) :
    ∃ (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ),
      Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ) = cl ∧
      (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧
      globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ ∧
      (C / (p : ℂ)) * ∑ i : Fin p, termF i cl = C * orb0 γ ∧
      (∀ u : New.FinPlace F, P₁ u → P₂ u →
        (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
        (2 * (p : ℤ)) ∣ (Valued.v
          (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))).val.det).log) := by
  let γ₀ := cl.out.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hη_eq : η z = 1 := by
    by_contra hη_ne
    let ζ : ℂ := ((η z : ℂˣ) : ℂ)⁻¹
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ hη_ne (Units.ext (inv_eq_one.mp h1))
    have hζ_pow : ζ ^ p = 1 := by
      dsimp only [ζ]; rw [inv_pow, ← Units.val_pow_eq_pow_val, hη_pow z, Units.val_one, inv_one]
    have hsum0 : ∑ i : Fin p, termF i cl = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hz_fac i, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun i ↦ ζ ^ i) p,
        geom_sum_eq hζ_ne p, hζ_pow, sub_self, zero_div, zero_mul]
    exact hsum_ne (by simp [hsum0])
  have hz_ker : z ∈ New.principalIdele.range ⊔ (Units.map (New.adeleNorm F L)).range := by
    rw [← hη_ker]; exact hη_eq
  obtain ⟨b, n, hn_mem, hzn⟩ : ∃ (b : Fˣ) (n : (New.𝔸f F)ˣ),
      n ∈ (Units.map (New.adeleNorm F L)).range ∧ z = New.principalIdele b * n := by
    rw [Subgroup.sup_eq_closure] at hz_ker
    refine Subgroup.closure_induction ?_ ⟨1, 1, one_mem _, by simp⟩ ?_ ?_ hz_ker
    · rintro y (⟨b, rfl⟩ | hy)
      · exact ⟨b, 1, one_mem _, (mul_one _).symm⟩
      · exact ⟨1, y, hy, by simp⟩
    · rintro _ _ _ _ ⟨b₁, n₁, hn₁, rfl⟩ ⟨b₂, n₂, hn₂, rfl⟩
      exact ⟨b₁ * b₂, n₁ * n₂, mul_mem hn₁ hn₂, by simp only [map_mul]; exact mul_mul_mul_comm _ _ _ _⟩
    · rintro _ _ ⟨b, n, hn, rfl⟩
      exact ⟨b⁻¹, n⁻¹, inv_mem hn, by simp only [map_inv, mul_inv]⟩
  let a := b⁻¹
  have haz : New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range := by
    rw [hzn, show a = b⁻¹ from rfl, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]; exact hn_mem
  obtain ⟨hloc_norm, hinert⟩ := (hz_crit a).mp haz
  let γ := Units.map (algebraMap F D.Carrier).toMonoidHom a * γ₀
  have hreg_γ : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val := fun hsing ↦ hreg₀ <| by
    have h1 : γ.val.re = a.val * γ₀.val.re := by simp [γ, Algebra.algebraMap_eq_smul_one]
    have h2 : quatNrd γ.val = a.val ^ 2 * quatNrd γ₀.val := by
      simp [γ, quatNrd, Algebra.algebraMap_eq_smul_one, sq]; ring
    rw [h1, h2] at hsing
    have ha2 : (a.val : F) ^ 2 ≠ 0 := pow_ne_zero 2 a.ne_zero
    apply mul_left_cancel₀ ha2; linear_combination hsing
  obtain ⟨δ₀, h₀, hh₀⟩ := (global_regular_norm_iff_local_norm D hD φ hp hdeg σ hσ_ord γ hreg_γ).mpr hloc_norm
  let δ := h₀⁻¹ * δ₀ * galoisCarrier D σ h₀
  have hnorm := classMatchingAux_norm_of_conj D σ hσ_ord δ₀ γ h₀ hh₀
  have hmk_γ : Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ) = cl := by
    have h2 : Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ₀) = cl :=
      (congrArg (Quotient.mk _) (QuotientGroup.out_eq' cl.out)).trans (Quotient.out_eq' cl)
    exact (congrArg (Quotient.mk (twistedConjSetoid D (MonoidHom.id _)))
      (classMatchingAux_mk_central_mul D a γ₀)).trans h2
  have hsumF_eq : (C / (p : ℂ)) * ∑ i : Fin p, termF i cl = C * orb0 γ := by
    have hsum_i : ∑ i : Fin p, termF i cl = (p : ℂ) * termF ⟨0, hp.pos⟩ cl := by
      have hfac : ∀ i : Fin p, termF i cl = termF ⟨0, hp.pos⟩ cl := fun i ↦ by
        rw [hz_fac i, hη_eq]; simp
      simp [hfac]
    rw [hsum_i, horb_congr γ hmk_γ]; field_simp [hpC]
  exact ⟨γ, δ, hmk_γ, hreg_γ, hnorm, hsumF_eq, hinert⟩

lemma classMatchingAux_L_crit_core (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (η : (New.𝔸f F)ˣ →* ℂˣ)
    (hη_ker : η.ker = New.principalIdele.range ⊔ (Units.map (New.adeleNorm F L)).range)
    (C : ℂ) (P₁ P₂ : New.FinPlace F → Prop)
    (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (hreg_γ : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (hinert : ∀ u : New.FinPlace F, P₁ u → P₂ u →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
      (2 * (p : ℤ)) ∣ (Valued.v (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))).val.det).log)
    (z : (New.𝔸f F)ˣ)
    (hz_crit : ∀ a : Fˣ, New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
      ((∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
          (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
          ∃ δ_w, IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * γ))))) ∧
        (∀ u : New.FinPlace F, P₁ u → P₂ u →
          (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
          (2 * (p : ℤ)) ∣ (Valued.v
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * γ)))).val.det).log)))
    (termL_val : ℂ) (termF_vals : Fin p → ℂ) (orb0_γ : ℂ)
    (htermL : termL_val = C * orb0_γ)
    (htermF0 : termF_vals ⟨0, hp.pos⟩ = orb0_γ)
    (hfac : ∀ i : Fin p, termF_vals i = ((η z : ℂˣ) : ℂ)⁻¹ ^ i.1 * termF_vals ⟨0, hp.pos⟩) :
    z ∈ (Units.map (New.adeleNorm F L)).range ∧
      termL_val = (C / (p : ℂ)) * ∑ i : Fin p, termF_vals i := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hloc_norm := (global_regular_norm_iff_local_norm D hD φ hp hdeg σ hσ_ord γ hreg_γ).mp
    ⟨δ, 1, by simpa using hnorm⟩
  have hz_range : z ∈ (Units.map (New.adeleNorm F L)).range := by
    have h1 := (hz_crit 1).mpr ⟨by simpa using hloc_norm, by simpa using hinert⟩
    rwa [map_one, one_mul] at h1
  have hη_z : η z = 1 := by
    rw [← MonoidHom.mem_ker, hη_ker]
    exact Subgroup.mem_sup_right hz_range
  refine ⟨hz_range, ?_⟩
  have hfac' (i : Fin p) : termF_vals i = termF_vals ⟨0, hp.pos⟩ := by
    rw [hfac i, hη_z]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hfac' i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    htermF0, htermL]
  field_simp [hpC]

lemma classMatchingAux_toL_toF_eq (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (P₁ P₂ : New.FinPlace F → Prop)
    (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (γ' : D.Carrierˣ) (δ' : (baseChangeQuat D L).Carrierˣ)
    (hreg_γ : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (hmk_γ' : Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ') =
      Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ))
    (hreg_γ' : (2 * γ'.val.re) ^ 2 ≠ 4 * quatNrd γ'.val)
    (hnorm' : globalTwistedNorm D σ p δ' = Units.map (quatMap (algebraMap F L)).toMonoidHom γ')
    (hinert' : ∀ u : New.FinPlace F, P₁ u → P₂ u →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
      (2 * (p : ℤ)) ∣ (Valued.v (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ'))).val.det).log)
    (z : (New.𝔸f F)ˣ) (hz_range : z ∈ (Units.map (New.adeleNorm F L)).range)
    (hz_crit : ∀ a : Fˣ, New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
      ((∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
          (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
          ∃ δ_w, IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * γ))))) ∧
        (∀ u : New.FinPlace F, P₁ u → P₂ u →
          (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
          (2 * (p : ℤ)) ∣ (Valued.v
            (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb
              (Units.map (algebraMap F D.Carrier).toMonoidHom a * γ)))).val.det).log))) :
    Quotient.mk (twistedConjSetoid (baseChangeQuat D L) (galoisCarrier D σ)) (QuotientGroup.mk δ') =
      Quotient.mk (twistedConjSetoid (baseChangeQuat D L) (galoisCarrier D σ)) (QuotientGroup.mk δ) := by
  let D_L := baseChangeQuat D L
  obtain ⟨u, a, hua⟩ := classMatchingAux_twistedConj_exact D (MonoidHom.id _) hmk_γ'
  simp only [MonoidHom.id_apply] at hua
  let scF := Units.map (algebraMap F D.Carrier).toMonoidHom
  let scL := Units.map (algebraMap L D_L.Carrier).toMonoidHom
  let uL : D_L.Carrierˣ := Units.map (quatMap (algebraMap F L)).toMonoidHom u
  let δ'' := uL⁻¹ * δ' * galoisCarrier D σ uL
  have hnorm'' : globalTwistedNorm D σ p δ'' = Units.map (quatMap (algebraMap F L)).toMonoidHom (scF a * γ) :=
    classMatchingAux_norm_of_conj D σ hσ_ord δ' (scF a * γ) uL (by
      dsimp only [uL]; rw [hnorm']; exact classMatchingAux_quatMap_conj_units D u γ' (scF a * γ) hua)
  have hreg_aγ : (2 * (scF a * γ).val.re) ^ 2 ≠ 4 * quatNrd (scF a * γ).val := by
    rw [← hua]
    intro hsing; apply hreg_γ'
    have hre := classMatchingAux_re_conj_eq D u γ'
    have hnrd := classMatchingAux_quatNrd_conj_eq D u γ'
    rwa [hre, hnrd] at hsing
  have hloc_aγ := (global_regular_norm_iff_local_norm D hD φ hp hdeg σ hσ_ord (scF a * γ) hreg_aγ).mp
    ⟨δ'', 1, by simpa using hnorm''⟩
  have hinert_aγ : ∀ u_v : New.FinPlace F, P₁ u_v → P₂ u_v →
      (∀ w : New.FinPlace L, w.below F = u_v → w.q = u_v.q ^ p) →
      (2 * (p : ℤ)) ∣ (Valued.v
        (Units.map (φ u_v).toMonoidHom (D.evalAt u_v (D.diagEmb (scF a * γ)))).val.det).log := by
    intro u_v huS huR hw_q
    have hdet_eq : (Units.map (φ u_v).toMonoidHom (D.evalAt u_v (D.diagEmb (scF a * γ)))).val.det =
        (Units.map (φ u_v).toMonoidHom (D.evalAt u_v (D.diagEmb γ'))).val.det := by
      rw [← hua]; simp only [map_mul, map_inv, Units.val_mul, Matrix.det_mul]
      rw [mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
    rw [hdet_eq]; exact hinert' u_v huS huR hw_q
  have ha_norm : New.principalIdele a ∈ (Units.map (New.adeleNorm F L)).range := by
    have haz := (hz_crit a).mpr ⟨hloc_aγ, hinert_aγ⟩
    simpa using mul_mem haz (inv_mem hz_range)
  obtain ⟨c, hc⟩ := hasse_norm_totallyReal hp hdeg σ hσ_ord a ha_norm
  let δ_c := scL c⁻¹ * δ''
  have hnorm_c : globalTwistedNorm D σ p δ_c = Units.map (quatMap (algebraMap F L)).toMonoidHom γ := by
    dsimp only [δ_c]
    rw [classMatchingAux_globalTwistedNorm_mul_center hdeg σ hσ_ord D c⁻¹ δ'', map_inv, hc, hnorm'']
    erw [classMatchingAux_scL_map_mul_base]; congr 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨k_conj, hk_conj⟩ := global_twisted_conj_unique_of_regular_norm D hD hp hdeg σ hσ_ord
    γ hreg_γ δ_c δ ⟨1, by simpa using hnorm_c⟩ ⟨1, by simpa using hnorm⟩
  have hmk_c : Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk δ_c) =
      Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk δ') := by
    have h1 : QuotientGroup.mk (s := quatCenterSubgroup D_L) δ_c = QuotientGroup.mk δ'' :=
      classMatchingAux_mk_central_mul D_L c⁻¹ δ''
    rw [h1]
    exact classMatchingAux_twistedConj_mk_eq_of_conj D_L (galoisCarrier D σ)
      (by simp only [inv_inv, map_inv, δ'']; group : (uL⁻¹)⁻¹ * δ'' * galoisCarrier D σ uL⁻¹ = δ')
  exact hmk_c.symm.trans (classMatchingAux_twistedConj_mk_eq_of_conj D_L (galoisCarrier D σ) hk_conj)

lemma classMatchingAux_toF_toL_eq (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (hreg_γ : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    let D_L := baseChangeQuat D L
    let clL := Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk δ)
    Quotient.mk (twistedConjSetoid D (MonoidHom.id _))
        (QuotientGroup.mk (exists_base_conj_of_globalTwistedNorm D hD φ hp hdeg σ hσ_ord clL.out.out).choose) =
      Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ) := by
  let D_L := baseChangeQuat D L
  let clL := Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk δ)
  let γ' := (exists_base_conj_of_globalTwistedNorm D hD φ hp hdeg σ hσ_ord clL.out.out).choose
  let h' := (exists_base_conj_of_globalTwistedNorm D hD φ hp hdeg σ hσ_ord clL.out.out).choose_spec.choose
  have hh' := (exists_base_conj_of_globalTwistedNorm D hD φ hp hdeg σ hσ_ord clL.out.out).choose_spec.choose_spec
  have hmk_out : Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk clL.out.out) =
      Quotient.mk (twistedConjSetoid D_L (galoisCarrier D σ)) (QuotientGroup.mk δ) :=
    (congrArg (Quotient.mk _) (QuotientGroup.out_eq' clL.out)).trans (Quotient.out_eq' clL)
  obtain ⟨u, c, huc⟩ := classMatchingAux_twistedConj_exact D_L (galoisCarrier D σ) hmk_out
  have hnorm_out := classMatchingAux_globalTwistedNorm_conj D σ p u clL.out.out
  rw [classMatchingAux_galoisCarrier_iterate_p σ hσ_ord, huc,
    classMatchingAux_globalTwistedNorm_mul_center hdeg σ hσ_ord D c δ, hnorm] at hnorm_out
  let a := c.map (Algebra.norm F : L →* F)
  let scF := Units.map (algebraMap F D.Carrier).toMonoidHom
  erw [classMatchingAux_scL_map_mul_base D a γ] at hnorm_out
  have hconj_L : (h'⁻¹ * u)⁻¹ *
        @Units.map D.Carrier D_L.Carrier _ _ (quatMap (algebraMap F L)).toMonoidHom γ' *
        (h'⁻¹ * u) =
      @Units.map D.Carrier D_L.Carrier _ _ (quatMap (algebraMap F L)).toMonoidHom (scF a * γ) := by
    have : u⁻¹ * globalTwistedNorm D σ p clL.out.out * u =
        (h'⁻¹ * u)⁻¹ * (h'⁻¹ * globalTwistedNorm D σ p clL.out.out * h') * (h'⁻¹ * u) := by group
    erw [← hh', ← this, hnorm_out]
  have hre : γ'.val.re = (scF a * γ).val.re := (algebraMap F L).injective <| by
    have := congrArg (fun x : D_L.Carrierˣ ↦ x.val.re) hconj_L
    rw [classMatchingAux_re_conj_eq D_L (h'⁻¹ * u) _] at this; exact this
  have hnrd : quatNrd γ'.val = quatNrd (scF a * γ).val := (algebraMap F L).injective <| by
    have := congrArg (fun x : D_L.Carrierˣ ↦ quatNrd x.val) hconj_L
    rw [classMatchingAux_quatNrd_conj_eq D_L (h'⁻¹ * u) _] at this
    change quatNrd (quatMap (algebraMap F L) γ'.val) = quatNrd (quatMap (algebraMap F L) (scF a * γ).val) at this
    simpa [quatNrd, quatMap] using this
  have hreg' : (2 * γ'.val.re) ^ 2 ≠ 4 * quatNrd γ'.val := fun hsing ↦ hreg_γ <| by
    rw [hre, hnrd] at hsing
    have h1 : (scF a * γ).val.re = a.val * γ.val.re := by simp [scF, Algebra.algebraMap_eq_smul_one]
    have h2 : quatNrd (scF a * γ).val = a.val ^ 2 * quatNrd γ.val := by
      simp [scF, quatNrd, Algebra.algebraMap_eq_smul_one, sq]; ring
    rw [h1, h2] at hsing
    apply mul_left_cancel₀ (pow_ne_zero 2 a.ne_zero); linear_combination hsing
  obtain ⟨k, hk⟩ := classMatchingAux_exists_conj_of_re_eq_of_nrd_eq D hD γ' (scF a * γ) hre hnrd hreg'
  have hmk_k := classMatchingAux_twistedConj_mk_eq_of_conj D (MonoidHom.id _) (by simpa using hk)
  have hmk_aγ : Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk (scF a * γ)) =
      Quotient.mk (twistedConjSetoid D (MonoidHom.id _)) (QuotientGroup.mk γ) :=
    congrArg (Quotient.mk (twistedConjSetoid D (MonoidHom.id _))) (classMatchingAux_mk_central_mul D a γ)
  exact hmk_k.trans hmk_aγ

lemma classMatchingAux_sum_zero_of_C_eq_zero (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (termL : Quotient (twistedConjSetoid (baseChangeQuat D L) (galoisCarrier D σ)) → ℂ)
    (orbL : (baseChangeQuat D L).Carrierˣ → ℂ) (orbF0 : D.Carrierˣ → ℂ)
    (inertCond : D.Carrierˣ → Prop) (C : ℂ) (hC0 : C = 0)
    (hL_fin : (Function.support termL).Finite)
    (hreg_of_termL : ∀ cl, termL cl ≠ 0 →
      (2 * (globalTwistedNorm D σ p cl.out.out).val.re) ^ 2 ≠
        4 * quatNrd (globalTwistedNorm D σ p cl.out.out).val)
    (htermL_conj : ∀ cl h, termL cl = orbL (h⁻¹ * cl.out.out * galoisCarrier D σ h))
    (hL_match : ∀ (γ : D.Carrierˣ), (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val →
      ∀ (δ : (baseChangeQuat D L).Carrierˣ),
        globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ →
        orbL δ = open scoped Classical in if inertCond γ then C * orbF0 γ else 0)
    (rhs : ℂ) :
    ∑ᶠ cl, termL cl = (C / (p : ℂ)) * rhs := by
  classical
  rw [finsum_eq_sum termL hL_fin, Finset.sum_eq_zero fun cl hcl ↦ ?_, hC0, zero_div, zero_mul]
  have hreg_N := hreg_of_termL cl (hL_fin.mem_toFinset.mp hcl)
  obtain ⟨γ, h, hh⟩ := exists_base_conj_of_globalTwistedNorm D hD φ hp hdeg σ hσ_ord cl.out.out
  rw [htermL_conj cl h, hL_match γ (classMatchingAux_reg_of_conj D σ cl.out.out γ h hh hreg_N) _
    (classMatchingAux_norm_of_conj D σ hσ_ord cl.out.out γ h hh)]
  split_ifs <;> simp [hC0]

end ClassMatchingAux5
end Lib.HilbertGalois.BaseChange
