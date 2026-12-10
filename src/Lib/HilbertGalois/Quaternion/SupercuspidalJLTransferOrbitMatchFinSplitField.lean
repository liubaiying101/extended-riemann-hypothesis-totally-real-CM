module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitFieldBase
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitQuad
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Split quadratic subfield helper

Provides `exists_split_prime_of_quad` for a monic irreducible quadratic over `F` splitting
into two distinct roots `r₁ ≠ r₂` in `LocField v₀`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Polynomial
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Given a monic irreducible quadratic `p = X^2 - C t * X + C n` over `F` with distinct roots
`r₁ ≠ r₂` in `LocField v₀`, there exist `c, d : F` such that `y = c + d * α` in `L = AdjoinRoot p`
satisfies `y ≠ 0`, `Valued.v (c + d * r₁) ≠ Valued.v (c + d * r₂)`, and for all `w ≠ v₀`,
`N_{L/F}(y)` has `w`-valuation `1` while `Tr_{L/F}(y)` is `w`-integral. -/
theorem exists_split_prime_of_quad (v₀ : New.FinPlace F) (t n : F)
    (hp_irr : Irreducible (X ^ 2 - C t * X + C n : F[X]))
    {r₁ r₂ : New.LocField v₀} (hr12 : r₁ ≠ r₂)
    (htr : algebraMap F (New.LocField v₀) t = r₁ + r₂)
    (hnrd : algebraMap F (New.LocField v₀) n = r₁ * r₂) :
    ∃ c d : F, (c ^ 2 + t * c * d + n * d ^ 2 ≠ 0) ∧
      Valued.v (algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₁) ≠
        Valued.v (algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₂) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ →
        Valued.v (algebraMap F (New.LocField w) (c ^ 2 + t * c * d + n * d ^ 2)) = 1 ∧
          algebraMap F (New.LocField w) (2 * c + t * d) ∈ New.LocInt w) := by
  let p : F[X] := X ^ 2 - C t * X + C n
  obtain ⟨hp_monic, hp_deg⟩ := quad_monic_deg t n
  have _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  have _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : Module.Finite F L := (AdjoinRoot.powerBasis hp_monic.ne_zero).finite
  have _ : Module.Finite ℚ L := Module.Finite.trans F L
  have hF_inj : Function.Injective (algebraMap F L) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hp_monic
      (by rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hp_deg]; exact zero_lt_two)
  have _ : CharZero L := ⟨fun m n h ↦ Nat.cast_injective (hF_inj (by simpa only [map_natCast] using h))⟩
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := ‹_› }
  let α : L := AdjoinRoot.root p
  have hα_root : α ^ 2 - algebraMap F L t * α + algebraMap F L n = 0 := by
    have h0 := AdjoinRoot.eval₂_root p
    simp only [p, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X,
      ← AdjoinRoot.algebraMap_eq] at h0
    exact h0
  let σ₁ : L →ₐ[F] New.LocField v₀ := AdjoinRoot.liftAlgHom p (Algebra.ofId F _) r₁ (by
    simp only [p, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    change r₁ ^ 2 - algebraMap F (New.LocField v₀) t * r₁ + algebraMap F (New.LocField v₀) n = 0
    rw [htr, hnrd]; ring)
  let σ₂ : L →ₐ[F] New.LocField v₀ := AdjoinRoot.liftAlgHom p (Algebra.ofId F _) r₂ (by
    simp only [p, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    change r₂ ^ 2 - algebraMap F (New.LocField v₀) t * r₂ + algebraMap F (New.LocField v₀) n = 0
    rw [htr, hnrd]; ring)
  let τ : L →ₐ[F] L := AdjoinRoot.liftAlgHom p (Algebra.ofId F _) (algebraMap F L t - α) (by
    simp only [p, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    change (algebraMap F L t - α) ^ 2 - algebraMap F L t * (algebraMap F L t - α) +
      algebraMap F L n = 0
    linear_combination hα_root)
  have hτ_root : τ α = algebraMap F L t - α := AdjoinRoot.liftAlgHom_root p _ _ _
  have hσ1_α : σ₁ α = r₁ := AdjoinRoot.liftAlgHom_root p _ _ _
  have hσ2_α : σ₂ α = r₂ := AdjoinRoot.liftAlgHom_root p _ _ _
  have hσ_conj (y : L) : σ₁ (τ y) = σ₂ y := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    induction f using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial m a =>
      rw [← AdjoinRoot.aeval_eq, aeval_monomial]
      change σ₁ (τ (algebraMap F L a * α ^ m)) = σ₂ (algebraMap F L a * α ^ m)
      rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, τ.commutes, σ₁.commutes,
        σ₂.commutes, hτ_root, map_sub, σ₁.commutes, htr, hσ1_α, hσ2_α]; ring
  have hdecom (y : L) : ∃ c d : F, y = algebraMap F L c + algebraMap F L d * α :=
    quad_adjoin_decom y
  have hσ_int (i : Fin 2) (x : 𝓞 L) :
      (if i = 0 then σ₁ (x : L) else σ₂ (x : L)) ∈ New.LocInt v₀ := by
    obtain ⟨q, hqm, hqe⟩ := NumberField.RingOfIntegers.isIntegral_coe x
    have hqe' : Polynomial.eval₂ (algebraMap ℤ L) (x : L) q = 0 := hqe
    have h_ev (σ : L →ₐ[F] New.LocField v₀) : IsIntegral (New.LocInt v₀) (σ (x : L)) := by
      refine ⟨q.map (Int.castRingHom (New.LocInt v₀)), hqm.map _, ?_⟩
      have h1 : σ.toRingHom (Polynomial.eval₂ (algebraMap ℤ L) (x : L) q) = 0 := by
        rw [hqe', map_zero]
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval₂_map, Subsingleton.elim
        ((algebraMap (New.LocInt v₀) (New.LocField v₀)).comp (Int.castRingHom _))
        (σ.toRingHom.comp (algebraMap ℤ L))]
      exact h1
    have hint' : IsIntegral (New.LocInt v₀) (if i = 0 then σ₁ (x : L) else σ₂ (x : L)) := by
      fin_cases i <;> [exact h_ev σ₁; exact h_ev σ₂]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    exact hy ▸ y.2
  let φ₁ : 𝓞 L →+* New.LocInt v₀ :=
    { toFun x := ⟨σ₁ (x : L), hσ_int 0 x⟩, map_one' := Subtype.ext (map_one _),
      map_mul' x y := Subtype.ext (σ₁.map_mul x y), map_zero' := Subtype.ext (map_zero _),
      map_add' x y := Subtype.ext (σ₁.map_add x y) }
  let φ₂ : 𝓞 L →+* New.LocInt v₀ :=
    { toFun x := ⟨σ₂ (x : L), hσ_int 1 x⟩, map_one' := Subtype.ext (map_one _),
      map_mul' x y := Subtype.ext (σ₂.map_mul x y), map_zero' := Subtype.ext (map_zero _),
      map_add' x y := Subtype.ext (σ₂.map_add x y) }
  let P₁ : Ideal (𝓞 L) := Ideal.comap φ₁ (IsLocalRing.maximalIdeal (New.LocInt v₀))
  let P₂ : Ideal (𝓞 L) := Ideal.comap φ₂ (IsLocalRing.maximalIdeal (New.LocInt v₀))
  have hP₁_prime : P₁.IsPrime := Ideal.IsPrime.comap _; have hP₂_prime : P₂.IsPrime := Ideal.IsPrime.comap _
  have hmem_P₁ (x : 𝓞 L) : x ∈ P₁ ↔ Valued.v (σ₁ (x : L)) < 1 := locInt_maxIdeal_mem_iff v₀ (φ₁ x)
  have hmem_P₂ (x : 𝓞 L) : x ∈ P₂ ↔ Valued.v (σ₂ (x : L)) < 1 := locInt_maxIdeal_mem_iff v₀ (φ₂ x)
  let I_F : (Ideal (𝓞 F))⁰ := ⟨v₀.asIdeal, mem_nonZeroDivisors_of_ne_zero v₀.ne_bot⟩
  let c_F := ClassGroup.mk0 I_F; have hordF_pos : 0 < orderOf c_F := orderOf_pos c_F
  obtain ⟨π_F, hπ_F⟩ := ((ClassGroup.mk0_eq_one_iff (I_F ^ orderOf c_F).2).mp
    (by rw [map_pow]; exact pow_orderOf_eq_one c_F)).principal
  have hπF_eq : v₀.asIdeal ^ orderOf c_F = Ideal.span {π_F} := hπ_F
  have hπF_ne : π_F ≠ 0 := fun h0 ↦
    pow_ne_zero (orderOf c_F) v₀.ne_bot (hπF_eq.trans (by rw [h0, Ideal.span_singleton_zero]; rfl))
  have hv_πF_v₀ : Valued.v (algebraMap (𝓞 F) (New.LocField v₀) π_F) < 1 := by
    change Valued.v (algebraMap F (New.LocField v₀) (algebraMap (𝓞 F) F π_F)) < 1
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v₀ _, HeightOneSpectrum.valuation_of_algebraMap]
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.pow_le_self hordF_pos.ne' (hπF_eq.symm ▸ Ideal.subset_span rfl)
  let π_L : 𝓞 L := algebraMap (𝓞 F) (𝓞 L) π_F
  have hF_inj_L : Function.Injective (algebraMap (𝓞 F) (𝓞 L)) := fun x y hxy ↦
    IsFractionRing.injective (𝓞 F) F ((RingHom.injective (algebraMap F L)) (congrArg Subtype.val hxy))
  have hπL_ne : π_L ≠ 0 := (map_ne_zero_iff _ hF_inj_L).mpr hπF_ne
  have hπL_P1 : π_L ∈ P₁ := (hmem_P₁ π_L).mpr (by
    change Valued.v (σ₁ (algebraMap F L (algebraMap (𝓞 F) F π_F))) < 1
    rw [σ₁.commutes]; exact hv_πF_v₀)
  have hπL_P2 : π_L ∈ P₂ := (hmem_P₂ π_L).mpr (by
    change Valued.v (σ₂ (algebraMap F L (algebraMap (𝓞 F) F π_F))) < 1
    rw [σ₂.commutes]; exact hv_πF_v₀)
  have hP₁_ne : P₁ ≠ ⊥ := fun hbot ↦ hπL_ne (Ideal.mem_bot.mp (hbot ▸ hπL_P1))
  have hP₂_ne : P₂ ≠ ⊥ := fun hbot ↦ hπL_ne (Ideal.mem_bot.mp (hbot ▸ hπL_P2))
  let τ_int : 𝓞 L →+* 𝓞 L :=
    { toFun x := ⟨τ (x : L),
        IsIntegral.map τ.toRingHom.toIntAlgHom (NumberField.RingOfIntegers.isIntegral_coe x)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (τ.map_mul x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (τ.map_add x y) }
  have h_norm_int_ex (y : 𝓞 L) : ∃ ny : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) ny = y * τ_int y := by
    obtain ⟨c, d, hy⟩ := hdecom (y : L)
    have hτy : τ (y : L) = algebraMap F L (c + d * t) - algebraMap F L d * α := by
      rw [hy, map_add, map_mul, τ.commutes, τ.commutes, hτ_root, map_add, map_mul]; ring
    have hprod : (y : L) * τ (y : L) = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) := by
      rw [hτy, hy]
      calc (algebraMap F L c + algebraMap F L d * α) *
            (algebraMap F L (c + d * t) - algebraMap F L d * α)
          = algebraMap F L (c * (c + d * t)) + algebraMap F L (d ^ 2 * t) * α -
              algebraMap F L (d ^ 2) * α ^ 2 := by simp only [map_add, map_mul, map_pow]; ring
        _ = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) -
              algebraMap F L (d ^ 2) * (α ^ 2 - algebraMap F L t * α + algebraMap F L n) := by
            simp only [map_add, map_mul, map_pow]; ring
        _ = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) := by rw [hα_root, mul_zero, sub_zero]
    have hint_F : IsIntegral ℤ (c ^ 2 + t * c * d + n * d ^ 2) := by
      rw [← isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L), ← hprod]
      exact NumberField.RingOfIntegers.isIntegral_coe (y * τ_int y)
    refine ⟨⟨c ^ 2 + t * c * d + n * d ^ 2, hint_F⟩, Subtype.ext hprod.symm⟩
  let normInt (y : 𝓞 L) : 𝓞 F := (h_norm_int_ex y).choose
  have hnormInt_spec (y : 𝓞 L) : algebraMap (𝓞 F) (𝓞 L) (normInt y) = y * τ_int y :=
    (h_norm_int_ex y).choose_spec
  let IP₁ : (Ideal (𝓞 L))⁰ := ⟨P₁, mem_nonZeroDivisors_of_ne_zero hP₁_ne⟩
  let c₁ := ClassGroup.mk0 IP₁
  have hord₁ : 0 < orderOf c₁ := orderOf_pos c₁
  obtain ⟨π₁, hπ₁⟩ := ((ClassGroup.mk0_eq_one_iff (IP₁ ^ orderOf c₁).2).mp
    (by rw [map_pow]; exact pow_orderOf_eq_one c₁)).principal
  have hπ₁_eq : P₁ ^ orderOf c₁ = Ideal.span {π₁} := hπ₁
  have hπ₁_ne : π₁ ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.span_singleton_zero] at hπ₁_eq
    exact pow_ne_zero (orderOf c₁) hP₁_ne hπ₁_eq
  have hπ₁_P₁ : π₁ ∈ P₁ :=
    Ideal.pow_le_self hord₁.ne' (hπ₁_eq.symm ▸ Ideal.subset_span rfl)
  have hP₁_ne_P₂ : P₁ ≠ P₂ := by
    intro hP12
    have hval1 (u : 𝓞 L) (hu : u ∉ P₁) :
        Valued.v (σ₁ (u : L)) = 1 ∧ Valued.v (σ₂ (u : L)) = 1 := by
      have hv1 : Valued.v (σ₁ (u : L)) = 1 :=
        le_antisymm (New.mem_LocInt.mp (φ₁ u).2) (not_lt.mp (fun h ↦ hu ((hmem_P₁ u).mpr h)))
      have hu2 : u ∉ P₂ := hP12 ▸ hu
      have hv2 : Valued.v (σ₂ (u : L)) = 1 :=
        le_antisymm (New.mem_LocInt.mp (φ₂ u).2) (not_lt.mp (fun h ↦ hu2 ((hmem_P₂ u).mpr h)))
      exact ⟨hv1, hv2⟩
    obtain ⟨e, u₀, hu₀, hπL_pow, he_pos_fn⟩ :=
      dedekind_prime_power_div hP₁_prime hP₁_ne hord₁ hπ₁_eq hπL_ne
    have he_pos : 0 < e := he_pos_fn hπL_P1
    have hσ_πL : σ₁ (π_L : L) = σ₂ (π_L : L) := by
      change σ₁ (algebraMap F L (π_F : F)) = σ₂ (algebraMap F L (π_F : F))
      rw [σ₁.commutes, σ₂.commutes]
    have hv_π₁ : Valued.v (σ₁ (π₁ : L)) = Valued.v (σ₂ (π₁ : L)) := by
      apply withZero_pow_inj he_pos
      obtain ⟨hu1, hu2⟩ := hval1 u₀ hu₀
      have h1 : Valued.v (σ₁ (π_L ^ orderOf c₁ : 𝓞 L)) = Valued.v (σ₂ (π_L ^ orderOf c₁ : 𝓞 L)) := by
        simp only [map_pow, hσ_πL]
      rw [hπL_pow] at h1
      simp only [map_mul, map_pow, hu1, hu2, mul_one] at h1
      exact h1
    have hv_int (y : 𝓞 L) : Valued.v (σ₁ (y : L)) = Valued.v (σ₂ (y : L)) := by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      obtain ⟨k, u, hu, hy_pow, _⟩ :=
        dedekind_prime_power_div hP₁_prime hP₁_ne hord₁ hπ₁_eq hy0
      apply withZero_pow_inj hord₁
      obtain ⟨hu1, hu2⟩ := hval1 u hu
      have h1 : Valued.v (σ₁ ((y ^ orderOf c₁ : 𝓞 L) : L)) =
          Valued.v (σ₁ ((π₁ ^ k * u : 𝓞 L) : L)) := by rw [hy_pow]
      have h2 : Valued.v (σ₂ ((y ^ orderOf c₁ : 𝓞 L) : L)) =
          Valued.v (σ₂ ((π₁ ^ k * u : 𝓞 L) : L)) := by rw [hy_pow]
      simp only [RingOfIntegers.coe_eq_algebraMap, map_pow, map_mul, hu1, hu2, mul_one] at h1 h2 ⊢
      rw [h1, h2, hv_π₁]
    have hr_ne0 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr12
    have hopen_q : IsOpen {x : New.LocField v₀ | Valued.v (x - r₁) < Valued.v (r₁ - r₂)} := by
      simp_rw [← Valued.v.restrict_lt_iff]
      exact (Valued.isOpen_ball (New.LocField v₀) (Valued.v.restrict (r₁ - r₂))).preimage
        (continuous_sub_right r₁)
    obtain ⟨q, hq_ball⟩ := (HeightOneSpectrum.denseRange_algebraMap F v₀).exists_mem_open
      hopen_q ⟨r₁, by simpa using Valued.v.pos_iff.mpr hr_ne0⟩
    have hq_lt : Valued.v (r₁ - algebraMap F (New.LocField v₀) q) < Valued.v (r₁ - r₂) := by
      rw [← neg_sub (algebraMap F (New.LocField v₀) q) r₁, Valuation.map_neg]
      exact hq_ball
    obtain ⟨⟨a_q, d_q⟩, hdq⟩ := IsLocalization.surj (𝓞 F)⁰ q
    obtain ⟨⟨a_t, d_t⟩, hdt⟩ := IsLocalization.surj (𝓞 F)⁰ t
    obtain ⟨⟨a_n, d_n⟩, hdn⟩ := IsLocalization.surj (𝓞 F)⁰ n
    let M : 𝓞 F := d_q.1 * d_t.1 * d_n.1
    have hM_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero d_q.2) (nonZeroDivisors.ne_zero d_t.2)) (nonZeroDivisors.ne_zero d_n.2)
    have hMq : (M : F) * q = (d_t.1 * d_n.1 * a_q : 𝓞 F) := by
      dsimp [M]; push_cast
      rw [show (d_q.1 : F) * d_t.1 * d_n.1 * q = (d_t.1 * d_n.1 : F) * (q * algebraMap (𝓞 F) F d_q.1) by ring, hdq]
    have hMt : (M : F) * t = (d_q.1 * d_n.1 * a_t : 𝓞 F) := by
      dsimp [M]; push_cast
      rw [show (d_q.1 : F) * d_t.1 * d_n.1 * t = (d_q.1 * d_n.1 : F) * (t * algebraMap (𝓞 F) F d_t.1) by ring, hdt]
    have hM2n : (M : F) ^ 2 * n = ((d_q.1 * d_t.1) ^ 2 * d_n.1 * a_n : 𝓞 F) := by
      dsimp [M]; push_cast
      rw [show ((d_q.1 : F) * d_t.1 * d_n.1) ^ 2 * n =
          ((d_q.1 * d_t.1) ^ 2 * d_n.1 : F) * (n * algebraMap (𝓞 F) F d_n.1) by ring, hdn]
    have hMα_int : IsIntegral ℤ (algebraMap F L (M : F) * α) := by
      let b₁' : integralClosure ℤ L := ⟨algebraMap F L (d_q.1 * d_n.1 * a_t : 𝓞 F),
        IsIntegral.map (algebraMap F L).toIntAlgHom
          (NumberField.RingOfIntegers.isIntegral_coe (d_q.1 * d_n.1 * a_t))⟩
      let b₂' : integralClosure ℤ L := ⟨algebraMap F L ((d_q.1 * d_t.1) ^ 2 * d_n.1 * a_n : 𝓞 F),
        IsIntegral.map (algebraMap F L).toIntAlgHom
          (NumberField.RingOfIntegers.isIntegral_coe ((d_q.1 * d_t.1) ^ 2 * d_n.1 * a_n))⟩
      let p_ic : (integralClosure ℤ L)[X] := X ^ 2 - C b₁' * X + C b₂'
      have hp_monic : p_ic.Monic := by
        rw [show p_ic = X ^ 2 - (C b₁' * X - C b₂') by dsimp [p_ic]; ring]
        refine (monic_X_pow 2).sub_of_left ?_
        rw [degree_X_pow]
        exact (degree_sub_le _ _).trans_lt (max_lt
          (((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)).trans_lt (by decide))
          (degree_C_le.trans_lt (by decide)))
      have heval_ic : Polynomial.aeval (algebraMap F L (M : F) * α) p_ic = 0 := by
        simp only [p_ic, aeval_add, aeval_sub, aeval_X_pow, aeval_mul, aeval_C, aeval_X]
        change (algebraMap F L (M : F) * α) ^ 2 -
            (b₁' : L) * (algebraMap F L (M : F) * α) + (b₂' : L) = 0
        change (algebraMap F L (M : F) * α) ^ 2 -
            algebraMap F L ((d_q.1 * d_n.1 * a_t : 𝓞 F) : F) * (algebraMap F L (M : F) * α) +
            algebraMap F L (((d_q.1 * d_t.1) ^ 2 * d_n.1 * a_n : 𝓞 F) : F) = 0
        rw [← hMt, ← hM2n, show (algebraMap F L (M : F) * α) ^ 2 - algebraMap F L ((M : F) * t) *
            (algebraMap F L (M : F) * α) + algebraMap F L ((M : F) ^ 2 * n) =
            algebraMap F L (M : F) ^ 2 * (α ^ 2 - algebraMap F L t * α + algebraMap F L n) by
          simp only [map_mul, map_pow]; ring, hα_root, mul_zero]
      exact isIntegral_trans _ ⟨p_ic, hp_monic, heval_ic⟩
    have hy₀_int : IsIntegral ℤ (algebraMap F L (M : F) * (α - algebraMap F L q)) := by
      rw [mul_sub, ← map_mul, hMq]
      exact hMα_int.sub (IsIntegral.map (algebraMap F L).toIntAlgHom
        (NumberField.RingOfIntegers.isIntegral_coe (d_t.1 * d_n.1 * a_q)))
    have hv_eq : Valued.v (σ₁ (algebraMap F L (M : F) * (α - algebraMap F L q))) =
        Valued.v (σ₂ (algebraMap F L (M : F) * (α - algebraMap F L q))) := hv_int ⟨_, hy₀_int⟩
    have hvM_ne : Valued.v (algebraMap (𝓞 F) (New.LocField v₀) M) ≠ 0 := by
      change Valued.v (algebraMap F (New.LocField v₀) (algebraMap (𝓞 F) F M)) ≠ 0
      exact Valued.v.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap F (New.LocField v₀))).mpr
        ((_root_.map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hM_ne))
    have hv_diff : Valued.v (r₁ - algebraMap F (New.LocField v₀) q) =
        Valued.v (r₂ - algebraMap F (New.LocField v₀) q) := by
      have h1 : Valued.v (algebraMap F (New.LocField v₀) (M : F)) *
          Valued.v (r₁ - algebraMap F (New.LocField v₀) q) =
          Valued.v (algebraMap F (New.LocField v₀) (M : F)) *
          Valued.v (r₂ - algebraMap F (New.LocField v₀) q) := by
        simpa only [map_mul, map_sub, AlgHom.commutes, hσ1_α, hσ2_α] using hv_eq
      exact mul_left_cancel₀ hvM_ne h1
    have hultra : Valued.v (r₂ - algebraMap F (New.LocField v₀) q) = Valued.v (r₁ - r₂) := by
      rw [show r₂ - algebraMap F (New.LocField v₀) q =
          (r₂ - r₁) + (r₁ - algebraMap F (New.LocField v₀) q) by ring]
      have hlt' : Valued.v (r₁ - algebraMap F (New.LocField v₀) q) < Valued.v (r₂ - r₁) := by
        rwa [← neg_sub r₁ r₂, Valuation.map_neg]
      rw [valued_add_eq_left_of_lt v₀ hlt', ← neg_sub r₁ r₂, Valuation.map_neg]
    exact hq_lt.ne (hv_diff.trans hultra)
  obtain ⟨c, d, hπ₁_decom⟩ := hdecom (π₁ : L)
  have hπ₁_not_P2 : π₁ ∉ P₂ := fun hmem ↦ hP₁_ne_P₂ <| by
    have hle : P₁ ^ orderOf c₁ ≤ P₂ := by
      rw [hπ₁_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    exact (Ring.DimensionLEOne.maximalOfPrime hP₁_ne hP₁_prime).eq_of_le hP₂_prime.ne_top
      (ideal_pow_le_prime_of_pos hP₂_prime hord₁ hle)
  have hτπ₁ : τ (π₁ : L) = algebraMap F L (c + d * t) - algebraMap F L d * α := by
    rw [hπ₁_decom, map_add, map_mul, τ.commutes, τ.commutes, hτ_root, map_add, map_mul]; ring
  have hnorm_eq : c ^ 2 + t * c * d + n * d ^ 2 = (normInt π₁ : F) :=
    RingHom.injective (algebraMap F L) <| by
      have hp : (π₁ : L) * τ (π₁ : L) = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) := by
        rw [hτπ₁, hπ₁_decom]
        calc (algebraMap F L c + algebraMap F L d * α) *
              (algebraMap F L (c + d * t) - algebraMap F L d * α)
            = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) -
                algebraMap F L (d ^ 2) * (α ^ 2 - algebraMap F L t * α + algebraMap F L n) := by
              simp only [map_add, map_mul, map_pow]; ring
          _ = algebraMap F L (c ^ 2 + t * c * d + n * d ^ 2) := by rw [hα_root, mul_zero, sub_zero]
      rw [← hp]; exact congrArg Subtype.val (hnormInt_spec π₁).symm
  have hnorm_ne0 : normInt π₁ ≠ 0 := fun h0 ↦ by
    have h1 : (π₁ : L) * τ (π₁ : L) = 0 := by
      have hs := congrArg Subtype.val (hnormInt_spec π₁)
      rw [h0, map_zero] at hs; exact hs.symm
    rcases mul_eq_zero.mp h1 with hπ0 | hτ0
    · exact hπ₁_ne (Subtype.ext hπ0)
    · have h2 : σ₂ (π₁ : L) = 0 := by rw [← hσ_conj, hτ0, map_zero]
      exact hπ₁_ne (Subtype.ext (RingHom.injective σ₂.toRingHom (h2.trans (map_zero σ₂).symm)))
  refine ⟨c, d, by rw [hnorm_eq]; exact (map_ne_zero_iff _
      (IsFractionRing.injective (𝓞 F) F)).mpr hnorm_ne0, ?_, fun w hw ↦ ⟨?_, ?_⟩⟩
  · have hv1 : Valued.v (σ₁ (π₁ : L)) < 1 := (hmem_P₁ π₁).mp hπ₁_P₁
    have hv2 : Valued.v (σ₂ (π₁ : L)) = 1 :=
      le_antisymm (New.mem_LocInt.mp (φ₂ π₁).2) (not_lt.mp fun h ↦ hπ₁_not_P2 ((hmem_P₂ π₁).mpr h))
    have hs1 : algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₁ =
        σ₁ (π₁ : L) := by
      rw [hπ₁_decom, map_add, map_mul, σ₁.commutes, σ₁.commutes, AdjoinRoot.liftAlgHom_root]
    have hs2 : algebraMap F (New.LocField v₀) c + algebraMap F (New.LocField v₀) d * r₂ =
        σ₂ (π₁ : L) := by
      rw [hπ₁_decom, map_add, map_mul, σ₂.commutes, σ₂.commutes, AdjoinRoot.liftAlgHom_root]
    rw [hs1, hs2]; exact (hv1.trans_eq hv2.symm).ne
  · rw [hnorm_eq]
    change Valued.v (algebraMap F (New.LocField w) (algebraMap (𝓞 F) F (normInt π₁))) = 1
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _,
      HeightOneSpectrum.valuation_of_algebraMap]
    refine HeightOneSpectrum.intValuation_eq_one_iff.mpr fun hmem ↦ ?_
    let _ : Algebra (𝓞 F) (𝓞 L) := (algebraMap (𝓞 F) (𝓞 L)).toAlgebra
    have _ : Algebra.IsIntegral (𝓞 F) (𝓞 L) := ⟨fun x ↦ by
      obtain ⟨q, hqm, hqe⟩ := NumberField.RingOfIntegers.isIntegral_coe x
      refine ⟨q.map (algebraMap ℤ (𝓞 F)), hqm.map _, Subtype.ext ?_⟩
      rw [Polynomial.eval₂_map]
      change (algebraMap (𝓞 L) L)
        (Polynomial.eval₂ ((algebraMap (𝓞 F) (𝓞 L)).comp (algebraMap ℤ (𝓞 F))) x q) = 0
      rw [Polynomial.hom_eval₂]; convert hqe; exact Subsingleton.elim _ _⟩
    obtain ⟨Q, hQ_max, hQ_lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
    have hmemQ : algebraMap (𝓞 F) (𝓞 L) (normInt π₁) ∈ Q := by
      change normInt π₁ ∈ Ideal.under (𝓞 F) Q
      rw [← hQ_lies.over]; exact hmem
    rw [hnormInt_spec] at hmemQ
    have hv0_eq : P₁.comap (algebraMap (𝓞 F) (𝓞 L)) = v₀.asIdeal := by
      ext x; change algebraMap (𝓞 F) (𝓞 L) x ∈ P₁ ↔ x ∈ v₀.asIdeal
      rw [hmem_P₁]; change Valued.v (σ₁ (algebraMap F L (x : F))) < 1 ↔ _
      rw [σ₁.commutes]
      change Valued.v (algebraMap F (New.LocField v₀) (algebraMap (𝓞 F) F x)) < 1 ↔ _
      erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v₀ _,
        HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_lt_one_iff_mem v₀ x
    have h_over_v0 (J : Ideal (𝓞 L)) (hJp : J.IsPrime) (hJtop : J ≠ ⊤)
        (hPJ : π₁ ∈ J) (hJw : J.comap (algebraMap (𝓞 F) (𝓞 L)) = w.asIdeal) : False := by
      have hle : P₁ ^ orderOf c₁ ≤ J := by
        rw [hπ₁_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPJ)
      have hPJ_eq : P₁ = J :=
        (Ring.DimensionLEOne.maximalOfPrime hP₁_ne hP₁_prime).eq_of_le hJtop
          (ideal_pow_le_prime_of_pos hJp hord₁ hle)
      have hv0w : v₀.asIdeal = w.asIdeal := by rw [← hv0_eq, hPJ_eq, hJw]
      exact hw (HeightOneSpectrum.ext hv0w.symm)
    rcases hQ_max.isPrime.mem_or_mem hmemQ with hπQ | hτQ
    · exact h_over_v0 Q hQ_max.isPrime hQ_max.ne_top hπQ
        (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).symm
    · refine h_over_v0 (Q.comap τ_int) (Ideal.IsPrime.comap τ_int)
        (Ideal.IsPrime.comap τ_int).ne_top hτQ ?_
      ext x
      have htx : τ_int (algebraMap (𝓞 F) (𝓞 L) x) = algebraMap (𝓞 F) (𝓞 L) x :=
        Subtype.ext (τ.commutes (x : F))
      change τ_int (algebraMap (𝓞 F) (𝓞 L) x) ∈ Q ↔ x ∈ w.asIdeal
      rw [htx, ← Ideal.mem_comap (f := algebraMap (𝓞 F) (𝓞 L))]
      exact hQ_lies.over.symm ▸ Iff.rfl
  · have htr_int : IsIntegral ℤ (2 * c + t * d) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)).mp <| by
        have htr_L : algebraMap F L (2 * c + t * d) = ((π₁ + τ_int π₁ : 𝓞 L) : L) := by
          change _ = (π₁ : L) + τ (π₁ : L)
          rw [hτπ₁, hπ₁_decom]; simp only [map_add, map_mul, map_ofNat]; ring
        rw [htr_L]; exact NumberField.RingOfIntegers.isIntegral_coe _
    let tr_O : 𝓞 F := ⟨2 * c + t * d, htr_int⟩
    change algebraMap F (New.LocField w) (algebraMap (𝓞 F) F tr_O) ∈ New.LocInt w
    rw [New.mem_LocInt]
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap (𝓞 F) F tr_O),
      HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one w tr_O

end Lib.HilbertGalois.SJL
