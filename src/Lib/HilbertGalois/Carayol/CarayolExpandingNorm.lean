module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolDualLagrangian
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.HilbertGalois.Carayol.CarayolAdelicLattice
import Lib.HilbertGalois.Carayol.CarayolPosSignNorm
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Valuation.Integral

/-!
# Analytic good reduction (`HasMultiplicativeNorm` and `HasGoodReduction`) at split primes

Applies `New.ThetaTori.hasMultiplicativeNorm_of_expanding`, `New.ThetaTori.exists_pow_eq_span_inv_lt`,
and `det_carayolCMAction` (with `sgn = fun _ ↦ -1` and `c = star a`) to the `4g`-dimensional
`B`-polarized Carayol complex tori, proving `New.ThetaTori.HasMultiplicativeNorm` and
`New.ThetaTori.HasGoodReduction` at every valuation `v` over a split prime `wE` of `E_d`
(`d ≡ 7 [MOD 8]`, `chiK d p = 1`, including `p = 2`) whose underlying place `u = wE.below F`
has a sibling place `u' ≠ u` over `p`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Submodule NNReal Ideal Valuation
open scoped Real Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section ExpandingGoodReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma card_nsmul_dualLattice_mem {V R : Type} [New.FinComplexSpace V] [CommRing R]
    [StarRing R] [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
    (hact : New.ThetaTori.IsHermitianAction L B F β) :
    ∀ a ∈ B.dualLattice, Nat.card (CarayolDualTorsion B) • a ∈ L := fun a ha ↦ by
  have := hact.isAppellHumbert
  have := New.isPosRiemann_of_re_pos hact.pos
  have := hact.isAppellHumbert.finite_dualLattice_quotient
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B)
  have h0 : Nat.card (CarayolDualTorsion B) •
      (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B) = 0 := by
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

private lemma notMem_comap_maxIdeal_of_isCoprime {R : Type*} [CommRing R]
    {v : Valuation ℂ NNReal} (ρ : R →+* v.valuationSubring) {x y : R}
    (hcop : IsCoprime x y) (hx : x ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)) :
    y ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) := fun hy ↦ by
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : R) ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_left _ b hy)
  exact (Ideal.IsPrime.ne_top (inferInstance :
    (Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)).IsPrime))
    ((Ideal.eq_top_iff_one _).mpr h1)

private lemma val_eq_one_of_notMem {E : Type} [Field E] {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} {Φ₀ : E →+* ℂ}
    (hρ : ∀ c : 𝓞 E, (ρ c : ℂ) = Φ₀ (c : E)) {y : 𝓞 E}
    (hy : y ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)) :
    v (Φ₀ (y : E)) = 1 := by
  rw [← hρ]
  rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff] at hy
  exact le_antisymm (ρ y).2 (not_lt.mp hy)

/-- For `d` prime `≡ 7 [MOD 8]`, rational prime `p` (including `p = 2`) with `New.chiK d p = 1`,
and a split prime `wE` of `E_d` over `u = wE.below F` having a sibling `u' ≠ u` over `p`, there
exist `b : ℤ` and a second prime `w' ≠ wE` of `E_d` (over `u'`) such that `p, β_d - b ∈ wE`,
`p, β_d - b ∈ w'`, and `IsCoprime (β_d - b) (star β_d - b)` in `𝓞 E_d`. -/
theorem exists_carayol_split_beta_and_second_prime {d p : ℕ} [New.PrimeSevenModEight d]
    [Fact p.Prime] [NumberField.IsCMField (cmCompositum F d)]
    (hchi : New.chiK d p = 1)
    {u : New.FinPlace F} (hu_p : (p : 𝓞 F) ∈ u.asIdeal) (hsib : HasSiblingPlace u)
    {wE : New.FinPlace (cmCompositum F d)} (hwE_below : wE.below F = u) :
    ∃ (b : ℤ) (w' : New.FinPlace (cmCompositum F d)),
      w' ≠ wE ∧
      (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal ∧
      (p : 𝓞 (cmCompositum F d)) ∈ w'.asIdeal ∧
      carayolHalfInt F d - b ∈ wE.asIdeal ∧
      carayolHalfInt F d - b ∈ w'.asIdeal ∧
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) := by
  classical
  let β := carayolHalfInt F d
  let c₀ : ℕ := (d + 1) / 4
  have hp_prime : p.Prime := Fact.out
  have hd_prime : d.Prime := Fact.out
  have hd_ge7 : 7 ≤ d := by have := New.PrimeSevenModEight.mod_eight (d := d); omega
  have hpd_ne : p ≠ d := by
    rcases New.chiK_cases d p with ⟨rfl, h0⟩ | ⟨hne, _⟩
    · simp [hchi] at h0
    · exact hne
  have hp_wE : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal := by
    have h : (p : 𝓞 F) ∈ (New.FinPlace.comap (algebraMap F (cmCompositum F d)) wE).asIdeal := by
      change (p : 𝓞 F) ∈ (wE.below F).asIdeal; rw [hwE_below]; exact hu_p
    simpa using (New.FinPlace.mem_comap (algebraMap F (cmCompositum F d)) (w := wE) (x := (p : 𝓞 F))).mp h
  obtain ⟨u', hu'_ne, hu'_min⟩ := hsib
  have hmin_p : u.q.minFac.Prime := Nat.minFac_prime u.one_lt_q.ne'
  have hmin_dvd : u.q.minFac ∣ p ^ u.asIdeal.inertiaDeg ℤ := by
    rw [← New.FinPlace.q_eq_pow_inertiaDeg u hu_p]; exact Nat.minFac_dvd u.q
  have hmin_eq : u.q.minFac = p :=
    (hp_prime.eq_one_or_self_of_dvd _ (hmin_p.dvd_of_dvd_pow hmin_dvd)).resolve_left hmin_p.ne_one
  have hu'_p : (p : 𝓞 F) ∈ u'.asIdeal := hmin_eq ▸ hu'_min
  obtain ⟨u₁, -, -, -, hu₁_p, hq₁, -⟩ := quadField_splits_of_chiK_eq_one hchi
  have : CharP (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) p := u₁.charP_quotient hu₁_p
  have : u₁.asIdeal.IsMaximal := u₁.isMaximal
  let : Field (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) := Ideal.Quotient.field u₁.asIdeal
  have : Finite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) := Nat.finite_of_card_ne_zero
    (by rw [← Ideal.absNorm_eq_natCard]; change u₁.q ≠ 0; simp [hq₁, hp_prime.ne_zero])
  let := Fintype.ofFinite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal)
  let f₁ : ZMod p →+* 𝓞 (New.QuadField d) ⧸ u₁.asIdeal := ZMod.castHom (dvd_refl p) _
  obtain ⟨k₀, hk₀⟩ := ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨f₁.injective, by
    rw [Fintype.card_eq_nat_card (α := 𝓞 (New.QuadField d) ⧸ u₁.asIdeal),
      ← Ideal.absNorm_eq_natCard, ZMod.card]; exact hq₁.symm⟩).2
      (Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d))
  let b₀ : ℤ := k₀.val
  have hmem_k₀ : New.QuadField.betaK d - (b₀ : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, map_intCast]
    have hk₀' : (b₀ : 𝓞 (New.QuadField d) ⧸ u₁.asIdeal) =
        Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d) := by simpa [f₁, b₀] using hk₀
    rw [hk₀', sub_self]
  have hdvd_p0 : (p : ℤ) ∣ b₀ ^ 2 - b₀ + (c₀ : ℤ) := by
    have h_eq : ((b₀ ^ 2 - b₀ : ℤ) : 𝓞 (New.QuadField d)) + (c₀ : 𝓞 (New.QuadField d)) =
        (New.QuadField.betaK d - b₀) * (1 - New.QuadField.betaK d - b₀) := by
      rw [show (New.QuadField.betaK d - b₀) * (1 - New.QuadField.betaK d - b₀) =
          New.QuadField.betaK d * (1 - New.QuadField.betaK d) -
            b₀ * (New.QuadField.betaK d + (1 - New.QuadField.betaK d)) + b₀ ^ 2 by ring,
        New.QuadField.betaK_mul_one_sub d]
      dsimp [c₀]; push_cast; ring
    rw [← CharP.intCast_eq_zero_iff (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) p,
      ← map_intCast (Ideal.Quotient.mk u₁.asIdeal), Ideal.Quotient.eq_zero_iff_mem,
      Int.cast_add, Int.cast_natCast, h_eq]
    exact u₁.asIdeal.mul_mem_right _ hmem_k₀
  let s : 𝓞 (cmCompositum F d) := 2 * β - 1
  have hs_sq : s ^ 2 = -(d : 𝓞 (cmCompositum F d)) := Subtype.ext <| by
    have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
    change ((s : cmCompositum F d) ^ 2) = -(d : cmCompositum F d)
    rw [show (s : cmCompositum F d) = 2 * (β : cmCompositum F d) - 1 from rfl, h2, sqrtNegDGen_sq]
  have hβ_star : star β = 1 - β := carayolHalfInt_star d
  have hβ_mul : β * star β = (c₀ : 𝓞 (cmCompositum F d)) := by
    apply Subtype.ext; apply mul_right_cancel₀ (by norm_num : (4 : cmCompositum F d) ≠ 0)
    have hdiv : (c₀ : cmCompositum F d) * 4 = (d : cmCompositum F d) + 1 := by
      dsimp [c₀]; exact_mod_cast Nat.div_mul_cancel (New.QuadField.four_dvd_d_add_one d)
    have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
    have hsq := sqrtNegDGen_sq F d
    have hstarE : (star β : cmCompositum F d) = 1 - (β : cmCompositum F d) :=
      congrArg Subtype.val hβ_star
    change (β : cmCompositum F d) * (star β : cmCompositum F d) * 4 = (c₀ : cmCompositum F d) * 4
    rw [hstarE, hdiv]; linear_combination -hsq - (2 * (β : cmCompositum F d) - 1 + sqrtNegDGen F d) * h2
  have hβ_prod (m : ℤ) :
      (β - m) * (star β - m) = ((m ^ 2 - m + (c₀ : ℤ) : ℤ) : 𝓞 (cmCompositum F d)) := by
    rw [show (β - m) * (star β - m) = β * star β - m * (β + star β) + m ^ 2 by ring,
      hβ_mul, hβ_star]; push_cast; ring
  have h_prod_mem (w : New.FinPlace (cmCompositum F d)) (hpw : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      {m : ℤ} (hm : (p : ℤ) ∣ m ^ 2 - m + (c₀ : ℤ)) : (β - m) * (star β - m) ∈ w.asIdeal := by
    rw [hβ_prod]; obtain ⟨q, hq⟩ := hm
    rw [hq, Int.cast_mul, Int.cast_natCast]; exact w.asIdeal.mul_mem_right _ hpw
  obtain ⟨b₁, hb₁_wE, hdvd_p1⟩ :
      ∃ b₁ : ℤ, β - b₁ ∈ wE.asIdeal ∧ (p : ℤ) ∣ b₁ ^ 2 - b₁ + (c₀ : ℤ) := by
    rcases wE.isPrime.mem_or_mem (h_prod_mem wE hp_wE hdvd_p0) with h | h
    · exact ⟨b₀, h, hdvd_p0⟩
    · refine ⟨1 - b₀, ?_, by convert hdvd_p0 using 1; ring⟩
      rw [show β - ((1 - b₀ : ℤ) : 𝓞 (cmCompositum F d)) = -(star β - b₀) by
        rw [hβ_star]; push_cast; ring]
      exact wE.asIdeal.neg_mem h
  let b : ℤ := if (d : ℤ) ∣ 1 - 2 * b₁ then b₁ + p else b₁
  have hb_wE : β - b ∈ wE.asIdeal := by
    dsimp [b]; split_ifs
    · rw [show β - ((b₁ + p : ℤ) : 𝓞 (cmCompositum F d)) = (β - b₁) - (p : 𝓞 (cmCompositum F d)) by
        push_cast; ring]; exact wE.asIdeal.sub_mem hb₁_wE hp_wE
    · exact hb₁_wE
  have hdvd_pb : (p : ℤ) ∣ b ^ 2 - b + (c₀ : ℤ) := by
    dsimp [b]; split_ifs
    · obtain ⟨q, hq⟩ := hdvd_p1; exact ⟨q + 2 * b₁ + p - 1, by linear_combination hq⟩
    · exact hdvd_p1
  have hndvd_d : ¬ (d : ℤ) ∣ 1 - 2 * b := by
    dsimp [b]; split_ifs with hdiv
    · intro hdiv'
      have h2p : (d : ℤ) ∣ 2 * (p : ℤ) :=
        (show 2 * (p : ℤ) = (1 - 2 * b₁) - (1 - 2 * (b₁ + p)) by ring) ▸ dvd_sub hdiv hdiv'
      rcases (Nat.prime_iff_prime_int.mp hd_prime).dvd_or_dvd h2p with hd2 | hdp
      · exact absurd (Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)) (by linarith)
      · rcases hp_prime.eq_one_or_self_of_dvd d (Int.natCast_dvd_natCast.mp hdp) with h1 | hdp'
        · exact absurd h1 (by linarith)
        · exact hpd_ne hdp'.symm
    · exact hdiv
  have hcop : IsCoprime (β - (b : 𝓞 (cmCompositum F d))) (star β - (b : 𝓞 (cmCompositum F d))) := by
    obtain ⟨u_z, v_z, huv⟩ :=
      ((Nat.prime_iff_prime_int.mp hd_prime).coprime_iff_not_dvd.mpr hndvd_d).symm
    refine ⟨(u_z : 𝓞 (cmCompositum F d)) - (v_z : 𝓞 (cmCompositum F d)) * s,
      (u_z : 𝓞 (cmCompositum F d)) + (v_z : 𝓞 (cmCompositum F d)) * s, ?_⟩
    have huvE : (u_z : 𝓞 (cmCompositum F d)) * (1 - 2 * (b : 𝓞 (cmCompositum F d))) +
        (v_z : 𝓞 (cmCompositum F d)) * (d : 𝓞 (cmCompositum F d)) = 1 := by exact_mod_cast huv
    have hsum : (β - b) + (star β - b) = 1 - 2 * (b : 𝓞 (cmCompositum F d)) := by rw [hβ_star]; ring
    have hdiff : (β - b) - (star β - b) = s := by rw [hβ_star]; dsimp [s]; ring
    linear_combination (u_z : 𝓞 (cmCompositum F d)) * hsum -
      (v_z : 𝓞 (cmCompositum F d)) * s * hdiff - (v_z : 𝓞 (cmCompositum F d)) * hs_sq + huvE
  obtain ⟨w₀', hw₀'⟩ := New.FinPlace.comap_surjective (algebraMap F (cmCompositum F d)) u'
  have hp_w₀' : (p : 𝓞 (cmCompositum F d)) ∈ w₀'.asIdeal := by
    have hu'_p' : (p : 𝓞 F) ∈ (New.FinPlace.comap (algebraMap F (cmCompositum F d)) w₀').asIdeal := by
      rw [hw₀']; exact hu'_p
    simpa using (New.FinPlace.mem_comap (algebraMap F (cmCompositum F d)) (w := w₀')
      (x := (p : 𝓞 F))).mp hu'_p'
  rcases w₀'.isPrime.mem_or_mem (h_prod_mem w₀' hp_w₀' hdvd_pb) with h | h
  · exact ⟨b, w₀', fun heq ↦ hu'_ne (hw₀' ▸ hwE_below ▸ congrArg (New.FinPlace.below F) heq),
      hp_wE, hp_w₀', hb_wE, h, hcop⟩
  · have h_below : (star w₀').below F = u' := by
      rw [← hw₀']; ext x
      have hstar_x : star (RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x) =
          RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x := Subtype.ext <| by
        change star (algebraMap F (cmCompositum F d) (x : F)) = algebraMap F (cmCompositum F d) (x : F)
        exact cmCompositum_star_algebraMap F d (x : F)
      change RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x ∈ (star w₀').asIdeal ↔
        RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x ∈ w₀'.asIdeal
      rw [New.mem_star_place, hstar_x]
    exact ⟨b, star w₀', fun heq ↦ hu'_ne (h_below ▸ hwE_below ▸ congrArg (New.FinPlace.below F) heq),
      hp_wE, by rw [New.mem_star_place, star_natCast]; exact hp_w₀', hb_wE,
      by rw [New.mem_star_place, star_sub, star_intCast]; exact h, hcop⟩

/-- **Main Wave 3C-2 Analytic Good Reduction (`HasMultiplicativeNorm`)**: for a normalized Carayol
torus `(L, B, Fcm, β_d)` (`sgn = fun _ ↦ -1`) and a valuation `v : Valuation ℂ NNReal` compatible
with `cmEmbAt F d τ₀` whose center `wE` contains `p` and `β_d - b` with a second prime `w' ≠ wE`
containing `p` and `β_d - b`, and `p ∤ #(CarayolDualTorsion B)`, the sup norm of theta functions
is multiplicative (`New.ThetaTori.HasMultiplicativeNorm v L`). -/
theorem carayol_hasMultiplicativeNorm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (g : D.QuatAdelic)
    (B : New.ThetaTori.LatticeForm (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g))
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g) B Fcm
      (carayolHalfInt F d))
    {v : Valuation ℂ NNReal} {ρ : 𝓞 (cmCompositum F d) →+* v.valuationSubring}
    (hρ : ∀ c : 𝓞 (cmCompositum F d), (ρ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d))
    {p : ℕ} (hp : p.Prime) {b : ℤ} {w' : New.FinPlace (cmCompositum F d)}
    (hp_mem : (p : 𝓞 (cmCompositum F d)) ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hb_mem : carayolHalfInt F d - b ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hw'_ne : w'.asIdeal ≠ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hp_w' : (p : 𝓞 (cmCompositum F d)) ∈ w'.asIdeal)
    (hb_w' : carayolHalfInt F d - b ∈ w'.asIdeal)
    (hT_ndvd : ¬ p ∣ Nat.card (CarayolDualTorsion B)) :
    New.ThetaTori.HasMultiplicativeNorm v (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g) := by
  let L := carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g
  let β := carayolHalfInt F d
  have : New.IsFullRankLattice L :=
    carayolPeriodLattice_isFullRank hindef 𝒪 d e₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z g
  have hvp : v p < 1 := by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff] at hp_mem
    have hp_sub : (ρ (p : 𝓞 (cmCompositum F d)) : ℂ) = (p : ℂ) := by simp
    rwa [hp_sub] at hp_mem
  have hv_star_beta : v (star (cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) :
      𝓞 (cmCompositum F d)) : cmCompositum F d))) = 1 := by
    have h1 := val_eq_one_of_notMem hρ (notMem_comap_maxIdeal_of_isCoprime ρ hcop hb_mem)
    have h2 : cmEmbAt F d τ₀ ((star β - (b : 𝓞 (cmCompositum F d)) :
        𝓞 (cmCompositum F d)) : cmCompositum F d) =
        star (cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) :
          𝓞 (cmCompositum F d)) : cmCompositum F d)) := by
      change cmEmbAt F d τ₀ ((star β : cmCompositum F d) - (b : cmCompositum F d)) =
        star (cmEmbAt F d τ₀ ((β : cmCompositum F d) - (b : cmCompositum F d)))
      rw [_root_.map_sub, (cmEmbAt_spec d τ₀).2.2, _root_.map_sub, map_intCast, star_sub, star_intCast]
    rwa [← h2]
  obtain ⟨t, ht_w', ht_not⟩ :
      ∃ t ∈ w'.asIdeal, t ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw'_ne (w'.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h_le)
  refine New.ThetaTori.hasMultiplicativeNorm_of_expanding hact hT_ndvd
    (card_nsmul_dualLattice_mem hact) hp hvp ?_
  let diagWeight (c : cmCompositum F d) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
    if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
    else star (cmEmbAt F d τ c)
  have hFcm_apply (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) (τ : InfinitePlace F)
      (i j : Fin 2) : Fcm c u τ i j = diagWeight (c : cmCompositum F d) τ j * u τ i j := by
    rw [hFcm c u]
    have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z (c : cmCompositum F d)
      (carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')))
    have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).2.1
      (fun τ'' ↦ Matrix.of (u τ''))
    by_cases hτ : τ = τ₀
    · subst hτ; fin_cases j
      · simpa [carayolCMActionFun, diagWeight, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.1 i
      · simpa [carayolCMActionFun, diagWeight, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.2.1 i
    · simpa [carayolCMActionFun, diagWeight, hτ, hinv, show ¬((0 : ℝ) < -1) by norm_num] using
        hsig.2.2 τ hτ i j
  let diagCLM (w : InfinitePlace F → Fin 2 → ℂ) :
      carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u τ i j ↦ w τ j * u τ i j
        map_add' := fun u₁ u₂ ↦ by ext τ i j; simp [mul_add]
        map_smul' := fun r u ↦ by ext τ i j; simp; ring }
  have h_cont : Continuous diagCLM := by
    simp only [continuous_clm_apply]; intro u
    refine continuous_pi fun τ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    dsimp [diagCLM]; fun_prop
  refine (h_cont.tendsto' 0 _ (by ext u τ i j; simp [diagCLM])).frequently
    (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
  obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ := New.ThetaTori.exists_pow_eq_span_inv_lt w'.one_lt_q hr_pos
  have dvd_pow {y : 𝓞 (cmCompositum F d)} (hy : y ∈ w'.asIdeal) : a ∣ y ^ k := by
    simpa [ha, Ideal.mem_span_singleton] using Ideal.pow_mem_pow hy k
  have unit_at (σ : cmCompositum F d →+* ℂ) {y : 𝓞 (cmCompositum F d)} (hy : y ∈ w'.asIdeal)
      (hvy : v (σ y) = 1) : v (σ a) = 1 := by
    obtain ⟨c', hc'⟩ := dvd_pow hy
    have v_le (z' : 𝓞 (cmCompositum F d)) : v (σ z') ≤ 1 :=
      (Valuation.valuationSubring.integers (v.comap σ)).mem_of_integral
        (RingOfIntegers.isIntegral_coe z').tower_top
    exact eq_one_of_one_le_mul_left (v_le a) (v_le c')
      (by simpa [hvy] using (congrArg (fun z' : 𝓞 (cmCompositum F d) ↦ v (σ z')) hc').le)
  have h_v₀ : v (cmEmbAt F d τ₀ (a : cmCompositum F d)) = 1 :=
    unit_at _ ht_w' (val_eq_one_of_notMem hρ ht_not)
  have h_other (τ : InfinitePlace F) : v (star (cmEmbAt F d τ (a : cmCompositum F d))) = 1 := by
    have heq : cmEmbAt F d τ ((β - (b : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
        cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
      change cmEmbAt F d τ ((1 + sqrtNegDGen F d) / 2 - (b : cmCompositum F d)) =
        cmEmbAt F d τ₀ ((1 + sqrtNegDGen F d) / 2 - (b : cmCompositum F d))
      simp only [_root_.map_sub, map_div₀, map_add, map_one, map_ofNat, map_intCast,
        (cmEmbAt_spec d τ).2.1, (cmEmbAt_spec d τ₀).2.1]
    exact unit_at ((starRingEnd ℂ).comp (cmEmbAt F d τ)) hb_w'
      (by change v (star (cmEmbAt F d τ _)) = 1; rwa [heq])
  have h_det : v (Fcm (star (star a))).det = 1 := by
    rw [star_star]
    change v (LinearMap.det ((Fcm a : carayolTangentSpace F →L[ℂ] carayolTangentSpace F) :
      carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F)) = 1
    rw [det_carayolCMAction z Fcm hFcm a, map_mul, map_mul, map_pow, map_pow, map_prod,
      h_v₀, h_other τ₀, Finset.prod_eq_one fun τ _ ↦ by rw [map_pow, h_other τ, one_pow]]
    norm_num
  let w_inv : InfinitePlace F → Fin 2 → ℂ := fun τ j ↦ (diagWeight (star (a : cmCompositum F d)) τ j)⁻¹
  have hw_ball : w_inv ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro τ; rw [dist_pi_lt_iff hr_pos]; intro j
    have hnorm : ‖w_inv τ j‖ = ‖cmEmbAt F d τ (a : cmCompositum F d)‖⁻¹ := by
      dsimp [w_inv, diagWeight]; by_cases hτ : τ = τ₀ <;> [subst hτ; skip]
      · fin_cases j <;> simp [(cmEmbAt_spec d τ).2.2]
      · simp [hτ, (cmEmbAt_spec d τ).2.2]
    simpa [Complex.dist_eq, hnorm] using ha_large (cmEmbAt F d τ)
  refine ⟨w_inv, hw_ball, star a, k, fun x ↦ ?_, by simpa using ha_unit, ?_,
    by simpa using map_dvd starRingAut (dvd_pow hp_w'), h_det⟩
  · ext τ i j; rw [hFcm_apply]
    have ha_ne : a ≠ 0 := fun ha0 ↦ pow_ne_zero k w'.ne_bot (by simpa [ha0] using ha)
    have hne : diagWeight (star (a : cmCompositum F d)) τ j ≠ 0 := by
      dsimp [diagWeight]; split_ifs <;> simp [ha_ne]
    change diagWeight (star (a : cmCompositum F d)) τ j * (w_inv τ j * x τ i j) = x τ i j
    dsimp [w_inv]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · have h_star : star a ∣ (star β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w')
    simpa using (hcop.pow.mono (dvd_pow hb_w') h_star).symm

/-- Packages `carayol_hasMultiplicativeNorm` into `New.ThetaTori.HasGoodReduction B hact.multiplier v r`
for any level `r ≥ 2` with `v r = 1` and `v (#(CarayolDualTorsion B)) = 1`. -/
theorem carayol_hasGoodReduction {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (g : D.QuatAdelic)
    (B : New.ThetaTori.LatticeForm (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g))
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g) B Fcm
      (carayolHalfInt F d))
    {v : Valuation ℂ NNReal} {ρ : 𝓞 (cmCompositum F d) →+* v.valuationSubring}
    (hρ : ∀ c : 𝓞 (cmCompositum F d), (ρ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d))
    {p r : ℕ} (hp : p.Prime) (hr : 1 < r) (hvr : v r = 1)
    {b : ℤ} {w' : New.FinPlace (cmCompositum F d)}
    (hp_mem : (p : 𝓞 (cmCompositum F d)) ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hb_mem : carayolHalfInt F d - b ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hw'_ne : w'.asIdeal ≠ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hp_w' : (p : 𝓞 (cmCompositum F d)) ∈ w'.asIdeal)
    (hb_w' : carayolHalfInt F d - b ∈ w'.asIdeal)
    (hT_ndvd : ¬ p ∣ Nat.card (CarayolDualTorsion B)) :
    New.ThetaTori.HasGoodReduction B hact.multiplier v r ∧
      v (Nat.card (CarayolDualTorsion B)) = 1 := by
  have : New.IsFullRankLattice (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z g) :=
    carayolPeriodLattice_isFullRank hindef 𝒪 d e₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z g
  have hvT : v (Nat.card (CarayolDualTorsion B)) = 1 := by
    have hcop_pN : IsCoprime (p : 𝓞 (cmCompositum F d))
        ((Nat.card (CarayolDualTorsion B) : ℕ) : 𝓞 (cmCompositum F d)) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hT_ndvd)).map
        (Int.castRingHom (𝓞 (cmCompositum F d)))
    simpa using val_eq_one_of_notMem hρ (notMem_comap_maxIdeal_of_isCoprime ρ hcop_pN hp_mem)
  exact ⟨{ hact.isAmpleType with
    dual_torsion := ⟨Nat.card (CarayolDualTorsion B), hvT, card_nsmul_dualLattice_mem hact⟩
    val_eq_one := hvr, one_lt := hr
    hasMultiplicativeNorm := carayol_hasMultiplicativeNorm hindef 𝒪 d e₀ z g B Fcm hFcm hact hρ
      hp hp_mem hb_mem hcop hw'_ne hp_w' hb_w' hT_ndvd }, hvT⟩

end ExpandingGoodReduction

end Lib.HilbertGalois.Carayol
