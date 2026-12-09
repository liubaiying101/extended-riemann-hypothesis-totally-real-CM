module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Lemma

/-!
# Minimal-prime annihilators and integral fraction-ring finiteness

Proves `mem_under_of_integral_domain`, `exists_killed_of_minimal_prime` (every minimal prime `q`
lying over `⊥` of a finite faithful `O`-algebra `𝕋` kills a nonzero element of `M`),
`clear_den_frac`, `clear_den_integral`, and `fractionRing_finite_of_finite`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms

lemma mem_under_of_integral_domain {O A : Type} [CommRing O] [Nontrivial O] [CommRing A]
    [Algebra O A] [Algebra.IsIntegral O A] [IsDomain A] {x : A} (hx : x ≠ 0) :
    ∃ c : A, ∃ a₀ : O, a₀ ≠ 0 ∧ c * x = algebraMap O A a₀ := by
  classical
  have hx_int : IsIntegral O x := Algebra.IsIntegral.isIntegral x
  let P_set : Set ℕ := {d | ∃ p : Polynomial O, p.Monic ∧ p.natDegree = d ∧
    Polynomial.aeval x p = 0}
  have hP_ne : P_set.Nonempty := ⟨_, hx_int.choose, hx_int.choose_spec.1, rfl, hx_int.choose_spec.2⟩
  let d := Nat.find hP_ne
  obtain ⟨p, hp_mon, hp_deg, hp_eval⟩ := Nat.find_spec hP_ne
  have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
      have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon (hp_deg.trans hd0)
      rw [h1, map_one] at hp_eval
      exact one_ne_zero hp_eval
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq_mon : q.Monic := by
      show q.leadingCoeff = 1
      have h1 := hp_mon.leadingCoeff
      rw [hq, Polynomial.leadingCoeff_monic_mul Polynomial.monic_X] at h1
      exact h1
    have hq_deg : q.natDegree < d := by
      have h1 := hp_deg
      rw [hq, Polynomial.natDegree_X_mul hq_mon.ne_zero] at h1
      omega
    have hq_eval : Polynomial.aeval x q = 0 := by
      rw [hq, map_mul, Polynomial.aeval_X] at hp_eval
      exact (mul_eq_zero.mp hp_eval).resolve_left hx
    exact Nat.find_min hP_ne hq_deg ⟨q, hq_mon, rfl, hq_eval⟩
  have hsplit : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) :=
    (Polynomial.X_mul_divX_add p).symm
  have hev := congrArg (Polynomial.aeval x) hsplit
  rw [hp_eval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  exact ⟨-(Polynomial.aeval x p.divX), p.coeff 0, hc0, by
    rw [neg_mul, mul_comm]; exact neg_eq_of_add_eq_zero_right hev.symm⟩

lemma exists_killed_of_minimal_prime
    {O 𝕋 M : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [CommRing 𝕋] [Algebra O 𝕋] [Module.Finite O 𝕋]
    [AddCommGroup M] [Module 𝕋 M] (hfaith : ∀ t : 𝕋, (∀ m : M, t • m = 0) → t = 0)
    (q : Ideal 𝕋) (hq_prime : q.IsPrime) (hbot : q.comap (algebraMap O 𝕋) = ⊥) :
    ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x ∈ q, x • m₀ = 0 := by
  classical
  have : Algebra.IsIntegral O 𝕋 := Algebra.IsIntegral.of_finite O 𝕋
  have hq_min : ∀ p' : Ideal 𝕋, p'.IsPrime → p' ≤ q → q ≤ p' := fun p' hp' hle x hx ↦ by
    by_contra hx_not
    have : IsDomain (𝕋 ⧸ p') := Ideal.Quotient.isDomain p'
    obtain ⟨c, a₀, ha₀, hca⟩ := mem_under_of_integral_domain (O := O) (A := 𝕋 ⧸ p')
      (fun hx' ↦ hx_not (Ideal.Quotient.eq_zero_iff_mem.mp hx'))
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hmem : algebraMap O 𝕋 a₀ ∈ q := by
      have hdiff : c₀ * x - algebraMap O 𝕋 a₀ ∈ p' := Ideal.Quotient.eq_zero_iff_mem.mp <| by
        rw [map_sub, map_mul]
        change (Ideal.Quotient.mk p') c₀ * (Ideal.Quotient.mk p') x - algebraMap O (𝕋 ⧸ p') a₀ = 0
        exact sub_eq_zero.mpr hca
      have hsub := q.sub_mem (q.mul_mem_left c₀ hx) (hle hdiff)
      rwa [sub_sub_cancel] at hsub
    exact ha₀ (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_comap.mpr hmem))
  have hq_nil : ∀ x ∈ q, ∃ s ∉ q, ∃ n : ℕ, s * x ^ n = 0 := fun x hx ↦ by
    let 𝕋q := Localization.AtPrime q
    have hx_nil : algebraMap 𝕋 𝕋q x ∈ nilradical 𝕋q := by
      rw [nilradical_eq_sInf]
      refine Ideal.mem_sInf.mpr fun Q hQ ↦ ?_
      have hQ_le : Q.comap (algebraMap 𝕋 𝕋q) ≤ q := fun r hr ↦ by
        by_contra hr_not
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hr
          (IsLocalization.map_units 𝕋q (⟨r, hr_not⟩ : q.primeCompl)))
      exact Ideal.mem_comap.mp ((le_antisymm hQ_le (hq_min _ (hQ.comap _) hQ_le)).symm ▸ hx)
    obtain ⟨n, hn⟩ := hx_nil
    change (algebraMap 𝕋 𝕋q x) ^ n = 0 at hn
    rw [← map_pow] at hn
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists q.primeCompl 𝕋q).mp (hn.trans (map_zero _).symm)
    exact ⟨s.1, s.2, n, by simpa using hs⟩
  have : IsNoetherianRing 𝕋 := isNoetherian_of_tower O (inferInstance : IsNoetherian O 𝕋)
  obtain ⟨Sq, hSq⟩ := IsNoetherian.noetherian q
  have hsup_pow : ∀ I J : Ideal 𝕋, ∀ a b : ℕ, (I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b := fun I J a b ↦ by
    rw [← Submodule.add_eq_sup, add_pow]
    refine Finset.sum_induction _ (· ≤ I ^ a ⊔ J ^ b)
      (fun _ _ hA hB ↦ by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
      (by rw [Ideal.zero_eq_bot]; exact bot_le) fun m hm ↦ ?_
    have hm_le : m ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc I ^ m * J ^ (a + b - m) * ↑(Nat.choose (a + b) m)
        ≤ I ^ m * J ^ (a + b - m) := Ideal.mul_le_left
      _ ≤ I ^ a ⊔ J ^ b := by
        rcases le_or_gt a m with ham | _
        · exact le_trans Ideal.mul_le_left (le_trans (Ideal.pow_le_pow_right ham) le_sup_left)
        · exact le_trans Ideal.mul_le_right (le_trans (Ideal.pow_le_pow_right (by omega)) le_sup_right)
  have hfin_pow : ∀ T : Finset 𝕋, (∀ x ∈ T, ∃ s ∉ q, ∃ n : ℕ, s * x ^ n = 0) →
      ∃ s ∉ q, ∃ N : ℕ, ∀ z ∈ (Ideal.span (T : Set 𝕋)) ^ N, s * z = 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      intro _; exact ⟨1, hq_prime.one_notMem, 1, fun z hz ↦ by simp at hz; rw [hz, mul_zero]⟩
    | @insert a T ha ih =>
      intro hT
      obtain ⟨s₁, hs₁, n₁, hn₁⟩ := hT a (Finset.mem_insert_self a T)
      obtain ⟨s₂, hs₂, N₂, hN₂⟩ := ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
      refine ⟨s₁ * s₂, q.primeCompl.mul_mem hs₁ hs₂, n₁ + N₂, fun z hz ↦ ?_⟩
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union] at hz
      have hz' := hsup_pow (Ideal.span {a}) (Ideal.span (T : Set 𝕋)) n₁ N₂ hz
      rw [Ideal.span_singleton_pow] at hz'
      rcases Submodule.mem_sup.mp hz' with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz₁
      have h1 : s₁ * (a ^ n₁ * r) = 0 := by rw [← mul_assoc, hn₁, zero_mul]
      calc s₁ * s₂ * (a ^ n₁ * r + z₂)
          = s₂ * (s₁ * (a ^ n₁ * r)) + s₁ * (s₂ * z₂) := by ring
        _ = 0 := by rw [h1, hN₂ z₂ hz₂, mul_zero, mul_zero, add_zero]
  obtain ⟨s₀, hs₀_not, N₀, hN₀⟩ := hfin_pow Sq fun x hx ↦ hq_nil x (hSq ▸ Ideal.subset_span hx)
  rw [show Ideal.span (Sq : Set 𝕋) = q from hSq] at hN₀
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ hs₀_not (h ▸ q.zero_mem)
  obtain ⟨m₁, hm₁⟩ : ∃ m : M, s₀ • m ≠ 0 := by
    by_contra h; push Not at h; exact hs₀_ne (hfaith s₀ h)
  let P_k : Set ℕ := {N | ∀ z ∈ q ^ N, ∀ m : M, z • (s₀ • m) = 0}
  have hP_ne : P_k.Nonempty := ⟨N₀, fun z hz m ↦ by
    rw [← mul_smul, mul_comm, hN₀ z hz, zero_smul]⟩
  let k₀ := Nat.find hP_ne
  have hk₀_spec : ∀ z ∈ q ^ k₀, ∀ m : M, z • (s₀ • m) = 0 := Nat.find_spec hP_ne
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hk0 ↦
    hm₁ (by simpa [hk0] using hk₀_spec 1 (by rw [hk0, pow_zero, Ideal.one_eq_top]; trivial) m₁)
  have hk₀_min : ¬ (∀ z ∈ q ^ (k₀ - 1), ∀ m : M, z • (s₀ • m) = 0) :=
    Nat.find_min hP_ne (Nat.sub_lt hk₀_pos one_pos)
  push Not at hk₀_min
  obtain ⟨z₀, hz₀, m_z, hm_z⟩ := hk₀_min
  refine ⟨z₀ • (s₀ • m_z), hm_z, fun x hx ↦ ?_⟩
  rw [← mul_smul]
  exact hk₀_spec (x * z₀)
    ((Nat.sub_add_cancel hk₀_pos).symm ▸ pow_succ' q (k₀ - 1) ▸ Ideal.mul_mem_mul hx hz₀) m_z

lemma clear_den_frac (A : Type) [CommRing A] [IsDomain A] (e : FractionRing A) :
    ∃ n d : A, d ≠ 0 ∧ e = algebraMap A (FractionRing A) n / algebraMap A (FractionRing A) d := by
  obtain ⟨⟨n, ⟨d, hd⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) e
  exact ⟨n, d, nonZeroDivisors.ne_zero hd, by simp [IsFractionRing.mk'_eq_div]⟩

lemma clear_den_integral (B_R B : Type) [CommRing B_R] [IsDomain B_R] [CommRing B] [IsDomain B]
    (i : B_R →+* B) (hi : Function.Injective i)
    (hint : @Algebra.IsIntegral B_R B _ _ i.toAlgebra) (x : FractionRing B) :
    ∃ a : B, ∃ d : B_R, d ≠ 0 ∧
      IsFractionRing.lift (A := B_R) (K := FractionRing B_R)
        (g := (algebraMap B (FractionRing B)).comp i)
        ((IsFractionRing.injective B (FractionRing B)).comp hi)
        (algebraMap B_R (FractionRing B_R) d) * x = algebraMap B (FractionRing B) a := by
  let : Algebra B_R B := i.toAlgebra
  have : Algebra.IsIntegral B_R B := hint
  obtain ⟨n, s, hs, rfl⟩ := clear_den_frac B x
  obtain ⟨c, d, hd, hcs⟩ := mem_under_of_integral_domain (O := B_R) hs
  have hcs' : c * s = i d := hcs
  refine ⟨n * c, d, hd, ?_⟩
  have hdl : IsFractionRing.lift (A := B_R) (K := FractionRing B_R)
      (g := (algebraMap B (FractionRing B)).comp i)
      ((IsFractionRing.injective B (FractionRing B)).comp hi)
      (algebraMap B_R (FractionRing B_R) d) = algebraMap B (FractionRing B) (i d) :=
    IsFractionRing.lift_algebraMap _ _
  have hsL : algebraMap B (FractionRing B) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr hs
  rw [hdl, ← hcs', map_mul, map_mul]
  field_simp [hsL]

lemma fractionRing_finite_of_finite (B_R B : Type) [CommRing B_R] [IsDomain B_R]
    [CommRing B] [IsDomain B] (i : B_R →+* B) (hi : Function.Injective i)
    (hfin : @Module.Finite B_R B _ _ i.toAlgebra.toModule) :
    let E := FractionRing B_R
    let L := FractionRing B
    let iEL : E →+* L :=
      IsFractionRing.lift (A := B_R) (K := E) (g := (algebraMap B L).comp i)
        ((IsFractionRing.injective B L).comp hi)
    @FiniteDimensional E L _ _ iEL.toAlgebra.toModule := by
  let : Algebra B_R B := i.toAlgebra
  have : Module.Finite B_R B := hfin
  have hint : Algebra.IsIntegral B_R B := Algebra.IsIntegral.of_finite B_R B
  let : Algebra (FractionRing B_R) (FractionRing B) :=
    (IsFractionRing.lift (A := B_R) (K := FractionRing B_R)
      (g := (algebraMap B (FractionRing B)).comp i)
      ((IsFractionRing.injective B (FractionRing B)).comp hi)).toAlgebra
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' B_R B
  let basisMap : (Fin n → FractionRing B_R) →ₗ[FractionRing B_R] FractionRing B :=
    { toFun := fun v ↦ ∑ j, v j • algebraMap B (FractionRing B) (g (Pi.single j 1))
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  refine Module.Finite.of_surjective basisMap fun x ↦ ?_
  obtain ⟨a, d, hd, had⟩ := clear_den_integral B_R B i hi hint x
  obtain ⟨w, hw⟩ := hg a
  have ha_eq : a = ∑ j, w j • g (Pi.single j 1) := by
    have hw_sum : w = ∑ j, w j • Pi.single j (1 : B_R) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hw, hw_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul]
  have hd_ne : algebraMap B_R (FractionRing B_R) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B_R _)).mpr hd
  refine ⟨fun j ↦ (algebraMap B_R (FractionRing B_R) d)⁻¹ * algebraMap B_R (FractionRing B_R) (w j), ?_⟩
  change ∑ j, ((algebraMap B_R (FractionRing B_R) d)⁻¹ * algebraMap B_R (FractionRing B_R) (w j)) •
      algebraMap B (FractionRing B) (g (Pi.single j 1)) = x
  have hsum : ∑ j, ((algebraMap B_R (FractionRing B_R) d)⁻¹ * algebraMap B_R (FractionRing B_R) (w j)) •
      algebraMap B (FractionRing B) (g (Pi.single j 1)) =
      (algebraMap (FractionRing B_R) (FractionRing B) (algebraMap B_R (FractionRing B_R) d))⁻¹ *
        algebraMap B (FractionRing B) a := by
    rw [ha_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_inv₀, mul_assoc]
    congr 1
    have h_alg : algebraMap (FractionRing B_R) (FractionRing B) (algebraMap B_R (FractionRing B_R) (w j)) =
        algebraMap B (FractionRing B) (i (w j)) :=
      IsFractionRing.lift_algebraMap _ _
    rw [h_alg, Algebra.smul_def, map_mul]; rfl
  have had' : (algebraMap (FractionRing B_R) (FractionRing B)
      (algebraMap B_R (FractionRing B_R) d)) * x = algebraMap B (FractionRing B) a := had
  rw [hsum, ← had', inv_mul_cancel_left₀]
  exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hd_ne

end Lib.HilbertModularForms
