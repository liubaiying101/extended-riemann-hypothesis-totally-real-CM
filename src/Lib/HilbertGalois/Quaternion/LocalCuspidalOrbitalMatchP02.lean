module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma mat2_elliptic_exists_roots (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2)
    (M : GL (Fin 2) (New.ResField v₀))
    (h_not_parab : ¬ ∃ c : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0)
    (h_not_split : ¬ ∃ a b : (New.ResField v₀)ˣ, a ≠ b ∧
      (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = a.1 + b.1 ∧
      (M.det : New.ResField v₀) = a.1 * b.1) :
    ∃ x : K₂ˣ, x.1 ^ v₀.q ≠ x.1 ∧
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).charpoly).map
          (algebraMap (New.ResField v₀) K₂) =
        (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q)) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  let Mmat : Matrix (Fin 2) (Fin 2) k := M
  let P : Polynomial k := Mmat.charpoly
  have hP_eq : P = Polynomial.X ^ 2 - Polynomial.C Mmat.trace * Polynomial.X + Polynomial.C Mmat.det :=
    Matrix.charpoly_fin_two Mmat
  have hP_eval0 : P.eval 0 = Mmat.det := by
    rw [hP_eq]; simp
  have h_no_root : ∀ a : k, ¬ P.IsRoot a := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have hdet0 : Mmat.det = 0 := by simpa [Polynomial.IsRoot, hP_eval0] using ha
      exact M.det.ne_zero hdet0
    let ua : kˣ := Units.mk0 a ha0
    let b : k := Mmat.trace - a
    have ha_root : a ^ 2 - Mmat.trace * a + Mmat.det = 0 := by
      simpa [Polynomial.IsRoot, hP_eq] using ha
    have hab_mul : a * b = Mmat.det := by
      dsimp [b]; linear_combination -ha_root
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at hab_mul
      exact M.det.ne_zero hab_mul.symm
    let ub : kˣ := Units.mk0 b hb0
    by_cases heq : ua = ub
    · apply h_not_parab
      refine ⟨ua, ?_⟩
      have hab_eq : a = b := congrArg Units.val heq
      have htr : Mmat.trace = 2 * a := by dsimp [b] at hab_eq; linear_combination -hab_eq
      have hdet : Mmat.det = a ^ 2 := by rw [← hab_mul, ← hab_eq, sq]
      have hP_sq : P = (Polynomial.X - Polynomial.C a) ^ 2 := by
        rw [hP_eq, htr, hdet]
        simp only [map_mul, map_ofNat, map_pow]
        ring
      have h_ch := Matrix.aeval_self_charpoly Mmat
      change Polynomial.aeval Mmat P = 0 at h_ch
      rw [hP_sq, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal] at h_ch
      change (Mmat - Matrix.scalar (Fin 2) ua.1) ^ 2 = 0
      simpa [ua, Matrix.scalar_apply] using h_ch
    · exact h_not_split ⟨ua, ub, heq, by simp [ua, ub, b, Mmat], by simpa [ua, ub] using hab_mul.symm⟩
  have hP_deg : P.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP_monic : P.Monic := Matrix.charpoly_monic Mmat
  have hP_irr : Irreducible P := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hane : a ≠ 0 := fun h => by
        rw [h, zero_mul] at hab; exact hP_monic.ne_zero hab
      have hbne : b ≠ 0 := fun h => by
        rw [h, mul_zero] at hab; exact hP_monic.ne_zero hab
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hane hbne, ← hab, hP_deg]
      have hdeg1_root : ∀ q : Polynomial k, q.natDegree = 1 → q ∣ P → False := by
        intro q hq hqdvd
        have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro hq0; rw [hq0, Polynomial.natDegree_zero] at hq; omega)
        let r : k := -(q.coeff 0) / q.leadingCoeff
        have hq_eq : q = Polynomial.C q.leadingCoeff * Polynomial.X + Polynomial.C (q.coeff 0) := by
          have h0 := Polynomial.eq_X_add_C_of_natDegree_le_one hq.le
          rwa [← hq, ← Polynomial.leadingCoeff] at h0
        have hr : q.IsRoot r := by
          rw [Polynomial.IsRoot, hq_eq]
          simp [r, mul_div_cancel₀ _ hlc]
        obtain ⟨q', hq'⟩ := hqdvd
        exact h_no_root r (by
          rw [Polynomial.IsRoot, hq', Polynomial.eval_mul, hr.eq_zero, zero_mul])
      by_cases ha0 : a.natDegree = 0
      · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
          rw [Polynomial.degree_eq_natDegree hane, ha0]; rfl)
      · by_cases hb0 : b.natDegree = 0
        · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
            rw [Polynomial.degree_eq_natDegree hbne, hb0]; rfl)
        · exfalso
          exact hdeg1_root a (by omega) ⟨b, hab⟩
  have hP_dvd : P ∣ Polynomial.X ^ Nat.card k ^ 2 - Polynomial.X := by
    rw [← hP_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, hP_deg]
  have hsplit_all : Polynomial.Splits
      ((Polynomial.X ^ Nat.card k ^ 2 - Polynomial.X : Polynomial k).map (algebraMap k K₂)) := by
    have h_isSplit : Polynomial.IsSplittingField k K₂ (Polynomial.X ^ Nat.card k ^ 2 - Polynomial.X) := by
      rw [← hdim, ← Module.natCard_eq_pow_finrank, ← Fintype.card_eq_nat_card]
      exact FiniteField.isSplittingField_sub K₂ k
    simpa using h_isSplit.splits
  have hmap_ne0 : ((Polynomial.X ^ Nat.card k ^ 2 - Polynomial.X : Polynomial k).map
      (algebraMap k K₂)) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    exact Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow (by norm_num) Finite.one_lt_card)
  have hP_split : Polynomial.Splits (P.map (algebraMap k K₂)) :=
    hsplit_all.of_dvd hmap_ne0 (Polynomial.map_dvd (algebraMap k K₂) hP_dvd)
  obtain ⟨r, hr⟩ := hP_split.exists_eval_eq_zero (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap k K₂).injective,
      Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
    simp)
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    have hr0 : (P.eval 0) = 0 := by
      rw [Polynomial.eval_map, ← map_zero (algebraMap k K₂), Polynomial.eval₂_at_apply] at hr
      exact (algebraMap k K₂).injective hr
    rw [hP_eval0] at hr0
    exact M.det.ne_zero hr0
  let x : K₂ˣ := Units.mk0 r hr_ne0
  have h_not_in_k : ∀ c : k, algebraMap k K₂ c ≠ r := by
    intro c hc
    apply h_no_root c
    rw [Polynomial.IsRoot]
    apply (algebraMap k K₂).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hc]
    exact hr
  have hx_pow_ne : r ^ v₀.q ≠ r := by
    intro hpow
    have hcard_k : Fintype.card k = v₀.q := by
      rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
    let Q : Polynomial K₂ := Polynomial.X ^ v₀.q - Polynomial.X
    have hQ_ne0 : Q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero v₀.one_lt_q
    let S : Finset K₂ := insert r (Finset.univ.image (algebraMap k K₂))
    have hS_roots : ∀ z ∈ S, Q.IsRoot z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simpa [Q, Polynomial.IsRoot] using sub_eq_zero.mpr hpow
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz'
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          ← map_pow, ← hcard_k, FiniteField.pow_card, sub_self]
    have hr_notin : r ∉ Finset.univ.image (algebraMap k K₂) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact h_not_in_k
    have hS_card : S.card = v₀.q + 1 := by
      rw [Finset.card_insert_of_notMem hr_notin,
        Finset.card_image_of_injective _ (algebraMap k K₂).injective, Finset.card_univ, hcard_k]
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0]
      exact hS_roots z hz
    have hle : S.card ≤ Q.natDegree :=
      (Finset.card_le_card hS_sub).trans
        ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
    have hQ_deg : Q.natDegree ≤ v₀.q :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    omega
  have hrq_root : (P.map (algebraMap k K₂)).IsRoot (r ^ v₀.q) := by
    obtain ⟨p, hchar_k, n, hp_prime, hcard_p⟩ := FiniteField.card' (K := k)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hchar_K2 : CharP K₂ p :=
      charP_of_injective_ringHom (algebraMap k K₂).injective p
    have hq_eq : v₀.q = p ^ (n : ℕ) := by
      rw [← hcard_p, ← Nat.card_eq_fintype_card]; exact (New.card_ResField v₀).symm
    have hres_pow : ∀ c : k, (algebraMap k K₂ c) ^ (p ^ (n : ℕ)) = algebraMap k K₂ c := fun c => by
      rw [← map_pow, ← hcard_p, FiniteField.pow_card]
    have hr_alg : r ^ 2 + algebraMap k K₂ Mmat.det = algebraMap k K₂ Mmat.trace * r := by
      have hr0 : r ^ 2 - algebraMap k K₂ Mmat.trace * r + algebraMap k K₂ Mmat.det = 0 := by
        simpa [Polynomial.IsRoot, hP_eq, Polynomial.eval_map] using hr
      linear_combination hr0
    have hrq_alg : (r ^ v₀.q) ^ 2 + algebraMap k K₂ Mmat.det =
        algebraMap k K₂ Mmat.trace * (r ^ v₀.q) := by
      have hpow_eq := congrArg (· ^ (p ^ (n : ℕ))) hr_alg
      rw [add_pow_char_pow, mul_pow, ← pow_mul, mul_comm 2 (p ^ (n : ℕ)), pow_mul, hres_pow,
        hres_pow, ← hq_eq] at hpow_eq
      exact hpow_eq
    simp only [Polynomial.IsRoot, hP_eq, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    linear_combination hrq_alg
  have hdvd₁ : Polynomial.X - Polynomial.C r ∣ P.map (algebraMap k K₂) :=
    Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨Q₁, hQ₁⟩ := hdvd₁
  have hQ₁_root : Q₁.IsRoot (r ^ v₀.q) := by
    have h0 := hrq_root
    rw [Polynomial.IsRoot, hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at h0
    exact h0.resolve_left (sub_ne_zero.mpr hx_pow_ne)
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_root
  have hPmap_monic : (P.map (algebraMap k K₂)).Monic := hP_monic.map _
  have hPmap_deg : (P.map (algebraMap k K₂)).natDegree = 2 := by
    rw [Polynomial.natDegree_map, hP_deg]
  have hQ₂_eq1 : Q₂ = 1 := by
    have hprod_ne0 : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r ^ v₀.q)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hQ₂_ne0 : Q₂ ≠ 0 := by
      intro h0
      rw [hQ₁, hQ₂, h0, mul_zero, mul_zero] at hPmap_monic
      exact one_ne_zero hPmap_monic.leadingCoeff.symm
    have hdeg_sum : (P.map (algebraMap k K₂)).natDegree = 2 + Q₂.natDegree := by
      rw [hQ₁, hQ₂, ← mul_assoc, Polynomial.natDegree_mul hprod_ne0 hQ₂_ne0,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hQ₂_deg : Q₂.natDegree = 0 := by omega
    have hQ₂_monic : Q₂.Monic := by
      have hm12 : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r ^ v₀.q))).Monic :=
        (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
      have hlc : ((Polynomial.X - Polynomial.C r) *
          (Polynomial.X - Polynomial.C (r ^ v₀.q))).leadingCoeff * Q₂.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, mul_assoc, ← hQ₂, ← hQ₁]
        exact hPmap_monic.leadingCoeff
      rw [hm12.leadingCoeff, one_mul] at hlc
      exact hlc
    exact Polynomial.eq_one_of_monic_natDegree_zero hQ₂_monic hQ₂_deg
  refine ⟨x, hx_pow_ne, ?_⟩
  rw [hQ₁, hQ₂, hQ₂_eq1, mul_one]
  rfl

omit [NumberField.IsTotallyReal F] in
lemma res_pow_q (v₀ : New.FinPlace F) (c : New.ResField v₀) :
    c ^ v₀.q = c := by
  have : Finite (New.ResField v₀) := New.instFiniteResField v₀
  have : Fintype (New.ResField v₀) := Fintype.ofFinite _
  have hcard : Fintype.card (New.ResField v₀) = v₀.q := by
    rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
  rw [← hcard]
  exact FiniteField.pow_card c

omit [NumberField.IsTotallyReal F] in
lemma k2_pow_q_sq (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (z : K₂) :
    z ^ (v₀.q ^ 2) = z := by
  have : Finite (New.ResField v₀) := New.instFiniteResField v₀
  have : Module.Finite (New.ResField v₀) K₂ :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite (New.ResField v₀)
  have : Fintype K₂ := Fintype.ofFinite K₂
  have hcard : Fintype.card K₂ = v₀.q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := New.ResField v₀), hdim,
      New.card_ResField v₀]
  rw [← hcard]
  exact FiniteField.pow_card z

omit [NumberField.IsTotallyReal F] in
lemma elliptic_char_val_eq (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (θ : K₂ˣ →* ℂˣ)
    {x y : K₂ˣ}
    (hxy : (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q)) =
      (Polynomial.X - Polynomial.C y.1) * (Polynomial.X - Polynomial.C (y.1 ^ v₀.q))) :
    (θ x : ℂ) + (θ (x ^ v₀.q) : ℂ) = (θ y : ℂ) + (θ (y ^ v₀.q) : ℂ) := by
  have heval := congrArg (Polynomial.eval x.1) hxy
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, zero_eq_mul, sub_eq_zero] at heval
  rcases heval with h1 | h2
  · have hxy' : x = y := Units.ext h1
    subst hxy'; rfl
  · have hx' : x = y ^ v₀.q := Units.ext h2
    have hxq' : x ^ v₀.q = y := Units.ext (by
      rw [Units.val_pow_eq_pow_val, h2, ← pow_mul, ← sq]
      exact k2_pow_q_sq v₀ K₂ hdim y.1)
    rw [hxq', hx', add_comm]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_scalar (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    (c : (New.ResField v₀)ˣ) :
    depth0CuspidalChar v₀ K₂ θ (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
      ((v₀.q : ℂ) - 1) * (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  have hex : ∃ d : (New.ResField v₀)ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 2) c = Matrix.GeneralLinearGroup.scalar (Fin 2) d :=
    ⟨c, rfl⟩
  rw [depth0CuspidalChar, dite_eq_left_of_eq_true (eq_true hex)]
  have hch : hex.choose = c := Units.ext (by
    have := congrArg (fun M : GL (Fin 2) (New.ResField v₀) =>
      (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) 0 0) hex.choose_spec
    simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this.symm)
  rw [hch]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_one (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) :
    depth0CuspidalChar v₀ K₂ θ 1 = (v₀.q : ℂ) - 1 := by
  have h1 : (1 : GL (Fin 2) (New.ResField v₀)) = Matrix.GeneralLinearGroup.scalar (Fin 2) 1 := by
    ext i j; simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply]
  rw [h1, depth0CuspidalChar_scalar, map_one, map_one, Units.val_one, mul_one]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_parabolic (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    {M : GL (Fin 2) (New.ResField v₀)}
    (h_not_sc : ¬ ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    {c : (New.ResField v₀)ˣ}
    (h_nilp : ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0) :
    depth0CuspidalChar v₀ K₂ θ M =
      -(θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  have hex : ∃ d : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) d.1) ^ 2 = 0 :=
    ⟨c, h_nilp⟩
  rw [depth0CuspidalChar, dite_eq_right_of_eq_false (eq_false h_not_sc),
    dite_eq_left_of_eq_true (eq_true hex)]
  have hch : hex.choose = c :=
    Units.ext (mat2_parabolic_unique_c (M := (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)))
      hex.choose_spec h_nilp)
  rw [hch]

end Lib.HilbertGalois.LCO
