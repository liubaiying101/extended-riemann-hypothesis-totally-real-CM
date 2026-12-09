module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP03
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP05
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Lib.HilbertModularForms.Analytic.Forms

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn

omit [IsTotallyReal F] in
lemma obGL2_exists_root_in_quad {k E : Type*} [Field k] [Fintype k]
    [Field E] [Fintype E] [Algebra k E] (hcard : Fintype.card E = Fintype.card k ^ 2)
    {c₀ : k} (hc₀ : ∀ x : k, x ^ 2 - x + c₀ ≠ 0) :
    ∃ b : E, b ^ 2 - b + algebraMap k E c₀ = 0 := by
  let L := QuadPair (1 : k) c₀
  let : Field L := quadPairField 1 c₀ (fun x ↦ by simpa using hc₀ x)
  let : Fintype L := Fintype.ofEquiv (k × k) (quadPairEquivProd 1 c₀).symm
  let : Algebra k L := (quadPairEmbed 1 c₀).toAlgebra
  have hLcard : Fintype.card L = Fintype.card k ^ 2 := by
    rw [Fintype.card_congr (quadPairEquivProd (1 : k) c₀), Fintype.card_prod, sq]
  let α : L := ⟨0, 1⟩
  have halgL (c : k) : algebraMap k L c = ⟨c, 0⟩ := rfl
  have hα_root : α ^ 2 - α + algebraMap k L c₀ = 0 := by
    rw [halgL, sq]
    ext
    · change (0 * 0 - c₀ * 1 * 1) - 0 + c₀ = 0; ring
    · change (0 * 1 + 1 * 0 + 1 * 1 * 1) - 1 + 0 = 0; ring
  have hα_pow : α ^ (Fintype.card k ^ 2) = α := by
    rw [← hLcard]
    by_cases h0 : α = 0
    · exfalso; exact one_ne_zero (congrArg QuadPair.snd h0)
    · have h1 : (Units.mk0 α h0) ^ (Fintype.card L - 1) = 1 := by
        rw [← Fintype.card_units]; exact pow_card_eq_one
      have h2 : α ^ (Fintype.card L - 1) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      have hpos : 0 < Fintype.card L := Fintype.card_pos
      calc α ^ Fintype.card L = α ^ (Fintype.card L - 1 + 1) := by congr 1; omega
        _ = α ^ (Fintype.card L - 1) * α := pow_succ _ _
        _ = 1 * α := by rw [h2]
        _ = α := one_mul _
  let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c₀
  have hP_monic : P.Monic := by
    have hlt : (Polynomial.X - Polynomial.C c₀ : Polynomial k).degree <
        (Polynomial.X ^ 2 : Polynomial k).degree := by
      have h1 : (Polynomial.X - Polynomial.C c₀ : Polynomial k).degree ≤
          max (Polynomial.X : Polynomial k).degree (Polynomial.C c₀).degree :=
        Polynomial.degree_sub_le _ _
      have h2 : (Polynomial.X : Polynomial k).degree ≤ 1 := Polynomial.degree_X_le
      have h3 : (Polynomial.C c₀ : Polynomial k).degree ≤ 0 := Polynomial.degree_C_le
      calc (Polynomial.X - Polynomial.C c₀ : Polynomial k).degree ≤ max 1 0 :=
            h1.trans (max_le_max h2 h3)
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : Polynomial k).degree := by simp
    rw [show P = Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c₀) by ring]
    exact (Polynomial.monic_X_pow 2).sub_of_left hlt
  have hP_deg : P.natDegree = 2 := by
    have hlt : (Polynomial.X - Polynomial.C c₀ : Polynomial k).natDegree < 2 := by
      have h1 := Polynomial.natDegree_sub_le (Polynomial.X : Polynomial k) (Polynomial.C c₀)
      have h2 := Polynomial.natDegree_X_le (R := k)
      have h3 : (Polynomial.C c₀ : Polynomial k).natDegree = 0 := by simp
      omega
    rw [show P = Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c₀) by ring,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hlt)]
    simp
  let R : Polynomial k := (Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X) %ₘ P
  have hR_deg : R.natDegree < 2 := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · exact hP_deg ▸ Polynomial.natDegree_lt_natDegree hR0 (Polynomial.degree_modByMonic_lt _ hP_monic)
  have hR_eval : Polynomial.aeval α R = 0 := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X) P
    have h1 := congrArg (Polynomial.aeval α) hdiv
    have hP0 : Polynomial.aeval α P = 0 := by simpa [P] using hα_root
    have hQ0 : Polynomial.aeval α (Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X : Polynomial k) = 0 := by
      simp [hα_pow]
    rw [map_add, map_mul, hP0, zero_mul, add_zero] at h1
    exact h1.trans hQ0
  have hR_eq0 : R = 0 := by
    have hR_lin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : R.natDegree ≤ 1)
    rw [hR_lin, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at hR_eval
    have hpair : (⟨R.coeff 0, R.coeff 1⟩ : L) = ⟨0, 0⟩ := by
      calc (⟨R.coeff 0, R.coeff 1⟩ : L) = algebraMap k L (R.coeff 1) * α + algebraMap k L (R.coeff 0) := by
            rw [halgL, halgL]
            ext
            · change R.coeff 0 = (R.coeff 1 * 0 - c₀ * 0 * 1) + R.coeff 0; ring
            · change R.coeff 1 = (R.coeff 1 * 1 + 0 * 0 + 1 * 0 * 1) + 0; ring
        _ = 0 := hR_eval
        _ = ⟨0, 0⟩ := rfl
    have hc1 : R.coeff 1 = 0 := congrArg QuadPair.snd hpair
    have hc0' : R.coeff 0 = 0 := congrArg QuadPair.fst hpair
    rw [hR_lin, hc1, hc0']; simp
  have hdvd : P ∣ Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X) P
    change R + P * ((Polynomial.X ^ Fintype.card k ^ 2 - Polynomial.X) /ₘ P) = _ at hdiv
    rw [hR_eq0, zero_add] at hdiv
    exact ⟨_, hdiv.symm⟩
  let Q_E : Polynomial E := Polynomial.X ^ Fintype.card E - Polynomial.X
  have h1lt : 1 < Fintype.card E := by
    rw [hcard]; exact one_lt_pow₀ Fintype.one_lt_card two_ne_zero
  have hQ_deg : Q_E.natDegree = Fintype.card E := by
    rw [show Q_E = Polynomial.X ^ Fintype.card E - Polynomial.X from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using h1lt)]
    simp
  have hQ_ne : Q_E ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hQ_root : ∀ e : E, Q_E.IsRoot e := fun e ↦ by
    simp only [Q_E, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    by_cases he : e = 0
    · subst he; simp [Nat.ne_of_gt (lt_trans zero_lt_one h1lt)]
    · have h1 : (Units.mk0 e he) ^ (Fintype.card E - 1) = 1 := by
        rw [← Fintype.card_units]; exact pow_card_eq_one
      have h2 : e ^ (Fintype.card E - 1) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      calc e ^ Fintype.card E = e ^ (Fintype.card E - 1 + 1) := by congr 1; omega
        _ = e ^ (Fintype.card E - 1) * e := pow_succ _ _
        _ = 1 * e := by rw [h2]
        _ = e := one_mul _
  have hprod_dvd : ∀ s : Finset E,
      (∀ e ∈ s, Q_E.IsRoot e) → (∏ e ∈ s, (Polynomial.X - Polynomial.C e)) ∣ Q_E := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      obtain ⟨g, hg⟩ := ih fun e he ↦ hs e (Finset.mem_insert_of_mem he)
      have ha_root := hs a (Finset.mem_insert_self a s)
      have hpa : (∏ e ∈ s, (a - e)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun e he ↦ sub_ne_zero.mpr fun hae ↦ ha (hae ▸ he)
      have hg_root : g.IsRoot a := by
        have hev := congrArg (Polynomial.eval a) hg
        rw [ha_root, Polynomial.eval_mul, Polynomial.eval_prod] at hev
        have hev' : (∏ x ∈ s, (a - x)) * g.eval a = 0 := by
          simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev.symm
        exact (mul_eq_zero.mp hev').resolve_left hpa
      obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.mpr hg_root
      refine ⟨g', ?_⟩
      rw [Finset.prod_insert ha, hg, hg']
      ring
  have hPE_dvd_prod : P.map (algebraMap k E) ∣ ∏ e : E, (Polynomial.X - Polynomial.C e) := by
    have hPE_dvd : P.map (algebraMap k E) ∣ Q_E := by
      have hmap := Polynomial.map_dvd (algebraMap k E) hdvd
      simpa [Q_E, hcard] using hmap
    have hdvd_Q := hprod_dvd Finset.univ fun e _ ↦ hQ_root e
    obtain ⟨g, hg⟩ := hdvd_Q
    have hmon_prod : (∏ e : E, (Polynomial.X - Polynomial.C e)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun e _ ↦ Polynomial.monic_X_sub_C e
    have hdeg_prod : (∏ e : E, (Polynomial.X - Polynomial.C e)).natDegree = Fintype.card E := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun e _ ↦ Polynomial.monic_X_sub_C e]
      simp
    have hg0 : g ≠ 0 := fun h ↦ hQ_ne (by rw [hg, h, mul_zero])
    have hg_deg : g.natDegree = 0 := by
      have hm := Polynomial.natDegree_mul hmon_prod.ne_zero hg0
      rw [← hg, hQ_deg, hdeg_prod] at hm
      omega
    have hQ_mon : Q_E.Monic := by
      rw [show Q_E = Polynomial.X ^ Fintype.card E - Polynomial.X from rfl]
      exact (Polynomial.monic_X_pow (Fintype.card E)).sub_of_left (by simpa using h1lt)
    have hg_lc : g.leadingCoeff = 1 := by
      have hl := congrArg Polynomial.leadingCoeff hg
      rw [Polynomial.leadingCoeff_mul, hmon_prod.leadingCoeff, one_mul, hQ_mon.leadingCoeff] at hl
      exact hl.symm
    have hg1 : g = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
      have hc : g.coeff 0 = 1 := by
        have hlc : g.coeff g.natDegree = 1 := hg_lc
        rwa [hg_deg] at hlc
      rw [hc, map_one]
    rw [hg1, mul_one] at hg
    exact hg ▸ hPE_dvd
  have hPE_deg : (P.map (algebraMap k E)).natDegree = 2 := by
    rw [Polynomial.natDegree_map, hP_deg]
  by_contra! hno
  have hPE_irr : Irreducible (P.map (algebraMap k E)) := by
    refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro u v huv
    have hu0 : u ≠ 0 := fun h ↦ by
      have h0 : (P.map (algebraMap k E)).natDegree = 0 := by rw [huv, h, zero_mul, Polynomial.natDegree_zero]
      omega
    have hv0 : v ≠ 0 := fun h ↦ by
      have h0 : (P.map (algebraMap k E)).natDegree = 0 := by rw [huv, h, mul_zero, Polynomial.natDegree_zero]
      omega
    have hdeg := Polynomial.natDegree_mul hu0 hv0
    rw [← huv, hPE_deg] at hdeg
    by_cases hu0' : u.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hu0', Polynomial.isUnit_C]
      refine IsUnit.mk0 _ fun hc ↦ hu0 ?_
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0', hc, map_zero]
    · by_cases hv0' : v.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hv0', Polynomial.isUnit_C]
        refine IsUnit.mk0 _ fun hc ↦ hv0 ?_
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv0', hc, map_zero]
      · have hu1 : u.natDegree = 1 := by omega
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : u.natDegree ≤ 1)
        have huc1 : u.coeff 1 ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_mul, zero_add] at hlin
          have : u.natDegree = 0 := by rw [hlin]; simp
          omega
        let r : E := -(u.coeff 0) / u.coeff 1
        have hur : u.IsRoot r := by
          rw [Polynomial.IsRoot, hlin]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
          field_simp [huc1]; ring
        have hpr : (P.map (algebraMap k E)).IsRoot r := by
          rw [Polynomial.IsRoot, huv, Polynomial.eval_mul, hur, zero_mul]
        exact absurd (by simpa [P, Polynomial.IsRoot, Polynomial.eval_map] using hpr) (hno r)
  have hPE_prime : Prime (P.map (algebraMap k E)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hPE_irr
  have hmem_prod : ∀ s : Finset E,
      P.map (algebraMap k E) ∣ ∏ e ∈ s, (Polynomial.X - Polynomial.C e) →
      ∃ e ∈ s, P.map (algebraMap k E) ∣ Polynomial.X - Polynomial.C e := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h1
      rw [Finset.prod_empty] at h1
      have hdeg0 := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
      rw [hPE_deg, Polynomial.natDegree_one] at hdeg0
      omega
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha] at hs
      rcases hPE_prime.2.2 _ _ hs with ha' | hs'
      · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
      · obtain ⟨e, he, hed⟩ := ih hs'
        exact ⟨e, Finset.mem_insert_of_mem he, hed⟩
  obtain ⟨e, _, he_dvd⟩ := hmem_prod Finset.univ hPE_dvd_prod
  have he_le : (P.map (algebraMap k E)).natDegree ≤ (Polynomial.X - Polynomial.C e).natDegree :=
    Polynomial.natDegree_le_of_dvd he_dvd (Polynomial.X_sub_C_ne_zero e)
  rw [hPE_deg, Polynomial.natDegree_X_sub_C] at he_le
  omega

def obSum (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (c₀ : New.ResField v₀)
    (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) : ℂ :=
  ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
    ((u (B.1 * X).trace).toMul : ℂ)⁻¹

omit [IsTotallyReal F] in
lemma obSum_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (c₀ : New.ResField v₀)
    (h : GL (Fin 2) (New.ResField v₀)) (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) :
    obSum v₀ u c₀ (h.inv * X * h.val) = obSum v₀ u c₀ X := by
  let e : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} ≃
      {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} :=
    { toFun B := ⟨h.val * B.1 * h.inv, ObGL2_conj v₀ c₀ h B.2⟩
      invFun B := ⟨h.inv * B.1 * h.val, by
        simpa [Units.inv_eq_val_inv, mul_assoc] using ObGL2_conj v₀ c₀ h⁻¹ B.2⟩
      left_inv B := Subtype.ext (by
        simp only [← mul_assoc h.inv, h.inv_val, one_mul, mul_assoc, mul_one])
      right_inv B := Subtype.ext (by
        simp only [← mul_assoc h.val, h.val_inv, one_mul, mul_assoc, mul_one]) }
  refine Fintype.sum_equiv e _ _ fun B ↦ ?_
  have htr : (B.1 * (h.inv * X * h.val)).trace = ((e B).1 * X).trace := by
    have heq1 : B.1 * (h.inv * X * h.val) = (B.1 * h.inv * X) * h.val := by
      simp only [mul_assoc]
    rw [heq1, Matrix.trace_mul_comm]
    change (h.val * (B.1 * h.inv * X)).trace = ((h.val * B.1 * h.inv) * X).trace
    simp only [mul_assoc]
  rw [htr]

omit [IsTotallyReal F] in
lemma fGL2_eq_obSum (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (z : (New.LocInt v₀)ˣ)
    (k : New.localCongruence (Fin 2) v₀ (m - 1)) :
    fGL2 v₀ m hm ω u hu c₀ (scalarIntGL v₀ z * k.1) =
      ((ω z)⁻¹ : ℂ) * ((ObGL2 v₀ c₀).card : ℂ)⁻¹ * obSum v₀ u c₀ (resMatOfCongr v₀ m hm k) := by
  have hmem : scalarIntGL v₀ z * k.1 ∈ H_GL2 v₀ m :=
    (H_GL2 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right k.2)
  rw [fGL2, dite_eq_left hmem, mul_assoc, mul_left_comm ((ω z)⁻¹ : ℂ)]
  congr 1
  rw [obSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [psiGL2_apply v₀ m hm ω u hu (ObGL2_trace B.2) rfl, Units.val_mul, _root_.mul_inv, mul_comm]

omit [IsTotallyReal F] in
lemma obSum_scalar (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (c₀ : New.ResField v₀)
    (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) (t : New.ResField v₀) :
    obSum v₀ u c₀ (t • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀))) =
      ((v₀.q : ℂ) * ((v₀.q : ℂ) - 1)) * ((u t).toMul : ℂ)⁻¹ := by
  have hterm : ∀ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
      ((u (B.1 * (t • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)))).trace).toMul : ℂ)⁻¹ =
      ((u t).toMul : ℂ)⁻¹ := fun B ↦ by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ObGL2_trace B.2, smul_eq_mul, mul_one]
  simp only [obSum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ObGL2_card v₀ c₀ hc₀]
  have hq : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
  push_cast [hq]
  rfl

def obGL2ProdEquiv (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (c₀ : New.ResField v₀)
    (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) :
    New.ResField v₀ × (New.ResField v₀)ˣ ≃
      {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} where
  toFun p := ⟨!![p.1, p.2.1; (p.1 - p.1 ^ 2 - c₀) / p.2.1, 1 - p.1], by
    simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨by ring, ?_⟩
    rw [mul_div_cancel₀ _ p.2.ne_zero]; ring⟩
  invFun B :=
    let hB := B.2
    have hy : B.1 0 1 ≠ 0 := by
      simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.trace_fin_two, Matrix.det_fin_two] at hB
      intro hy0
      apply hc₀ (B.1 0 0)
      have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
      rw [hy0, zero_mul, sub_zero, h11] at hB
      linear_combination -hB.2
    ⟨B.1 0 0, Units.mk0 (B.1 0 1) hy⟩
  left_inv p := by ext <;> simp
  right_inv B := by
    apply Subtype.ext; ext i j
    have hB := B.2
    simp only [ObGL2, Finset.mem_filter, Finset.mem_univ, true_and,
      Matrix.trace_fin_two, Matrix.det_fin_two] at hB
    fin_cases i <;> fin_cases j <;> simp
    · have hy : B.1 0 1 ≠ 0 := by
        intro hy0; apply hc₀ (B.1 0 0)
        have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
        rw [hy0, zero_mul, sub_zero, h11] at hB; linear_combination -hB.2
      have h11 : B.1 1 1 = 1 - B.1 0 0 := by linear_combination hB.1
      rw [h11] at hB
      field_simp [hy]; linear_combination hB.2
    · linear_combination -hB.1

omit [IsTotallyReal F] in
lemma obSum_split (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (hu : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {a₁ a₂ : New.ResField v₀} (hne : a₁ ≠ a₂) :
    obSum v₀ u c₀ !![a₁, 0; 0, a₂] = 0 := by
  rw [obSum, Fintype.sum_equiv (obGL2ProdEquiv v₀ c₀ hc₀).symm _
    (fun p : New.ResField v₀ × (New.ResField v₀)ˣ ↦
      ((u ((a₁ - a₂) * p.1 + a₂)).toMul : ℂ)⁻¹) fun B ↦ by
    have hB : B = obGL2ProdEquiv v₀ c₀ hc₀ ((obGL2ProdEquiv v₀ c₀ hc₀).symm B) :=
      ((obGL2ProdEquiv v₀ c₀ hc₀).apply_symm_apply B).symm
    conv_lhs => rw [hB]
    congr 2
    simp only [obGL2ProdEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.isValue,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : New.ResField v₀,
      (∑ _y : (New.ResField v₀)ˣ, ((u ((a₁ - a₂) * x + a₂)).toMul : ℂ)⁻¹) =
      ((v₀.q - 1 : ℕ) : ℂ) * ((u a₂).toMul : ℂ)⁻¹ *
        ((u (-((a₁ - a₂) * x))).toMul : ℂ) := fun x ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, ← Nat.card_eq_fintype_card,
      New.card_ResField, nsmul_eq_mul, map_add, toMul_add, Units.val_mul, _root_.mul_inv,
      show (((u ((a₁ - a₂) * x)).toMul : ℂ)⁻¹) = ((u (-((a₁ - a₂) * x))).toMul : ℂ) from by
        simp [map_neg, toMul_neg]]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  have hsum0 : (∑ x : New.ResField v₀, ((u (-((a₁ - a₂) * x))).toMul : ℂ)) = 0 := by
    have heq : (∑ x : New.ResField v₀, ((u (-((a₁ - a₂) * x))).toMul : ℂ)) =
        ∑ x : New.ResField v₀, ((u (-(a₁ - a₂) * x)).toMul : ℂ) := by
      refine Finset.sum_congr rfl fun x _ ↦ by rw [neg_mul]
    rw [heq]
    exact sum_addChar_mul_eq_zero v₀ u hu (neg_ne_zero.mpr (sub_ne_zero.mpr hne))
  rw [hsum0, mul_zero]

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
