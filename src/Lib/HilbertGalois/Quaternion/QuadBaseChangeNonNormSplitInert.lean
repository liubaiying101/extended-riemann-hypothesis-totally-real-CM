module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormInert
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormSplitInertAux
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Inert Split Non-Norm Orbital Vanishing

Proves `local_orbital_inert_split_nonNorm`: at an inert place `w` over `v`, if a regular split
element `δ ∈ GL₂(F_v)` has eigenvalues `αu, βu` that are both non-norms (`localQuadChar = -1`),
then the local orbital integral of `localConvPow v K_v (localInertBaseFn v) n` vanishes on `δ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

private lemma scalar_comm_gl2 {K : Type} [Field K] (a : Kˣ) (g : GL (Fin 2) K) :
    g * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a * g := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

private lemma tsum_finset_sum_eq {α : Type*} (s : Finset ℕ) (f : ℕ → α → ℂ)
    (hf : ∀ j ∈ s, Summable (f j)) :
    (∑' x, ∑ j ∈ s, f j x) = ∑ j ∈ s, ∑' x, f j x := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf1 : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hf2 : Summable (fun x ↦ ∑ j ∈ s, f j x) :=
      summable_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [hf1.tsum_add hf2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
private lemma split_v_odd_orbital_side {F : Type} [Field F] [NumberField F] (v : New.FinPlace F)
    (m : ℕ) (δ g₀ : GL (Fin 2) (New.LocField v)) (αu βu : (New.LocField v)ˣ) (a₀ b₀ : ℤ)
    (hne : αu.1 ≠ βu.1)
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (hg₀ : g₀⁻¹ * δ * g₀ = QBCI.diagGL2 αu βu)
    (hvα : Valued.v αu.1 = WithZero.exp (-(2 * a₀ + 1)))
    (hvβ : Valued.v βu.1 = WithZero.exp (-(2 * b₀ + 1)))
    (hsum : a₀ + b₀ + 1 = (m : ℤ))
    (hdet_eq : Valued.v (αu.1 * βu.1) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      QBCI.J_fn v m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      QBCI.J_fn v m (q.out⁻¹ * δ * q.out)) = 0 := by
  intro K_v Z_δ
  let δ' := g₀⁻¹ * δ * g₀
  let Z_δ' : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ'}
  have hZδ'_eq : Z_δ' = QBCI.diagSubgroup (New.LocField v) := by
    change Subgroup.centralizer {δ'} = _
    rw [show δ' = QBCI.diagGL2 αu βu from hg₀]
    exact QBCI.centralizer_diagGL2 (fun h ↦ hne (congrArg Units.val h))
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  let Λ_v := QBCI.diagLattice ϖ_v
  let U_v := Z_δ' ⊓ K_v
  have hZδ'_closed : IsClosed (Z_δ' : Set (GL (Fin 2) (New.LocField v))) := by
    rw [hZδ'_eq]
    have heq : (QBCI.diagSubgroup (New.LocField v) : Set (GL (Fin 2) (New.LocField v))) =
        ((fun g : GL (Fin 2) (New.LocField v) ↦ g 0 1) ⁻¹' {0}) ∩
        ((fun g : GL (Fin 2) (New.LocField v) ↦ g 1 0) ⁻¹' {0}) := rfl
    rw [heq]
    have hcont (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v))))
    exact (isClosed_singleton.preimage (hcont 0 1)).inter (isClosed_singleton.preimage (hcont 1 0))
  have h_U_v_max : IsCompact (U_v : Set (GL (Fin 2) (New.LocField v))) ∧
      ∀ V : Subgroup (GL (Fin 2) (New.LocField v)),
        V ≤ Z_δ' → IsCompact (V : Set (GL (Fin 2) (New.LocField v))) → V ≤ U_v := by
    have hU_eq : U_v = QBCI.diagSubgroup (New.LocField v) ⊓ K_v := by simp only [U_v, hZδ'_eq]
    rw [hU_eq]
    exact ⟨(QBCI.diag_maxCompact_aux v).1,
      fun V hVZ hVcpt ↦ (QBCI.diag_maxCompact_aux v).2 V (hZδ'_eq ▸ hVZ) hVcpt⟩
  have hZδ'_comm : ∀ a ∈ Z_δ', ∀ b ∈ Z_δ', a * b = b * a := fun a ha b hb ↦
    QBCI.diagSubgroup_comm a (hZδ'_eq ▸ ha) b (hZδ'_eq ▸ hb)
  have hΛv_le : Λ_v ≤ Z_δ' := by rw [hZδ'_eq]; exact QBCI.diagLattice_le_diagSubgroup ϖ_v
  have hΛvU : ∀ z ∈ Z_δ', ∃ l ∈ Λ_v, ∃ u ∈ U_v, z = l * u := fun z hz ↦ by
    obtain ⟨l, hl, u, hu, rfl⟩ := QBCI.diagLattice_mul_U v ϖ_v hϖ_v z (hZδ'_eq ▸ hz)
    exact ⟨l, hl, u, ⟨hZδ'_eq ▸ hu.1, hu.2⟩, rfl⟩
  have hΛvU_disj : ∀ x, x ∈ Λ_v → x ∈ U_v → x = 1 := fun x hxΛ hxU ↦
    QBCI.diagLattice_disj_U v ϖ_v hϖ_v x hxΛ ⟨hZδ'_eq ▸ hxU.1, hxU.2⟩
  let f_v (g : GL (Fin 2) (New.LocField v)) : ℂ := QBCI.J_fn v m (g⁻¹ * δ' * g)
  have hf_v_inv : ∀ a b : GL (Fin 2) (New.LocField v),
      DoubleCoset.mk Z_δ' K_v a = DoubleCoset.mk Z_δ' K_v b → f_v a = f_v b := by
    intro a b hab
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hz' : δ' * z = z * δ' := (Subgroup.mem_centralizer_iff.mp hz) δ' rfl
    have heq : (z * a * k)⁻¹ * δ' * (z * a * k) = k⁻¹ * (a⁻¹ * δ' * a) * k := by
      calc (z * a * k)⁻¹ * δ' * (z * a * k) = k⁻¹ * a⁻¹ * (z⁻¹ * (δ' * z)) * a * k := by
            simp only [mul_inv_rev, mul_assoc]
        _ = k⁻¹ * a⁻¹ * (z⁻¹ * (z * δ')) * a * k := by rw [hz']
        _ = k⁻¹ * (a⁻¹ * δ' * a) * k := by group
    dsimp only [f_v]; rw [heq, QBCI.J_fn_biInv v m (K_v.inv_mem hk) hk]
  have h_O_eval := split_O_odd_diag_eval v m αu βu a₀ b₀ hne hvα hvβ hsum hdet_eq
  have hfv_eq (x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _)) :
      f_v x.out = QBCI.J_fn v m (x.out⁻¹ * QBCI.diagGL2 αu βu * x.out) := by
    dsimp only [f_v]; rw [show δ' = QBCI.diagGL2 αu βu from hg₀]
  have hv_fin : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0}.Finite := by
    have hset : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0} =
        {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) |
          QBCI.J_fn v m (x.out⁻¹ * QBCI.diagGL2 αu βu * x.out) ≠ 0} := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hfv_eq x]
    rw [hset]; exact h_O_eval.1
  have hv_sum : (∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out) = 0 :=
    (tsum_congr hfv_eq).trans h_O_eval.2
  have hO_eq : (∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      f_v q.out) = ∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out :=
    QBCI.tsum_doubleCoset_commensIndex_eq Z_δ' K_v U_v Λ_v hZδ'_comm hZδ'_closed
      inf_le_left h_U_v_max.1 h_U_v_max.2 hΛv_le hΛvU hΛvU_disj
      (New.isOpen_localIntGL (n := Fin 2) v) (New.isCompact_localIntGL (n := Fin 2) v)
      f_v hf_v_inv hv_fin
  have h_summ_v' : Summable (fun q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      QBCI.J_fn v m (q.out⁻¹ * δ' * q.out)) :=
    QBCI.summable_of_doubleCoset_finite Z_δ' Λ_v K_v hΛv_le f_v hf_v_inv hv_fin
  refine ⟨QBCI.conj_O_summable v δ g₀ hreg (QBCI.J_fn v m)
      (fun _ hu _ hk g ↦ QBCI.J_fn_biInv v m hu hk g) h_summ_v', ?_⟩
  have h_eq_v : (∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      QBCI.J_fn v m (q.out⁻¹ * δ' * q.out)) =
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        QBCI.J_fn v m (q.out⁻¹ * δ * q.out) :=
    QBCI.conj_O_eq v δ g₀ hreg (QBCI.J_fn v m) (fun _ hu _ hk g ↦ QBCI.J_fn_biInv v m hu hk g)
  exact h_eq_v.symm.trans (hO_eq.trans hv_sum)

/-- At an inert place `w` over `v`, if a regular split element `δ ∈ GL₂(F_v)` has eigenvalues
`αu, βu` with `localQuadChar = -1` for both, then the orbital integral of
`localConvPow v K_v (localInertBaseFn v) n` vanishes on `δ`. -/
theorem local_orbital_inert_split_nonNorm {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (δ g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (αu βu : (New.LocField (w.below F))ˣ)
    (hne : αu.1 ≠ βu.1)
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hg₀ : g₀⁻¹ * δ * g₀ = QBCI.diagGL2 αu βu)
    (hα : localQuadChar F d w hwσ αu = -1)
    (hβ : localQuadChar F d w hwσ βu = -1) (n : ℕ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow v K_v (localInertBaseFn v) n (q.out⁻¹ * δ * q.out)) = 0 := by
  intro v K_v Z_δ
  have hdet_v : Valued.v (δ.det : New.LocField v) = Valued.v (αu.1 * βu.1) := by
    have h : (g₀⁻¹ * δ * g₀).det = δ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
    rw [← h, hg₀]
    change Valued.v ((QBCI.diagGL2 αu βu).1.det) = _
    simp [QBCI.diagGL2_val, Matrix.det_diagonal]
  by_cases h_det_ok : Valued.v (δ.det : New.LocField v) = WithZero.exp (-((2 * n : ℕ) : ℤ))
  · obtain ⟨a₀, hvα⟩ := val_odd_of_localQuadChar_neg_one hd hd8 h2 hσ hwσ hinert αu hα
    obtain ⟨b₀, hvβ⟩ := val_odd_of_localQuadChar_neg_one hd hd8 h2 hσ hwσ hinert βu hβ
    have hdet_eq : Valued.v (αu.1 * βu.1) = WithZero.exp (-((2 * n : ℕ) : ℤ)) :=
      hdet_v.symm.trans h_det_ok
    have hsum : a₀ + b₀ + 1 = (n : ℤ) := by
      have hexp : WithZero.exp (-((2 * a₀ + 1) + (2 * b₀ + 1))) = WithZero.exp (-((2 * n : ℕ) : ℤ)) := by
        rw [← hdet_eq, map_mul, hvα, hvβ, ← WithZero.exp_add]
        congr 1; omega
      have hlog := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hexp)
      simp only [toAdd_ofAdd] at hlog
      omega
    have h_exp : ∀ q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          localConvPow v K_v (localInertBaseFn v) n (q.out⁻¹ * δ * q.out) =
        ∑ j ∈ Finset.range (n / 2 + 1), QBCI.inertHeckeCoeff v.q n j *
          (commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            QBCI.J_fn v (n - 2 * j)
              (q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * δ) *
                q.out)) := fun q ↦ by
      rw [QBCI.localConvPow_inertBaseFn_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs_comm : q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j)) =
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j)) * q.out⁻¹ := by
        rw [← map_inv, ← map_pow]; exact scalar_comm_gl2 _ _
      rw [show q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * δ) *
          q.out = (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) *
            (q.out⁻¹ * δ * q.out) by
        calc q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * δ) * q.out
            = (q.out⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j)) * δ * q.out := by group
          _ = ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * q.out⁻¹) * δ * q.out := by rw [hs_comm]
          _ = _ := by group]
      ring
    simp_rw [h_exp]
    have h_term (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) :
        Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
          QBCI.inertHeckeCoeff v.q n j *
            (commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
              QBCI.J_fn v (n - 2 * j)
                (q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * δ) *
                  q.out))) ∧
        (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          QBCI.inertHeckeCoeff v.q n j *
            (commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
              QBCI.J_fn v (n - 2 * j)
                (q.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j) * δ) *
                  q.out))) = 0 := by
      have hj_le : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
      let s_j := (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ (2 * j)
      let δ_j := s_j * δ
      let α_j : (New.LocField v)ˣ := (New.uniformizer v)⁻¹ ^ (2 * j) * αu
      let β_j : (New.LocField v)ˣ := (New.uniformizer v)⁻¹ ^ (2 * j) * βu
      have hs_eq : s_j = Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j)) := by
        dsimp only [s_j]; rw [← map_inv, ← map_pow]
      have hne_j : α_j.1 ≠ β_j.1 := fun h ↦ hne (by
        have h' : ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) * αu.1 =
            ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) * βu.1 := by simpa [α_j, β_j] using h
        exact mul_left_cancel₀ (pow_ne_zero _ (New.uniformizer v)⁻¹.ne_zero) h')
      have hreg_j : δ_j.1.trace ^ 2 ≠ 4 * (δ_j.det : New.LocField v) := by
        have htr_j : δ_j.1.trace = ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) * δ.1.trace := by
          have hs_mat : s_j.1 = Matrix.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) := by
            rw [hs_eq]; rfl
          dsimp only [δ_j]; rw [Units.val_mul, hs_mat, Matrix.trace_fin_two]
          simp [Matrix.trace_fin_two]; ring
        have hdet_j : (δ_j.det : New.LocField v) =
            ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) ^ 2 * (δ.det : New.LocField v) := by
          dsimp only [δ_j]; rw [hs_eq, map_mul, Units.val_mul]
          change (Matrix.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v)).det * _ = _
          rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, sq]
        intro heq; apply hreg; rw [htr_j, hdet_j, mul_pow] at heq
        exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero (2 * j) (New.uniformizer v)⁻¹.ne_zero))
          (by linear_combination heq)
      have hg₀_j : g₀⁻¹ * δ_j * g₀ = QBCI.diagGL2 α_j β_j := by
        have hcomm : g₀⁻¹ * s_j = s_j * g₀⁻¹ := by
          rw [hs_eq]; exact scalar_comm_gl2 _ _
        calc g₀⁻¹ * (s_j * δ) * g₀ = (g₀⁻¹ * s_j) * δ * g₀ := by group
          _ = s_j * (g₀⁻¹ * δ * g₀) := by rw [hcomm]; group
          _ = s_j * QBCI.diagGL2 αu βu := by rw [hg₀]
          _ = QBCI.diagGL2 α_j β_j := by
              have hs_mat : s_j.1 = Matrix.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ (2 * j) : New.LocField v) := by
                rw [hs_eq]; rfl
              apply Units.ext; refine Matrix.ext fun i k ↦ ?_
              rw [Units.val_mul, hs_mat]
              fin_cases i <;> fin_cases k <;> simp [QBCI.diagGL2_val, α_j, β_j]
      have hvα_j : Valued.v α_j.1 = WithZero.exp (-(2 * (a₀ - j) + 1)) := by
        simp only [α_j, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          map_mul, map_pow, map_inv₀, New.v_uniformizer v, hvα, ← WithZero.exp_neg, neg_neg,
          ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
        congr 1; omega
      have hvβ_j : Valued.v β_j.1 = WithZero.exp (-(2 * (b₀ - j) + 1)) := by
        simp only [β_j, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          map_mul, map_pow, map_inv₀, New.v_uniformizer v, hvβ, ← WithZero.exp_neg, neg_neg,
          ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
        congr 1; omega
      have hdet_j : Valued.v (α_j.1 * β_j.1) = WithZero.exp (-((2 * (n - 2 * j) : ℕ) : ℤ)) := by
        rw [map_mul, hvα_j, hvβ_j, ← WithZero.exp_add]; congr 1; omega
      have h_Z_eq : Subgroup.centralizer {δ_j} = Z_δ := by
        ext x; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Z_δ]
        have hcomm : x * s_j = s_j * x := by
          rw [hs_eq]; exact scalar_comm_gl2 _ _
        constructor <;> intro h
        · exact mul_left_cancel (by
            calc s_j * (δ * x) = (s_j * δ) * x := by group
              _ = x * (s_j * δ) := h
              _ = (x * s_j) * δ := by group
              _ = (s_j * x) * δ := by rw [hcomm]
              _ = s_j * (x * δ) := by group)
        · calc (s_j * δ) * x = s_j * (δ * x) := by group
            _ = s_j * (x * δ) := by rw [h]
            _ = (s_j * x) * δ := by group
            _ = (x * s_j) * δ := by rw [← hcomm]
            _ = x * (s_j * δ) := by group
      have h_orb_j := split_v_odd_orbital_side v (n - 2 * j) δ_j g₀ α_j β_j (a₀ - j) (b₀ - j)
        hne_j hreg_j hg₀_j hvα_j hvβ_j (by omega) hdet_j
      have h_aux : ∀ (Z : Subgroup (GL (Fin 2) (New.LocField v))),
          Subgroup.centralizer {δ_j} = Z →
          Summable (fun q : DoubleCoset.Quotient (Z : Set _) (K_v : Set _) ↦
            QBCI.inertHeckeCoeff v.q n j *
              (commensIndex (maxCompactSubgroup Z) (Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
                QBCI.J_fn v (n - 2 * j) (q.out⁻¹ * δ_j * q.out))) ∧
          (∑' q : DoubleCoset.Quotient (Z : Set _) (K_v : Set _),
            QBCI.inertHeckeCoeff v.q n j *
              (commensIndex (maxCompactSubgroup Z) (Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
                QBCI.J_fn v (n - 2 * j) (q.out⁻¹ * δ_j * q.out))) = 0 := by
        rintro Z rfl
        exact ⟨h_orb_j.1.mul_left _, by rw [tsum_mul_left, h_orb_j.2, mul_zero]⟩
      exact h_aux Z_δ h_Z_eq
    rw [tsum_finset_sum_eq _ _ fun j hj ↦ (h_term j hj).1,
      Finset.sum_eq_zero fun j hj ↦ (h_term j hj).2]
  · have hzero (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) :
        localConvPow v K_v (localInertBaseFn v) n (q.out⁻¹ * δ * q.out) = 0 := by
      by_contra hne0
      have hv_conj := v_det_localConvPow_inert v n (q.out⁻¹ * δ * q.out) hne0
      have hdet_c : (q.out⁻¹ * δ * q.out).det = δ.det := by
        rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
      rw [hdet_c] at hv_conj
      exact h_det_ok hv_conj
    simp_rw [hzero, mul_zero, tsum_zero]

end Lib.HilbertGalois.QBCNN
