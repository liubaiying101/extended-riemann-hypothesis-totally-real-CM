module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP11
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP23
public import Mathlib.Topology.Sheaves.Presheaf
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP20
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP22
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma split_vanish_depthM (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (γ : GL (Fin 2) (New.LocField v₀))
    (hsplit : ∃ r₁ r₂ : New.LocField v₀,
      (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
      (γ.det : New.LocField v₀) = r₁ * r₂)
    (hns : ¬ ∃ c : (New.LocField v₀)ˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c) :
    localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ = 0 := by
  let K := New.LocField v₀
  by_cases hdet1 : Valued.v (γ.det : K) ≠ 1
  · rw [localGL2SplitOrbitalFn]
    have hzero_term : (fun q : DoubleCoset.Quotient (Subgroup.centralizer {γ} : Set (GL (Fin 2) K))
          (K_tree v₀ : Set (GL (Fin 2) K)) ↦
        ((Nat.card (((Subgroup.centralizer {γ} ⊓ K_tree v₀ : Subgroup _) ⧸
            ((Subgroup.centralizer {γ} ⊓ K_tree v₀) ⊓
              (Subgroup.centralizer {γ} ⊓
                (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
              (Subgroup.centralizer {γ} ⊓ K_tree v₀))) : ℂ) /
          (Nat.card (((Subgroup.centralizer {γ} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
            ((Subgroup.centralizer {γ} ⊓ K_tree v₀) ⊓
              (Subgroup.centralizer {γ} ⊓
                (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
              (Subgroup.centralizer {γ} ⊓
                (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
          fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out)) = fun _ ↦ 0 := funext fun q ↦ by
      have hqdet : ((q.out⁻¹ * γ * q.out).det : K) = (γ.det : K) := by
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_right_comm, inv_mul_cancel₀ q.out.det.ne_zero, one_mul]
      have hnotin : q.out⁻¹ * γ * q.out ∉ H_GL2 v₀ m := fun hmem ↦ hdet1 <| by
        have hk := ((mem_localIntGL_iff_det v₀ _).mp (H_GL2_le_localIntGL v₀ m hmem)).2
        rwa [hqdet] at hk
      rw [show fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out) = 0 from by rw [fGL2, dite_eq_right hnotin],
        mul_zero]
    change ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {γ} : Set (GL (Fin 2) K))
        (K_tree v₀ : Set (GL (Fin 2) K)), _ = 0
    rw [hzero_term, tsum_zero]
  · push Not at hdet1
    obtain ⟨r₁, r₂, htr, hdet⟩ := hsplit
    have hr_ne0 : r₁ ≠ 0 ∧ r₂ ≠ 0 := by
      have hmul : r₁ * r₂ ≠ 0 := hdet ▸ γ.det.ne_zero
      exact mul_ne_zero_iff.mp hmul
    have hns' : ¬ ∃ c : K, γ.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 ↦ γ.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, hc, h0, zero_smul, Matrix.det_zero])
      exact hns ⟨Units.mk0 c hc0, Units.ext (by rw [hc]; refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.GeneralLinearGroup.scalar])⟩
    obtain ⟨P, hP⟩ := gl_conj_companion_local γ hns'
    have hCdet : IsUnit (!![(0 : K), -(γ.det : K); 1, γ.1.trace]).det := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, neg_mul, sub_neg_eq_add, zero_add, isUnit_iff_ne_zero, ne_eq]
      simp only [mul_one]
      exact γ.det.ne_zero
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![0, -(γ.det : K); 1, γ.1.trace] hCdet
    have hPC : P⁻¹ * γ * P = C := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      exact Units.ext hP.symm
    by_cases hne_r : r₁ ≠ r₂
    · let Q : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![-r₂, -r₁; 1, 1]
        (by rw [Matrix.det_fin_two]; simp; exact fun h ↦ hne_r (eq_of_sub_eq_zero (by linear_combination h)))
      let γ₁ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![r₁, 0; 0, r₂]
        (by simp [Matrix.det_fin_two, hr_ne0.1, hr_ne0.2])
      have hPQ : (P * Q)⁻¹ * γ * (P * Q) = γ₁ := by
        have hQC : Q⁻¹ * C * Q = γ₁ := by
          rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; rw [Units.val_mul, Units.val_mul]
          refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
            simp only [Q, C, γ₁, gl_mk''_val,
              Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, htr, hdet,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;> ring
        calc (P * Q)⁻¹ * γ * (P * Q) = Q⁻¹ * (P⁻¹ * γ * P) * Q := by group
          _ = Q⁻¹ * C * Q := by rw [hPC]
          _ = γ₁ := hQC
      obtain ⟨hz, hsum⟩ := split_vanish_diag v₀ m hm ω u hu hu_ne c₀ hc₀ hne_r hr_ne0.1 hr_ne0.2
        (hdet ▸ hdet1)
      have hz' : localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₁ = 0 := hz
      have hsum' : Summable fun q : DoubleCoset.Quotient (Subgroup.centralizer {γ₁} : Set _) (K_tree v₀ : Set _) ↦
          ((Nat.card (((Subgroup.centralizer {γ₁} ⊓ K_tree v₀ : Subgroup _) ⧸
              ((Subgroup.centralizer {γ₁} ⊓ K_tree v₀) ⊓
                (Subgroup.centralizer {γ₁} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
                (Subgroup.centralizer {γ₁} ⊓ K_tree v₀))) : ℂ) /
            (Nat.card (((Subgroup.centralizer {γ₁} ⊓
                (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
              ((Subgroup.centralizer {γ₁} ⊓ K_tree v₀) ⊓
                (Subgroup.centralizer {γ₁} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
                (Subgroup.centralizer {γ₁} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
            fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₁ * q.out) := hsum
      exact localGL2SplitOrbitalFn_conj v₀ m hm ω u hu c₀ hns (hPQ ▸ hz') (hPQ ▸ hsum')
    · push Not at hne_r; subst hne_r
      have hr1_v : Valued.v r₁ = 1 := by
        have hsq : Valued.v r₁ * Valued.v r₁ = 1 := by rw [← map_mul, ← hdet, hdet1]
        rcases lt_trichotomy (Valued.v r₁) 1 with hlt | heq | hgt
        · exfalso; have := mul_lt_mul'' hlt hlt zero_le zero_le; rw [mul_one] at this; exact this.ne hsq
        · exact heq
        · exfalso; have := mul_lt_mul'' hgt hgt zero_le zero_le; rw [mul_one] at this; exact this.ne' hsq
      let Q : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![-r₁, 1; 1, 0]
        (by simp [Matrix.det_fin_two])
      let D₁ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, 0; 0, r₁]
        (by simp [Matrix.det_fin_two, hr_ne0.1])
      let γ₂ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![r₁, r₁; 0, r₁]
        (by simp [Matrix.det_fin_two, hr_ne0.1])
      have hPQD : (P * Q * D₁)⁻¹ * γ * (P * Q * D₁) = γ₂ := by
        have hQC : (Q * D₁)⁻¹ * C * (Q * D₁) = γ₂ := by
          rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext
          simp only [Units.val_mul]
          refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
            simp only [Q, D₁, C, γ₂, gl_mk''_val,
              Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, htr, hdet,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;> ring
        calc (P * Q * D₁)⁻¹ * γ * (P * Q * D₁) = (Q * D₁)⁻¹ * (P⁻¹ * γ * P) * (Q * D₁) := by group
          _ = (Q * D₁)⁻¹ * C * (Q * D₁) := by rw [hPC]
          _ = γ₂ := hQC
      obtain ⟨hz, hsum⟩ := split_vanish_parab v₀ m hm ω u hu hu_ne c₀ hc₀ hr_ne0.1 hr1_v
      have hz' : localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₂ = 0 := hz
      have hsum' : Summable fun q : DoubleCoset.Quotient (Subgroup.centralizer {γ₂} : Set _) (K_tree v₀ : Set _) ↦
          ((Nat.card (((Subgroup.centralizer {γ₂} ⊓ K_tree v₀ : Subgroup _) ⧸
              ((Subgroup.centralizer {γ₂} ⊓ K_tree v₀) ⊓
                (Subgroup.centralizer {γ₂} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
                (Subgroup.centralizer {γ₂} ⊓ K_tree v₀))) : ℂ) /
            (Nat.card (((Subgroup.centralizer {γ₂} ⊓
                (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
              ((Subgroup.centralizer {γ₂} ⊓ K_tree v₀) ⊓
                (Subgroup.centralizer {γ₂} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
                (Subgroup.centralizer {γ₂} ⊓
                  (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
            fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₂ * q.out) := hsum
      exact localGL2SplitOrbitalFn_conj v₀ m hm ω u hu c₀ hns (hPQD ▸ hz') (hPQD ▸ hsum')

omit [IsTotallyReal F] in
lemma localGL2TreeOrbitalFn_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (P γ : GL (Fin 2) (New.LocField v₀)) :
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) (P⁻¹ * γ * P) =
      localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ := by
  let G := GL (Fin 2) (New.LocField v₀)
  let e : (G ⧸ K_tree v₀) ≃ (G ⧸ K_tree v₀) :=
    { toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (P * g)) fun a b hab ↦ by
        rw [QuotientGroup.eq]
        have hab' : a⁻¹ * b ∈ K_tree v₀ := QuotientGroup.leftRel_apply.mp hab
        simpa [mul_assoc] using hab'
      invFun := Quotient.lift (fun g ↦ QuotientGroup.mk (P⁻¹ * g)) fun a b hab ↦ by
        rw [QuotientGroup.eq]
        have hab' : a⁻¹ * b ∈ K_tree v₀ := QuotientGroup.leftRel_apply.mp hab
        simpa [mul_assoc] using hab'
      left_inv q := by
        induction q using Quotient.inductionOn' with | _ g =>
        change QuotientGroup.mk (P⁻¹ * (P * g)) = QuotientGroup.mk g
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      right_inv q := by
        induction q using Quotient.inductionOn' with | _ g =>
        change QuotientGroup.mk (P * (P⁻¹ * g)) = QuotientGroup.mk g
        rw [← mul_assoc, mul_inv_cancel, one_mul] }
  rw [localGL2TreeOrbitalFn, localGL2TreeOrbitalFn]
  have htsum : (∑' q : G ⧸ K_tree v₀, fGL2 v₀ m hm ω u hu c₀ ((e q).out⁻¹ * γ * (e q).out)) =
      ∑' q : G ⧸ K_tree v₀, fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (P⁻¹ * γ * P) * q.out) := by
    refine tsum_congr fun q ↦ ?_
    have hmk : QuotientGroup.mk (P * q.out) = e q := by
      conv_rhs => rw [← Quotient.out_eq' q]
      rfl
    have hk_mem : (P * q.out)⁻¹ * (e q).out ∈ K_tree v₀ :=
      QuotientGroup.eq.mp (hmk.trans (Quotient.out_eq' (e q)).symm)
    let k := (P * q.out)⁻¹ * (e q).out
    have hq_eq : (e q).out = P * q.out * k := by dsimp [k]; group
    have hconj : (e q).out⁻¹ * γ * (e q).out = k⁻¹ * (q.out⁻¹ * (P⁻¹ * γ * P) * q.out) * k := by
      rw [hq_eq]; group
    rw [hconj, fGL2_conj_K_tree v₀ m hm ω u hu c₀ hk_mem]
  exact ((Equiv.tsum_eq e (fun r ↦ fGL2 v₀ m hm ω u hu c₀ (r.out⁻¹ * γ * r.out))).symm.trans htsum).symm

omit [IsTotallyReal F] in
lemma localGL2TreeOrbitalFn_summable_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) (P γ : GL (Fin 2) (New.LocField v₀))
    (hsum : Summable fun q : GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀ ↦
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (P⁻¹ * γ * P) * q.out)) :
    Summable fun q : GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀ ↦
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out) := by
  let G := GL (Fin 2) (New.LocField v₀)
  let e : (G ⧸ K_tree v₀) ≃ (G ⧸ K_tree v₀) :=
    { toFun := Quotient.lift (fun g ↦ QuotientGroup.mk (P * g)) fun a b hab ↦ by
        rw [QuotientGroup.eq]
        have hab' : a⁻¹ * b ∈ K_tree v₀ := QuotientGroup.leftRel_apply.mp hab
        simpa [mul_assoc] using hab'
      invFun := Quotient.lift (fun g ↦ QuotientGroup.mk (P⁻¹ * g)) fun a b hab ↦ by
        rw [QuotientGroup.eq]
        have hab' : a⁻¹ * b ∈ K_tree v₀ := QuotientGroup.leftRel_apply.mp hab
        simpa [mul_assoc] using hab'
      left_inv q := by
        induction q using Quotient.inductionOn' with | _ g =>
        change QuotientGroup.mk (P⁻¹ * (P * g)) = QuotientGroup.mk g
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      right_inv q := by
        induction q using Quotient.inductionOn' with | _ g =>
        change QuotientGroup.mk (P * (P⁻¹ * g)) = QuotientGroup.mk g
        rw [← mul_assoc, mul_inv_cancel, one_mul] }
  refine (e.summable_iff (f := fun q : G ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out))).mp ?_
  have hfn : (fun q : G ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ ((e q).out⁻¹ * γ * (e q).out)) =
      (fun q : G ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (P⁻¹ * γ * P) * q.out)) := by
    ext q
    have hmk : QuotientGroup.mk (P * q.out) = e q := by
      conv_rhs => rw [← Quotient.out_eq' q]
      rfl
    have hk_mem : (P * q.out)⁻¹ * (e q).out ∈ K_tree v₀ :=
      QuotientGroup.eq.mp (hmk.trans (Quotient.out_eq' (e q)).symm)
    let k := (P * q.out)⁻¹ * (e q).out
    have hq_eq : (e q).out = P * q.out * k := by dsimp [k]; group
    rw [hq_eq, show (P * q.out * k)⁻¹ * γ * (P * q.out * k) =
      k⁻¹ * (q.out⁻¹ * (P⁻¹ * γ * P) * q.out) * k by group,
      fGL2_conj_K_tree v₀ m hm ω u hu c₀ hk_mem]
  change Summable (fun q : G ⧸ K_tree v₀ ↦ fGL2 v₀ m hm ω u hu c₀ ((e q).out⁻¹ * γ * (e q).out))
  rw [hfn]
  exact hsum

omit [IsTotallyReal F] in
lemma irred_quad_of_no_root {k : Type*} [Field k] {t n : k}
    (hno : ∀ x : k, x ^ 2 - t * x + n ≠ 0) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n : Polynomial k) := by
  let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n
  have hlt_deg : (Polynomial.C t * Polynomial.X - Polynomial.C n : Polynomial k).natDegree < 2 := by
    calc (Polynomial.C t * Polynomial.X - Polynomial.C n : Polynomial k).natDegree
        ≤ max (Polynomial.C t * Polynomial.X : Polynomial k).natDegree (Polynomial.C n).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max ((Polynomial.C t : Polynomial k).natDegree + Polynomial.X.natDegree) 0 := by
          gcongr
          · exact Polynomial.natDegree_mul_le
          · simp
      _ ≤ max (0 + 1) 0 := by simp
      _ < 2 := by decide
  have hP_deg : P.natDegree = 2 := by
    rw [show P = Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C n) by ring,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt_deg)]
    simp
  have hlt_d : (Polynomial.C t * Polynomial.X - Polynomial.C n : Polynomial k).degree <
      (Polynomial.X ^ 2 : Polynomial k).degree := by
    calc (Polynomial.C t * Polynomial.X - Polynomial.C n : Polynomial k).degree
        ≤ max (Polynomial.C t * Polynomial.X : Polynomial k).degree (Polynomial.C n).degree :=
          Polynomial.degree_sub_le _ _
      _ ≤ max ((Polynomial.C t : Polynomial k).degree + (Polynomial.X : Polynomial k).degree) 0 :=
          max_le_max (Polynomial.degree_mul_le _ _) Polynomial.degree_C_le
      _ ≤ max (0 + 1) 0 := max_le_max (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) le_rfl
      _ < 2 := by decide
      _ = (Polynomial.X ^ 2 : Polynomial k).degree := by simp
  have hP_monic : P.Monic := by
    rw [show P = Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C n) by ring]
    exact (Polynomial.monic_X_pow 2).sub_of_left hlt_d
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hP_deg] at h0; omega,
    fun p q hpq ↦ ?_⟩
  change P = p * q at hpq
  have hp0 : p ≠ 0 := fun h ↦ hP_monic.ne_zero (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h ↦ hP_monic.ne_zero (by rw [hpq, h, mul_zero])
  have hdeg : p.natDegree + q.natDegree = 2 := by
    rw [← hP_deg, hpq, Polynomial.natDegree_mul hp0 hq0]
  by_cases hpd : p.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hpd] at hp0 ⊢
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hp0 (by simp [h0]))
  · by_cases hqd : q.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd] at hq0 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hq0 (by simp [h0]))
    · have hpd1 : p.natDegree = 1 := by omega
      have hc1 : p.coeff 1 ≠ 0 := fun h0 ↦
        hp0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hpd1]; exact h0))
      have hpr : p.IsRoot (-p.coeff 0 / p.coeff 1) := by
        rw [Polynomial.IsRoot, Polynomial.eq_X_add_C_of_natDegree_le_one hpd1.le]
        simp; field_simp [hc1]; ring
      have hPr : P.IsRoot (-p.coeff 0 / p.coeff 1) := by
        rw [hpq, Polynomial.IsRoot, Polynomial.eval_mul, hpr.eq_zero, zero_mul]
      simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hPr
      exact absurd hPr (hno _)

omit [IsTotallyReal F] in
lemma card_locInt_quot_ker {v₀ : New.FinPlace F} [Fintype (New.ResField v₀)]
    {h r : ℕ} (hle : h ≤ r) :
    let q_hom : (New.LocInt v₀ ⧸ locIntPowAdd v₀ r) →+ (New.LocInt v₀ ⧸ locIntPowAdd v₀ h) :=
      QuotientAddGroup.map (locIntPowAdd v₀ r) (locIntPowAdd v₀ h) (AddMonoidHom.id _)
        fun _ hx ↦ le_trans hx (WithZero.exp_le_exp.mpr (by omega))
    Nat.card q_hom.ker = v₀.q ^ (r - h) := by
  intro q_hom
  let _ : Finite (New.LocInt v₀ ⧸ locIntPowAdd v₀ r) := locInt_quot_pow_finite v₀ r
  let _ : Finite (New.LocInt v₀ ⧸ locIntPowAdd v₀ h) := locInt_quot_pow_finite v₀ h
  have hsurj : Function.Surjective q_hom := fun y ↦ by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  have hcard_idx : Nat.card ((New.LocInt v₀ ⧸ locIntPowAdd v₀ r) ⧸ q_hom.ker) = v₀.q ^ h := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q_hom hsurj).toEquiv,
      card_locInt_quot_pow v₀ h]
  have h_idx : q_hom.ker.index = v₀.q ^ h := by
    rw [AddSubgroup.index_eq_card]; exact hcard_idx
  have hmul := AddSubgroup.card_mul_index q_hom.ker
  rw [h_idx, card_locInt_quot_pow v₀ r] at hmul
  have hpow : v₀.q ^ r = v₀.q ^ (r - h) * v₀.q ^ h := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos v₀.q_pos h) hmul

omit [IsTotallyReal F] in
noncomputable def treeVert (v₀ : New.FinPlace F) (s : ℤ) (x : New.LocField v₀) :
    GL (Fin 2) (New.LocField v₀) :=
  Matrix.GeneralLinearGroup.mk'' !![(New.uniformizer v₀ : New.LocField v₀) ^ s, -x; 0, 1]
    (by
      have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
        Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
      simp [Matrix.det_fin_two, zpow_ne_zero s hϖ_ne])

omit [IsTotallyReal F] in
lemma treeVert_inv (v₀ : New.FinPlace F) (s : ℤ) (x : New.LocField v₀) :
    (treeVert v₀ s x)⁻¹ =
      Matrix.GeneralLinearGroup.mk''
        !![(New.uniformizer v₀ : New.LocField v₀) ^ (-s),
          (New.uniformizer v₀ : New.LocField v₀) ^ (-s) * x; 0, 1]
        (by
          have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
            Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
          simp [Matrix.det_fin_two, zpow_ne_zero _ hϖ_ne]) := by
  have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul]
  refine mat_fin2_ext ?_ ?_ ?_ ?_
  · simp only [treeVert, gl_mk''_val, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero]
    rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero]; rfl
  · simp only [treeVert, gl_mk''_val, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, Fin.reduceEq, ↓reduceIte]
    calc (New.uniformizer v₀ : New.LocField v₀) ^ s * ((New.uniformizer v₀ : New.LocField v₀) ^ (-s) * x) + -x
        = ((New.uniformizer v₀ : New.LocField v₀) ^ s * (New.uniformizer v₀ : New.LocField v₀) ^ (-s)) * x - x := by ring
      _ = 1 * x - x := by rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero]
      _ = 0 := by ring
  · simp [treeVert, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [treeVert, Matrix.mul_apply, Fin.sum_univ_two]

end OrbitalMatching

end Lib.HilbertGalois.LDM
