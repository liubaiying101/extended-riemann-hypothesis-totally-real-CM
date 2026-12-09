module

public import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke

/-!
# Local Split-Matrix Isomorphism `carayolSplitMatIso`

Base-changes a local quaternion splitting `φ : D_{w.below F} ≃ₐ M₂(LocField (w.below F))` to a
`LocField w`-algebra isomorphism `carayolLocalAlg D E_d w ≃ₐ M₂(LocField w)` compatible with
`carayolLocalQuatIncl`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Base-change a local matrix splitting `φ : D_{w.below F} ≃ₐ M₂(LocField (w.below F))` to a
`LocField w`-algebra isomorphism `B_w ≃ₐ M₂(LocField w)`. -/
def carayolSplitMatIso {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d))
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    carayolLocalAlg D (cmCompositum F d) w ≃ₐ[New.LocField w]
      Matrix (Fin 2) (Fin 2) (New.LocField w) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := carayolLocFieldIncl d w
  let ψ : D.atFinPlace v →+* Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    (RingHom.mapMatrix ι).comp φ.toRingHom
  let qI : D.atFinPlace v := ⟨0, 1, 0, 0⟩
  let qJ : D.atFinPlace v := ⟨0, 0, 1, 0⟩
  let qK : D.atFinPlace v := ⟨0, 0, 0, 1⟩
  let mI := ψ qI; let mJ := ψ qJ; let mK := ψ qK
  let c₁ : New.LocField w := ((New.evalAt w).comp
    ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
      (algebraMap F (cmCompositum F d)))) D.a
  let c₃ : New.LocField w := ((New.evalAt w).comp
    ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
      (algebraMap F (cmCompositum F d)))) D.b
  have hψ_alg (t : New.LocField v) : ψ (algebraMap (New.LocField v) (D.atFinPlace v) t) =
      ι t • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
    change ((φ (algebraMap (New.LocField v) (D.atFinPlace v) t)).map ι) = _
    rw [φ.commutes]
    ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.algebraMap_eq_diagonal]
  have hψ_c₁ : ψ (algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap F (New.LocField v) D.a)) =
      c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
    rw [hψ_alg]; congr 1; exact carayolLocFieldIncl_algebraMap d w D.a
  have hψ_c₃ : ψ (algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap F (New.LocField v) D.b)) =
      c₃ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
    rw [hψ_alg]; congr 1; exact carayolLocFieldIncl_algebraMap d w D.b
  have hmII : mI * mI = c₁ • 1 := by
    rw [← map_mul]; convert hψ_c₁ using 2; ext <;> simp [qI, Algebra.algebraMap_eq_smul_one]
  have hmJJ : mJ * mJ = c₃ • 1 := by
    rw [← map_mul]; convert hψ_c₃ using 2; ext <;> simp [qJ, Algebra.algebraMap_eq_smul_one]
  have hmIJ : mI * mJ = mK := by
    rw [← map_mul]; congr 1; ext <;> simp [qI, qJ, qK]
  have hmJI : mJ * mI = -mK := by
    rw [← map_mul, ← map_neg]; congr 1; ext <;> simp [qI, qJ, qK]
  have hmIK : mI * mK = c₁ • mJ := by
    rw [← hmIJ, ← mul_assoc, hmII, smul_mul_assoc, one_mul]
  have hmKI : mK * mI = -(c₁ • mJ) := by
    rw [← hmIJ, mul_assoc, hmJI, mul_neg, hmIK]
  have hmJK : mJ * mK = -(c₃ • mI) := by
    rw [← hmIJ, ← mul_assoc, hmJI, neg_mul, ← hmIJ, mul_assoc, hmJJ, mul_smul_comm, mul_one]
  have hmKJ : mK * mJ = c₃ • mI := by
    rw [← hmIJ, mul_assoc, hmJJ, mul_smul_comm, mul_one]
  have hmKK : mK * mK = -(c₁ * c₃) • 1 := by
    rw [← hmIJ, mul_assoc, ← mul_assoc mJ, hmJI, neg_mul, hmKJ, mul_neg, mul_smul_comm, hmII,
      smul_smul, neg_smul, mul_comm c₃ c₁]
  let toF (x : carayolLocalAlg D (cmCompositum F d) w) : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    x.re • 1 + x.imI • mI + x.imJ • mJ + x.imK • mK
  have hto_incl (q : D.atFinPlace v) : toF (carayolLocalQuatIncl D d w q) = ψ q := by
    have hq : q = algebraMap (New.LocField v) (D.atFinPlace v) q.re +
        algebraMap (New.LocField v) (D.atFinPlace v) q.imI * qI +
        algebraMap (New.LocField v) (D.atFinPlace v) q.imJ * qJ +
        algebraMap (New.LocField v) (D.atFinPlace v) q.imK * qK := by
      ext <;> simp [qI, qJ, qK, Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [hq]
    simp only [map_add, map_mul, hψ_alg, smul_mul_assoc, one_mul, toF, carayolLocalQuatIncl]
    rfl
  let E_mat (p q : Fin 2) : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    Matrix.of fun r c ↦ if r = p ∧ c = q then 1 else 0
  let invF (M : Matrix (Fin 2) (Fin 2) (New.LocField w)) : carayolLocalAlg D (cmCompositum F d) w :=
    ∑ p : Fin 2, ∑ q : Fin 2, (M p q) • carayolLocalQuatIncl D d w (φ.symm (E_mat p q))
  have hto_add (x y) : toF (x + y) = toF x + toF y := by
    simp only [toF, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add, add_smul]
    abel
  have hto_smul (a : New.LocField w) (x) : toF (a • x) = a • toF x := by
    simp only [toF, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_add, smul_smul, smul_eq_mul]
  have hto_mul (x y) : toF (x * y) = toF x * toF y := by
    simp only [toF, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hmII, hmIJ, hmIK, hmJI, hmJJ, hmJK, hmKI, hmKJ, hmKK, smul_neg, smul_smul]
    ext p q
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    dsimp only [c₁, c₃]
    ring_nf
  have hright (M) : toF (invF M) = M := by
    have hsum : ∀ (s : Finset (Fin 2)) (f : Fin 2 → carayolLocalAlg D (cmCompositum F d) w),
        toF (∑ p ∈ s, f p) = ∑ p ∈ s, toF (f p) := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [toF]
      | cons a s ha ih => rw [Finset.sum_cons, hto_add, ih, Finset.sum_cons]
    simp only [invF, hsum, hto_smul, hto_incl]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [ψ, E_mat, Fin.sum_univ_two, Matrix.sum_apply, Matrix.map_apply]
  have hleft_incl (q : D.atFinPlace v) : invF (ψ q) = carayolLocalQuatIncl D d w q := by
    have hM : φ q = ∑ p : Fin 2, ∑ r : Fin 2, (φ q p r) • E_mat p r := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E_mat, Fin.sum_univ_two]
    have hq : q = ∑ p : Fin 2, ∑ r : Fin 2, (φ q p r) • φ.symm (E_mat p r) := by
      simpa only [map_sum, map_smul, AlgEquiv.symm_apply_apply] using congrArg φ.symm hM
    conv_rhs => rw [hq]
    simp only [invF, map_sum, ψ, RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      · change ι (φ q p r) * ι _ = ι (φ q p r * _); rw [map_mul]
  have hleft (x) : invF (toF x) = x := by
    have hinv_add (M N) : invF (M + N) = invF M + invF N := by
      simp only [invF, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    have hinv_smul (a : New.LocField w) (M) : invF (a • M) = a • invF M := by
      simp only [invF, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
    have hOne : invF (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) = 1 := by
      rw [← map_one ψ, hleft_incl, map_one]
    have hI : invF mI = ⟨0, 1, 0, 0⟩ :=
      (hleft_incl qI).trans (QuaternionAlgebra.ext (map_zero _) (map_one _) (map_zero _) (map_zero _))
    have hJ : invF mJ = ⟨0, 0, 1, 0⟩ :=
      (hleft_incl qJ).trans (QuaternionAlgebra.ext (map_zero _) (map_zero _) (map_one _) (map_zero _))
    have hK : invF mK = ⟨0, 0, 0, 1⟩ :=
      (hleft_incl qK).trans (QuaternionAlgebra.ext (map_zero _) (map_zero _) (map_zero _) (map_one _))
    dsimp only [toF]
    rw [hinv_add, hinv_add, hinv_add, hinv_smul, hinv_smul, hinv_smul, hinv_smul, hOne, hI, hJ, hK]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change x.re * 1 + x.imI * 0 + x.imJ * 0 + x.imK * 0 = x.re; ring
    · change x.re * 0 + x.imI * 1 + x.imJ * 0 + x.imK * 0 = x.imI; ring
    · change x.re * 0 + x.imI * 0 + x.imJ * 1 + x.imK * 0 = x.imJ; ring
    · change x.re * 0 + x.imI * 0 + x.imJ * 0 + x.imK * 1 = x.imK; ring
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_mul' := hto_mul
      map_add' := hto_add
      commutes' := fun a ↦ by
        ext p q
        fin_cases p <;> fin_cases q <;>
          simp [toF, Algebra.algebraMap_eq_smul_one] }

theorem carayolSplitMatIso_localQuatIncl {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d))
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (q : D.atFinPlace (w.below F)) :
    carayolSplitMatIso d w φ (carayolLocalQuatIncl D d w q) =
      (φ q).map (carayolLocFieldIncl d w) := by
  let v := w.below F
  let qI : D.atFinPlace v := ⟨0, 1, 0, 0⟩
  let qJ : D.atFinPlace v := ⟨0, 0, 1, 0⟩
  let qK : D.atFinPlace v := ⟨0, 0, 0, 1⟩
  have hq : q = algebraMap (New.LocField v) (D.atFinPlace v) q.re +
      algebraMap (New.LocField v) (D.atFinPlace v) q.imI * qI +
      algebraMap (New.LocField v) (D.atFinPlace v) q.imJ * qJ +
      algebraMap (New.LocField v) (D.atFinPlace v) q.imK * qK := by
    ext <;> simp [qI, qJ, qK, Algebra.algebraMap_eq_smul_one]
  conv_rhs => rw [hq]
  change _ = ((RingHom.mapMatrix (carayolLocFieldIncl d w)).comp φ.toRingHom) _
  simp only [map_add, map_mul]
  have halg (t : New.LocField v) :
      ((RingHom.mapMatrix (carayolLocFieldIncl d w)).comp φ.toRingHom)
        (algebraMap (New.LocField v) (D.atFinPlace v) t) =
      carayolLocFieldIncl d w t • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
    change (φ (algebraMap (New.LocField v) (D.atFinPlace v) t)).map (carayolLocFieldIncl d w) = _
    rw [φ.commutes]
    ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.algebraMap_eq_diagonal]
  simp only [halg, smul_mul_assoc, one_mul]
  rfl

end Lib.HilbertGalois.Carayol
