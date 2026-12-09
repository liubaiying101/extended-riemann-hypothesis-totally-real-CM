module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP19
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
lemma gl_conj_companion_local {K : Type*} [Field K] (M : GL (Fin 2) K)
    (hns : ¬ ∃ c : K, (M : Matrix (Fin 2) (Fin 2) K) = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∃ P : GL (Fin 2) K,
      P.val * !![0, -(M.det : K); 1, Matrix.trace (M : Matrix (Fin 2) (Fin 2) K)] =
        M.val * P.val := by
  let A : Matrix (Fin 2) (Fin 2) K := M.val
  have hmk (x y : K) (hdet : (!![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]).det ≠ 0) :
      ∃ Q : GL (Fin 2) K,
        Q.val * !![0, -(M.det : K); 1, Matrix.trace A] = A * Q.val :=
    ⟨Matrix.GeneralLinearGroup.mk'' _ (isUnit_iff_ne_zero.mpr hdet),
      companion_conj_of_vec_local A x y⟩
  by_cases hc : A 1 0 ≠ 0
  · exact hmk 1 0 (by simp [Matrix.det_fin_two, hc])
  · push Not at hc
    by_cases hb : A 0 1 ≠ 0
    · exact hmk 0 1 (by simp [Matrix.det_fin_two, hb])
    · push Not at hb
      have had : A 0 0 ≠ A 1 1 := fun heq ↦ hns ⟨A 0 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, hb, hc, heq]⟩
      exact hmk 1 1 (by simp [Matrix.det_fin_two, hb, hc, sub_ne_zero.mpr had.symm])

omit [IsTotallyReal F] in
lemma centralizer_companion_eq {K : Type*} [CommRing K] {d t : K}
    (M : Matrix (Fin 2) (Fin 2) K)
    (hcom : M * !![0, -d; 1, t] = !![0, -d; 1, t] * M) :
    M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) + M 1 0 • !![0, -d; 1, t] := by
  have h00 := congrFun (congrFun hcom 0) 0
  have h10 := congrFun (congrFun hcom 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h10
  have h01 : M 0 1 = -d * M 1 0 := by linear_combination h00
  have h11 : M 1 1 = M 0 0 + t * M 1 0 := by linear_combination h10
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11, mul_comm]

omit [IsTotallyReal F] in
lemma centralizer_comm_of_non_scalar {K : Type*} [Field K] (γ : GL (Fin 2) K)
    (hns : ¬ ∃ c : Kˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    {a b : GL (Fin 2) K} (ha : a ∈ Subgroup.centralizer {γ}) (hb : b ∈ Subgroup.centralizer {γ}) :
    a * b = b * a := by
  have hns' : ¬ ∃ c : K, γ.1 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ γ.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, hc, h0, zero_smul, Matrix.det_zero])
    exact hns ⟨Units.mk0 c hc0, Units.ext (by rw [hc]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar])⟩
  obtain ⟨P, hP⟩ := gl_conj_companion_local γ hns'
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -(γ.det : K); 1, γ.1.trace]
  have hγC : P.inv * γ.1 * P.1 = C := by
    rw [Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
  have ha' : (P.inv * a.1 * P.1) * C = C * (P.inv * a.1 * P.1) := by
    have haγ : a.1 * γ.1 = γ.1 * a.1 := congrArg Units.val (Subgroup.mem_centralizer_iff.mp ha γ rfl).symm
    calc (P.inv * a.1 * P.1) * C
        = (P.inv * a.1 * P.1) * (P.inv * γ.1 * P.1) := by rw [hγC]
      _ = P.inv * (a.1 * (P.1 * P.inv) * γ.1) * P.1 := by simp only [Matrix.mul_assoc]
      _ = P.inv * (a.1 * γ.1) * P.1 := by rw [P.val_inv, Matrix.mul_one]
      _ = P.inv * (γ.1 * a.1) * P.1 := by rw [haγ]
      _ = P.inv * (γ.1 * (P.1 * P.inv) * a.1) * P.1 := by rw [P.val_inv, Matrix.mul_one]
      _ = (P.inv * γ.1 * P.1) * (P.inv * a.1 * P.1) := by simp only [Matrix.mul_assoc]
      _ = C * (P.inv * a.1 * P.1) := by rw [hγC]
  have hb' : (P.inv * b.1 * P.1) * C = C * (P.inv * b.1 * P.1) := by
    have hbγ : b.1 * γ.1 = γ.1 * b.1 := congrArg Units.val (Subgroup.mem_centralizer_iff.mp hb γ rfl).symm
    calc (P.inv * b.1 * P.1) * C
        = (P.inv * b.1 * P.1) * (P.inv * γ.1 * P.1) := by rw [hγC]
      _ = P.inv * (b.1 * (P.1 * P.inv) * γ.1) * P.1 := by simp only [Matrix.mul_assoc]
      _ = P.inv * (b.1 * γ.1) * P.1 := by rw [P.val_inv, Matrix.mul_one]
      _ = P.inv * (γ.1 * b.1) * P.1 := by rw [hbγ]
      _ = P.inv * (γ.1 * (P.1 * P.inv) * b.1) * P.1 := by rw [P.val_inv, Matrix.mul_one]
      _ = (P.inv * γ.1 * P.1) * (P.inv * b.1 * P.1) := by simp only [Matrix.mul_assoc]
      _ = C * (P.inv * b.1 * P.1) := by rw [hγC]
  have haC := centralizer_companion_eq _ ha'
  have hbC := centralizer_companion_eq _ hb'
  have hcommC : (P.inv * a.1 * P.1) * (P.inv * b.1 * P.1) = (P.inv * b.1 * P.1) * (P.inv * a.1 * P.1) := by
    conv_lhs => rw [haC, hbC]
    conv_rhs => rw [haC, hbC]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  apply Units.ext
  calc a.1 * b.1
      = (P.1 * P.inv) * a.1 * (P.1 * P.inv) * b.1 * (P.1 * P.inv) := by
          simp only [P.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = P.1 * ((P.inv * a.1 * P.1) * (P.inv * b.1 * P.1)) * P.inv := by simp only [Matrix.mul_assoc]
    _ = P.1 * ((P.inv * b.1 * P.1) * (P.inv * a.1 * P.1)) * P.inv := by rw [hcommC]
    _ = (P.1 * P.inv) * b.1 * (P.1 * P.inv) * a.1 * (P.1 * P.inv) := by simp only [Matrix.mul_assoc]
    _ = b.1 * a.1 := by simp only [P.val_inv, Matrix.one_mul, Matrix.mul_one]

omit [IsTotallyReal F] in
lemma localGL2SplitOrbitalFn_conj (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    {γ P : GL (Fin 2) (New.LocField v₀)}
    (hns : ¬ ∃ c : (New.LocField v₀)ˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    (hzero : localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) (P⁻¹ * γ * P) = 0)
    (hsum : Summable fun q : DoubleCoset.Quotient (Subgroup.centralizer {P⁻¹ * γ * P} : Set _)
        (K_tree v₀ : Set _) ↦
      ((Nat.card (((Subgroup.centralizer {P⁻¹ * γ * P} ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Subgroup.centralizer {P⁻¹ * γ * P} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {P⁻¹ * γ * P} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {P⁻¹ * γ * P} ⊓ K_tree v₀))) : ℂ) /
        (Nat.card (((Subgroup.centralizer {P⁻¹ * γ * P} ⊓
            (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
          ((Subgroup.centralizer {P⁻¹ * γ * P} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {P⁻¹ * γ * P} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {P⁻¹ * γ * P} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * (P⁻¹ * γ * P) * q.out)) :
    localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ = 0 := by
  let G := GL (Fin 2) (New.LocField v₀)
  let Z := Subgroup.centralizer {γ}
  let γ' := P⁻¹ * γ * P
  let Z' := Subgroup.centralizer {γ'}
  have hns' : ¬ ∃ c : (New.LocField v₀)ˣ, γ' = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rintro ⟨c, hc⟩
    apply hns ⟨c, ?_⟩
    have hconj : γ = P * γ' * P⁻¹ := by
      simp only [γ', mul_assoc, mul_inv_cancel_left]
      rw [mul_inv_cancel, mul_one]
    rw [hconj, hc]
    have hcomm := Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨c, rfl⟩) P
    calc P * Matrix.GeneralLinearGroup.scalar (Fin 2) c * P⁻¹
        = (P * Matrix.GeneralLinearGroup.scalar (Fin 2) c) * P⁻¹ := rfl
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * P) * P⁻¹ := by rw [hcomm]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by rw [mul_assoc, mul_inv_cancel, mul_one]
  have hZ_map : Z.map (MulAut.conj P⁻¹).toMonoidHom = Z' := by
    ext x
    simp only [Z, Z', γ', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y * γ = γ * y := hy.symm
      calc P⁻¹ * γ * P * (P⁻¹ * y * P⁻¹⁻¹)
          = P⁻¹ * (γ * (P * P⁻¹)) * y * P := by simp only [inv_inv, mul_assoc]
        _ = P⁻¹ * (γ * y) * P := by simp only [mul_inv_cancel, mul_one, mul_assoc]
        _ = P⁻¹ * (y * γ) * P := by rw [hy']
        _ = P⁻¹ * y * P⁻¹⁻¹ * (P⁻¹ * γ * P) := by
            simp only [inv_inv, mul_assoc, mul_inv_cancel_left]
    · intro hx
      refine ⟨P * x * P⁻¹, ?_, by simp only [inv_inv, mul_assoc, inv_mul_cancel_left]; rw [inv_mul_cancel, mul_one]⟩
      have hx' : x * (P⁻¹ * γ * P) = (P⁻¹ * γ * P) * x := hx.symm
      calc γ * (P * x * P⁻¹) = P * ((P⁻¹ * γ * P) * x) * P⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left]
        _ = P * (x * (P⁻¹ * γ * P)) * P⁻¹ := by rw [← hx']
        _ = P * x * P⁻¹ * γ := by
            simp only [mul_assoc]; rw [mul_inv_cancel, mul_one]
  let H (g : G) : Subgroup G := Z ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom
  let H' (g : G) : Subgroup G := Z' ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom
  have hH_dc : ∀ z ∈ Z, ∀ k ∈ K_tree v₀, ∀ g : G, H (z * g * k) = H g := by
    intro z hz k hk g
    ext x
    simp only [H, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, k * t * k⁻¹, ?_, ?_⟩
      · have hkm : (K_tree v₀).map (MulAut.conj k).toMonoidHom = K_tree v₀ := by
          ext w; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ (K_tree v₀).mul_mem ((K_tree v₀).mul_mem hk ha)
            ((K_tree v₀).inv_mem hk), fun hw ↦ ⟨k⁻¹ * w * k, (K_tree v₀).mul_mem
            ((K_tree v₀).mul_mem ((K_tree v₀).inv_mem hk) hw) hk, by group⟩⟩
        rw [← hkm]
        exact ⟨t, ht, rfl⟩
      · have hcomm : z * x = x * z := centralizer_comm_of_non_scalar γ hns hz hxZ
        calc g * (k * t * k⁻¹) * g⁻¹
            = z⁻¹ * (z * g * k * t * (z * g * k)⁻¹) * z := by group
          _ = z⁻¹ * x * z := by rw [htx]
          _ = z⁻¹ * (x * z) := by rw [mul_assoc]
          _ = z⁻¹ * (z * x) := by rw [← hcomm]
          _ = x := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, k⁻¹ * t * k, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem ((K_tree v₀).inv_mem hk) ht) hk, ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar γ hns hz hxZ
      calc z * g * k * (k⁻¹ * t * k) * (z * g * k)⁻¹
          = z * (g * t * g⁻¹) * z⁻¹ := by group
        _ = z * x * z⁻¹ := by rw [htx]
        _ = (x * z) * z⁻¹ := by rw [hcomm]
        _ = x := by rw [mul_assoc, mul_inv_cancel, mul_one]
  have hH'_dc : ∀ z ∈ Z', ∀ k ∈ K_tree v₀, ∀ g : G, H' (z * g * k) = H' g := by
    intro z hz k hk g
    ext x
    simp only [H', Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, k * t * k⁻¹, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem hk ht) ((K_tree v₀).inv_mem hk), ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar γ' hns' hz hxZ
      calc g * (k * t * k⁻¹) * g⁻¹
          = z⁻¹ * (z * g * k * t * (z * g * k)⁻¹) * z := by group
        _ = z⁻¹ * x * z := by rw [htx]
        _ = z⁻¹ * (x * z) := by rw [mul_assoc]
        _ = z⁻¹ * (z * x) := by rw [← hcomm]
        _ = x := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨hxZ, t, ht, htx⟩
      refine ⟨hxZ, k⁻¹ * t * k, (K_tree v₀).mul_mem ((K_tree v₀).mul_mem ((K_tree v₀).inv_mem hk) ht) hk, ?_⟩
      have hcomm : z * x = x * z := centralizer_comm_of_non_scalar γ' hns' hz hxZ
      calc z * g * k * (k⁻¹ * t * k) * (z * g * k)⁻¹
          = z * (g * t * g⁻¹) * z⁻¹ := by group
        _ = z * x * z⁻¹ := by rw [htx]
        _ = (x * z) * z⁻¹ := by rw [hcomm]
        _ = x := by rw [mul_assoc, mul_inv_cancel, mul_one]
  have hH_map (g : G) : (H g).map (MulAut.conj P⁻¹).toMonoidHom = H' (P⁻¹ * g) := by
    ext x
    simp only [H, H', Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, ⟨hyZ, t, ht, hty⟩, rfl⟩
      refine ⟨?_, t, ht, ?_⟩
      · rw [← hZ_map]
        exact ⟨y, hyZ, rfl⟩
      · rw [← hty]; group
    · rintro ⟨hxZ', t, ht, htx⟩
      rw [← hZ_map] at hxZ'
      obtain ⟨y, hyZ, hyx⟩ := hxZ'
      refine ⟨y, ⟨hyZ, t, ht, ?_⟩, hyx⟩
      calc g * t * g⁻¹ = P * (P⁻¹ * g * t * (P⁻¹ * g)⁻¹) * P⁻¹ := by group
        _ = P * x * P⁻¹ := by rw [htx]
        _ = P * ((MulAut.conj P⁻¹) y) * P⁻¹ := by rw [← hyx]; rfl
        _ = P * (P⁻¹ * y * P) * P⁻¹ := by simp
        _ = y := by group
  have hrel_map (A B : Subgroup G) : A.relIndex B =
      (A.map (MulAut.conj P⁻¹).toMonoidHom).relIndex (B.map (MulAut.conj P⁻¹).toMonoidHom) :=
    (Subgroup.relIndex_map_map_of_injective A B (MulAut.conj P⁻¹).injective).symm
  let e_dc : DoubleCoset.Quotient (Z : Set G) (K_tree v₀ : Set G) ≃
      DoubleCoset.Quotient (Z' : Set G) (K_tree v₀ : Set G) :=
    { toFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z' (K_tree v₀) (P⁻¹ * g)) fun a b hab ↦ by
        obtain ⟨z, hz, k, hk, hba⟩ := DoubleCoset.rel_iff.mp hab
        rw [DoubleCoset.eq]
        refine ⟨P⁻¹ * z * P, hZ_map ▸ ⟨z, hz, rfl⟩, k, hk, ?_⟩
        rw [hba]; simp only [mul_assoc, mul_inv_cancel_left]
      invFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z (K_tree v₀) (P * g)) fun a b hab ↦ by
        obtain ⟨z', hz', k, hk, hba⟩ := DoubleCoset.rel_iff.mp hab
        rw [DoubleCoset.eq]
        rw [← hZ_map] at hz'
        obtain ⟨z, hz, rfl⟩ := hz'
        refine ⟨z, hz, k, hk, ?_⟩
        rw [hba]
        change P * ((P⁻¹ * z * P⁻¹⁻¹) * a * k) = z * (P * a) * k
        simp only [inv_inv, mul_assoc, mul_inv_cancel_left]
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ g =>
        change DoubleCoset.mk Z (K_tree v₀) (P * (P⁻¹ * g)) = DoubleCoset.mk Z (K_tree v₀) g
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ g =>
        change DoubleCoset.mk Z' (K_tree v₀) (P⁻¹ * (P * g)) = DoubleCoset.mk Z' (K_tree v₀) g
        rw [← mul_assoc, inv_mul_cancel, one_mul] }
  let C_P : ℂ := ((H' 1).relIndex (H' P⁻¹) : ℂ) / ((H' P⁻¹).relIndex (H' 1) : ℂ)
  have hterm (q : DoubleCoset.Quotient (Z : Set G) (K_tree v₀ : Set G)) :
      ((Nat.card (((Z ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (Z ⊓ K_tree v₀))) : ℂ) /
        (Nat.card ((H q.out) ⧸
          ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (H q.out)) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out) =
      C_P * (((Nat.card (((Z' ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Z' ⊓ K_tree v₀) ⊓ H' (e_dc q).out).subgroupOf (Z' ⊓ K_tree v₀))) : ℂ) /
        (Nat.card ((H' (e_dc q).out) ⧸
          ((Z' ⊓ K_tree v₀) ⊓ H' (e_dc q).out).subgroupOf (H' (e_dc q).out)) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ ((e_dc q).out⁻¹ * γ' * (e_dc q).out)) := by
    have hmk : DoubleCoset.mk Z' (K_tree v₀) (P⁻¹ * q.out) = e_dc q := by
      conv_rhs => rw [← DoubleCoset.out_eq' q]
      rfl
    obtain ⟨z', hz', k, hk, heq_out⟩ := DoubleCoset.eq.mp (hmk.trans (DoubleCoset.out_eq' (e_dc q)).symm)
    have hf_eq : fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out) =
        fGL2 v₀ m hm ω u hu c₀ ((e_dc q).out⁻¹ * γ' * (e_dc q).out) := by
      have hz_comm : z'⁻¹ * γ' * z' = γ' := by
        have h : z' * γ' = γ' * z' := (Subgroup.mem_centralizer_iff.mp hz' γ' rfl).symm
        calc z'⁻¹ * γ' * z' = z'⁻¹ * (γ' * z') := by rw [mul_assoc]
          _ = z'⁻¹ * (z' * γ') := by rw [h]
          _ = γ' := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      have hconj_eq : (e_dc q).out⁻¹ * γ' * (e_dc q).out =
          k⁻¹ * (q.out⁻¹ * γ * q.out) * k := by
        rw [heq_out]
        calc (z' * (P⁻¹ * q.out) * k)⁻¹ * γ' * (z' * (P⁻¹ * q.out) * k)
            = k⁻¹ * ((P⁻¹ * q.out)⁻¹ * (z'⁻¹ * γ' * z') * (P⁻¹ * q.out)) * k := by
                simp only [_root_.mul_inv_rev, mul_assoc]
          _ = k⁻¹ * ((P⁻¹ * q.out)⁻¹ * γ' * (P⁻¹ * q.out)) * k := by rw [hz_comm]
          _ = k⁻¹ * (q.out⁻¹ * γ * q.out) * k := by
                simp only [γ', _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [hconj_eq, fGL2_conj_K_tree v₀ m hm ω u hu c₀ hk]
    have h1_map : (K_tree v₀).map (MulAut.conj (1 : G)).toMonoidHom = K_tree v₀ := by
      ext t; simp [Subgroup.mem_map]
    have hH0_eq : Z ⊓ K_tree v₀ = H 1 := by simp only [H, h1_map]
    have hH'0_eq : Z' ⊓ K_tree v₀ = H' 1 := by simp only [H', h1_map]
    have hH'q_eq : H' (e_dc q).out = H' (P⁻¹ * q.out) := by
      rw [heq_out]; exact hH'_dc z' hz' k hk (P⁻¹ * q.out)
    have hL_ratio :
        ((Nat.card (((Z ⊓ K_tree v₀ : Subgroup _) ⧸
            ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (Z ⊓ K_tree v₀))) : ℂ) /
          (Nat.card ((H q.out) ⧸
            ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (H q.out)) : ℂ)) =
        ((H q.out).relIndex (H 1) : ℂ) / ((H 1).relIndex (H q.out) : ℂ) := by
      rw [hH0_eq, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
      change ((H 1 ⊓ H q.out).relIndex (H 1) : ℂ) /
        ((H 1 ⊓ H q.out).relIndex (H q.out) : ℂ) = _
      rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_left]
    have hR_ratio :
        ((Nat.card (((Z' ⊓ K_tree v₀ : Subgroup _) ⧸
            ((Z' ⊓ K_tree v₀) ⊓ H' (e_dc q).out).subgroupOf (Z' ⊓ K_tree v₀))) : ℂ) /
          (Nat.card ((H' (e_dc q).out) ⧸
            ((Z' ⊓ K_tree v₀) ⊓ H' (e_dc q).out).subgroupOf (H' (e_dc q).out)) : ℂ)) =
        ((H' (P⁻¹ * q.out)).relIndex (H' 1) : ℂ) / ((H' 1).relIndex (H' (P⁻¹ * q.out)) : ℂ) := by
      rw [hH'0_eq, hH'q_eq, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
      change ((H' 1 ⊓ H' (P⁻¹ * q.out)).relIndex (H' 1) : ℂ) /
        ((H' 1 ⊓ H' (P⁻¹ * q.out)).relIndex (H' (P⁻¹ * q.out)) : ℂ) = _
      rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_left]
    have hL_conj : ((H q.out).relIndex (H 1) : ℂ) / ((H 1).relIndex (H q.out) : ℂ) =
        ((H' (P⁻¹ * q.out)).relIndex (H' P⁻¹) : ℂ) /
          ((H' P⁻¹).relIndex (H' (P⁻¹ * q.out)) : ℂ) := by
      rw [hrel_map (H q.out) (H 1), hrel_map (H 1) (H q.out), hH_map q.out, hH_map 1, mul_one]
    have hI_fin : ∀ x y w : G,
        ((H' x ⊓ H' y ⊓ H' w)).relIndex (H' x) ≠ 0 := by
      intro x y w
      have hpair (u : G) : (H' u).relIndex (H' x) ≠ 0 := by
        have hmap_u : (K_tree v₀).map (MulAut.conj u).toMonoidHom =
            ((K_tree v₀).map (MulAut.conj (x⁻¹ * u)).toMonoidHom).map
              (MulAut.conj x).toMonoidHom := by
          ext t; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩
            refine ⟨x⁻¹ * u * a * (x⁻¹ * u)⁻¹, ⟨a, ha, rfl⟩, by group⟩
          · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
            refine ⟨a, ha, by group⟩
        have hfin_u : Finite ((K_tree v₀).map (MulAut.conj x).toMonoidHom ⧸
            ((K_tree v₀).map (MulAut.conj x).toMonoidHom ⊓
              (K_tree v₀).map (MulAut.conj u).toMonoidHom).subgroupOf
              ((K_tree v₀).map (MulAut.conj x).toMonoidHom)) := by
          have hne0 : ((K_tree v₀).map (MulAut.conj u).toMonoidHom).relIndex
              ((K_tree v₀).map (MulAut.conj x).toMonoidHom) ≠ 0 := by
            rw [hmap_u, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj x).injective]
            have hfin_sym : Finite (K_tree v₀ ⧸
                (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj (x⁻¹ * u)).toMonoidHom).subgroupOf
                  (K_tree v₀)) :=
              K_tree_conj_finite v₀ (x⁻¹ * u)
            rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Subgroup.inf_subgroupOf_right, inf_comm]
            exact Nat.card_ne_zero.mpr ⟨⟨QuotientGroup.mk 1⟩, hfin_sym⟩
          rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Subgroup.inf_subgroupOf_right,
            inf_comm] at hne0
          exact Nat.finite_of_card_ne_zero hne0
        exact subgroup_relIndex_ne_zero_of_le_finite (K₀ := (K_tree v₀).map (MulAut.conj x).toMonoidHom)
          (L₀ := (K_tree v₀).map (MulAut.conj u).toMonoidHom)
          inf_le_right inf_le_right (fun _ hw ↦ ⟨hw.1.1, hw.2⟩) hfin_u
      rw [inf_assoc, Subgroup.inf_relIndex_left]
      exact Subgroup.relIndex_inf_ne_zero (hpair y) (hpair w)
    have hchain := subgroup_relIndex_ratio_chain (H' P⁻¹) (H' (P⁻¹ * q.out)) (H' 1)
      (hI_fin P⁻¹ (P⁻¹ * q.out) 1)
      (by have := hI_fin (P⁻¹ * q.out) P⁻¹ 1; rwa [inf_comm (H' (P⁻¹ * q.out)) (H' P⁻¹)] at this)
      (by have := hI_fin 1 P⁻¹ (P⁻¹ * q.out)
          rwa [show H' 1 ⊓ H' P⁻¹ ⊓ H' (P⁻¹ * q.out) = H' P⁻¹ ⊓ H' (P⁻¹ * q.out) ⊓ H' 1 by ac_rfl] at this)
    rw [hf_eq, hL_ratio, hL_conj, hR_ratio, hchain]
    dsimp [C_P]; ring
  rw [localGL2SplitOrbitalFn]
  have heq : (∑' q : DoubleCoset.Quotient (Z : Set G) (K_tree v₀ : Set G),
      ((Nat.card (((Z ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (Z ⊓ K_tree v₀))) : ℂ) /
        (Nat.card ((H q.out) ⧸
          ((Z ⊓ K_tree v₀) ⊓ H q.out).subgroupOf (H q.out)) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ * q.out)) =
      C_P * localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ' := by
    simp_rw [hterm]
    exact (Equiv.tsum_eq e_dc (fun q' ↦ C_P * _)).trans (hsum.tsum_mul_left C_P)
  rw [heq, hzero, mul_zero]

end OrbitalMatching

end Lib.HilbertGalois.LDM
