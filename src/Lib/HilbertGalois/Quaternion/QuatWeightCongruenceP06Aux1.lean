module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP04
public import Lib.Weil.Unramified.HeckeGL
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP02
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Pointwise

omit [IsTotallyReal F] in
abbrev qwcCastTc (k : ℕ) (T : Set (InfinitePlace F)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0) :
    (∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (w.k τ.1 - 2 + 1)) ≃
      (∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin ((QuatWeight.parallel k).k τ.1 - 2 + 1)) :=
  Equiv.piCongrRight fun τ ↦
    Fin.castOrderIso (by simp [QuatWeight.parallel, (hwT τ.1 τ.2).1]) |>.toEquiv

omit [IsTotallyReal F] in
def qwcM (ℓ : ℕ) [New.ThePrime ℓ] (k : ℕ) (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0)
    (β : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ) :
    Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w) (PadicAlgCl ℓ) :=
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  let e_w := quatWeightIdxEquiv T w
  let castTc := qwcCastTc k T w hwT
  fun idx idx' ↦
    (if (e₀ idx).1 = (e₀ y).1 then β (e_w idx').1 else 0) *
      (if (e₀ idx).2 = castTc (e_w idx').2 then 1 else 0)

omit [IsTotallyReal F] in
lemma qwcM_intertwine (ℓ : ℕ) [New.ThePrime ℓ] (k : ℕ) (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0)
    (β : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ)
    (z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ)) (hz : ∀ τ ∈ T, z τ = 1) :
    quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * qwcM ℓ k T y w hwT β *
        quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹) =
      qwcM ℓ k T y w hwT β := by
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  let e_w := quatWeightIdxEquiv T w
  let castTc := qwcCastTc k T w hwT
  have hwTc_k (τ : { τ : InfinitePlace F // τ ∉ T }) : w.k τ.1 = k := (hwT τ.1 τ.2).1
  ext idx idx'
  let Z₀ := quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z
  let Zw := quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹)
  have hZ₀ (a b : QuatWeightIdx F (QuatWeight.parallel k)) :
      Z₀ a b = (if (e₀ a).1 = (e₀ b).1 then 1 else 0) *
        ∏ τ : { τ : InfinitePlace F // τ ∉ T },
          symMatrix (k - 2) (z τ.1).val ((e₀ a).2 τ) ((e₀ b).2 τ) := by
    dsimp only [Z₀, quatPadicWeightMatrix]
    have hdet : (∏ τ : InfinitePlace F, ((z τ).det.val) ^ (QuatWeight.parallel k).detPow τ) = 1 :=
      Finset.prod_eq_one fun τ _ ↦ by simp [QuatWeight.parallel]
    rw [hdet, one_mul, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ T)]
    congr 1
    split_ifs with hab
    · refine Finset.prod_eq_one fun τ _ ↦ ?_
      have hτ := congrFun hab τ
      simp only [e₀, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply] at hτ
      simp [hz τ.1 τ.2, symMatrix_one, hτ]
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hab
      simp only [e₀, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply] at hτ
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hz τ.1 τ.2, symMatrix_one, hτ])
  have hZw (a b : QuatWeightIdx F w) :
      Zw a b = (if (e_w a).1 = (e_w b).1 then 1 else 0) *
        ∏ τ : { τ : InfinitePlace F // τ ∉ T },
          symMatrix (k - 2) (z τ.1)⁻¹.val (castTc (e_w a).2 τ) (castTc (e_w b).2 τ) := by
    dsimp only [Zw, quatPadicWeightMatrix]
    have hdet : (∏ τ : InfinitePlace F, (((z τ)⁻¹).det.val) ^ w.detPow τ) = 1 := by
      refine Finset.prod_eq_one fun τ _ ↦ ?_
      by_cases hτ : τ ∈ T
      · simp [hz τ hτ]
      · simp [(hwT τ hτ).2]
    rw [hdet, one_mul, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ T)]
    congr 1
    · split_ifs with hab
      · refine Finset.prod_eq_one fun τ _ ↦ ?_
        have hτ := congrFun hab τ
        simp only [e_w, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply] at hτ
        simp [hz τ.1 τ.2, symMatrix_one, hτ]
      · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hab
        simp only [e_w, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply] at hτ
        exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hz τ.1 τ.2, symMatrix_one, hτ])
    · exact Finset.prod_congr rfl fun τ _ ↦ symMatrix_cast (by rw [hwTc_k τ]) _ _ _
  change (∑ s : QuatWeightIdx F w,
      (∑ r : QuatWeightIdx F (QuatWeight.parallel k), Z₀ idx r * qwcM ℓ k T y w hwT β r s) * Zw s idx') =
    qwcM ℓ k T y w hwT β idx idx'
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  change (∑ r : QuatWeightIdx F (QuatWeight.parallel k),
      ∑ s : QuatWeightIdx F w, Z₀ idx r * qwcM ℓ k T y w hwT β r s * Zw s idx') =
    qwcM ℓ k T y w hwT β idx idx'
  simp_rw [hZ₀, hZw, qwcM]
  rw [Fintype.sum_equiv e₀ _ (fun r ↦ ∑ s : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) ×
      (∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (w.k τ.1 - 2 + 1)),
    ((if (e₀ idx).1 = r.1 then 1 else 0) *
      ∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r.2 τ)) *
    ((if r.1 = (e₀ y).1 then β s.1 else 0) * (if r.2 = castTc s.2 then 1 else 0)) *
    ((if s.1 = (e_w idx').1 then 1 else 0) *
      ∏ τ, symMatrix (k - 2) (z τ.1)⁻¹.val (castTc s.2 τ) (castTc (e_w idx').2 τ)))
    (fun r ↦ Fintype.sum_equiv e_w _ _ fun s ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (e₀ idx).1 (fun r₁ _ hr₁ ↦ by simp [Ne.symm hr₁])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul]
  have hsum_s1 : ∀ r₂, (∑ s₁ : ∀ τ : T, Fin (w.k τ.1 - 2 + 1),
      ∑ s₂ : ∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (w.k τ.1 - 2 + 1),
        (∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ)) *
        ((if (e₀ idx).1 = (e₀ y).1 then β s₁ else 0) * (if r₂ = castTc s₂ then 1 else 0)) *
        ((if s₁ = (e_w idx').1 then 1 else 0) *
          ∏ τ, symMatrix (k - 2) (z τ.1)⁻¹.val (castTc s₂ τ) (castTc (e_w idx').2 τ))) =
      (if (e₀ idx).1 = (e₀ y).1 then β (e_w idx').1 else 0) *
        ((∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ)) *
          ∏ τ, symMatrix (k - 2) (z τ.1)⁻¹.val (r₂ τ) (castTc (e_w idx').2 τ)) := fun r₂ ↦ by
    rw [Finset.sum_eq_single (e_w idx').1 (fun s₁ _ hs₁ ↦
        Finset.sum_eq_zero fun s₂ _ ↦ by simp [hs₁]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (castTc.symm r₂) (fun s₂ _ hs₂ ↦ by
        have hne : r₂ ≠ castTc s₂ := fun h ↦ hs₂ (castTc.symm_apply_eq.mpr h).symm
        simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]; ring
  simp_rw [hsum_s1, ← Finset.mul_sum]
  have hprod_mul : (∑ r₂ : ∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (k - 2 + 1),
      (∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ)) *
        ∏ τ, symMatrix (k - 2) (z τ.1)⁻¹.val (r₂ τ) (castTc (e_w idx').2 τ)) =
      if (e₀ idx).2 = castTc (e_w idx').2 then 1 else 0 := by
    have hsimp (r₂ : ∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (k - 2 + 1)) :
        (∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ)) *
          (∏ τ, symMatrix (k - 2) (z τ.1)⁻¹.val (r₂ τ) (castTc (e_w idx').2 τ)) =
          ∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ) *
            symMatrix (k - 2) (z τ.1)⁻¹.val (r₂ τ) (castTc (e_w idx').2 τ) :=
      Finset.prod_mul_distrib.symm
    simp_rw [hsimp]
    have hcast_eq : (∑ r₂ : ∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (k - 2 + 1),
        ∏ τ, symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) (r₂ τ) *
          symMatrix (k - 2) (z τ.1)⁻¹.val (r₂ τ) (castTc (e_w idx').2 τ)) =
        ∏ τ, ∑ j : Fin (k - 2 + 1), symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) j *
          symMatrix (k - 2) (z τ.1)⁻¹.val j (castTc (e_w idx').2 τ) :=
      (Fintype.prod_sum (fun (τ : { τ : InfinitePlace F // τ ∉ T }) (j : Fin (k - 2 + 1)) ↦
        symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) j *
          symMatrix (k - 2) (z τ.1)⁻¹.val j (castTc (e_w idx').2 τ))).symm
    rw [hcast_eq]
    have hterm_id (τ : { τ : InfinitePlace F // τ ∉ T }) :
        (∑ j : Fin (k - 2 + 1), symMatrix (k - 2) (z τ.1).val ((e₀ idx).2 τ) j *
          symMatrix (k - 2) (z τ.1)⁻¹.val j (castTc (e_w idx').2 τ)) =
          if (e₀ idx).2 τ = castTc (e_w idx').2 τ then 1 else 0 := by
      let iτ : Fin (k - 2 + 1) := (e₀ idx).2 τ
      let jτ : Fin (k - 2 + 1) := castTc (e_w idx').2 τ
      change (symMatrix (k - 2) (z τ.1).val * symMatrix (k - 2) (z τ.1)⁻¹.val) iτ jτ =
        if iτ = jτ then 1 else 0
      rw [← symMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, symMatrix_one,
        Matrix.one_apply]
    simp_rw [hterm_id]
    split_ifs with h2
    · exact Finset.prod_eq_one fun τ _ ↦ by simp [congrFun h2 τ]
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h2
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])
  exact congrArg ((if (e₀ idx).1 = (e₀ y).1 then β (e_w idx').1 else 0) * ·) hprod_mul

omit [IsTotallyReal F] in
def qwcPsiRaw (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0) (k₀ : D.QuatAdelic)
    (ξ : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ) :
    D.QuatAdelic → QuatWeightSpace F w := fun x idx' ↦
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  let e_w := quatWeightIdxEquiv T w
  let castTc := qwcCastTc k T w hwT
  f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x⁻¹ * k₀))) *
    New.ιℓ.symm (ξ (e_w idx').1 * (if castTc (e_w idx').2 = (e₀ y).2 then 1 else 0))

omit [IsTotallyReal F] in
lemma qwcPsiRaw_right (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (m : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0) (k₀ : D.QuatAdelic)
    (ξ : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ)
    (x : D.QuatAdelic) (u : K₀) :
    qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ (x * u.1) =
      qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x := by
  ext idx'; dsimp only [qwcPsiRaw]; congr 1
  have hu_gl2 : Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u.1⁻¹) ∈ New.localCongruence (Fin 2) v₀ m :=
    (hK₀_char u.1⁻¹ (hK₀_le (K₀.inv_mem u.2))).mp (K₀.inv_mem u.2)
  have hmul : (x * u.1)⁻¹ * k₀ = u.1⁻¹ * (x⁻¹ * k₀) := by group
  rw [hmul, map_mul, map_mul]
  exact (hbiinv _ hu_gl2 _).1

lemma qwcPsiRaw_z (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (hcent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
      f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
        ((ω u)⁻¹ : ℂ) * f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀)
    (hcent : ∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
      ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0) (k₀ : D.QuatAdelic)
    (ξ : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ)
    (x : D.QuatAdelic) {a : Fˣ} (ha : D.centerUnitsHom a ∈ D.centerUnitsIn K') :
    qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ (x * D.diagEmb (D.centerUnitsHom a)) =
      ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) •
        qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x := by
  obtain ⟨u_v, hu_eq, hu_om⟩ := hcent a ha
  let u_gl2 : GL (Fin 2) (New.LocInt v₀) := Matrix.GeneralLinearGroup.scalar (Fin 2) u_v
  let x_u_unit : (D.atFinPlace v₀)ˣ := Units.map φ_v₀.symm.toMonoidHom
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) u_gl2)
  let z_v₀ : D.QuatAdelic := D.singleQuatUnit v₀ x_u_unit
  have hz_v₀_K' : z_v₀ ∈ K' := hmax_v₀.1 u_gl2
  let d_away : D.QuatAdelic := D.diagEmb (D.centerUnitsHom a) * z_v₀⁻¹
  have hd_away_K₀ : d_away ∈ K₀ := by
    refine hK'_away d_away (K'.mul_mem ha.2 (K'.inv_mem hz_v₀_K')) ?_
    have h1 : D.evalAt v₀ (D.diagEmb (D.centerUnitsHom a)) = x_u_unit := by
      apply Units.ext
      have hx_u : (x_u_unit : D.atFinPlace v₀) = algebraMap (New.LocField v₀) (D.atFinPlace v₀) a.1 := by
        have hx_sc' : (x_u_unit : D.atFinPlace v₀) =
            φ_v₀.symm (Matrix.diagonal fun _ ↦ (u_v : New.LocField v₀)) := by
          dsimp [x_u_unit, u_gl2]; congr 1; ext i j
          simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply]
          split_ifs <;> rfl
        have hdiag : (Matrix.diagonal fun _ : Fin 2 ↦ (u_v : New.LocField v₀)) =
            algebraMap (New.LocField v₀) (Matrix (Fin 2) (Fin 2) (New.LocField v₀))
              (algebraMap F (New.LocField v₀) a.1) := by
          ext i j
          simp [Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
            Matrix.one_apply, hu_eq]
        rw [hx_sc', hdiag, AlgEquiv.commutes]
        rfl
      rw [hx_u]
      exact QuaternionAlgebra.ext rfl rfl rfl rfl
    have h2 : D.evalAt v₀ z_v₀ = x_u_unit := evalAt_singleQuatUnit_eq D v₀ x_u_unit
    rw [map_mul, map_inv, h1, h2, mul_inv_cancel]
  have hsplit_eq : x * D.diagEmb (D.centerUnitsHom a) = (x * z_v₀) * d_away := by
    have hcomm : z_v₀ * D.diagEmb (D.centerUnitsHom a) = D.diagEmb (D.centerUnitsHom a) * z_v₀ :=
      quat_diagEmb_center_comm' D ⟨a, rfl⟩ z_v₀
    calc x * D.diagEmb (D.centerUnitsHom a)
        = x * (z_v₀ * D.diagEmb (D.centerUnitsHom a) * z_v₀⁻¹) := by
          rw [hcomm, mul_assoc (D.diagEmb (D.centerUnitsHom a)), mul_inv_cancel, mul_one]
      _ = (x * z_v₀) * d_away := by dsimp [d_away]; group
  have hx_eq := qwcPsiRaw_right ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_le hK₀_char
    T y w hwT k₀ ξ (x * z_v₀) ⟨d_away, hd_away_K₀⟩
  rw [← hsplit_eq] at hx_eq
  rw [hx_eq]
  ext idx'; dsimp only [qwcPsiRaw, Pi.smul_apply, smul_eq_mul]
  have hprod_ev : Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((x * z_v₀)⁻¹ * k₀)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u_v⁻¹) *
      Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x⁻¹ * k₀)) := by
    have hinv : (x * z_v₀)⁻¹ * k₀ = z_v₀⁻¹ * (x⁻¹ * k₀) := by group
    have hx_sc : x_u_unit = Units.map φ_v₀.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u_v)) := by
      dsimp [x_u_unit]; congr 1
      apply Units.ext; ext i j
      simp [u_gl2, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply]
      split_ifs <;> rfl
    rw [hinv, map_mul, map_mul, map_inv, map_inv, evalAt_singleQuatUnit_eq, hx_sc]
    congr 1
    rw [← map_inv]
    apply Units.ext
    change φ_v₀ (φ_v₀.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [hprod_ev, hcent_gl2 u_v⁻¹]
  have hsq1 : (Algebra.norm ℚ (a : F) : ℂ) ^ 2 = 1 := norm_sq_eq_one_of_centerUnitsIn D hK'_cpt ha
  have hk_odd_sub : Odd (k - 2) := by
    obtain ⟨r, hr⟩ := hk_odd
    refine ⟨r - 1, by omega⟩
  have hpow_eq : (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) = (Algebra.norm ℚ (a : F) : ℂ) := by
    obtain ⟨r, hr⟩ := hk_odd_sub
    rw [hr, pow_add, pow_mul, hsq1, one_pow, one_mul, pow_one]
  have hom_inv : ((ω u_v⁻¹)⁻¹ : ℂ) = (ω u_v : ℂ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, inv_inv]
  rw [hom_inv, hu_om]
  conv_lhs => rw [← hpow_eq]
  ring

end UniformClosure

end Lib.HilbertGalois.QWC
