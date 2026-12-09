module

public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP06Aux1
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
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
def qwcPhi (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (K' : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (c : D.QuatAdelic) (w : QuatWeight F) (ψ_raw : D.QuatAdelic → QuatWeightSpace F w) :
    DefiniteQuatFn D w := fun g idx' ↦
  ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g,
    D.weightRep w q.out⁻¹ (ψ_raw (c⁻¹ * D.diagEmb q.out * g)) idx'

lemma qwcPhi_mem (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_le : K₀ ≤ K')
    (c : D.QuatAdelic) (k : ℕ) (hk3 : 3 ≤ k) (w : QuatWeight F)
    (hw2 : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (ψ_raw : D.QuatAdelic → QuatWeightSpace F w)
    (hψ_right : ∀ x : D.QuatAdelic, ∀ u : K₀, ψ_raw (x * u.1) = ψ_raw x)
    (hψ_z : ∀ x : D.QuatAdelic, ∀ {a : Fˣ}, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
      ψ_raw (x * D.diagEmb (D.centerUnitsHom a)) = ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • ψ_raw x) :
    qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw ∈ DefiniteQuatForms D w K₀ := by
  have hterm_well (g : D.QuatAdelic) (γ : D.Carrierˣ) :
      D.weightRep w γ⁻¹ (ψ_raw (c⁻¹ * D.diagEmb γ * g)) =
        D.weightRep w (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out⁻¹
          (ψ_raw (c⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out * g)) := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K') γ
    obtain ⟨a, ha⟩ := z.2.1
    have hz_in : D.centerUnitsHom a ∈ D.centerUnitsIn K' := ha ▸ z.2
    have hcomm : g * D.diagEmb z.1 = D.diagEmb z.1 * g := quat_diagEmb_center_comm' D z.2.1 g
    have hk_eq : c⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out * g =
        (c⁻¹ * D.diagEmb γ * g) * D.diagEmb (D.centerUnitsHom a) := by
      rw [hz, ← ha, map_mul]; simp only [mul_assoc]; rw [← ha] at hcomm; rw [← hcomm]
    have hψ_eq : ψ_raw (c⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out * g) =
        ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • ψ_raw (c⁻¹ * D.diagEmb γ * g) := by
      simpa [hk_eq] using hψ_z (c⁻¹ * D.diagEmb γ * g) hz_in
    have hwinv (v : QuatWeightSpace F w) :
        D.weightRep w (D.centerUnitsHom a)⁻¹ v =
          ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))⁻¹ • v := by
      have h1 := congrArg (· (D.weightRep w (D.centerUnitsHom a)⁻¹ v))
        (weightRep_centerUnitsHom_eq D w (by omega) hw2 hwk a)
      have hinv_id : D.weightRep w (D.centerUnitsHom a) (D.weightRep w (D.centerUnitsHom a)⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      rw [hinv_id, LinearMap.smul_apply, one_apply_eq_self] at h1
      have hne : (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) ≠ 0 :=
        pow_ne_zero _ (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))
      calc D.weightRep w (D.centerUnitsHom a)⁻¹ v
          = ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))⁻¹ •
              (((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • D.weightRep w (D.centerUnitsHom a)⁻¹ v) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))⁻¹ • v := by rw [← h1]
    rw [hψ_eq, hz, ← ha, _root_.mul_inv_rev, map_mul, mul_apply_eq_comp, map_smul, hwinv, smul_smul]
    have hne : (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) ≠ 0 :=
      pow_ne_zero _ (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))
    rw [inv_mul_cancel₀ hne, one_smul]
  have hφ_right : ∀ u ∈ K₀, ∀ g : D.QuatAdelic,
      qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw (g * u) =
        qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw g := fun u hu g ↦ by
    ext idx'
    have hset : transporterFinset D hdef K' hK'_open hK'_cpt c (g * u) =
        transporterFinset D hdef K' hK'_open hK'_cpt c g := by
      ext q; simp only [mem_transporterFinset_iff, ← mul_assoc]
      exact K'.mul_mem_cancel_right (hK₀_le hu)
    change (∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c (g * u), _) =
      ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g, _
    rw [hset]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hψ' := hψ_right (c⁻¹ * D.diagEmb q.out * g) ⟨u, hu⟩
    have heq : c⁻¹ * D.diagEmb q.out * (g * u) = (c⁻¹ * D.diagEmb q.out * g) * u := by group
    simpa [heq] using congrFun (congrArg (D.weightRep w q.out⁻¹) hψ') idx'
  have hφ_left : ∀ (δ : D.Carrierˣ) (g : D.QuatAdelic),
      qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw (D.diagEmb δ * g) =
        D.weightRep w δ (qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw g) := fun δ g ↦ by
    ext idx'
    change (∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c (D.diagEmb δ * g), _) =
      (D.weightRep w δ (fun idx'' ↦ ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g, _)) idx'
    rw [show (fun idx'' ↦ ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g,
        D.weightRep w q.out⁻¹ (ψ_raw (c⁻¹ * D.diagEmb q.out * g)) idx'') =
        ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g,
          D.weightRep w q.out⁻¹ (ψ_raw (c⁻¹ * D.diagEmb q.out * g)) from by ext; simp [Finset.sum_apply],
      map_sum, Finset.sum_apply]
    refine Finset.sum_nbij (fun q ↦ q * QuotientGroup.mk δ)
      (fun q hq ↦ by
        simp only [mem_transporterFinset_iff] at hq ⊢
        rw [← QuotientGroup.out_eq' q] at hq
        have hmem' : c⁻¹ * D.diagEmb (q.out * δ) * g ∈ K' := by
          simpa [map_mul, mul_assoc] using hq
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        exact (mem_transporterSet_iff_of_mk D K' c g (q.out * δ)).mpr hmem')
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun q' hq' ↦ by
        refine ⟨q' * (QuotientGroup.mk δ)⁻¹, ?_, by group⟩
        simp only [Finset.mem_coe, mem_transporterFinset_iff] at hq' ⊢
        have hmem' : c⁻¹ * D.diagEmb (q'.out * δ⁻¹) * (D.diagEmb δ * g) ∈ K' := by
          simpa [map_mul, map_inv, mul_assoc] using hq'
        have hmk' : q' * (QuotientGroup.mk (s := D.centerUnitsIn K') δ)⁻¹ =
            QuotientGroup.mk (q'.out * δ⁻¹) := by
          conv_lhs => rw [← QuotientGroup.out_eq' q']
          rfl
        rw [hmk']
        exact (mem_transporterSet_iff_of_mk D K' c (D.diagEmb δ * g) (q'.out * δ⁻¹)).mpr hmem')
      (fun q _ ↦ ?_)
    have ht := hterm_well g (q.out * δ)
    have hmk_q : QuotientGroup.mk (s := D.centerUnitsIn K') (q.out * δ) = q * QuotientGroup.mk δ := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [hmk_q] at ht
    have heq_w : D.weightRep w δ (D.weightRep w (q.out * δ)⁻¹ (ψ_raw (c⁻¹ * D.diagEmb (q.out * δ) * g))) =
        D.weightRep w q.out⁻¹ (ψ_raw (c⁻¹ * D.diagEmb q.out * (D.diagEmb δ * g))) := by
      rw [← mul_apply_eq_comp, ← map_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      congr 2; simp [map_mul, mul_assoc]
    exact congrFun (heq_w.symm.trans (congrArg (D.weightRep w δ) ht)) idx'
  have hφ_loc : IsLocallyConstant (qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw) := by
    let _ := isTopologicalRing_adelicRing D
    refine (IsLocallyConstant.iff_exists_open _).mpr fun g ↦
      ⟨(fun x ↦ g⁻¹ * x) ⁻¹' (K₀ : Set D.QuatAdelic), hK₀_open.preimage (continuous_const_mul g⁻¹),
        by simp [K₀.one_mem], fun x hx ↦ ?_⟩
    rw [show x = g * (g⁻¹ * x) by group]
    exact hφ_right _ hx g
  exact ⟨hφ_loc, hφ_left, hφ_right⟩

omit [IsTotallyReal F] in
lemma qwc_hT_vec (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (c : D.QuatAdelic) (y : QuatWeightIdx F (QuatWeight.parallel k)) (w : QuatWeight F)
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0) (k₀ : D.QuatAdelic)
    (β ξ : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ) (x_q : D.QuatAdelic) :
    (qwcM ℓ k T y w hwT β *ᵥ
        quatPadicWeightMatrix ℓ w (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) *ᵥ
        fun idx'' ↦ New.ιℓ (qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x_q idx'')) =
      fun r ↦ if r = y then
        New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x_q⁻¹ * k₀)))) *
          (β ⬝ᵥ quatPadicWeightMatrixOn ℓ Subtype.val w
            (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹) *ᵥ ξ)
      else 0 := by
  classical
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  let e_w := quatWeightIdxEquiv T w
  let castTc := qwcCastTc k T w hwT
  let f_val : PadicAlgCl ℓ := New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x_q⁻¹ * k₀))))
  have hψ_vec : (fun idx'' ↦ New.ιℓ (qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x_q idx'')) =
      fun idx'' ↦ f_val * (ξ (e_w idx'').1 * if castTc (e_w idx'').2 = (e₀ y).2 then 1 else 0) := by
    ext idx''; dsimp only [qwcPsiRaw, f_val]
    rw [map_mul, New.ιℓ.apply_symm_apply]
  have hWT : ∀ idx',
      (quatPadicWeightMatrix ℓ w (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) *ᵥ
        fun idx'' ↦ New.ιℓ (qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x_q idx'')) idx' =
      f_val * (quatPadicWeightMatrixOn ℓ Subtype.val w
          (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹) *ᵥ ξ) (e_w idx').1 *
        (if castTc (e_w idx').2 = (e₀ y).2 then 1 else 0) := fun idx' ↦ by
    rw [hψ_vec]
    simp only [Matrix.mulVec, dotProduct, quatPadicWeightMatrix]
    rw [Fintype.sum_equiv e_w _ (fun idx'' ↦
        ((∏ τ : InfinitePlace F,
            ((T.mulIndicator (fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) τ).det.val) ^ w.detPow τ) *
          (∏ τ : T, symMatrix (w.k τ.1 - 2) (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹.val (idx' τ.1) (idx''.1 τ)) *
          (if (e_w idx').2 = idx''.2 then 1 else 0)) *
        (f_val * (ξ idx''.1 * if castTc idx''.2 = (e₀ y).2 then 1 else 0))) fun idx'' ↦ by
      congr 1; rw [mul_assoc]; congr 1
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ T)]
      congr 1
      · refine Finset.prod_congr rfl fun τ _ ↦ ?_
        simp; rfl
      · split_ifs with hTc
        · refine Finset.prod_eq_one fun τ _ ↦ ?_
          have hτ : idx' τ.1 = idx'' τ.1 := by
            have := congrFun hTc τ; simpa [e_w, quatWeightIdxEquiv] using this
          simp [Set.mulIndicator_of_notMem τ.2, symMatrix_one, hτ]
        · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hTc
          exact Finset.prod_eq_zero (Finset.mem_univ τ) (by
            simp [Set.mulIndicator_of_notMem τ.2, symMatrix_one, Matrix.one_apply]
            simpa [e_w, quatWeightIdxEquiv] using hτ)]
    rw [Fintype.sum_prod_type]
    have hdet : (∏ τ : InfinitePlace F,
        ((T.mulIndicator (fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) τ).det.val) ^ w.detPow τ) =
        ∏ τ : T, ((quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹.det.val) ^ w.detPow τ.1 := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ T)]
      conv_rhs => rw [← mul_one (∏ τ : T, _)]
      congr 1
      · refine Finset.prod_congr rfl fun τ _ ↦ ?_
        simp
      · exact Finset.prod_eq_one fun τ _ ↦ by simp [Set.mulIndicator_of_notMem τ.2]
    simp_rw [hdet]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (e_w idx').2 (fun s₂ _ hs₂ ↦
        Finset.sum_eq_zero fun s₁ _ ↦ by simp [Ne.symm hs₂]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, mul_one, quatPadicWeightMatrixOn]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    change _ = f_val * (((∏ τ : T, ((quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹.det.val) ^ w.detPow τ.1) *
      ∏ τ : T, symMatrix (w.k τ.1 - 2) (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹.val ((e_w idx').1 τ) (s₁ τ)) * ξ s₁) * _
    simp only [e_w, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply]
    ring
  ext r
  rw [show (quatPadicWeightMatrix ℓ w
      (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) *ᵥ
      fun idx'' ↦ New.ιℓ (qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀ ξ x_q idx'')) = _ from funext hWT]
  simp only [Matrix.mulVec, dotProduct, qwcM]
  rw [Fintype.sum_equiv e_w _ (fun s ↦
      ((if (e₀ r).1 = (e₀ y).1 then β s.1 else 0) * (if (e₀ r).2 = castTc s.2 then 1 else 0)) *
      (f_val * (quatPadicWeightMatrixOn ℓ Subtype.val w
          (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹) *ᵥ ξ) s.1 *
        (if castTc s.2 = (e₀ y).2 then 1 else 0))) fun idx' ↦ by rfl]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (castTc.symm (e₀ y).2) (fun s₂ _ hs₂ ↦
      Finset.sum_eq_zero fun s₁ _ ↦ by
        have hne : castTc s₂ ≠ (e₀ y).2 := fun h ↦ hs₂ (castTc.eq_symm_apply.mpr h)
        simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  by_cases hr : r = y
  · subst hr
    simp only [↓reduceIte, mul_one, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [hr, ↓reduceIte]
    have hne : (e₀ r).1 ≠ (e₀ y).1 ∨ (e₀ r).2 ≠ (e₀ y).2 := by
      by_contra hcon
      exact hr (e₀.injective (Prod.ext (by_contra fun h1 ↦ hcon (.inl h1))
        (by_contra fun h2 ↦ hcon (.inr h2))))
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

end UniformClosure

end Lib.HilbertGalois.QWC
