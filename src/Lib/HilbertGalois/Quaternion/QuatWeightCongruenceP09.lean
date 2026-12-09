module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP04
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP08
import Lib.HilbertGalois.Quaternion.QuatWeightRep
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EigenformSpan
open DoubleCoset ComplexConjugate Pointwise

omit [IsTotallyReal F] in
lemma quatHeckeOp_conj_central_eq (D : QuatAlg F) (w_wt : QuatWeight F)
    (K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic))
    (x_w z_w s_w : D.QuatAdelic) (hs_w : s_w ∈ K₀) (hs_inv : s_w⁻¹ = s_w)
    (hz_cent : ∀ a, a * z_w⁻¹ = z_w⁻¹ * a) (hx_inv : x_w⁻¹ = z_w⁻¹ * (s_w * x_w * s_w⁻¹))
    {f : DefiniteQuatFn D w_wt} (hf : f ∈ DefiniteQuatForms D w_wt K₀) :
    quatHeckeOp x_w⁻¹ K₀ f = quatRightTranslate z_w⁻¹ (quatHeckeOp x_w K₀ f) := by
  classical
  have hcz : ∀ t, z_w⁻¹ * t * z_w = t := fun t ↦ by rw [← hz_cent t]; group
  have hz_all : ∀ a, a * z_w = z_w * a := fun a ↦ by
    have h := hz_cent a
    simpa [mul_assoc] using (congrArg (fun p ↦ z_w * p * z_w) h).symm
  have hcz' : ∀ t, z_w * t * z_w⁻¹ = t := fun t ↦ by rw [← hz_all t]; group
  have hs2 : s_w * s_w = 1 := by nth_rw 2 [← hs_inv]; exact mul_inv_cancel s_w
  have hx_eq : x_w = s_w * x_w⁻¹ * s_w⁻¹ * z_w := by
    have h := congrArg Inv.inv hx_inv
    rw [inv_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv] at h
    exact h.trans (by group)
  have hrel (u : D.QuatAdelic) :
      u ∈ (ConjAct.toConjAct x_w • K₀) ↔ (s_w * u * s_w⁻¹) ∈ (ConjAct.toConjAct x_w⁻¹ • K₀) := by
    simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    constructor
    · rintro ⟨k, hk, hk_eq⟩
      refine ⟨s_w * k * s_w⁻¹, K₀.mul_mem (K₀.mul_mem hs_w hk) (K₀.inv_mem hs_w), ?_⟩
      change x_w⁻¹ * (s_w * k * s_w⁻¹) * (x_w⁻¹)⁻¹ = s_w * u * s_w⁻¹
      rw [inv_inv]
      conv_lhs => arg 1; arg 1; rw [hx_inv]
      conv_lhs => arg 2; rw [hx_eq]
      rw [show (z_w⁻¹ * (s_w * x_w * s_w⁻¹)) * (s_w * k * s_w⁻¹) * (s_w * x_w⁻¹ * s_w⁻¹ * z_w) =
          z_w⁻¹ * (s_w * (x_w * k * x_w⁻¹) * s_w⁻¹) * z_w by group, hcz, hk_eq]
    · rintro ⟨k, hk, hk_eq⟩
      refine ⟨s_w⁻¹ * k * s_w, K₀.mul_mem (K₀.mul_mem (K₀.inv_mem hs_w) hk) hs_w, ?_⟩
      change x_w * (s_w⁻¹ * k * s_w) * x_w⁻¹ = u
      have hx_w1 : x_w = s_w⁻¹ * x_w⁻¹ * z_w * s_w := by
        calc x_w = s_w * x_w⁻¹ * s_w⁻¹ * z_w := hx_eq
          _ = s_w⁻¹ * x_w⁻¹ * (s_w * z_w) := by rw [hs_inv]; group
          _ = s_w⁻¹ * x_w⁻¹ * (z_w * s_w) := by rw [hz_all s_w]
          _ = s_w⁻¹ * x_w⁻¹ * z_w * s_w := by group
      have heq_u : x_w⁻¹ * k * x_w = s_w * u * s_w⁻¹ := by simpa [inv_inv] using hk_eq
      conv_lhs => arg 1; arg 1; rw [hx_w1]
      conv_lhs => arg 2; rw [hx_inv]
      calc (s_w⁻¹ * x_w⁻¹ * z_w * s_w) * (s_w⁻¹ * k * s_w) * (z_w⁻¹ * (s_w * x_w * s_w⁻¹))
          = s_w⁻¹ * x_w⁻¹ * z_w * k * (s_w * z_w⁻¹) * s_w * x_w * s_w⁻¹ := by group
        _ = s_w⁻¹ * x_w⁻¹ * z_w * k * (z_w⁻¹ * s_w) * s_w * x_w * s_w⁻¹ := by rw [hz_cent s_w]
        _ = s_w⁻¹ * x_w⁻¹ * (z_w * k * z_w⁻¹) * (s_w * s_w) * x_w * s_w⁻¹ := by group
        _ = s_w⁻¹ * (x_w⁻¹ * k * x_w) * s_w⁻¹ := by rw [hs2, hcz']; group
        _ = s_w⁻¹ * (s_w * u * s_w⁻¹) * s_w⁻¹ := by rw [heq_u]
        _ = (s_w⁻¹ * s_w) * u * (s_w⁻¹ * s_w⁻¹) := by group
        _ = u := by rw [inv_mul_cancel, hs_inv, hs2, one_mul, mul_one]
  have : Finite (DecompQuotient K₀ K₀ x_w) := finite_decompQuotient_quat hK₀_open hK₀_cpt x_w
  have : Finite (DecompQuotient K₀ K₀ x_w⁻¹) := finite_decompQuotient_quat hK₀_open hK₀_cpt x_w⁻¹
  let _ : Fintype (DecompQuotient K₀ K₀ x_w) := Fintype.ofFinite _
  let _ : Fintype (DecompQuotient K₀ K₀ x_w⁻¹) := Fintype.ofFinite _
  let fwd : DecompQuotient K₀ K₀ x_w → DecompQuotient K₀ K₀ x_w⁻¹ := fun q ↦
    QuotientGroup.mk ⟨q.out.1 * s_w⁻¹, K₀.mul_mem q.out.2 (K₀.inv_mem hs_w)⟩
  let bwd : DecompQuotient K₀ K₀ x_w⁻¹ → DecompQuotient K₀ K₀ x_w := fun r ↦
    QuotientGroup.mk ⟨r.out.1 * s_w, K₀.mul_mem r.out.2 hs_w⟩
  let e : DecompQuotient K₀ K₀ x_w ≃ DecompQuotient K₀ K₀ x_w⁻¹ :=
    { toFun := fwd
      invFun := bwd
      left_inv q := by
        dsimp only [fwd, bwd]
        obtain ⟨u, hqu⟩ := QuotientGroup.mk_out_eq_mul
          ((ConjAct.toConjAct x_w⁻¹ • K₀).subgroupOf K₀)
          ⟨q.out.1 * s_w⁻¹, K₀.mul_mem q.out.2 (K₀.inv_mem hs_w)⟩
        have h1 : ((QuotientGroup.mk (s := (ConjAct.toConjAct x_w⁻¹ • K₀).subgroupOf K₀)
            ⟨q.out.1 * s_w⁻¹, K₀.mul_mem q.out.2 (K₀.inv_mem hs_w)⟩).out : D.QuatAdelic) =
            q.out.1 * s_w⁻¹ * u.1 := by
          have := congrArg Subtype.val hqu
          rw [Subgroup.coe_mul] at this
          exact this
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [h1]
        have h2 : s_w⁻¹ * u.1 * s_w ∈ ConjAct.toConjAct x_w • K₀ := by
          rw [hrel, show s_w * (s_w⁻¹ * u.1 * s_w) * s_w⁻¹ = u.1 by group]
          exact Subgroup.mem_subgroupOf.mp u.2
        have heq_inv : (q.out.1 * s_w⁻¹ * u.1 * s_w)⁻¹ * q.out.1 = (s_w⁻¹ * u.1 * s_w)⁻¹ := by
          group
        rw [heq_inv]
        exact (ConjAct.toConjAct x_w • K₀).inv_mem h2
      right_inv r := by
        dsimp only [fwd, bwd]
        obtain ⟨u, hru⟩ := QuotientGroup.mk_out_eq_mul
          ((ConjAct.toConjAct x_w • K₀).subgroupOf K₀)
          ⟨r.out.1 * s_w, K₀.mul_mem r.out.2 hs_w⟩
        have h1 : ((QuotientGroup.mk (s := (ConjAct.toConjAct x_w • K₀).subgroupOf K₀)
            ⟨r.out.1 * s_w, K₀.mul_mem r.out.2 hs_w⟩).out : D.QuatAdelic) =
            r.out.1 * s_w * u.1 := by
          have := congrArg Subtype.val hru
          rw [Subgroup.coe_mul] at this
          exact this
        conv_rhs => rw [← QuotientGroup.out_eq' r]
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [h1]
        have h2 : s_w * u.1 * s_w⁻¹ ∈ ConjAct.toConjAct x_w⁻¹ • K₀ :=
          (hrel u.1).mp (Subgroup.mem_subgroupOf.mp u.2)
        have heq_inv : (r.out.1 * s_w * u.1 * s_w⁻¹)⁻¹ * r.out.1 = (s_w * u.1 * s_w⁻¹)⁻¹ := by
          group
        rw [heq_inv]
        exact (ConjAct.toConjAct x_w⁻¹ • K₀).inv_mem h2 }
  ext x idx
  simp only [quatRightTranslate, quatHeckeOp, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Fintype.sum_equiv e _ _ fun q ↦ ?_]
  dsimp only [e, fwd]
  simp only [Equiv.coe_fn_mk]
  obtain ⟨u, hqu⟩ := QuotientGroup.mk_out_eq_mul
    ((ConjAct.toConjAct x_w⁻¹ • K₀).subgroupOf K₀)
    ⟨q.out.1 * s_w⁻¹, K₀.mul_mem q.out.2 (K₀.inv_mem hs_w)⟩
  have hqout : ((QuotientGroup.mk (s := (ConjAct.toConjAct x_w⁻¹ • K₀).subgroupOf K₀)
      ⟨q.out.1 * s_w⁻¹, K₀.mul_mem q.out.2 (K₀.inv_mem hs_w)⟩).out : D.QuatAdelic) =
      q.out.1 * s_w⁻¹ * u.1 := by
    have := congrArg Subtype.val hqu
    rw [Subgroup.coe_mul] at this
    exact this
  obtain ⟨k, hk, hku⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp
    (Subgroup.mem_subgroupOf.mp u.2)
  have hk_eq : u.1 * x_w⁻¹ = x_w⁻¹ * k := by
    have : x_w⁻¹ * k * x_w = u.1 := by simpa [ConjAct.smul_def] using hku
    rw [← this]; group
  rw [hqout, mul_assoc (q.out.1 * s_w⁻¹) u.1 x_w⁻¹, hk_eq]
  rw [show x * (q.out.1 * s_w⁻¹ * (x_w⁻¹ * k)) = (x * (q.out.1 * s_w⁻¹) * x_w⁻¹) * k by group]
  rw [congrFun (hf.2.2 k hk _) idx, hx_inv]
  rw [show x * (q.out.1 * s_w⁻¹) * (z_w⁻¹ * (s_w * x_w * s_w⁻¹)) =
      (x * z_w⁻¹ * (q.out.1 * x_w)) * s_w⁻¹ by
    rw [← mul_assoc (x * (q.out.1 * s_w⁻¹)) z_w⁻¹, mul_assoc x (q.out.1 * s_w⁻¹) z_w⁻¹,
      hz_cent (q.out.1 * s_w⁻¹)]
    group]
  exact (congrFun (hf.2.2 s_w⁻¹ (K₀.inv_mem hs_w) _) idx).symm

omit [IsTotallyReal F] in
lemma quatHeckeOp_inv_eq_rightTranslate_comp_heckeT (D : QuatAlg F) (w_wt : QuatWeight F)
    (w : New.FinPlace F)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic)) (hmax_w : IsMaximalCompactAt D K₀ w φ_w)
    {f : DefiniteQuatFn D w_wt} (hf : f ∈ DefiniteQuatForms D w_wt K₀) :
    quatHeckeOp (D.diagAtPlace w φ_w (New.uniformizer w) 1)⁻¹ K₀ f =
      quatRightTranslate (D.diagAtPlace w φ_w (New.uniformizer w) (New.uniformizer w))⁻¹
        (quatHeckeT D w φ_w K₀ f) := by
  let x_w := D.diagAtPlace w φ_w (New.uniformizer w) 1
  let z_w := D.diagAtPlace w φ_w (New.uniformizer w) (New.uniformizer w)
  have hz_cent : ∀ a, a * z_w⁻¹ = z_w⁻¹ * a := fun a ↦ by
    rw [diagAtPlace_inv_eq]; exact diagAtPlace_same_central D w φ_w _ a
  let s_int : GL (Fin 2) (New.LocInt w) :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let s_gl2 : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) s_int
  let s_w : D.QuatAdelic := D.singleQuatUnit w (Units.map φ_w.symm.toMonoidHom s_gl2)
  have hs_w : s_w ∈ K₀ := hmax_w.1 s_int
  have hs_inv : s_w⁻¹ = s_w := quatAdelic_ext'' fun v ↦ by
    simp only [map_inv, s_w]
    by_cases hv : v = w
    · subst hv; simp only [evalAt_singleQuatUnit_eq]; rw [← map_inv, ← map_inv]; rfl
    · simp [evalAt_singleQuatUnit_ne D hv]
  have hx_inv : x_w⁻¹ = z_w⁻¹ * (s_w * x_w * s_w⁻¹) := by
    have hdiag_inv (a b : (New.LocField w)ˣ) :
        (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
      inv_eq_of_mul_eq_one_right (Units.ext <| by
        rw [Units.val_mul, Units.val_one, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
        ext i' j'; fin_cases i' <;> fin_cases j' <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    have hs_gl2_inv : s_gl2⁻¹ = s_gl2 := by rw [← map_inv]; rfl
    have hgl2_eq : (TauCeti.diagGL ![New.uniformizer w, 1])⁻¹ =
        (TauCeti.diagGL ![New.uniformizer w, New.uniformizer w])⁻¹ *
          (s_gl2 * TauCeti.diagGL ![New.uniformizer w, 1] * s_gl2⁻¹) := by
      rw [hdiag_inv, hdiag_inv, hs_gl2_inv]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul,
        TauCeti.diagGL_coe, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [s_gl2, s_int, Matrix.GeneralLinearGroup.map, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 := congrArg (fun u ↦ D.singleQuatUnit w (Units.map φ_w.symm.toMonoidHom u)) hgl2_eq
    simpa [x_w, z_w, s_w, QuatAlg.diagAtPlace, map_mul, map_inv] using h1
  exact quatHeckeOp_conj_central_eq D w_wt K₀ hK₀_open hK₀_cpt x_w z_w s_w hs_w hs_inv
    hz_cent hx_inv hf

lemma quatWeightDiag_pos' (D : QuatAlg F) (w : QuatWeight F)
    (idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) : 0 < quatWeightDiag D w idx :=
  Finset.prod_pos fun τ _ ↦ mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (idx τ).isLt))))
    (pow_pos (abs_pos.mpr ((map_ne_zero _).mpr D.hb)) _)

lemma quatWeightInner_self_eq' (D : QuatAlg F) (w : QuatWeight F) (u : QuatWeightSpace F w) :
    quatWeightInner D w u u =
      ((∑ idx, quatWeightDiag D w idx * Complex.normSq (u idx) : ℝ) : ℂ) := by
  simp only [quatWeightInner, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [mul_assoc, mul_comm (conj (u idx)) (u idx), Complex.mul_conj]

lemma stabProjCard_pos' (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic) : 0 < D.stabProjCard K g := by
  have := finite_cosetStab_quot D hdef K hopen hcpt g; exact Nat.card_pos

/-- General-weight Petersson inner product on `DefiniteQuatFn D w`. -/
noncomputable def weightPetersson (D : QuatAlg F) (k : ℕ) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (f₁ f₂ : DefiniteQuatFn D w) : ℂ :=
  ∑' q : QuatDoubleCoset D K,
    ((D.stabProjCard K q.out : ℂ)⁻¹ *
      ((finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2) : ℂ)) *
      quatWeightInner D w (f₁ q.out) (f₂ q.out)

lemma weightPetersson_conj_symm (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (f₁ f₂ : DefiniteQuatFn D w) :
    conj (weightPetersson D k w K f₁ f₂) = weightPetersson D k w K f₂ f₁ := by
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  let _ : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  simp only [weightPetersson, tsum_fintype, map_sum, map_mul, map_inv₀, Complex.conj_natCast]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Complex.ofReal_zpow, Complex.conj_ofReal]
  congr 1
  simp only [quatWeightInner, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma weightPetersson_add_right (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (f₁ f₂ f₃ : DefiniteQuatFn D w) :
    weightPetersson D k w K f₁ (f₂ + f₃) =
      weightPetersson D k w K f₁ f₂ + weightPetersson D k w K f₁ f₃ := by
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  let _ : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  simp only [weightPetersson, tsum_fintype, Pi.add_apply, quatWeightInner]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

lemma weightPetersson_smul_right (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (a : ℂ) (f₁ f₂ : DefiniteQuatFn D w) :
    weightPetersson D k w K f₁ (a • f₂) = a * weightPetersson D k w K f₁ f₂ := by
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  let _ : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  simp only [weightPetersson, tsum_fintype, Pi.smul_apply, smul_eq_mul, quatWeightInner,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring

lemma weightPetersson_smul_left (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (a : ℂ) (f₁ f₂ : DefiniteQuatFn D w) :
    weightPetersson D k w K (a • f₁) f₂ = conj a * weightPetersson D k w K f₁ f₂ := by
  have h1 := congrArg conj (weightPetersson_smul_right D hdef k w K hopen a f₂ f₁)
  rwa [weightPetersson_conj_symm D hdef k w K hopen, map_mul,
    weightPetersson_conj_symm D hdef k w K hopen] at h1

lemma weightPetersson_self_pos (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (k : ℕ)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K) (hne : f ≠ 0) :
    0 < (weightPetersson D k w K f f).re := by
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  let _ : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  let term (q : QuatDoubleCoset D K) : ℝ :=
    ((D.stabProjCard K q.out : ℝ)⁻¹ * (finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2)) *
      ∑ idx, quatWeightDiag D w idx * Complex.normSq (f q.out idx)
  have hre : (weightPetersson D k w K f f).re = ∑ q : QuatDoubleCoset D K, term q := by
    simp only [weightPetersson, tsum_fintype, quatWeightInner_self_eq', term]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [show ((D.stabProjCard K q.out : ℂ)⁻¹ *
          ((finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2) : ℂ) *
          (∑ idx, quatWeightDiag D w idx * Complex.normSq (f q.out idx) : ℝ)) =
          ((term q : ℝ) : ℂ) by dsimp [term]; push_cast; rfl, Complex.ofReal_re]
  have hnn (q : QuatDoubleCoset D K) : 0 ≤ term q :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (zpow_nonneg (finIdeleNorm_pos _).le _))
      (Finset.sum_nonneg fun idx _ ↦ mul_nonneg (quatWeightDiag_pos' D w idx).le (Complex.normSq_nonneg _))
  obtain ⟨g, hg⟩ : ∃ g, f g ≠ 0 := Function.ne_iff.mp hne
  let q₀ : QuatDoubleCoset D K := Quotient.mk (quatDoubleCosetSetoid D K) g
  obtain ⟨γ, u, hgu⟩ := quatDoubleCoset_eq_exists (D := D) (K := K) g
  have hfq₀ : f q₀.out ≠ 0 := fun h0 ↦ hg <| by
    rw [hgu, hf.2.2 u u.2, hf.2.1 γ q₀.out, h0]; exact map_zero _
  obtain ⟨idx₀, hidx₀⟩ : ∃ idx, f q₀.out idx ≠ 0 := Function.ne_iff.mp hfq₀
  have hq₀_pos : 0 < term q₀ := mul_pos
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (stabProjCard_pos' D hdef K hopen hcpt q₀.out)))
      (zpow_pos (finIdeleNorm_pos _) _))
    (lt_of_lt_of_le (mul_pos (quatWeightDiag_pos' D w idx₀) (Complex.normSq_pos.mpr hidx₀))
      (Finset.single_le_sum
        (fun idx _ ↦ mul_nonneg (quatWeightDiag_pos' D w idx).le (Complex.normSq_nonneg _))
        (Finset.mem_univ idx₀)))
  rw [hre]; exact lt_of_lt_of_le hq₀_pos (Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ q₀))

lemma prod_realEmb_nrd_mul_finIdeleNorm' (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (γ : D.Carrierˣ) :
    ((finIdeleNorm (D.adelicNrd (D.diagEmb γ)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) *
      (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ ((k : ℤ) - 2)) = 1 := by
  have hpos : ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) := fun τ ↦
    (NumberField.isTotallyPositive_iff.mp (D.isTotallyPositive_nrd_of_definite hdef γ)) τ
      (IsTotallyReal.isReal τ)
  have hnrd0 : D.nrd γ.val ≠ 0 := fun h0 ↦ by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := hpos τ₀; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  have hprod : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) = (Algebra.norm ℚ (D.nrd γ.val) : ℝ) := by
    have h : ((∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) : ℝ) : ℂ) =
        ((Algebra.norm ℚ (D.nrd γ.val) : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (D.nrd γ.val)),
        Algebra.norm_eq_prod_embeddings ℚ ℂ,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (D.nrd γ.val))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ (D.nrd γ.val)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
        fun φ ↦ ⟨InfinitePlace.mk φ,
          InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        (fun τ ↦ τ.embedding (D.nrd γ.val)) (fun φ ↦ φ (D.nrd γ.val)) fun _ ↦ rfl
    exact_mod_cast h
  have hadelic : D.adelicNrd (D.diagEmb γ) = New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0) :=
    Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
  have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.val) hnrd0)
  simp only [Units.val_mk0] at hpf
  rw [abs_of_pos (hprod ▸ Finset.prod_pos fun τ _ ↦ hpos τ), ← hadelic] at hpf
  have hpow : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
  rw [hpow]; simp_rw [zpow_natCast]
  have hprod_pow : (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (k - 2)) =
      ((Algebra.norm ℚ (D.nrd γ.val) : ℝ) ^ (k - 2) : ℂ) := by
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_prod, Finset.prod_pow, hprod]
  rw [hprod_pow, Complex.ofReal_pow, ← mul_pow, ← Complex.ofReal_mul, hpf, Complex.ofReal_one, one_pow]

noncomputable def weightPeterssonPair (D : QuatAlg F) (k : ℕ) (w : QuatWeight F)
    (f₁ f₂ : DefiniteQuatFn D w) (x y : D.QuatAdelic) : ℂ :=
  ((finIdeleNorm (D.adelicNrd x)) ^ ((k : ℤ) - 2) : ℂ) * quatWeightInner D w (f₁ x) (f₂ y)

lemma weightPeterssonPair_mul_left {D : QuatAlg F} {k : ℕ} {w : QuatWeight F}
    {K : Subgroup D.QuatAdelic} (hcpt : IsCompact (K : Set D.QuatAdelic))
    {f₁ f₂ : DefiniteQuatFn D w} (hf₁ : f₁ ∈ DefiniteQuatForms D w K)
    {u : D.QuatAdelic} (hu : u ∈ K) (x y : D.QuatAdelic) :
    weightPeterssonPair D k w f₁ f₂ (x * u) y = weightPeterssonPair D k w f₁ f₂ x y := by
  simp only [weightPeterssonPair, map_mul, finIdeleNorm_mul,
    finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt hu, mul_one, hf₁.2.2 u hu x]

lemma weightPeterssonPair_mul_right {D : QuatAlg F} {k : ℕ} {w : QuatWeight F}
    {K : Subgroup D.QuatAdelic} {f₁ f₂ : DefiniteQuatFn D w}
    (hf₂ : f₂ ∈ DefiniteQuatForms D w K) {u : D.QuatAdelic} (hu : u ∈ K) (x y : D.QuatAdelic) :
    weightPeterssonPair D k w f₁ f₂ x (y * u) = weightPeterssonPair D k w f₁ f₂ x y := by
  simp only [weightPeterssonPair, hf₂.2.2 u hu y]

lemma weightPeterssonPair_diagEmb (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (w : QuatWeight F) (hw2 : ∀ τ, 2 ≤ w.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (K : Subgroup D.QuatAdelic) {f₁ f₂ : DefiniteQuatFn D w}
    (hf₁ : f₁ ∈ DefiniteQuatForms D w K) (hf₂ : f₂ ∈ DefiniteQuatForms D w K)
    (γ : D.Carrierˣ) (x y : D.QuatAdelic) :
    weightPeterssonPair D k w f₁ f₂ (D.diagEmb γ * x) (D.diagEmb γ * y) =
      weightPeterssonPair D k w f₁ f₂ x y := by
  simp only [weightPeterssonPair, map_mul, finIdeleNorm_mul, hf₁.2.1 γ x, hf₂.2.1 γ y]
  rw [quatWeightInner_weightRep D hdef w hw2 γ (f₁ x) (f₂ y)]
  have hpow : ∀ τ : InfinitePlace F, (w.k τ : ℤ) - 2 + 2 * w.detPow τ = (k : ℤ) - 2 := fun τ ↦ by
    have := hwk τ; omega
  simp_rw [hpow]
  rw [Complex.ofReal_mul, mul_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    mul_assoc, mul_left_comm ((finIdeleNorm (D.adelicNrd x) ^ ((k : ℤ) - 2) : ℝ) : ℂ),
    ← mul_assoc ((finIdeleNorm (D.adelicNrd (D.diagEmb γ)) ^ ((k : ℤ) - 2) : ℝ) : ℂ),
    prod_realEmb_nrd_mul_finIdeleNorm' D hdef hk γ, one_mul]

omit [IsTotallyReal F] in
lemma diagEmb_centerUnitsIn' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {z : D.Carrierˣ} (hz : z ∈ D.centerUnitsIn K) :
    D.diagEmb z ∈ K ∧ ∀ a : D.QuatAdelic, a * D.diagEmb z = D.diagEmb z * a :=
  ⟨hz.2, fun a ↦ quat_diagEmb_center_comm' D hz.1 a⟩

end EigenformSpan

end Lib.HilbertGalois.QWC
