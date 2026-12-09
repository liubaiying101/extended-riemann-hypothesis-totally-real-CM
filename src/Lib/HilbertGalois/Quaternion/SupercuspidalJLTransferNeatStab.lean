module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferCenter
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Central compatibility and projective centralizers for `K_indef`

Provides:
- `def_weightRep_center_eq_one`, `indefCentralCompat_indefLevel`,
- `quatProjCentralizer_indefLevel_eq_elemCentralizer`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma symMatrix_smul_one_neat (n : ℕ) (c : ℂ) :
    symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
  ext i j
  have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) =
      MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have hx0 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C c * MvPolynomial.X 0 := by simp [symLinHom]
  have hx1 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) =
      MvPolynomial.C c * MvPolynomial.X 1 := by simp [symLinHom]
  have hpow : n - j.1 + j.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
  dsimp [symMatrix]
  rw [hmon, map_mul, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow,
    show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
        (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1 + j.1)) *
          (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
      rw [pow_add, map_mul, map_pow, map_pow]; ring,
    hpow, ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have hinj : (symExp n j = symExp n i) ↔ i = j :=
    ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm),
     fun h ↦ by subst h; rfl⟩
  simp [Matrix.one_apply, hinj]

private lemma prod_realEmb_eq_norm_neat (x : F) :
    ∏ τ : InfinitePlace F, realEmb τ x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ τ : InfinitePlace F, realEmb τ x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding
      ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      _ _ fun _ ↦ rfl
  exact_mod_cast h

omit [NumberField F] in
private lemma toGL2Complex_center (D : QuatAlg F) (τ : InfinitePlace F) (a : Fˣ) :
    (D.toGL2Complex τ (D.centerUnitsHom a)).val = (realEmb τ (a : F) : ℂ) • 1 := by
  have hEmb : τ.embedding (a : F) = (realEmb τ (a : F) : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) _).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QuatAlg.toGL2Complex, quatComplexSplit, QuatAlg.centerUnitsHom, quatMap] <;>
    exact hEmb

lemma def_weightRep_center_eq_one (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u_v : (New.LocInt v₀)ˣ,
      Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1)
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hcent : ∀ a : Fˣ, D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K' →
      ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (k : ℕ) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {γ : D_inf.Carrierˣ} (hγ : γ ∈ D_inf.centerUnitsIn K₀) :
    D_inf.weightRep w γ = 1 := by
  obtain ⟨a, rfl⟩ := hγ.1
  have hnorm : Algebra.norm ℚ (a : F) = 1 :=
    centerUnits_norm_eq_one D_inf v₀ φ_inf ω m hω_triv K' K₀ hK₀_le hK₀_char hcent hγ
  refine LinearMap.ext fun f ↦ funext fun idx ↦ ?_
  change (∑ idx' : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
      ((∏ τ : InfinitePlace F, ((D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).det.val) ^ w.detPow τ) *
        ∏ τ : InfinitePlace F, symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).val
          (idx τ) (idx' τ)) * f idx') = f idx
  have hterm (τ : InfinitePlace F) (i j : Fin (w.k τ - 2 + 1)) :
      ((D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).det.val) ^ w.detPow τ *
        symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).val i j =
      (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2) * if i = j then 1 else 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, toGL2Complex_center, Matrix.det_smul, Matrix.det_one,
      mul_one, Fintype.card_fin, symMatrix_smul_one_neat]
    have hne : (realEmb τ (a : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr a.ne_zero)
    have hexp : (2 : ℤ) * w.detPow τ + ((w.k τ - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
      have := hconst τ; have := hw τ; omega
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [← zpow_natCast (realEmb τ (a : F) : ℂ) 2, ← _root_.zpow_mul,
        ← zpow_natCast (realEmb τ (a : F) : ℂ) (w.k τ - 2), ← zpow_add₀ hne,
        Nat.cast_ofNat, hexp]
    · simp
  have hfac : ∀ idx', ((∏ τ, ((D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).det.val) ^ w.detPow τ) *
      ∏ τ, symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ (D_inf.centerUnitsHom a)).val (idx τ) (idx' τ)) =
      if idx = idx' then (∏ τ : InfinitePlace F, (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2)) else 0 := by
    intro idx'
    rw [← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    by_cases heq : idx = idx'
    · subst heq; simp
    · have h1 : ¬ ∀ i ∈ Finset.univ, idx i = idx' i :=
        fun h ↦ heq (funext fun τ ↦ h τ (Finset.mem_univ τ))
      simp only [heq, h1, ↓reduceIte, mul_zero]
  simp_rw [hfac]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hprod : ∏ τ : InfinitePlace F, (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2) = 1 := by
    rw [Finset.prod_zpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm_neat, hnorm]; simp
  rw [hprod, one_mul]

lemma indefCentralCompat_indefLevel (D_inf D_v₀ : QuatAlg F) (τ₀ : InfinitePlace F)
    (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u_v : (New.LocInt v₀)ˣ,
      Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1)
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (hcent : ∀ a : Fˣ, D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K' →
      ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder)
    (k : ℕ) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) :
    IndefCentralCompat D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m) := by
  intro a ha
  have ha_inf := (centerUnitsIn_indefLevel_iff D_inf D_v₀ v₀ φ_inf φ_indef S K₀ K' hK₀_le
    hK'_away hK₀_char hmax_v₀ iso 𝒪₀ a).mpr ha
  have hnorm : Algebra.norm ℚ (a : F) = 1 :=
    centerUnits_norm_eq_one D_inf v₀ φ_inf ω m hω_triv K' K₀ hK₀_le hK₀_char hcent ha_inf
  refine LinearMap.ext fun f ↦ funext fun idx ↦ ?_
  change _ = ∑ idx' : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
      ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((D_v₀.toGL2Complex τ.1 (D_v₀.centerUnitsHom a)).det.val) ^ w.detPow τ.1) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        symMatrix (w.k τ.1 - 2) (D_v₀.toGL2Complex τ.1 (D_v₀.centerUnitsHom a)).val
          (idx τ) (idx' τ)) * f idx'
  have hterm (τ : InfinitePlace F) (i j : Fin (w.k τ - 2 + 1)) :
      ((D_v₀.toGL2Complex τ (D_v₀.centerUnitsHom a)).det.val) ^ w.detPow τ *
        symMatrix (w.k τ - 2) (D_v₀.toGL2Complex τ (D_v₀.centerUnitsHom a)).val i j =
      (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2) * if i = j then 1 else 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, toGL2Complex_center, Matrix.det_smul, Matrix.det_one,
      mul_one, Fintype.card_fin, symMatrix_smul_one_neat]
    have hne : (realEmb τ (a : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr a.ne_zero)
    have hexp : (2 : ℤ) * w.detPow τ + ((w.k τ - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
      have := hconst τ; have := hw τ; omega
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [← zpow_natCast (realEmb τ (a : F) : ℂ) 2, ← _root_.zpow_mul,
        ← zpow_natCast (realEmb τ (a : F) : ℂ) (w.k τ - 2), ← zpow_add₀ hne,
        Nat.cast_ofNat, hexp]
    · simp
  have hfac : ∀ idx', ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((D_v₀.toGL2Complex τ.1 (D_v₀.centerUnitsHom a)).det.val) ^ w.detPow τ.1) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        symMatrix (w.k τ.1 - 2) (D_v₀.toGL2Complex τ.1 (D_v₀.centerUnitsHom a)).val
          (idx τ) (idx' τ)) =
      if idx = idx' then (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (realEmb τ.1 (a : F) : ℂ) ^ ((k : ℤ) - 2)) else 0 := by
    intro idx'
    rw [← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    by_cases heq : idx = idx'
    · subst heq; simp
    · have h1 : ¬ ∀ i ∈ Finset.univ, idx i = idx' i :=
        fun h ↦ heq (funext fun τ ↦ h τ (Finset.mem_univ τ))
      simp only [heq, h1, ↓reduceIte, mul_zero]
  simp_rw [hfac]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfull : (realEmb τ₀ (a : F) : ℂ) ^ ((k : ℤ) - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (a : F) : ℂ) ^ ((k : ℤ) - 2) = 1 := by
    rw [Fintype.prod_equiv (Equiv.subtypeEquivRight fun τ ↦ by simp)
        (fun τ : {τ // τ ≠ τ₀} ↦ (realEmb τ.1 (a : F) : ℂ) ^ ((k : ℤ) - 2))
        (fun τ : {τ // τ ∈ Finset.univ.erase τ₀} ↦ (realEmb τ.1 (a : F) : ℂ) ^ ((k : ℤ) - 2))
        (fun _ ↦ rfl),
      Finset.prod_coe_sort (Finset.univ.erase τ₀) (fun τ ↦ (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2)),
      Finset.mul_prod_erase Finset.univ (fun τ ↦ (realEmb τ (a : F) : ℂ) ^ ((k : ℤ) - 2))
        (Finset.mem_univ τ₀),
      Finset.prod_zpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm_neat, hnorm]
    simp
  have hne₀ : (realEmb τ₀ (a : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr a.ne_zero)
  have hpow_eq : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (a : F) : ℂ) ^ ((k : ℤ) - 2)) =
      (realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) := by
    have hexp : (2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ) = -((k : ℤ) - 2) := by
      have := hconst τ₀; omega
    rw [hexp, _root_.zpow_neg]
    exact eq_inv_of_mul_eq_one_right hfull
  rw [hpow_eq]; rfl

omit [NumberField.IsTotallyReal F] in
lemma quatProjCentralizer_indefLevel_eq_elemCentralizer
    {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) {m : ℕ} (hm : quatNeatDepth v₀ ≤ m) (δ' : D_v₀.Carrierˣ) :
    quatProjCentralizer D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ' = elemCentralizer δ' := by
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ by
    show t * δ' * t⁻¹ * δ'⁻¹ ∈ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)
    rw [show t * δ' = δ' * t from ht]; simp)
  have hz : t * δ' * t⁻¹ * δ'⁻¹ ∈ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m) := ht
  obtain ⟨a, ha_eq⟩ := hz.1
  have hconj : t * δ' * t⁻¹ = D_v₀.centerUnitsHom a * δ' := by
    rw [ha_eq]; group
  have hnrd : D_v₀.nrd (t.1 * δ'.1 * t.inv) = D_v₀.nrd (D_v₀.centerUnitsHom a * δ').1 :=
    congrArg (fun u : D_v₀.Carrierˣ ↦ D_v₀.nrd u.1) hconj
  have hnrdL : D_v₀.nrd (t.1 * δ'.1 * t.inv) = D_v₀.nrd δ'.1 := by
    rw [map_mul, map_mul, mul_comm (D_v₀.nrd t.1 * D_v₀.nrd δ'.1), ← mul_assoc, ← map_mul,
      t.inv_val, map_one, one_mul]
  have hnrdR : D_v₀.nrd (D_v₀.centerUnitsHom a * δ').1 = a.1 ^ 2 * D_v₀.nrd δ'.1 := by
    rw [Units.val_mul, map_mul, show D_v₀.nrd (D_v₀.centerUnitsHom a).1 = a.1 ^ 2 by
      simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]]
  have ha2 : a.1 ^ 2 = 1 := by
    have hδ0 : D_v₀.nrd δ'.1 ≠ 0 := fun h0 ↦ by
      have h1 : D_v₀.nrd (1 : D_v₀.Carrier) = 1 := map_one D_v₀.nrd
      rw [← δ'.val_inv, map_mul, h0, zero_mul] at h1; exact one_ne_zero h1.symm
    exact mul_right_cancel₀ hδ0 (by rw [← hnrdR, ← hnrd, hnrdL, one_mul])
  rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
  · have h1 : D_v₀.centerUnitsHom a = 1 := Units.ext (by simp [QuatAlg.centerUnitsHom, ha1])
    rw [h1, one_mul] at hconj
    exact mul_right_cancel (b := t⁻¹) (by simpa [mul_assoc] using hconj)
  · exfalso
    have hneg : (-1 : D_v₀.Carrierˣ) ∈ (indefLevelSubgroup iso 𝒪₀ m).comap D_v₀.diagEmb := by
      have h := hz.2
      rw [← ha_eq, show D_v₀.centerUnitsHom a = (-1 : D_v₀.Carrierˣ) from
        Units.ext (by simp [QuatAlg.centerUnitsHom, ha1])] at h
      exact h
    have hloc : (-1 : (D_v₀.atFinPlace v₀)ˣ) ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
      have h1 : D_v₀.evalAt v₀ (D_v₀.diagEmb (-1)) = -1 := by
        rw [show (-1 : D_v₀.Carrierˣ) = D_v₀.centerUnitsHom (-1) from
            Units.ext (by simp [QuatAlg.centerUnitsHom]), center_evalAt_scalar]
        exact Units.ext (by simp)
      exact h1 ▸ hneg.2
    exact not_neg_one_mem_divCongruence D_v₀ 𝒪₀ v₀ hm hloc

end Lib.HilbertGalois.SJL
