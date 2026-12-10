module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP09
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP14
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma divOrderUnits_mem_iff_maxLocalOrder (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (x : (D.atFinPlace v₀)ˣ) :
    x ∈ divOrderUnits D 𝒪 v₀ ↔ Valued.v (quatNrd x.1) = 1 := by
  have hloc := localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [hloc] at hx1 hx2
    have hm : Valued.v (quatNrd x.1) * Valued.v (quatNrd x.inv) = 1 := by
      rw [← map_mul, ← map_mul, x.val_inv, map_one, map_one]
    refine le_antisymm hx1 ?_
    by_contra! hlt
    have hlt1 : Valued.v (quatNrd x.1) * Valued.v (quatNrd x.inv) < 1 :=
      (mul_le_of_le_one_right zero_le hx2).trans_lt hlt
    exact hlt1.ne hm
  · intro h1
    have hinv1 : Valued.v (quatNrd x.inv) = 1 := by
      have hm : Valued.v (quatNrd x.1) * Valued.v (quatNrd x.inv) = 1 := by
        rw [← map_mul, ← map_mul, x.val_inv, map_one, map_one]
      rwa [h1, one_mul] at hm
    exact ⟨hloc ▸ h1.le, hloc ▸ hinv1.le⟩

def scalarDivMap (D : QuatAlg F) (v₀ : New.FinPlace F) :
    (New.LocInt v₀)ˣ →* (D.atFinPlace v₀)ˣ :=
  Units.map ((algebraMap (New.LocField v₀) (D.atFinPlace v₀)).comp
    (algebraMap (New.LocInt v₀) (New.LocField v₀))).toMonoidHom

def scalarDiv (D : QuatAlg F) (v₀ : New.FinPlace F) : Subgroup (D.atFinPlace v₀)ˣ :=
  (scalarDivMap D v₀).range

def H_Div (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ) :
    Subgroup (D.atFinPlace v₀)ˣ :=
  scalarDiv D v₀ ⊔ divCongruence D 𝒪 v₀ (m - 1)

omit [IsTotallyReal F] in
lemma scalarDiv_mem_divOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (v₀ : New.FinPlace F) (z : (New.LocInt v₀)ˣ) :
    scalarDivMap D v₀ z ∈ divOrderUnits D 𝒪 v₀ := by
  refine ⟨Subring.subset_closure (Or.inl ⟨z.1, rfl⟩), Subring.subset_closure (Or.inl ⟨z.inv, rfl⟩)⟩

omit [IsTotallyReal F] in
lemma H_Div_le_divOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ) :
    H_Div D 𝒪 v₀ m ≤ divOrderUnits D 𝒪 v₀ :=
  sup_le (by rintro _ ⟨z, rfl⟩; exact scalarDiv_mem_divOrderUnits D 𝒪 v₀ z)
    (fun _ hk ↦ hk.1)

omit [IsTotallyReal F] in
lemma H_Div_mem_iff (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ)
    {x : (D.atFinPlace v₀)ˣ} :
    x ∈ H_Div D 𝒪 v₀ m ↔
      ∃ (z : (New.LocInt v₀)ˣ) (k : divCongruence D 𝒪 v₀ (m - 1)),
        x = scalarDivMap D v₀ z * k.1 := by
  have hnorm : (scalarDiv D v₀).Normal :=
    { conj_mem := by
        rintro _ ⟨z, rfl⟩ g
        refine ⟨z, Units.ext ?_⟩
        change algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z : New.LocField v₀) =
          g.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z : New.LocField v₀) * g.inv
        rw [← Algebra.commutes, mul_assoc, g.val_inv, mul_one] }
  rw [H_Div, subgroup_mem_sup_of_normal _ _ hnorm]
  constructor
  · rintro ⟨a, ⟨z, rfl⟩, b, hb, rfl⟩; exact ⟨z, ⟨b, hb⟩, rfl⟩
  · rintro ⟨z, k, rfl⟩; exact ⟨scalarDivMap D v₀ z, ⟨z, rfl⟩, k.1, k.2, rfl⟩

def congDivVal (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (k : divCongruence D 𝒪 v₀ (m - 1)) : maxLocalOrder D v₀ hram :=
  ⟨algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀)⁻¹ ^ m) * (k.1.1 - 1), by
    obtain ⟨y, hy, hyk⟩ := k.2.2
    have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
      Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
    have hpow_eq : ((New.uniformizer v₀ : New.LocField v₀) ^ ((m - 1) + 1)) =
        (New.uniformizer v₀ : New.LocField v₀) ^ m := by congr 1; omega
    rw [hyk, hpow_eq, ← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
      ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, map_one, one_mul]
    rw [← localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram]
    exact hy⟩

omit [IsTotallyReal F] in
lemma congDivVal_eq (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (k : divCongruence D 𝒪 v₀ (m - 1)) :
    k.1.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ m) * (congDivVal D 𝒪 hmax v₀ hram m hm k).1 := by
  have hϖ_ne : (New.uniformizer v₀ : New.LocField v₀) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hdiff : algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ m) *
      (congDivVal D 𝒪 hmax v₀ hram m hm k).1 = k.1.1 - 1 := by
    change algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ m) *
        (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          ((New.uniformizer v₀ : New.LocField v₀)⁻¹ ^ m) * (k.1.1 - 1)) = k.1.1 - 1
    rw [← mul_assoc, ← RingHom.map_mul, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, map_one, one_mul]
  rw [hdiff]
  abel

omit [IsTotallyReal F] in
lemma psiDiv_wellDef (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {z₁ z₂ : (New.LocInt v₀)ˣ} {k₁ k₂ : divCongruence D 𝒪 v₀ (m - 1)}
    (heq : scalarDivMap D v₀ z₁ * k₁.1 = scalarDivMap D v₀ z₂ * k₂.1) :
    ω z₁ * (u (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm k₁).1),
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 (congDivVal D 𝒪 hmax v₀ hram m hm k₁).2))⟩)).toMul =
      ω z₂ * (u (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm k₂).1),
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 (congDivVal D 𝒪 hmax v₀ hram m hm k₂).2))⟩)).toMul := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  let z₀ : (New.LocInt v₀)ˣ := z₂⁻¹ * z₁
  have hk_rel : scalarDivMap D v₀ z₀ * k₁.1 = k₂.1 := by
    calc scalarDivMap D v₀ z₀ * k₁.1
        = (scalarDivMap D v₀ z₂)⁻¹ * (scalarDivMap D v₀ z₁ * k₁.1) := by
            dsimp [z₀]; rw [map_mul, map_inv, mul_assoc]
      _ = (scalarDivMap D v₀ z₂)⁻¹ * (scalarDivMap D v₀ z₂ * k₂.1) := by rw [heq]
      _ = k₂.1 := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hz₀_cong : scalarDivMap D v₀ z₀ ∈ divCongruence D 𝒪 v₀ (m - 1) := by
    have : scalarDivMap D v₀ z₀ = k₂.1 * k₁.1⁻¹ := by rw [← hk_rel, mul_inv_cancel_right]
    rw [this]; exact (divCongruence D 𝒪 v₀ (m - 1)).mul_mem k₂.2 ((divCongruence D 𝒪 v₀ (m - 1)).inv_mem k₁.2)
  obtain ⟨yz, hyz, hyz_eq⟩ := hz₀_cong.2
  have hyz_max : yz ∈ maxLocalOrder D v₀ hram := (localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram) ▸ hyz
  have htz_eq : algebraMap K (D.atFinPlace v₀) (((z₀ : New.LocInt v₀) : K) - 1) =
      algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * yz := by
    have hpow : (New.uniformizer v₀ : K) ^ ((m - 1) + 1) = ϖ ^ m := by congr 1; omega
    rw [← hpow, ← hyz_eq, map_sub, map_one]; rfl
  let t_val : K := (((z₀ : New.LocInt v₀) : K) - 1) / ϖ ^ m
  let t_int : New.LocInt v₀ := ⟨t_val, by
    rw [New.mem_LocInt]
    have h2 : yz = algebraMap K (D.atFinPlace v₀) t_val := by
      have hpow_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_ne
      calc yz = algebraMap K (D.atFinPlace v₀) (ϖ ^ m)⁻¹ *
            (algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * yz) := by
              rw [← mul_assoc, ← (algebraMap K (D.atFinPlace v₀)).map_mul,
                inv_mul_cancel₀ hpow_ne, map_one, one_mul]
        _ = algebraMap K (D.atFinPlace v₀) t_val := by
            dsimp [t_val]; rw [← htz_eq, div_eq_inv_mul, (algebraMap K (D.atFinPlace v₀)).map_mul]
    have hv2 : Valued.v t_val ^ 2 ≤ 1 := by
      rw [← map_pow, ← quatNrd_algebraMap, ← h2]; exact hyz_max
    by_contra! hgt
    have hgt2 : 1 < Valued.v t_val ^ 2 := by
      rw [sq]; exact lt_of_lt_of_le hgt (le_mul_of_one_le_right zero_le hgt.le)
    exact not_lt_of_ge hv2 hgt2⟩
  have hzt_def : ((z₀ : New.LocInt v₀) : K) = 1 + ϖ ^ (m : ℤ) * (t_int : K) := by
    have hpow_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_ne
    change ((z₀ : New.LocInt v₀) : K) = 1 + ϖ ^ (m : ℤ) * ((((z₀ : New.LocInt v₀) : K) - 1) / ϖ ^ m)
    rw [zpow_natCast, mul_div_cancel₀ _ hpow_ne]; ring
  have hω_z₀ : (u (IsLocalRing.residue (New.LocInt v₀) t_int)).toMul = ω z₀ := hu t_int z₀ hzt_def
  let y₁ := congDivVal D 𝒪 hmax v₀ hram m hm k₁
  let y₂ := congDivVal D 𝒪 hmax v₀ hram m hm k₂
  have hy_rel : y₂.1 = algebraMap K (D.atFinPlace v₀) (t_int : K) + y₁.1 +
      algebraMap K (D.atFinPlace v₀) (ϖ ^ m * (t_int : K)) * y₁.1 := by
    have hk_val := congrArg Units.val hk_rel
    change algebraMap K (D.atFinPlace v₀) ((z₀ : New.LocInt v₀) : K) * k₁.1.1 = k₂.1.1 at hk_val
    have hk₁_eq := congDivVal_eq D 𝒪 hmax v₀ hram m hm k₁
    have hk₂_eq := congDivVal_eq D 𝒪 hmax v₀ hram m hm k₂
    change k₁.1.1 = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₁.1 at hk₁_eq
    change k₂.1.1 = 1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₂.1 at hk₂_eq
    rw [hk₁_eq, hk₂_eq, hzt_def, map_add, map_mul, map_one, zpow_natCast] at hk_val
    have hϖ_m_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_ne
    have hcomm1 : algebraMap K (D.atFinPlace v₀) (t_int : K) * algebraMap K (D.atFinPlace v₀) (ϖ ^ m) =
        algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * algebraMap K (D.atFinPlace v₀) (t_int : K) := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hdiff : algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₂.1 =
        algebraMap K (D.atFinPlace v₀) (ϖ ^ m) *
          (algebraMap K (D.atFinPlace v₀) (t_int : K) + y₁.1 +
           algebraMap K (D.atFinPlace v₀) (ϖ ^ m * (t_int : K)) * y₁.1) := by
      calc algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₂.1
          = (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₂.1) - 1 := by abel
        _ = (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * algebraMap K (D.atFinPlace v₀) (t_int : K)) *
              (1 + algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₁.1) - 1 := by rw [← hk_val]
        _ = algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * algebraMap K (D.atFinPlace v₀) (t_int : K) +
              algebraMap K (D.atFinPlace v₀) (ϖ ^ m) * y₁.1 +
              algebraMap K (D.atFinPlace v₀) (ϖ ^ m) *
                ((algebraMap K (D.atFinPlace v₀) (t_int : K) *
                  algebraMap K (D.atFinPlace v₀) (ϖ ^ m)) * y₁.1) := by noncomm_ring
        _ = algebraMap K (D.atFinPlace v₀) (ϖ ^ m) *
              (algebraMap K (D.atFinPlace v₀) (t_int : K) + y₁.1 +
               algebraMap K (D.atFinPlace v₀) (ϖ ^ m * (t_int : K)) * y₁.1) := by
            rw [hcomm1]; simp only [RingHom.map_mul]; noncomm_ring
    have := congrArg (algebraMap K (D.atFinPlace v₀) (ϖ ^ m)⁻¹ * ·) hdiff
    simpa only [← mul_assoc, ← (algebraMap K (D.atFinPlace v₀)).map_mul,
      inv_mul_cancel₀ hϖ_m_ne, map_one, one_mul] using this
  have htrd_eq : quatTrd (b_D.1 * y₂.1) = (t_int : K) + quatTrd (b_D.1 * y₁.1) +
      ϖ ^ m * (t_int : K) * quatTrd (b_D.1 * y₁.1) := by
    rw [hy_rel, mul_add, mul_add, map_add, map_add]
    have ht1 : quatTrd (b_D.1 * algebraMap K (D.atFinPlace v₀) (t_int : K)) = (t_int : K) := by
      rw [← Algebra.commutes, quatNrd_sub_algebraMap_mul, hb_trd, mul_one]
    have ht2 : quatTrd (b_D.1 * (algebraMap K (D.atFinPlace v₀) (ϖ ^ m * (t_int : K)) * y₁.1)) =
        ϖ ^ m * (t_int : K) * quatTrd (b_D.1 * y₁.1) := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, quatNrd_sub_algebraMap_mul]
    rw [ht1, ht2]
  have hres_eq : IsLocalRing.residue (New.LocInt v₀)
        ⟨quatTrd (b_D.1 * y₂.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₂.2))⟩ =
      IsLocalRing.residue (New.LocInt v₀) t_int +
        IsLocalRing.residue (New.LocInt v₀)
          ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩ := by
    let err_int : New.LocInt v₀ := ⟨ϖ ^ m * (t_int : K) * quatTrd (b_D.1 * y₁.1), by
      rw [New.mem_LocInt, map_mul, map_mul, map_pow, New.v_uniformizer]
      have h1 : (WithZero.exp (-1 : ℤ)) ^ m ≤ 1 := pow_le_one₀ zero_le (WithZero.exp_le_exp.mpr (by omega))
      have h2 := mul_le_mul' h1 (New.mem_LocInt.mp t_int.property)
      rw [mul_one] at h2
      exact (mul_le_mul' h2 (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))).trans (by simp)⟩
    have herr0 : IsLocalRing.residue (New.LocInt v₀) err_int = 0 := by
      rw [residue_eq_zero_iff_v_lt_one]
      change Valued.v (ϖ ^ m * (t_int : K) * quatTrd (b_D.1 * y₁.1)) < 1
      rw [map_mul, map_mul, map_pow, New.v_uniformizer]
      have hlt : (WithZero.exp (-1 : ℤ)) ^ m < 1 := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      have hle2 : Valued.v (t_int : K) * Valued.v (quatTrd (b_D.1 * y₁.1)) ≤ 1 := by
        calc Valued.v (t_int : K) * Valued.v (quatTrd (b_D.1 * y₁.1))
            ≤ 1 * 1 := mul_le_mul' (New.mem_LocInt.mp t_int.property)
              (v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))
          _ = 1 := one_mul 1
      rw [mul_assoc]
      exact (mul_le_of_le_one_right zero_le hle2).trans_lt hlt
    have hsum_int : (⟨quatTrd (b_D.1 * y₂.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₂.2))⟩ : New.LocInt v₀) =
        t_int + ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩ + err_int := Subtype.ext htrd_eq
    rw [hsum_int, map_add, map_add, herr0, add_zero]
  rw [hres_eq, map_add, toMul_add, hω_z₀]
  have hz₀_ω : ω z₀ = (ω z₂)⁻¹ * ω z₁ := by dsimp [z₀]; rw [map_mul, map_inv]
  rw [hz₀_ω]
  calc ω z₁ * (u (IsLocalRing.residue (New.LocInt v₀)
          ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩)).toMul
      = (ω z₂ * (ω z₂)⁻¹) * (ω z₁ * (u (IsLocalRing.residue (New.LocInt v₀)
          ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩)).toMul) := by simp
    _ = ω z₂ * ((ω z₂)⁻¹ * ω z₁ * (u (IsLocalRing.residue (New.LocInt v₀)
          ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩)).toMul) := by group

omit [IsTotallyReal F] in
lemma psiDiv_congDivVal_mul_res (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (b_D : maxLocalOrder D v₀ hram) (k₁ k₂ : divCongruence D 𝒪 v₀ (m - 1)) :
    IsLocalRing.residue (New.LocInt v₀)
        ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm (k₁ * k₂)).1),
          New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2
              (congDivVal D 𝒪 hmax v₀ hram m hm (k₁ * k₂)).2))⟩ =
      IsLocalRing.residue (New.LocInt v₀)
        ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm k₁).1),
          New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2
              (congDivVal D 𝒪 hmax v₀ hram m hm k₁).2))⟩ +
      IsLocalRing.residue (New.LocInt v₀)
        ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm k₂).1),
          New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2
              (congDivVal D 𝒪 hmax v₀ hram m hm k₂).2))⟩ := by
  let y₁ := congDivVal D 𝒪 hmax v₀ hram m hm k₁
  let y₂ := congDivVal D 𝒪 hmax v₀ hram m hm k₂
  let y₁₂ := congDivVal D 𝒪 hmax v₀ hram m hm (k₁ * k₂)
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hy₁₂_eq : y₁₂.1 = y₁.1 + y₂.1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * (y₁.1 * y₂.1) := by
    have hk_eq : (k₁ * k₂).1.1 = k₁.1.1 * k₂.1.1 := rfl
    have h12 := congDivVal_eq D 𝒪 hmax v₀ hram m hm (k₁ * k₂)
    have h1 := congDivVal_eq D 𝒪 hmax v₀ hram m hm k₁
    have h2 := congDivVal_eq D 𝒪 hmax v₀ hram m hm k₂
    change (k₁ * k₂).1.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * y₁₂.1 at h12
    change k₁.1.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * y₁.1 at h1
    change k₂.1.1 = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * y₂.1 at h2
    rw [h12, h1, h2] at hk_eq
    have hcomm1 : y₁.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * y₁.1 := (Algebra.commutes _ _).symm
    let p : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m)
    have hdiff : p * y₁₂.1 = p * (y₁.1 + y₂.1 + p * (y₁.1 * y₂.1)) := by
      have hk' : 1 + p * y₁₂.1 = (1 + p * y₁.1) * (1 + p * y₂.1) := hk_eq
      calc p * y₁₂.1 = (1 + p * y₁₂.1) - 1 := by abel
        _ = (1 + p * y₁.1) * (1 + p * y₂.1) - 1 := by rw [hk']
        _ = p * y₁.1 + p * y₂.1 + p * (y₁.1 * p) * y₂.1 := by noncomm_ring
        _ = p * y₁.1 + p * y₂.1 + p * (p * y₁.1) * y₂.1 := by rw [hcomm1]
        _ = p * (y₁.1 + y₂.1 + p * (y₁.1 * y₂.1)) := by noncomm_ring
    have hϖ_m_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_ne
    have hm1 : algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m)⁻¹ * p = 1 :=
      calc algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m)⁻¹ *
            algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m)
          = algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((ϖ ^ m)⁻¹ * ϖ ^ m) :=
            (RingHom.map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hϖ_m_ne, map_one]
    have := congrArg (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m)⁻¹ * ·) hdiff
    simpa only [← mul_assoc, hm1, one_mul] using this
  have htrd_add : quatTrd (b_D.1 * y₁₂.1) = quatTrd (b_D.1 * y₁.1) + quatTrd (b_D.1 * y₂.1) +
      ϖ ^ m * quatTrd (b_D.1 * (y₁.1 * y₂.1)) := by
    rw [hy₁₂_eq, mul_add, mul_add, map_add, map_add]
    have hcom : quatTrd (b_D.1 * (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ m) * (y₁.1 * y₂.1))) =
        ϖ ^ m * quatTrd (b_D.1 * (y₁.1 * y₂.1)) := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, quatNrd_sub_algebraMap_mul]
    rw [hcom]
  let err_int : New.LocInt v₀ := ⟨ϖ ^ m * quatTrd (b_D.1 * (y₁.1 * y₂.1)), by
    rw [New.mem_LocInt, map_mul, map_pow, New.v_uniformizer]
    have h1 : (WithZero.exp (-1 : ℤ)) ^ m ≤ 1 := pow_le_one₀ zero_le (WithZero.exp_le_exp.mpr (by omega))
    exact (mul_le_mul' h1 (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
      ((maxLocalOrder D v₀ hram).mul_mem b_D.2 ((maxLocalOrder D v₀ hram).mul_mem y₁.2 y₂.2)))).trans
      (by simp)⟩
  have herr0 : IsLocalRing.residue (New.LocInt v₀) err_int = 0 := by
    rw [residue_eq_zero_iff_v_lt_one]
    change Valued.v (ϖ ^ m * quatTrd (b_D.1 * (y₁.1 * y₂.1))) < 1
    rw [map_mul, map_pow, New.v_uniformizer]
    have hlt : (WithZero.exp (-1 : ℤ)) ^ m < 1 := by
      rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    exact (mul_le_of_le_one_right zero_le (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
      ((maxLocalOrder D v₀ hram).mul_mem b_D.2 ((maxLocalOrder D v₀ hram).mul_mem y₁.2 y₂.2)))).trans_lt hlt
  have hsum : (⟨quatTrd (b_D.1 * y₁₂.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁₂.2))⟩ : New.LocInt v₀) =
      ⟨quatTrd (b_D.1 * y₁.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₁.2))⟩ +
      ⟨quatTrd (b_D.1 * y₂.1), New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y₂.2))⟩ + err_int := Subtype.ext htrd_add
  rw [hsum, map_add, map_add, herr0, add_zero]

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
