module

public import Lib.HilbertGalois.Quaternion.IndefFinSet
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Balancing reduced norms and global slash bounds on Shimura curves
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  UpperHalfPlane
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_mem_indefFinSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {B C : Set UpperHalfPlane}
    (hC_cov : ∀ (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane),
      ∃ γ ∈ D.indefCosetStab τ₀ K q.out, (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C)
    {m : ℕ} (hm_pos : 0 < m)
    (hpow_mem : ∀ a : (𝓞 F)ˣ, D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) ∈ K)
    {c_dir : ℝ} (hc_dir : 0 < c_dir)
    (hbal : ∀ y : InfinitePlace F → ℝ, (∀ w : InfinitePlace F, 0 < y w) →
      ∃ ε ∈ totallyPositiveIntegerUnits (K := F),
        ∀ w : InfinitePlace F, c_dir * (∏ v, y v) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
          realEmb w ((ε : 𝓞 F) : F) * y w)
    (q : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) (hz : z ∈ B) :
    ∃ γ ∈ D.indefCosetStab τ₀ K q.out,
      γ.1 ∈ indefFinSet D τ₀ hsplit K B C ((c_dir ^ (2 * m)) ^ (-((Fintype.card (InfinitePlace F) : ℤ) - 1))) q ∧
      (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C := by
  classical
  let _ := isTopologicalRing_adelicRing D
  let U_off := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  let c_max : ℝ := (c_dir ^ (2 * m)) ^ (-((n_inf : ℤ) - 1))
  obtain ⟨γ, hγ, hzC⟩ := hC_cov q z
  have hγ_Kg : D.diagEmb γ.1 ∈ K.map (MulAut.conj q.out).toMonoidHom := hγ
  have h_off : D.adelicNrd (D.diagEmb γ.1) ∈ U_off := by
    let qmk : (New.𝔸f F)ˣ → (New.𝔸f F)ˣ ⧸ U_off := QuotientGroup.mk
    have : DiscreteTopology ((New.𝔸f F)ˣ ⧸ U_off) := QuotientGroup.discreteTopology (New.isOpen_idelesUnitOff (K := F) (S := ∅))
    have hcnrd : Continuous D.adelicNrd := by
      have ⟨_, _, _, _⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
      have heq : (quatNrd (R := New.𝔸f F) (a := algebraMap F (New.𝔸f F) D.a) (b := algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → _) =
          fun x ↦ x.re * x.re - algebraMap F (New.𝔸f F) D.a * (x.imI * x.imI) - algebraMap F (New.𝔸f F) D.b * (x.imJ * x.imJ) +
            (algebraMap F (New.𝔸f F) D.a * algebraMap F (New.𝔸f F) D.b) * (x.imK * x.imK) := by
        ext1 x; change (x * star x).re = _; simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
          QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; ring
      exact (heq ▸ (by fun_prop : Continuous fun x : D.AdelicRing ↦ _)).units_map
    have hcpt_Kq : IsCompact ((K.map (MulAut.conj q.out).toMonoidHom : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
      have : (K.map (MulAut.conj q.out).toMonoidHom : Set D.QuatAdelic) =
          (fun x ↦ q.out * x * q.out⁻¹) '' (K : Set D.QuatAdelic) := by ext x; simp [MulAut.conj_apply]
      rw [this]; exact hcpt.image (by fun_prop)
    have hfin : (qmk '' (D.adelicNrd '' (K.map (MulAut.conj q.out).toMonoidHom : Set D.QuatAdelic))).Finite :=
      ((hcpt_Kq.image hcnrd).image QuotientGroup.continuous_mk).finite_of_discrete
    let _ : Finite (qmk '' (D.adelicNrd '' (K.map (MulAut.conj q.out).toMonoidHom : Set D.QuatAdelic))) := hfin.to_subtype
    let fn : ℕ → qmk '' (D.adelicNrd '' (K.map (MulAut.conj q.out).toMonoidHom : Set D.QuatAdelic)) := fun k ↦
      ⟨qmk (D.adelicNrd ((D.diagEmb γ.1) ^ k)), D.adelicNrd ((D.diagEmb γ.1) ^ k), ⟨_, Subgroup.pow_mem _ hγ_Kg k, rfl⟩, rfl⟩
    obtain ⟨k₁, k₂, hne, hk12⟩ := Finite.exists_ne_map_eq_of_infinite fn
    have hpow : ∃ k : ℕ, 0 < k ∧ D.adelicNrd (D.diagEmb γ.1) ^ k ∈ U_off := by
      have hs {a b : ℕ} (hab : a < b) (h : qmk (D.adelicNrd ((D.diagEmb γ.1) ^ a)) = qmk (D.adelicNrd ((D.diagEmb γ.1) ^ b))) :
          ∃ k : ℕ, 0 < k ∧ D.adelicNrd (D.diagEmb γ.1) ^ k ∈ U_off := by
        refine ⟨b - a, Nat.sub_pos_of_lt hab, (QuotientGroup.eq_one_iff _).mp ?_⟩
        have h1 : (qmk (D.adelicNrd (D.diagEmb γ.1))) ^ a = (qmk (D.adelicNrd (D.diagEmb γ.1))) ^ b := by
          simpa only [qmk, map_pow, QuotientGroup.mk_pow] using h
        have h2 : (qmk (D.adelicNrd (D.diagEmb γ.1))) ^ a * (qmk (D.adelicNrd (D.diagEmb γ.1))) ^ (b - a) =
            (qmk (D.adelicNrd (D.diagEmb γ.1))) ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, ← h1]
        simpa only [qmk, QuotientGroup.mk_pow] using mul_left_cancel h2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hs hlt (congrArg Subtype.val hk12)
      · exact hs hlt (congrArg Subtype.val hk12.symm)
    obtain ⟨k, hk, hmem⟩ := hpow
    rw [New.mem_idelesUnitOff]; intro v _; rw [← adicOrd_eq_zero_iff]
    have h0 := adicOrd_eq_zero_iff.mpr (New.mem_idelesUnitOff.mp hmem v (Set.notMem_empty v))
    rw [adicOrd_pow] at h0; exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  have hnrd0 : D.nrd γ.1.val ≠ 0 := fun h0 ↦ by
    have hpos : 0 < realEmb τ₀ (D.nrd γ.1.val) := γ.2
    rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hnrd_eq : D.adelicNrd (D.diagEmb γ.1) = New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0) :=
    Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
  have hfrac1 : toFractionalIdeal (New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0)) = 1 :=
    toFractionalIdeal_eq_one_iff.mpr fun v ↦ adicOrd_eq_zero_iff.mpr (New.mem_idelesUnitOff.mp (hnrd_eq ▸ h_off) v (Set.notMem_empty v))
  have hspan1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (D.nrd γ.1.val) = 1 := by
    have h := congrArg Units.val hfrac1
    rwa [show toFractionalIdeal (New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0)) =
      toFractionalIdeal (unitEmbedding (𝓞 F) F _) from rfl, toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal] at h
  have hnrd_pos : ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.1.val) := fun τ ↦ by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hnrd_prod1 : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val) = 1 := by
    obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hspan1 ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (D.nrd γ.1.val))
    obtain ⟨a₂, ha₂⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (by
      have hspan2 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((D.nrd γ.1.val)⁻¹) = 1 := by
        rw [← FractionalIdeal.spanSingleton_inv, hspan1, inv_one]
      exact hspan2 ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((D.nrd γ.1.val)⁻¹))
    let uγ : (𝓞 F)ˣ := ⟨a₁, a₂,
      Subtype.ext (by change algebraMap (𝓞 F) F a₁ * algebraMap (𝓞 F) F a₂ = 1; rw [ha₁, ha₂, mul_inv_cancel₀ hnrd0]),
      Subtype.ext (by change algebraMap (𝓞 F) F a₂ * algebraMap (𝓞 F) F a₁ = 1; rw [ha₁, ha₂, inv_mul_cancel₀ hnrd0])⟩
    have hnorm1 : |(Algebra.norm ℚ ((uγ : 𝓞 F) : F) : ℝ)| = 1 := by
      have h1 : (Algebra.norm ℚ ((uγ : 𝓞 F) : F) : ℝ) = ((Algebra.norm ℤ (uγ : 𝓞 F) : ℤ) : ℝ) := by
        exact_mod_cast (Algebra.coe_norm_int (K := F) (uγ : 𝓞 F)).symm
      rcases Int.isUnit_iff.mp ((Units.isUnit uγ).map (Algebra.norm ℤ)) with h2 | h2 <;> simp [h1, h2]
    have hpos_prod : 0 < (Algebra.norm ℚ (D.nrd γ.1.val) : ℝ) := by
      rw [← prod_realEmb_eq_norm']; exact Finset.prod_pos fun τ _ ↦ hnrd_pos τ
    have hpos_u : 0 < (Algebra.norm ℚ ((uγ : 𝓞 F) : F) : ℝ) := by simpa [← ha₁] using hpos_prod
    rw [prod_realEmb_eq_norm', show D.nrd γ.1.val = ((uγ : 𝓞 F) : F) from ha₁.symm, ← abs_of_pos hpos_u, hnorm1]
  obtain ⟨ε, -, hε_bal⟩ := hbal (fun τ ↦ (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))))
    fun τ ↦ Real.rpow_pos_of_pos (hnrd_pos τ) _
  let z_ε : D.Carrierˣ := D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (ε ^ m))
  have hz_pow : z_ε = (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ^ m := by
    simp [z_ε, ← map_pow]
  have hz_pos : z_ε ∈ D.plusGroup τ₀ := by
    change 0 < realEmb τ₀ (D.nrd z_ε.val)
    have hn : D.nrd z_ε.val = ((ε : 𝓞 F) : F) ^ (2 * m) := by
      rw [hz_pow, Units.val_pow_eq_pow_val, map_pow]
      have hn1 : D.nrd (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)).val =
          ((ε : 𝓞 F) : F) ^ 2 := by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
      rw [hn1, ← pow_mul, mul_comm]
    rw [hn, map_pow, mul_comm 2 m, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero m ((map_ne_zero (realEmb τ₀)).mpr
      ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero ε))))
  have hz_stab : (⟨z_ε, hz_pos⟩ : ↥(D.plusGroup τ₀)) ∈ D.indefCosetStab τ₀ K q.out := by
    refine ⟨D.diagEmb z_ε, hpow_mem ε, Units.ext ?_⟩
    change q.out.val * (D.diagEmb z_ε : D.AdelicRing) * q.out.inv = (D.diagEmb z_ε : D.AdelicRing)
    have hcoe : (D.diagEmb z_ε : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing
        (algebraMap F (New.𝔸f F) ((ε ^ m : (𝓞 F)ˣ) : F)) := by
      rw [hz_pow]; push_cast; simp only [map_pow]; congr 1
    rw [hcoe, ← Algebra.commutes, mul_assoc, Units.val_inv, mul_one]
  let γ' : ↥(D.plusGroup τ₀) := γ * ⟨z_ε, hz_pos⟩
  have hγ'_stab : γ' ∈ D.indefCosetStab τ₀ K q.out := Subgroup.mul_mem _ hγ hz_stab
  have hnrd_γ' (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) =
      (realEmb τ ((ε : 𝓞 F) : F)) ^ (2 * m) * realEmb τ (D.nrd γ.1.val) := by
    have hn : D.nrd z_ε.val = ((ε : 𝓞 F) : F) ^ (2 * m) := by
      simp [z_ε, QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq, pow_mul, Units.val_pow_eq_pow_val, map_pow]
    change realEmb τ (D.nrd (γ.1.val * z_ε.val)) = _; rw [map_mul, map_mul, hn, map_pow, mul_comm]
  have hprod_y : ∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))) = 1 := by
    have hp : ∀ s : Finset (InfinitePlace F),
        ∏ τ ∈ s, (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))) =
          (∏ τ ∈ s, realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Real.mul_rpow (hnrd_pos a).le (Finset.prod_nonneg fun τ _ ↦ (hnrd_pos τ).le)]
    rw [hp, hnrd_prod1, Real.one_rpow]
  have hε_lb (τ : InfinitePlace F) : c_dir ^ (2 * m) ≤ realEmb τ (D.nrd γ'.1.val) := by
    have h1 := hε_bal τ; rw [hprod_y, Real.one_rpow, mul_one] at h1
    have h2 := pow_le_pow_left₀ hc_dir.le h1 (2 * m)
    rw [mul_pow, ← Real.rpow_natCast ((realEmb τ (D.nrd γ.1.val)) ^ _), ← Real.rpow_mul (hnrd_pos τ).le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne'],
      Real.rpow_one] at h2
    exact h2.trans_eq (hnrd_γ' τ).symm
  have hprod_γ' : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ'.1.val) = 1 := by
    simp_rw [hnrd_γ', Finset.prod_mul_distrib, hnrd_prod1, mul_one, Finset.prod_pow]
    rw [prod_realEmb_eq_norm']
    have h1 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) = ((Algebra.norm ℤ (ε : 𝓞 F) : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int (K := F) (ε : 𝓞 F)).symm
    rcases Int.isUnit_iff.mp ((Units.isUnit ε).map (Algebra.norm ℤ)) with h2 | h2
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp [pow_mul]
  have hγ'_le (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) ≤ c_max := by
    have hsplit_p := Finset.mul_prod_erase Finset.univ (fun v ↦ realEmb v (D.nrd γ'.1.val)) (Finset.mem_univ τ)
    rw [hprod_γ'] at hsplit_p
    have hprod_other : (c_dir ^ (2 * m)) ^ (n_inf - 1) ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) := by
      calc (c_dir ^ (2 * m)) ^ (n_inf - 1) = ∏ _v ∈ Finset.univ.erase τ, c_dir ^ (2 * m) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
        _ ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ hε_lb v
    calc realEmb τ (D.nrd γ'.1.val) = (∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val))⁻¹ :=
        eq_inv_of_mul_eq_one_left hsplit_p
      _ ≤ ((c_dir ^ (2 * m)) ^ (n_inf - 1))⁻¹ := inv_anti₀ (by positivity) hprod_other
      _ = c_max := by
        dsimp [c_max]; rw [← zpow_natCast, ← zpow_neg]; congr 1
        have h1 : 1 ≤ n_inf := Fintype.card_pos; omega
  have hact_eq : (D.toGL2Real τ₀ hsplit γ'.1) • z = (D.toGL2Real τ₀ hsplit γ.1) • z := by
    have hsc : D.toGL2Real τ₀ hsplit z_ε = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (realEmb τ₀ ((ε ^ m : (𝓞 F)ˣ) : F))
          ((map_ne_zero _).mpr ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero _)))) := by
      apply Units.ext; ext i j
      have h1 : quatMap (realEmb τ₀) z_ε.val = algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ ((ε ^ m : (𝓞 F)ˣ) : F)) := by
        have hbase : quatMap (realEmb τ₀) (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)).val =
            algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ ((ε : (𝓞 F)ˣ) : F)) := by
          apply QuaternionAlgebra.ext <;> simp [QuatAlg.centerUnitsHom, quatMap]
        rw [hz_pow, Units.val_pow_eq_pow_val, map_pow, hbase, ← map_pow (algebraMap ℝ (D.atInfPlace τ₀)),
          ← map_pow (realEmb τ₀), ← map_pow (algebraMap (𝓞 F) F), ← Units.val_pow_eq_pow_val]
      change (Classical.choice hsplit (quatMap (realEmb τ₀) z_ε.val)) i j = _
      rw [h1, (Classical.choice hsplit).commutes, Matrix.algebraMap_eq_diagonal, Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.diagonal_apply]
    rw [show γ'.1 = γ.1 * z_ε from rfl, map_mul, mul_smul, hsc, UpperHalfPlane.glScalar_smul]
  refine ⟨γ', hγ'_stab, ⟨hγ'_stab, fun τ ↦ ⟨(pow_pos hc_dir (2 * m)).trans_le (hε_lb τ), hγ'_le τ⟩, z, hz, hact_eq ▸ hzC⟩,
    hact_eq ▸ hzC⟩

lemma exists_global_slash_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    [Fintype (IndefDoubleCoset D τ₀ K)]
    {B : Set UpperHalfPlane} (hB_cpt : IsCompact B) (hB_ne : B.Nonempty)
    (S_fin : IndefDoubleCoset D τ₀ K → Set D.Carrierˣ)
    (hS_fin : ∀ q : IndefDoubleCoset D τ₀ K, (S_fin q).Finite) :
    ∃ M_glob : ℝ, 0 < M_glob ∧
      ∀ (q : IndefDoubleCoset D τ₀ K) (γ : D.Carrierˣ), γ ∈ S_fin q → ∀ z ∈ B,
        ‖cSlash D τ₀ hsplit w γ z‖ * repNorm D τ₀ w γ ≤ M_glob := by
  classical
  let _ (q : IndefDoubleCoset D τ₀ K) : Fintype (S_fin q) := (hS_fin q).fintype
  have hz_max_ex (q : IndefDoubleCoset D τ₀ K) (γ : S_fin q) :=
    hB_cpt.exists_isMaxOn hB_ne (continuous_norm_cSlash D τ₀ hsplit w γ.1).continuousOn
  let z_max (q : IndefDoubleCoset D τ₀ K) (γ : S_fin q) : UpperHalfPlane := (hz_max_ex q γ).choose
  let f_bd (q : IndefDoubleCoset D τ₀ K) (γ : S_fin q) : ℝ :=
    ‖cSlash D τ₀ hsplit w γ.1 (z_max q γ)‖ * repNorm D τ₀ w γ.1
  let M_glob : ℝ := 1 + ∑ q : IndefDoubleCoset D τ₀ K, ∑ γ : S_fin q, f_bd q γ
  refine ⟨M_glob, ?_, fun q γ hγ z hz ↦ ?_⟩
  · have hnn : 0 ≤ ∑ q : IndefDoubleCoset D τ₀ K, ∑ γ : S_fin q, f_bd q γ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (repNorm_nonneg D τ₀ w _)
    linarith
  · have h1 : ‖cSlash D τ₀ hsplit w γ z‖ ≤ ‖cSlash D τ₀ hsplit w γ (z_max q ⟨γ, hγ⟩)‖ :=
      (hz_max_ex q ⟨γ, hγ⟩).choose_spec.2 hz
    have h2 : ‖cSlash D τ₀ hsplit w γ z‖ * repNorm D τ₀ w γ ≤ f_bd q ⟨γ, hγ⟩ :=
      mul_le_mul_of_nonneg_right h1 (repNorm_nonneg D τ₀ w γ)
    have h3 : f_bd q ⟨γ, hγ⟩ ≤ ∑ γ₀ : S_fin q, f_bd q γ₀ :=
      Finset.single_le_sum (f := f_bd q) (fun γ₀ _ ↦ mul_nonneg (norm_nonneg _) (repNorm_nonneg D τ₀ w _))
        (Finset.mem_univ (⟨γ, hγ⟩ : S_fin q))
    have h4 : ∑ γ₀ : S_fin q, f_bd q γ₀ ≤ ∑ q' : IndefDoubleCoset D τ₀ K, ∑ γ₀ : S_fin q', f_bd q' γ₀ :=
      Finset.single_le_sum (f := fun q' ↦ ∑ γ₀ : S_fin q', f_bd q' γ₀)
        (fun q' _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
        (repNorm_nonneg D τ₀ w _)) (Finset.mem_univ q)
    dsimp [M_glob]; linarith


end Lib.HilbertGalois
