module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Codimension `≥ 2` at `FormalRingQ0Lat.augIdeal`

1. `finrank_le_ringKrullDim_localization_augIdeal`: for `2 ≤ [F : ℚ]`, `[U.FiniteIndex]`,
   `L ≠ ⊥`, and any Noetherian domain `A`, `[F : ℚ] ≤ ringKrullDim (Localization.AtPrime (augIdeal A))`.
2. `two_le_coheight_formalRingQ0Lat_augIdeal`: every point `x ∈ V(augIdeal A)` has
   `2 ≤ Order.coheight x`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry IsLocalRing NumberField NumberField.InfinitePlace Order
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
section AugIdealCoheight

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Lower bound `[F : ℚ] ≤ ringKrullDim (Localization.AtPrime (FormalRingQ0Lat.augIdeal A))`
for any Noetherian domain `A` when `2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, and `L ≠ ⊥`. -/
theorem finrank_le_ringKrullDim_localization_augIdeal (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥)
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] :
    (Module.finrank ℚ F : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi)
        (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL) A)) := by
  classical
  let T := FormalRingQ0Lat L M_hi hL U hU hUL A
  let P_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) A
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : P_aug.IsPrime := isPrime_augIdeal_of_isDomain A
  let R := Localization.AtPrime P_aug
  let K := FractionRing A
  let : Field K := FractionRing.field A
  have hconst_nmem (a : A) (ha : a ∈ A⁰) :
      FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
        (hUL := hUL) A a ∈ P_aug.primeCompl := by
    change FormalRingQ0Lat.constCoeffHom A (FormalRingQ0Lat.constHom A a) ≠ 0
    have hcc : FormalRingQ0Lat.constCoeffHom A (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi)
        (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL) A a) = a := by
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then a else 0) = a; simp
    rw [hcc]; exact nonZeroDivisors.ne_zero ha
  let f_A : A →+* R := (algebraMap T R).comp (FormalRingQ0Lat.constHom A)
  have hf_unit : ∀ a : A⁰, IsUnit (f_A a) := fun a ↦
    IsLocalization.map_units R ⟨FormalRingQ0Lat.constHom A a, hconst_nmem a a.2⟩
  let ι_K : K →+* R := IsLocalization.lift hf_unit
  let : Algebra K R := ι_K.toAlgebra
  have hιK_const (a : A) : algebraMap K R (algebraMap A K a) = f_A a :=
    IsLocalization.lift_eq hf_unit a
  obtain ⟨b₀, d, hd_le, hfin_pow_le⟩ :=
    exists_finrank_quot_maximalIdeal_pow_le hg hL_ne (A := A) (K := K) (L := L) (M_hi := M_hi)
      (hL := hL) (U := U) (hU := hU) (hUL := hUL) hιK_const
  obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg hUL hL_ne
  let g : ℕ := Module.finrank ℚ F; let gR : ℕ := Fintype.card (InfinitePlace F)
  have hg_eq : gR = g := card_infinitePlace_eq_finrank
  have _ : Nonempty (Fin g) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨d₁, hd₁_pos, hd₁_mem⟩ := exists_pos_nat_mem_fracIdeal M_lo
  let b_rat := Module.finBasis ℚ F
  choose m_rat b_int hm_mem using fun j : Fin g ↦ exists_pos_nat_mul_mem_ringOfIntegers (b_rat j)
  let v (j : Fin g) : F := (d₁ : F) * ((m_rat j : F) * b_rat j)
  have hv_mem (j : Fin g) : v j ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [v]; rw [mul_comm, ← (hm_mem j).2]
    exact ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (b_int j) hd₁_mem
  have hv_indep : LinearIndependent ℚ v :=
    (show (fun j ↦ Units.mk0 ((d₁ : ℚ) * m_rat j)
        (mul_ne_zero (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr (hm_mem j).1.ne')) •
        b_rat j) = v from funext fun j ↦ by simp [v, Units.smul_def, Rat.smul_def, mul_assoc]) ▸
      b_rat.linearIndependent.units_smul _
  have hv_top : Submodule.span ℚ (Set.range v) = ⊤ :=
    hv_indep.span_eq_top_of_card_eq_finrank (by simp [g])
  obtain ⟨c_d, hc_d⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (hv_top ▸ trivial : (d₁ : F) ∈ Submodule.span ℚ (Set.range v))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c_d j₀ ≠ 0 := by
    by_contra! h0; exact (Nat.cast_ne_zero.mpr hd₁_pos.ne' : (d₁ : F) ≠ 0) (by simpa [h0] using hc_d.symm)
  let B_neg : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun p : Fin g × InfinitePlace F ↦ |realEmb p.2 (v p.1)| / realEmb p.2 (d₁ : F)
  let K_sh : ℕ := Nat.ceil B_neg + 1
  let w (j : Fin g) : F := if j = j₀ then (d₁ : F) else v j + (K_sh : F) * (d₁ : F)
  have hw_mem (j : Fin g) : w j ∈ L := hM_lo <| by
    change w j ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F); by_cases hj : j = j₀
    · simp [w, hj, hd₁_mem]
    · simp only [w, hj, ↓reduceIte]
      exact Submodule.add_mem _ (hv_mem j) (by
        simpa [Algebra.smul_def] using
          ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (K_sh : 𝓞 F) hd₁_mem)
  have hw_tot (j : Fin g) : NumberField.IsTotallyPositive (w j) := isTotallyPositive_iff.mpr fun w' _ ↦ by
    change 0 < realEmb w' (w j); by_cases hj : j = j₀; · simp [w, hj, hd₁_pos]
    · simp only [w, hj, ↓reduceIte, map_add, map_mul, map_natCast]
      have h1 : |realEmb w' (v j)| < (K_sh : ℝ) * (d₁ : ℝ) := by
        simpa only [map_natCast] using (div_lt_iff₀ (by simpa using hd₁_pos)).mp
          ((Finset.le_sup' (f := fun p : Fin g × InfinitePlace F ↦
              |realEmb p.2 (v p.1)| / realEmb p.2 (d₁ : F)) (Finset.mem_univ (j, w'))).trans_lt
            (lt_of_le_of_lt (Nat.le_ceil B_neg) (by exact_mod_cast Nat.lt_succ_self (Nat.ceil B_neg))))
      linarith [neg_le_abs (realEmb w' (v j))]
  have hw_indep : LinearIndependent ℚ w := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ ↦ ?_) (by simp [g])
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (hv_top ▸ trivial : x ∈ Submodule.span ℚ (Set.range v))
    have hd_w : (d₁ : F) ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨j₀, by simp [w]⟩
    have hv_ne (j' : Fin g) (hj' : j' ≠ j₀) : v j' ∈ Submodule.span ℚ (Set.range w) :=
      (show v j' = w j' - (K_sh : ℚ) • (d₁ : F) by simp [w, hj', Algebra.smul_def]) ▸
        Submodule.sub_mem _ (Submodule.subset_span ⟨j', rfl⟩) (Submodule.smul_mem _ _ hd_w)
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rcases eq_or_ne j j₀ with rfl | hj
    · rw [show v j = (c_d j)⁻¹ • ((d₁ : F) - ∑ t ∈ Finset.univ.erase j, c_d t • v t) by
        rw [← hc_d, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right, smul_smul,
          inv_mul_cancel₀ hj₀, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hd_w
        (Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ (hv_ne t (Finset.ne_of_mem_erase ht))))
    · exact hv_ne j hj
  let U_bd := {u : U // ∀ w' : InfinitePlace F, realEmb w' ((u.1 : 𝓞 F) : F) ≤ 2}
  have _ : Finite U_bd := by
    have h_fin := finite_posSupport_trace_le_lat M_hi (2 * gR * d₁ : ℝ)
    exact @Finite.of_injective _ _ h_fin (fun u : U_bd ↦ (⟨⟨((u.1.1 : 𝓞 F) : F) * (d₁ : F),
      hL (hM_lo (by simpa [Algebra.smul_def] using
        ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u.1.1 : 𝓞 F) hd₁_mem)),
      Or.inr ((mem_totallyPositiveIntegerUnits.mp (hU u.1.2)).mul
        (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₁_pos))⟩,
      by simp_rw [map_mul, map_natCast]
         exact (Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_right (u.2 w') (Nat.cast_nonneg _)).trans_eq
           (by simp [gR]; ring)⟩ :
      {ν : PosSupport M_hi // ∑ w' : InfinitePlace F, realEmb w' ν.1 ≤ (2 * gR * d₁ : ℝ)}))
      fun ⟨⟨u₁, _⟩, _⟩ ⟨⟨u₂, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (Units.ext
        (FaithfulSMul.algebraMap_injective (𝓞 F) F
          (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd₁_pos.ne')
            (congrArg (fun x : {ν : PosSupport M_hi // _} ↦ x.1.1) h)))))
  let N₀ : ℕ := Nat.card U_bd
  let C_box : ℝ := ∏ w' : InfinitePlace F, ∑ j : Fin g, realEmb w' (w j)
  let C₂ : ℕ := Nat.ceil ((posNormScale M_hi * C_box) ^ (1 / (gR : ℝ)))
  suffices hgd : g ≤ d from (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hgd)).trans hd_le
  by_contra hlt; have hdg : d + 1 ≤ g := Nat.lt_of_not_ge hlt
  let K₀ : ℕ := N₀ * b₀ * (2 * C₂ + 2) ^ d + 2; have hK₀_pos : 0 < K₀ := by positivity
  let νOf (c : Fin g → Fin K₀) : PosSupport M_hi :=
    ⟨∑ j : Fin g, ((K₀ + (c j).1 + 1 : ℕ) : F) * w j,
      hL (Submodule.sum_mem _ fun j _ ↦ by
        simpa only [zsmul_eq_mul, Int.cast_natCast] using
          L.smul_mem ((K₀ + (c j).1 + 1 : ℕ) : ℤ) (hw_mem j)),
      Or.inr (isTotallyPositive_iff.mpr fun w' _ ↦ by
        change 0 < (realEmb w') _; rw [map_sum]
        exact Finset.sum_pos (fun j _ ↦ by
          rw [map_mul, map_natCast]
          exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _))
            (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')))
          ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩)⟩
  have hνOf_inj : Function.Injective νOf := fun c₁ c₂ h ↦ funext fun j ↦ by
    have heq : ∑ t, (((K₀ + (c₁ t).1 + 1 : ℕ) : ℚ) - ((K₀ + (c₂ t).1 + 1 : ℕ) : ℚ)) • w t = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hc := Fintype.linearIndependent_iff.mp hw_indep _ heq j
    rw [sub_eq_zero, Nat.cast_inj] at hc; exact Fin.ext (by omega)
  let S_box : Setoid (Fin g → Fin K₀) :=
    { r c₁ c₂ := ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) (νOf c₁) = νOf c₂
      iseqv := ⟨fun c ↦ ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩,
        fun ⟨u, hu⟩ ↦ ⟨u⁻¹, Subtype.ext (by
          rw [← hu]
          change algebraMap (𝓞 F) F ((u⁻¹ : U) : (𝓞 F)ˣ) *
            (algebraMap (𝓞 F) F (u.1 : (𝓞 F)ˣ) * (νOf _).1) = _
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel,
            Units.val_one, map_one, one_mul])⟩,
        fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₂ * u₁, Subtype.ext (by
          rw [← h₂, ← h₁]; change ((((u₂ * u₁ : U) : (𝓞 F)ˣ) : F) * _) = _
          simp [PosSupport.smulUnit, mul_assoc])⟩⟩ }
  let Q_box := Quotient S_box
  have _ : Fintype Q_box := Quotient.fintype S_box
  have _ : Fintype U_bd := Fintype.ofFinite U_bd
  have hν_emb (c : Fin g → Fin K₀) (w' : InfinitePlace F) :
      (K₀ : ℝ) * ∑ j : Fin g, realEmb w' (w j) ≤ realEmb w' (νOf c).1 ∧
        realEmb w' (νOf c).1 ≤ (2 * K₀ : ℝ) * ∑ j : Fin g, realEmb w' (w j) := by
    have hval : realEmb w' (νOf c).1 = ∑ j : Fin g, ((K₀ + (c j).1 + 1 : ℕ) : ℝ) * realEmb w' (w j) := by
      simp [νOf, map_sum, map_mul, map_natCast]
    have hw_nn (j : Fin g) : 0 ≤ realEmb w' (w j) :=
      (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le
    rw [hval, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right _ _ |>.trans (Nat.le_succ _)) (hw_nn j),
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast show K₀ + (c j).1 + 1 ≤ 2 * K₀ by have := (c j).2; omega) (hw_nn j)⟩
  have hcard_box : K₀ ^ g ≤ N₀ * Fintype.card Q_box := by
    have hfib (q : Q_box) : Fintype.card {c : Fin g → Fin K₀ // Quotient.mk S_box c = q} ≤ N₀ := by
      choose u hu using fun c : {c // Quotient.mk S_box c = q} ↦
        (Quotient.exact ((Quotient.out_eq q).trans c.2.symm) : S_box.r q.out c.1)
      let φ : {c // Quotient.mk S_box c = q} → U_bd := fun c ↦ ⟨u c, fun w' ↦ by
        have hs_pos : 0 < ∑ j : Fin g, realEmb w' (w j) :=
          Finset.sum_pos (fun j _ ↦ isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w'))
            ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
        have hq_pos : 0 < realEmb w' (νOf q.out).1 :=
          lt_of_lt_of_le (mul_pos (by exact_mod_cast hK₀_pos) hs_pos) (hν_emb q.out w').1
        have heq : realEmb w' ((u c).1 : F) * realEmb w' (νOf q.out).1 = realEmb w' (νOf c.1).1 := by
          rw [← map_mul]; exact congrArg (fun x : PosSupport M_hi ↦ realEmb w' x.1) (hu c)
        exact le_of_mul_le_mul_right (heq.symm ▸ (hν_emb c.1 w').2.trans
          ((by ring : (2 * K₀ : ℝ) * _ = 2 * (K₀ * _)).trans_le
            (mul_le_mul_of_nonneg_left (hν_emb q.out w').1 zero_le_two))) hq_pos⟩
      exact (Fintype.card_le_of_injective φ fun c₁ c₂ h ↦ Subtype.ext (hνOf_inj <| by
        have : u c₁ = u c₂ := Subtype.ext_iff.mp h; rw [← hu c₁, ← hu c₂, this])).trans_eq
        (Nat.card_eq_fintype_card (α := U_bd)).symm
    exact (calc K₀ ^ g = Fintype.card (Fin g → Fin K₀) := by simp [Fintype.card_fin]
      _ = ∑ q : Q_box, Fintype.card {c // Quotient.mk S_box c = q} := by
          rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk S_box))]
      _ ≤ ∑ _ : Q_box, N₀ := Finset.sum_le_sum fun q _ ↦ hfib q
      _ = N₀ * Fintype.card Q_box := by simp [mul_comm])
  let M_pow : ℕ := (2 * C₂ + 2) * K₀; have _ := (hfin_pow_le M_pow).1
  have hν_mem (q : Q_box) : (νOf q.out).1 ∈ L := by
    dsimp only [νOf]
    exact Submodule.sum_mem _ fun j _ ↦ by
      simpa only [zsmul_eq_mul, Int.cast_natCast] using
        L.smul_mem ((K₀ + (q.out j).1 + 1 : ℕ) : ℤ) (hw_mem j)
  let basisT (q : Q_box) : T := orbitSumLat A (νOf q.out) (hν_mem q)
  let basisQ (q : Q_box) : R := algebraMap T R (basisT q)
  have hQ_indep : LinearIndependent K
      (fun q : Q_box ↦ ((maximalIdeal R ^ M_pow).restrictScalars K).mkQ (basisQ q)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha q; by_contra hq0
    choose num den hden_mem hdiv using fun q' : Q_box ↦ IsFractionRing.div_surjective (A := A) (a q')
    let D_den : A := ∏ q' : Q_box, den q'
    have hD_mem : D_den ∈ A⁰ := Submonoid.prod_mem A⁰ fun q' _ ↦ hden_mem q'
    let c (q' : Q_box) : A := num q' * ∏ q'' ∈ Finset.univ.erase q', den q''
    have hc_eq (q' : Q_box) : algebraMap A K (c q') = algebraMap A K D_den * a q' := by
      dsimp only [c, D_den]
      rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ (den x : A)) (Finset.mem_univ q'),
        ← hdiv q', map_mul, map_mul]
      have hden0 : algebraMap A K (den q') ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem q')
      field_simp [hden0]
    have hcq0 : c q ≠ 0 := by
      intro h0
      have h1 := hc_eq q; rw [h0, map_zero] at h1
      have hD0 : algebraMap A K D_den ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD_mem
      exact hq0 ((mul_eq_zero.mp h1.symm).resolve_left hD0)
    have hsum_R : (∑ q' : Q_box, algebraMap T R (FormalRingQ0Lat.constHom A (c q') * basisT q')) ∈
        maximalIdeal R ^ M_pow := by
      have hD_eq : ((maximalIdeal R ^ M_pow).restrictScalars K).mkQ
          (∑ q' : Q_box, algebraMap T R (FormalRingQ0Lat.constHom A (c q') * basisT q')) = 0 := by
        have hsum_K : ∑ q' : Q_box, algebraMap T R (FormalRingQ0Lat.constHom A (c q') * basisT q') =
            algebraMap A K D_den • ∑ q' : Q_box, a q' • basisQ q' := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [map_mul, smul_smul, ← hc_eq q', Algebra.smul_def, hιK_const (c q')]; rfl
        rw [hsum_K, map_smul, map_sum]
        simp_rw [map_smul, ha, smul_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mp hD_eq
    rw [← map_sum, ← IsLocalization.AtPrime.map_eq_maximalIdeal P_aug R, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P_aug.primeCompl] at hsum_R
    obtain ⟨s, hs_nmem, hs_mem⟩ := hsum_R
    let S_nz : Finset Q_box := Finset.univ.filter fun q' ↦ c q' ≠ 0
    have hSnz : S_nz.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq0⟩⟩
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := S_nz.exists_min_image (fun q' ↦ posNormReal (νOf q'.out)) hSnz
    have hcq₀ : c q₀ ≠ 0 := (Finset.mem_filter.mp hq₀_mem).2
    let f_sum : T := ∑ q' : Q_box, FormalRingQ0Lat.constHom A (c q') * basisT q'
    have hcm (r : A) (f : T) (ν : PosSupport M_hi) :
        (FormalRingQ0Lat.constHom A r * f).1.1.coeff ν = r * f.1.1.coeff ν := by
      change ∑ p ∈ posPairs M_hi ν, (if p.1 = PosSupport.zero M_hi then r else 0) * f.1.1.coeff p.2 =
        r * f.1.1.coeff ν
      rw [Finset.sum_eq_single (PosSupport.zero M_hi, ν)]
      · simp
      · intro p hp hne; have h1 : p.1 ≠ PosSupport.zero M_hi := fun h ↦ hne <| Prod.ext h <| Subtype.ext <| by
          have hp_eq := FormalQSeries.mem_posPairs.mp hp; rw [h] at hp_eq
          simpa [PosSupport.zero] using (hp_eq : (PosSupport.zero M_hi : F) + p.2 = ν)
        simp [h1]
      · exact fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) h
    have hf_supp (ν : PosSupport M_hi) (hν : f_sum.1.1.coeff ν ≠ 0) :
        posNormReal (νOf q₀.out) ≤ posNormReal ν := by
      change (∑ q' : Q_box, FormalRingQ0Lat.constHom A (c q') * basisT q').1.1.coeff ν ≠ 0 at hν
      rw [coeff_finset_sum] at hν
      obtain ⟨q', -, hq'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
      rw [hcm, coeff_orbitSumLat] at hq'_ne
      have hcq' : c q' ≠ 0 := left_ne_zero_of_mul hq'_ne
      have horb : ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) (νOf q'.out) = ν := by
        by_contra hnot; rw [ite_eq_right hnot, mul_zero] at hq'_ne; exact hq'_ne rfl
      obtain ⟨u, rfl⟩ := horb
      rw [posNormReal_smulUnit]
      exact hq₀_min q' (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hcq'⟩)
    have hf_val : f_sum.1.1.coeff (νOf q₀.out) = c q₀ := by
      dsimp only [f_sum]
      rw [coeff_finset_sum, Finset.sum_eq_single q₀]
      · rw [hcm, coeff_orbitSumLat, ite_eq_left_iff.mpr fun h ↦
          absurd ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩ h, mul_one]
      · intro q' _ hne; rw [hcm, coeff_orbitSumLat, ite_eq_right_iff.mpr fun ⟨u, hu⟩ ↦
          absurd (Quotient.out_eq q' ▸ Quotient.out_eq q₀ ▸ Quotient.sound ⟨u, hu⟩) hne, mul_zero]
      · simp
    have hsf_coeff : (s * f_sum).1.1.coeff (νOf q₀.out) =
        FormalRingQ0Lat.constCoeffHom A s * c q₀ := by
      change ∑ p ∈ posPairs M_hi (νOf q₀.out), s.1.1.coeff p.1 * f_sum.1.1.coeff p.2 = _
      rw [Finset.sum_eq_single (PosSupport.zero M_hi, νOf q₀.out)]
      · rw [hf_val]; rfl
      · intro p hp hne
        by_cases hp1 : p.1 = PosSupport.zero M_hi
        · exfalso; apply hne; refine Prod.ext hp1 (Subtype.ext ?_)
          have hp_eq := FormalQSeries.mem_posPairs.mp hp; rw [hp1] at hp_eq
          simpa [PosSupport.zero] using (hp_eq : (PosSupport.zero M_hi : F) + p.2 = (νOf q₀.out).1)
        · by_cases hf0 : f_sum.1.1.coeff p.2 = 0
          · simp [hf0]
          · exfalso
            have hp2_ne : p.2 ≠ PosSupport.zero M_hi := fun h0 ↦ by
              have hle := hf_supp p.2 hf0
              rw [h0, show posNormReal (PosSupport.zero M_hi) = 0 from by
                simp [posNormReal, PosSupport.zero, Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (InfinitePlace F)))]] at hle
              have hpos : 0 < posNormReal (νOf q₀.out) := posNormReal_pos fun h ↦ by
                have he0 := congrArg (fun x : PosSupport M_hi ↦ realEmb (Classical.arbitrary _) x.1) h
                have hgt := hν_emb q₀.out (Classical.arbitrary _)
                have hwt : 0 < ∑ j : Fin g, realEmb (Classical.arbitrary _) (w j) :=
                  Finset.sum_pos (fun j _ ↦ isTotallyPositive_iff.mp (hw_tot j) _ (IsTotallyReal.isReal _))
                    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
                have := mul_pos (by exact_mod_cast hK₀_pos : (0 : ℝ) < K₀) hwt
                linarith [show realEmb (Classical.arbitrary _) (νOf q₀.out).1 = 0 by simpa [PosSupport.zero] using he0]
              linarith
            have hadd_lt : posNormReal p.2 ^ (1 / (gR : ℝ)) < posNormReal (νOf q₀.out) ^ (1 / (gR : ℝ)) := by
              have h1 := posNormReal_rpow_add_le' hp1 hp2_ne
              have hp_eq : p.1.add p.2 = νOf q₀.out := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
              rw [hp_eq] at h1
              have hpos1 : 0 < posNormReal p.1 ^ (1 / (gR : ℝ)) :=
                Real.rpow_pos_of_pos (posNormReal_pos hp1) _
              linarith
            have hle_pow := hf_supp p.2 hf0
            have hge_pow : posNormReal (νOf q₀.out) ^ (1 / (gR : ℝ)) ≤ posNormReal p.2 ^ (1 / (gR : ℝ)) :=
              Real.rpow_le_rpow (posNormReal_nonneg _) hle_pow (by positivity)
            linarith
      · exact fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) h
    have hs0 : FormalRingQ0Lat.constCoeffHom A s ≠ 0 := hs_nmem
    have hsf_ne : (s * f_sum).1.1.coeff (νOf q₀.out) ≠ 0 := by
      rw [hsf_coeff]; exact mul_ne_zero hs0 hcq₀
    have hnorm_le : posNormReal (νOf q₀.out) ≤ (2 * K₀ : ℝ) ^ gR * C_box :=
      (prod_le_prod_nn' Finset.univ
        (fun w' _ ↦ (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦
          (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le)).trans
          (hν_emb q₀.out w').1)
        fun w' _ ↦ (hν_emb q₀.out w').2).trans_eq (by simp [C_box, gR, Finset.prod_mul_distrib])
    have hgR_pos : (0 : ℝ) < gR := by rw [hg_eq]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have h1 : (posNormScale M_hi * posNormReal (νOf q₀.out)) ^ (1 / (gR : ℝ)) ≤
        (2 * K₀ : ℝ) * (posNormScale M_hi * C_box) ^ (1 / (gR : ℝ)) := by
      have hC_nn : 0 ≤ C_box := Finset.prod_nonneg fun w' _ ↦ Finset.sum_nonneg fun j _ ↦
        (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le
      have h1a : ((2 * K₀ : ℝ) ^ gR * (posNormScale M_hi * C_box)) ^ (1 / (gR : ℝ)) =
          (2 * K₀ : ℝ) * (posNormScale M_hi * C_box) ^ (1 / (gR : ℝ)) := by
        rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (mul_nonneg (Nat.cast_nonneg _) hC_nn),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hgR_pos.ne', Real.rpow_one]
      exact (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (posNormReal_nonneg _))
        ((mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)).trans_eq (by ring))
        (by positivity)).trans_eq h1a
    have h4 : (2 * C₂ + 2) * K₀ ≤ 2 * C₂ * K₀ :=
      (by exact_mod_cast (pow_augIdeal_posNormReal_le A M_pow (s * f_sum) hs_mem
          (νOf q₀.out) hsf_ne).trans (h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))) :
        M_pow ≤ 2 * K₀ * C₂).trans_eq (by ring)
    rw [add_mul] at h4
    exact absurd h4 (not_le_of_gt (lt_add_of_pos_right _ (mul_pos Nat.zero_lt_two hK₀_pos)))
  have hfin_lt : (N₀ * b₀ * (2 * C₂ + 2) ^ d) * K₀ ^ d < K₀ ^ g :=
    (Nat.mul_lt_mul_of_pos_right (by dsimp only [K₀]; omega) (pow_pos hK₀_pos d)).trans_le
      ((pow_succ' K₀ d).symm ▸ Nat.pow_le_pow_right hK₀_pos hdg)
  exact ((hcard_box.trans (Nat.mul_le_mul_left N₀
      (hQ_indep.fintype_card_le_finrank.trans (hfin_pow_le M_pow).2))).trans_eq
    (by simp only [M_pow, mul_pow]; ring) |>.trans_lt hfin_lt).false.elim
/-- For `2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, `L ≠ ⊥`, and any Noetherian domain `A`, every point `x`
in `V(FormalRingQ0Lat.augIdeal A)` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_formalRingQ0Lat_augIdeal (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥)
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (x : Spec (.of (FormalRingQ0Lat L M_hi hL U hU hUL A)))
    (hx : FormalRingQ0Lat.augIdeal A ≤ x.asIdeal) :
    2 ≤ Order.coheight x := by
  let T := FormalRingQ0Lat L M_hi hL U hU hUL A
  let P_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) A
  have : P_aug.IsPrime := isPrime_augIdeal_of_isDomain A
  have h1 : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P_aug) :=
    (show (2 : WithBot ℕ∞) ≤ Module.finrank ℚ F from WithBot.coe_le_coe.mpr (by exact_mod_cast hg)).trans
      (finrank_le_ringKrullDim_localization_augIdeal hg hL_ne)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P_aug (Localization.AtPrime P_aug)] at h1
  have h2 : (2 : ℕ∞) ≤ x.asIdeal.height :=
    (WithBot.coe_le_coe.mp h1).trans (Ideal.height_mono hx)
  have h3 : ((Order.coheight x : ℕ∞) : WithBot ℕ∞) = x.asIdeal.height := by
    have : x.asIdeal.IsPrime := x.isPrime
    rw [← ringKrullDim_stalk_eq_coheight,
      ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (.of T) x).commRingCatIsoToRingEquiv,
      IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal (Localization.AtPrime x.asIdeal)]
  exact WithBot.coe_le_coe.mp (h3 ▸ WithBot.coe_le_coe.mpr h2)
end AugIdealCoheight
end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
