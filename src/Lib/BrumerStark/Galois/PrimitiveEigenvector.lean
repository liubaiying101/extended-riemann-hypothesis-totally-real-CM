module

public import Lib.BrumerStark.Galois.ArtinRecipChar
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Primitive DVR Eigenvector Characters

Extracts two `𝔪`-adically continuous diagonal characters `χ₁, χ₂ : Gal(New.Ω/F) →* O'ˣ` from any
nonzero common eigenvector `w : Fin 2 → FractionRing O'` of an `𝔪`-adically continuous representation
`ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` over a DVR `O'`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-- Elementary group lemma: if `G` is covered by two subgroups `H₁, H₂`, then `H₁ = ⊤ ∨ H₂ = ⊤`. -/
lemma eq_top_or_eq_top_of_union {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    (h : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) : H₁ = ⊤ ∨ H₂ = ⊤ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ ∉ H₁ := by
    by_contra! hall; exact hnot.1 (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ ∉ H₂ := by
    by_contra! hall; exact hnot.2 (eq_top_iff.mpr fun g _ ↦ hall g)
  have hg₁_2 : g₁ ∈ H₂ := (h g₁).resolve_left hg₁
  have hg₂_1 : g₂ ∈ H₁ := (h g₂).resolve_right hg₂
  rcases h (g₁ * g₂) with h12 | h12
  · exact hg₁ (by simpa using H₁.mul_mem h12 (H₁.inv_mem hg₂_1))
  · exact hg₂ (by simpa using H₂.mul_mem (H₂.inv_mem hg₁_2) h12)

/-- Given an `𝔪`-adically continuous `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` over a DVR `O'` and a
nonzero common eigenvector `w : Fin 2 → FractionRing O'`, rescales `w` to a primitive `O'`-vector
and extracts two `𝔪`-adically continuous characters `χ₁, χ₂ : Gal(New.Ω/F) →* O'ˣ` giving the
trace and determinant of `ρ`. -/
theorem exists_primitive_eigenvector_chars {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hcont : IsAdicContinuousRep ρ)
    {w : Fin 2 → FractionRing O'} (hw0 : w ≠ 0)
    (heig : ∀ g : Gal(New.Ω/F), ∃ c : FractionRing O', repMatrixK ρ g *ᵥ w = c • w) :
    ∃ χ₁ χ₂ : Gal(New.Ω/F) →* O'ˣ,
      IsAdicContinuousChar χ₁ ∧ IsAdicContinuousChar χ₂ ∧
      (∀ g, Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) O') = (χ₁ g : O') + (χ₂ g : O')) ∧
      (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) O').det = (χ₁ g : O') * (χ₂ g : O')) ∧
      (∀ g, ρ g = 1 → χ₁ g = 1 ∧ χ₂ g = 1) ∧
      (∀ g, repMatrixK ρ g *ᵥ w = algebraMap O' (FractionRing O') (χ₁ g : O') • w) := by
  classical
  let φ := algebraMap O' (FractionRing O')
  have hφ_inj : Function.Injective φ := IsFractionRing.injective O' (FractionRing O')
  -- Step 1: clear denominators to get nonzero `v' : Fin 2 → O'` proportional to `w`
  obtain ⟨a₀, b₀, hb₀, hw₀⟩ := IsFractionRing.div_surjective (A := O') (w 0)
  obtain ⟨a₁, b₁, hb₁, hw₁⟩ := IsFractionRing.div_surjective (A := O') (w 1)
  let s : O' := b₀ * b₁
  have hs0 : s ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hb₀) (nonZeroDivisors.ne_zero hb₁)
  let v' : Fin 2 → O' := ![a₀ * b₁, a₁ * b₀]
  have hv'_eq : (fun i ↦ φ (v' i)) = φ s • w := by
    funext i; fin_cases i
    · have hb₀K : φ b₀ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero hb₀)
      change φ a₀ / φ b₀ = w 0 at hw₀
      change φ (a₀ * b₁) = φ (b₀ * b₁) * w 0
      rw [← hw₀, map_mul, map_mul]; field_simp [hb₀K]
    · have hb₁K : φ b₁ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero hb₁)
      change φ a₁ / φ b₁ = w 1 at hw₁
      change φ (a₁ * b₀) = φ (b₀ * b₁) * w 1
      rw [← hw₁, map_mul, map_mul]; field_simp [hb₁K]
  have hv'0 : v' ≠ 0 := fun h0 ↦ hw0 <| by
    have hsm : φ s • w = 0 := by rw [← hv'_eq, h0]; funext i; simp
    exact (smul_eq_zero.mp hsm).resolve_left ((map_ne_zero_iff φ hφ_inj).mpr hs0)
  -- Step 2: factor out minimal power of uniformizer `ϖ` to get primitive `v₀ : Fin 2 → O'`
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hprim : ∃ (v₀ : Fin 2 → O') (d : O'), d ≠ 0 ∧ (∀ i, v' i = d * v₀ i) ∧
      (IsUnit (v₀ 0) ∨ IsUnit (v₀ 1)) := by
    by_cases h0 : v' 0 = 0
    · have h1 : v' 1 ≠ 0 := fun h1 ↦ hv'0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h1 hϖ
      refine ⟨![0, (u : O')], ϖ ^ n, pow_ne_zero n hϖ.ne_zero, fun i ↦ ?_, Or.inr u.isUnit⟩
      fin_cases i <;> simp [h0, hu, mul_comm]
    · by_cases h1 : v' 1 = 0
      · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
        refine ⟨![(u : O'), 0], ϖ ^ n, pow_ne_zero n hϖ.ne_zero, fun i ↦ ?_, Or.inl u.isUnit⟩
        fin_cases i <;> simp [h1, hu, mul_comm]
      · obtain ⟨n₀, u₀, hu₀⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
        obtain ⟨n₁, u₁, hu₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h1 hϖ
        by_cases hle : n₀ ≤ n₁
        · refine ⟨![(u₀ : O'), (u₁ : O') * ϖ ^ (n₁ - n₀)], ϖ ^ n₀, pow_ne_zero n₀ hϖ.ne_zero,
            fun i ↦ ?_, Or.inl u₀.isUnit⟩
          fin_cases i
          · simp [hu₀, mul_comm]
          · change v' 1 = ϖ ^ n₀ * ((u₁ : O') * ϖ ^ (n₁ - n₀))
            rw [hu₁]
            calc (u₁ : O') * ϖ ^ n₁ = (u₁ : O') * (ϖ ^ n₀ * ϖ ^ (n₁ - n₀)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hle]
              _ = ϖ ^ n₀ * ((u₁ : O') * ϖ ^ (n₁ - n₀)) := by ring
        · have hle' : n₁ ≤ n₀ := Nat.le_of_not_le hle
          refine ⟨![(u₀ : O') * ϖ ^ (n₀ - n₁), (u₁ : O')], ϖ ^ n₁, pow_ne_zero n₁ hϖ.ne_zero,
            fun i ↦ ?_, Or.inr u₁.isUnit⟩
          fin_cases i
          · change v' 0 = ϖ ^ n₁ * ((u₀ : O') * ϖ ^ (n₀ - n₁))
            rw [hu₀]
            calc (u₀ : O') * ϖ ^ n₀ = (u₀ : O') * (ϖ ^ n₁ * ϖ ^ (n₀ - n₁)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hle']
              _ = ϖ ^ n₁ * ((u₀ : O') * ϖ ^ (n₀ - n₁)) := by ring
          · simp [hu₁, mul_comm]
  obtain ⟨v₀, d, hd0, hv'd, hunit⟩ := hprim
  -- Step 3: complete `v₀` to `P ∈ GL (Fin 2) O'` with 0-th column `v₀`
  have hP_gl : ∃ P : GL (Fin 2) O', (P : Matrix (Fin 2) (Fin 2) O') 0 0 = v₀ 0 ∧
      (P : Matrix (Fin 2) (Fin 2) O') 1 0 = v₀ 1 := by
    rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨⟨!![v₀ 0, 0; v₀ 1, 1], !![(u⁻¹ : O'ˣ).1, 0; -(u⁻¹ : O'ˣ).1 * v₀ 1, 1], ?_, ?_⟩, rfl, rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← hu]; ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← hu];
          rw [mul_right_comm, Units.inv_mul]; ring
    · refine ⟨⟨!![v₀ 0, 1; v₀ 1, 0], !![0, (u⁻¹ : O'ˣ).1; 1, -(u⁻¹ : O'ˣ).1 * v₀ 0], ?_, ?_⟩, rfl, rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← hu]; ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← hu];
          rw [mul_right_comm, Units.inv_mul]; ring
  obtain ⟨P, hP0, hP1⟩ := hP_gl
  let ρ' : Gal(New.Ω/F) →* GL (Fin 2) O' :=
    { toFun := fun g ↦ P⁻¹ * ρ g * P
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
  have hupper_eig : ∀ g : Gal(New.Ω/F), (ρ' g : Matrix (Fin 2) (Fin 2) O') 1 0 = 0 ∧
      repMatrixK ρ g *ᵥ w = φ ((ρ' g : Matrix (Fin 2) (Fin 2) O') 0 0) • w := fun g ↦ by
    obtain ⟨c, hc⟩ := heig g
    have hv₀K : (fun i ↦ φ (v₀ i)) = (φ d)⁻¹ • (φ s • w) := by
      have hdK : φ d ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hd0
      funext i
      have h1 := congrArg φ (hv'd i)
      rw [map_mul] at h1
      have h2 := congrFun hv'_eq i
      simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
      rw [← h2, h1, inv_mul_cancel_left₀ hdK]
    have hmul_v₀ : repMatrixK ρ g *ᵥ (fun i ↦ φ (v₀ i)) = c • (fun i ↦ φ (v₀ i)) := by
      rw [hv₀K, Matrix.mulVec_smul, Matrix.mulVec_smul, hc, smul_comm c, smul_comm c]
    have he₀ : ((P : Matrix (Fin 2) (Fin 2) O').map φ) *ᵥ ![1, 0] = fun i ↦ φ (v₀ i) := by
      funext i; fin_cases i
      · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [hP0]
      · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [hP1]
    have hPinvP : (((P⁻¹ : GL (Fin 2) O') : Matrix (Fin 2) (Fin 2) O').map φ) *
        ((P : Matrix (Fin 2) (Fin 2) O').map φ) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one φ (map_zero φ) (map_one φ)]
    have hρ'e₀ : repMatrixK ρ' g *ᵥ ![1, 0] = c • ![1, 0] := by
      have h1 : repMatrixK ρ' g =
          (((P⁻¹ : GL (Fin 2) O') : Matrix (Fin 2) (Fin 2) O').map φ) * repMatrixK ρ g *
            ((P : Matrix (Fin 2) (Fin 2) O').map φ) := by
        simp [ρ', repMatrixK, φ, Matrix.map_mul]
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he₀, hmul_v₀, Matrix.mulVec_smul, ← he₀,
        Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
    have h00 := congrFun hρ'e₀ 0
    have h10 := congrFun hρ'e₀ 1
    simp only [repMatrixK, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      Pi.smul_apply, smul_eq_mul] at h00 h10
    refine ⟨by simpa using h10, ?_⟩
    rw [hc, show φ ((ρ' g : Matrix (Fin 2) (Fin 2) O') 0 0) = c from h00]
  have hupper : ∀ g : Gal(New.Ω/F), (ρ' g : Matrix (Fin 2) (Fin 2) O') 1 0 = 0 :=
    fun g ↦ (hupper_eig g).1
  have hunit_diag : ∀ g : Gal(New.Ω/F),
      IsUnit ((ρ' g : Matrix (Fin 2) (Fin 2) O') 0 0) ∧ IsUnit ((ρ' g : Matrix (Fin 2) (Fin 2) O') 1 1) := fun g ↦ by
    have hdet : IsUnit ((ρ' g : Matrix (Fin 2) (Fin 2) O').det) :=
      Matrix.isUnit_iff_isUnit_det _ |>.mp (ρ' g).isUnit
    rw [Matrix.det_fin_two, hupper g, mul_zero, sub_zero] at hdet
    exact IsUnit.mul_iff.mp hdet
  let χ₁ : Gal(New.Ω/F) →* O'ˣ :=
    { toFun := fun g ↦ (hunit_diag g).1.unit
      map_one' := Units.ext (by simp [ρ'])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change (ρ' (g₁ * g₂) : Matrix (Fin 2) (Fin 2) O') 0 0 =
          (ρ' g₁ : Matrix (Fin 2) (Fin 2) O') 0 0 * (ρ' g₂ : Matrix (Fin 2) (Fin 2) O') 0 0
        rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hupper g₂, mul_zero, add_zero]) }
  let χ₂ : Gal(New.Ω/F) →* O'ˣ :=
    { toFun := fun g ↦ (hunit_diag g).2.unit
      map_one' := Units.ext (by simp [ρ'])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change (ρ' (g₁ * g₂) : Matrix (Fin 2) (Fin 2) O') 1 1 =
          (ρ' g₁ : Matrix (Fin 2) (Fin 2) O') 1 1 * (ρ' g₂ : Matrix (Fin 2) (Fin 2) O') 1 1
        rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hupper g₁, zero_mul, zero_add]) }
  have hρ'_cont : IsAdicContinuousRep ρ' := fun n ↦ by
    have hsub : {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
        (ρ g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
          IsLocalRing.maximalIdeal O' ^ n} ⊆
        {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
          (ρ' g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
            IsLocalRing.maximalIdeal O' ^ n} := fun g hg i j ↦ by
      have hconj : (ρ' g : Matrix (Fin 2) (Fin 2) O') - 1 =
          (P⁻¹ : Matrix (Fin 2) (Fin 2) O') * ((ρ g : Matrix (Fin 2) (Fin 2) O') - 1) *
            (P : Matrix (Fin 2) (Fin 2) O') := by
        simp [ρ', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.sub_apply, hconj, Matrix.mul_apply]
      refine Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ ?_
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hg l k)
    let K : Subgroup Gal(New.Ω/F) :=
      { carrier := {g | ∀ i j : Fin 2, (ρ' g : Matrix (Fin 2) (Fin 2) O') i j -
          (1 : Matrix (Fin 2) (Fin 2) O') i j ∈ IsLocalRing.maximalIdeal O' ^ n}
        one_mem' := fun _ _ ↦ by rw [map_one, Units.val_one, sub_self]; exact zero_mem _
        mul_mem' := fun {a b} ha hb i j ↦ by
          have h1 : (ρ' (a * b) : Matrix (Fin 2) (Fin 2) O') - 1 =
              (ρ' a : Matrix (Fin 2) (Fin 2) O') * ((ρ' b : Matrix (Fin 2) (Fin 2) O') - 1) +
                ((ρ' a : Matrix (Fin 2) (Fin 2) O') - 1) := by
            rw [map_mul, Units.val_mul, Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel]
          rw [← Matrix.sub_apply, h1, Matrix.add_apply]
          exact Ideal.add_mem _ (by
            rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hb k j))
            (ha i j)
        inv_mem' := fun {a} ha i j ↦ by
          have h1 : (ρ' a⁻¹ : Matrix (Fin 2) (Fin 2) O') - 1 =
              -(ρ' a⁻¹ : Matrix (Fin 2) (Fin 2) O') * ((ρ' a : Matrix (Fin 2) (Fin 2) O') - 1) := by
            rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, ← map_mul,
              inv_mul_cancel, map_one, Units.val_one, neg_sub]
          rw [← Matrix.sub_apply, h1, Matrix.mul_apply]
          exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (ha k j) }
    have h1_mem : (1 : Gal(New.Ω/F)) ∈ {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
        (ρ g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
          IsLocalRing.maximalIdeal O' ^ n} := fun _ _ ↦ by
      rw [map_one, Units.val_one, sub_self]; exact zero_mem _
    exact Subgroup.isOpen_of_mem_nhds K (Filter.mem_of_superset ((hcont n).mem_nhds h1_mem) hsub)
  have hcont_diag : ∀ (idx : Fin 2) (χ : Gal(New.Ω/F) →* O'ˣ),
      (∀ g, (χ g : O') = (ρ' g : Matrix (Fin 2) (Fin 2) O') idx idx) → IsAdicContinuousChar χ := by
    intro idx χ hχ n
    have hsub : {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
        (ρ' g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
          IsLocalRing.maximalIdeal O' ^ n} ⊆ (charModHom χ n).ker := fun g hg ↦ by
      change g ∈ (charModHom χ n).ker
      rw [mem_ker_charModHom_iff, hχ g]; simpa using hg idx idx
    have h1_mem : (1 : Gal(New.Ω/F)) ∈ {g : Gal(New.Ω/F) | ∀ i j : Fin 2,
        (ρ' g : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈
          IsLocalRing.maximalIdeal O' ^ n} := fun _ _ ↦ by
      rw [map_one, Units.val_one, sub_self]; exact zero_mem _
    have hopen : ((charModHom χ n).ker : Subgroup Gal(New.Ω/F)).IsOpen :=
      Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset ((hρ'_cont n).mem_nhds h1_mem) hsub)
    convert hopen using 1; ext g; exact (mem_ker_charModHom_iff χ n g).symm
  refine ⟨χ₁, χ₂, hcont_diag 0 χ₁ fun _ ↦ rfl, hcont_diag 1 χ₂ fun _ ↦ rfl, fun g ↦ ?_,
    fun g ↦ ?_, fun g hg ↦ ?_, fun g ↦ (hupper_eig g).2⟩
  · have htr : Matrix.trace (ρ' g : Matrix (Fin 2) (Fin 2) O') =
        Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) O') := by
      simp [ρ', Matrix.trace_mul_cycle]
    rw [← htr, Matrix.trace_fin_two]; rfl
  · have hdt : (ρ' g : Matrix (Fin 2) (Fin 2) O').det = (ρ g : Matrix (Fin 2) (Fin 2) O').det := by
      have h1 : (((P⁻¹ : GL (Fin 2) O') : Matrix (Fin 2) (Fin 2) O')).det *
          (P : Matrix (Fin 2) (Fin 2) O').det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      have hval : (ρ' g : Matrix (Fin 2) (Fin 2) O') =
          ((P⁻¹ : GL (Fin 2) O') : Matrix (Fin 2) (Fin 2) O') *
            (ρ g : Matrix (Fin 2) (Fin 2) O') * (P : Matrix (Fin 2) (Fin 2) O') := by
        change ((P⁻¹ * ρ g * P : GL (Fin 2) O') : Matrix (Fin 2) (Fin 2) O') = _
        simp
      rw [hval, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h1, one_mul]
    rw [← hdt, Matrix.det_fin_two, hupper g, mul_zero, sub_zero]; rfl
  · have h1 : ρ' g = 1 := by simp [ρ', hg]
    exact ⟨Units.ext (by change (ρ' g : Matrix (Fin 2) (Fin 2) O') 0 0 = 1; simp [h1]),
      Units.ext (by change (ρ' g : Matrix (Fin 2) (Fin 2) O') 1 1 = 1; simp [h1])⟩

end Lib.BrumerStark.Galois
