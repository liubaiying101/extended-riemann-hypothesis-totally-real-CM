module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Lib.HilbertGalois.Carayol.CarayolGPrimeNeat
import Lib.HilbertGalois.Carayol.CarayolOrbitalEval
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real

/-!
# Elliptic Stabilizer Triviality (`card = 1`) and Auxiliary Neat Primes

Proves:
1. `gPrime_elliptic_stabilizer_card_one`: elliptic stabilizers in `gPrimeSubgroupH c` have `card = 1`.
2. `gPrime_rat_elliptic_stabilizer_card_one`: elliptic conjugation stabilizers in `gPrimeGammaStab`
   have `card = 1`.
3. `exists_neat_prime`: existence of primes `p_neat` avoiding any finite set and `torsionOrder E`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped ComplexConjugate Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Elliptic stabilizers in `gPrimeSubgroupH c` have cardinality `1`. -/
theorem gPrime_elliptic_stabilizer_card_one {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (q : PlusBar D τ₀ (D.adelicOrderUnits 𝒪))
    (hell : (D.toGL2Real τ₀ hsplit q.out.1).IsElliptic) :
    Nat.card (MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q) = 1 := by
  let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  let G_bar := GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
  have hfin_G : Finite (MulAction.stabilizer G_bar q) :=
    finite_elliptic_stabilizer D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl
      (gPrimeQuatFactor c) q hell
  have hfin_H : Finite (MulAction.stabilizer H q) :=
    Finite.of_injective
      (fun x : MulAction.stabilizer H q ↦ (⟨x.1.1, x.2⟩ : MulAction.stabilizer G_bar q))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : MulAction.stabilizer G_bar q ↦ u.1) h))
  have : Subsingleton (MulAction.stabilizer H q) := ⟨fun x y ↦ by
    suffices h1 : ∀ z : MulAction.stabilizer H q, z = 1 from (h1 x).trans (h1 y).symm
    intro z
    have hord : 0 < orderOf z := orderOf_pos z
    have hz_pow : (z.1.1) ^ orderOf z = 1 :=
      congrArg (fun u : MulAction.stabilizer H q ↦ u.1.1) (pow_orderOf_eq_one z)
    obtain ⟨γ, hγ⟩ := z.1.2
    have hγ_pow : gPrimeToGammaBar τ₀ 𝒪 hNeat c (γ ^ orderOf z) = 1 := by
      rw [map_pow, hγ, hz_pow]
    have hγ_one : γ ^ orderOf z = 1 :=
      (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c) (hγ_pow.trans (map_one _).symm)
    have hγ_triv := gPrimeGammaStab_torsionFree τ₀ hsplit 𝒪 hNeat c γ (orderOf z) hord hγ_one
    refine Subtype.ext (Subtype.ext ?_); change z.1.1 = 1; rw [← hγ, hγ_triv, map_one]⟩
  exact Nat.card_unique

theorem gPrime_rat_elliptic_stabilizer_card_one {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) {γ₀ : carayolSimilRatPos D d}
    {d₀ : D.plusGroup τ₀} (hd₀ : γ₀.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic) :
    Nat.card {η : gPrimeGammaStab D d K c.out | η.1 * γ₀ * η.1⁻¹ = γ₀} = 1 := by
  let q : PlusBar D τ₀ (D.adelicOrderUnits 𝒪) := QuotientGroup.mk d₀
  have hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ (D.adelicOrderUnits 𝒪)) q.out d₀ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
  obtain ⟨u, _, hu_eq⟩ := QuotientGroup.leftRel_apply.mp hrel
  have hell_q : (D.toGL2Real τ₀ hsplit q.out.1).IsElliptic := by
    have hM : D.toGL2Real τ₀ hsplit q.out.1 =
        D.toGL2Real τ₀ hsplit d₀.1 * D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹ := by
      rw [← map_inv, ← map_mul]; congr 1
      exact Units.ext (congrArg Units.val (eq_mul_inv_of_mul_eq (eq_mul_of_inv_mul_eq hu_eq).symm))
    have hinv_u : (centralUnit D u)⁻¹ = centralUnit D u⁻¹ :=
      (eq_inv_of_mul_eq_one_right <| Units.ext <| by
        change algebraMap F D.Carrier u.val * algebraMap F D.Carrier u⁻¹.val = 1
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]).symm
    have h1 : (D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹).val = (realEmb τ₀ u⁻¹ : ℝ) • 1 := by
      rw [hinv_u]
      let φ := Classical.choice hsplit
      change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier u⁻¹.val)) = _
      rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier u⁻¹.val) =
          algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ u⁻¹.val) by ext <;> simp [quatMap], φ.commutes]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    have htr : (D.toGL2Real τ₀ hsplit q.out.1).val.trace =
        (D.toGL2Real τ₀ hsplit d₀.1).val.trace * (realEmb τ₀ u⁻¹ : ℝ) := by
      rw [hM, Units.val_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
    have hdet : (D.toGL2Real τ₀ hsplit q.out.1).val.det =
        (D.toGL2Real τ₀ hsplit d₀.1).val.det * (realEmb τ₀ u⁻¹ : ℝ) ^ 2 := by
      rw [hM, Units.val_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.det_smul, Fintype.card_fin]
      exact mul_comm _ _
    change (D.toGL2Real τ₀ hsplit q.out.1).val.discr < 0
    rw [Matrix.discr_fin_two, htr, hdet]
    have hhell : (D.toGL2Real τ₀ hsplit d₀.1).val.trace ^ 2 -
        4 * (D.toGL2Real τ₀ hsplit d₀.1).val.det < 0 := by
      simpa [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two] using hell
    have hsq_pos : 0 < (realEmb τ₀ u⁻¹ : ℝ) ^ 2 :=
      sq_pos_of_ne_zero ((map_ne_zero (realEmb τ₀)).mpr (inv_ne_zero u.ne_zero))
    nlinarith [hhell, hsq_pos]
  have hcard1 := gPrime_elliptic_stabilizer_card_one τ₀ hindef hsplit 𝒪 hNeat c q hell_q
  have : Subsingleton {η : gPrimeGammaStab D d K c.out | η.1 * γ₀ * η.1⁻¹ = γ₀} := ⟨fun η₁ η₂ ↦ by
    suffices h1 : ∀ η : gPrimeGammaStab D d K c.out, η.1 * γ₀ * η.1⁻¹ = γ₀ → η = 1 from
      Subtype.ext ((h1 η₁.1 η₁.2).trans (h1 η₂.1 η₂.2).symm)
    intro η hη
    obtain ⟨d_η, _, _, hη_d₀, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η
    have hcomm : d_η.1 * d₀.1 * d_η.1⁻¹ = d₀.1 := by
      have hmul : d_η.1 * d₀.1 = d₀.1 * d_η.1 := Units.ext (quatMap_diag_inj D d <| by
        have hconj := congrArg (fun x : carayolSimilRatPos D d ↦ x.1.val)
          (eq_mul_inv_iff_mul_eq.mp hη.symm).symm
        change η.1.1.val * γ₀.1.val = γ₀.1.val * η.1.1.val at hconj
        rw [hη_d₀, hd₀, ← map_mul, ← map_mul] at hconj
        exact hconj)
      rw [hmul, mul_inv_cancel_right]
    have hstab : gPrimeToGammaBar τ₀ 𝒪 hNeat c η • q = q := by
      rw [hη_bar]; apply QuotientGroup.eq.mpr; refine ⟨1, (centralStab _ _).one_mem, ?_⟩
      change (d_η.1 * d₀.1 * d_η.1⁻¹)⁻¹ * d₀.1 = centralUnit D 1
      rw [hcomm, inv_mul_cancel]; simp [centralUnit]
    have hbar1 : (⟨⟨gPrimeToGammaBar τ₀ 𝒪 hNeat c η, ⟨η, rfl⟩⟩, hstab⟩ :
        MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q) = 1 := by
      have : Subsingleton (MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q) :=
        Nat.card_eq_one_iff_unique.mp hcard1 |>.1
      exact Subsingleton.elim _ _
    exact (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c)
      ((congrArg (fun x : MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q ↦ x.1.1) hbar1).trans
        (map_one _).symm)⟩
  have : Nonempty {η : gPrimeGammaStab D d K c.out | η.1 * γ₀ * η.1⁻¹ = γ₀} := ⟨⟨1, by simp⟩⟩
  exact Nat.card_unique

/-- Existence of a prime `p_neat` satisfying `5 ≤ p_neat`, `2 * [F : ℚ] + 2 ≤ p_neat`,
avoiding `bad` and not dividing `torsionOrder (cmCompositum F d)`. -/
theorem exists_neat_prime (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (bad : Finset ℕ) :
    ∃ p_neat : ℕ, p_neat.Prime ∧ 5 ≤ p_neat ∧ 2 * Module.finrank ℚ F + 2 ≤ p_neat ∧
      p_neat ∉ bad ∧ ¬ p_neat ∣ NumberField.Units.torsionOrder (cmCompositum F d) := by
  let E := cmCompositum F d
  let M : ℕ := max (2 * Module.finrank ℚ F + 2)
    (max 5 (bad.sup id + NumberField.Units.torsionOrder E + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨p, hp_prime, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge,
    le_trans (le_max_left _ _) hp_ge, fun hmem ↦ ?_, fun hdvd ↦ ?_⟩
  · have hle : p ≤ bad.sup id := Finset.le_sup (f := id) hmem
    have hge : bad.sup id + 1 ≤ p :=
      le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge))
    omega
  · have hle : p ≤ NumberField.Units.torsionOrder E :=
      Nat.le_of_dvd (NumberField.Units.torsionOrder_pos E) hdvd
    have hge : NumberField.Units.torsionOrder E + 1 ≤ p :=
      le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge))
    omega

end Lib.HilbertGalois.Carayol
