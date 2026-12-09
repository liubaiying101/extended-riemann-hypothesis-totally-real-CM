module

public import Lib.HilbertGalois.Carayol.CarayolCentralUnits
public import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolQuatLattice
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Proper Discontinuity and Double-Coset Finiteness Modulo `centralStab`

Proves `finite_doubleCoset_inter_compact`: for any compact `K₁, K₂ ⊆ ℍ` and adelic `g₁, g₂, h`,
the set `{γ ∈ D⁺ | g₂⁻¹ γ g₁ h ∈ K ∧ (γ • K₁) ∩ K₂ ≠ ∅}` is a finite union of `centralStab D K`-cosets.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma gl2Real_entries_bounded_of_compact {d : ℝ} (hd : 0 < d)
    {K₁ K₂ : Set UpperHalfPlane} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : GL (Fin 2) ℝ, M.det.val = d →
      (∃ w ∈ K₁, M • w ∈ K₂) → ∀ i j : Fin 2, |M i j| ≤ B := by
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · obtain ⟨w_max, _, hw_max⟩ := hK₁.exists_isMaxOn h1 UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨w_min, _, hw_min⟩ := hK₁.exists_isMinOn h1 UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨w_nrm, _, hw_nrm⟩ := hK₁.exists_isMaxOn h1 UpperHalfPlane.continuous_coe.norm.continuousOn
      obtain ⟨z_min, _, hz_min⟩ := hK₂.exists_isMinOn h2 UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨z_nrm, _, hz_nrm⟩ := hK₂.exists_isMaxOn h2 UpperHalfPlane.continuous_coe.norm.continuousOn
      let R1 := ‖(w_nrm : ℂ)‖; let R2 := ‖(z_nrm : ℂ)‖
      let C1 : ℝ := Real.sqrt (d * w_max.im / z_min.im)
      let Bc : ℝ := C1 / w_min.im
      let Be : ℝ := C1 + Bc * R1
      let Ba : ℝ := R2 * C1 / w_min.im
      let Bb : ℝ := R2 * C1 + Ba * R1
      refine ⟨max (max Ba Bb) (max Bc Be), le_max_of_le_right (le_max_of_le_left (by positivity)),
        fun M hdet ⟨w, hw1, hz2⟩ ↦ ?_⟩
      have hMpos : 0 < M.det.val := hdet ▸ hd
      have hden_sq : ‖UpperHalfPlane.denom M w‖ ^ 2 = d * w.im / (M • w).im := by
        have him := UpperHalfPlane.im_smul_eq_div_normSq M w
        rw [abs_of_pos hMpos, hdet, Complex.normSq_eq_norm_sq] at him
        field_simp [(M • w).im_pos.ne', (norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero M w)).ne'] at him ⊢; linarith
      have hden_le : ‖UpperHalfPlane.denom M w‖ ≤ C1 := by
        have hle : ‖UpperHalfPlane.denom M w‖ ^ 2 ≤ d * w_max.im / z_min.im := by
          rw [hden_sq]; exact div_le_div₀ (mul_nonneg hd.le w_max.im_pos.le)
            (mul_le_mul_of_nonneg_left (hw_max hw1) hd.le) z_min.im_pos (hz_min hz2)
        exact Real.sqrt_sq (norm_nonneg (UpperHalfPlane.denom M w)) ▸ Real.sqrt_le_sqrt hle
      have hwre : |w.re| ≤ R1 := (Complex.abs_re_le_norm (w : ℂ)).trans (hw_nrm hw1)
      have hc_le : |M 1 0| ≤ Bc := by
        have him : |M 1 0| * w.im ≤ ‖UpperHalfPlane.denom M w‖ := by
          have h : (UpperHalfPlane.denom M w).im = M 1 0 * w.im := by simp [UpperHalfPlane.denom]
          rw [← abs_of_pos w.im_pos, ← abs_mul, ← h]; exact Complex.abs_im_le_norm _
        exact ((le_div_iff₀ w.im_pos).mpr (him.trans hden_le)).trans
          (div_le_div_of_nonneg_left (by positivity) w_min.im_pos (hw_min hw1))
      have he_le : |M 1 1| ≤ Be := by
        have hre : M 1 1 = (UpperHalfPlane.denom M w).re - M 1 0 * w.re := by simp [UpperHalfPlane.denom]
        rw [hre]; exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hden_le)
          (by rw [abs_mul]; exact mul_le_mul hc_le hwre (abs_nonneg _) (by positivity)))
      have hmul : (M 0 0 : ℂ) * w + M 0 1 = (M • w : UpperHalfPlane) * UpperHalfPlane.denom M w := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hMpos w, div_mul_cancel₀ _ (UpperHalfPlane.denom_ne_zero M w)]; rfl
      have hzd : ‖((M • w : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom M w‖ ≤ R2 * C1 := by
        rw [norm_mul]; exact mul_le_mul (hz_nrm hz2) hden_le (norm_nonneg _) (norm_nonneg _)
      have ha_le : |M 0 0| ≤ Ba := by
        have him : |M 0 0| * w.im ≤ R2 * C1 := by
          have h : M 0 0 * w.im = (((M • w : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom M w).im := by
            have h' := congrArg Complex.im hmul
            simpa [Complex.add_im, Complex.mul_im] using h'
          rw [← abs_of_pos w.im_pos, ← abs_mul, h]; exact (Complex.abs_im_le_norm _).trans hzd
        exact ((le_div_iff₀ w.im_pos).mpr him).trans
          (div_le_div_of_nonneg_left (by positivity) w_min.im_pos (hw_min hw1))
      have hb_le : |M 0 1| ≤ Bb := by
        have hre : M 0 1 = (((M • w : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom M w).re - M 0 0 * w.re := by
          have h' := congrArg Complex.re hmul
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
          change M 0 0 * w.re + M 0 1 = _ at h'
          simp only [Complex.mul_re]; linarith
        rw [hre]
        exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hzd)
          (by rw [abs_mul]; exact mul_le_mul ha_le hwre (abs_nonneg _) (by positivity)))
      intro i j; fin_cases i <;> fin_cases j
      · exact ha_le.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact hb_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact hc_le.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact he_le.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact ⟨0, le_rfl, fun _ _ ⟨_, _, hz2⟩ ↦ absurd ⟨_, hz2⟩ h2⟩
  · exact ⟨0, le_rfl, fun _ _ ⟨w, hw1, _⟩ ↦ absurd ⟨w, hw1⟩ h1⟩

private lemma algEquiv_det_eq_quatNrd' {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (x : QuaternionAlgebra ℝ a 0 b) :
    (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      simpa [smul_smul, h, div_eq_inv_mul, r] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
    have hxr : x = r • 1 := φ.injective (by simpa [map_smul, map_one] using hMr)
    have htr2 : (φ x).trace = quatTrd x := by
      conv_lhs => rw [hMr]
      conv_rhs => rw [hxr]
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin, map_smul]
      change r * (2 : ℝ) = r • quatTrd (1 : QuaternionAlgebra ℝ a 0 b)
      simp [quatTrd, mul_comm]
    exact absurd (sub_eq_zero.mpr htr2) h

omit [IsTotallyReal F] in
private lemma mul_coordQuat_mem_Ô {a b : F} {N : ℕ}
    (ha : algebraMap F (New.𝔸f F) ((N : F) * a) ∈ New.Ô F)
    (hb : algebraMap F (New.𝔸f F) ((N : F) * b) ∈ New.Ô F)
    {Nx Ny : ℕ} {x y : QuaternionAlgebra (New.𝔸f F) (algebraMap F (New.𝔸f F) a) 0 (algebraMap F (New.𝔸f F) b)}
    (hx : ∀ i, (Nx : New.𝔸f F) * coordQuat i x ∈ New.Ô F)
    (hy : ∀ i, (Ny : New.𝔸f F) * coordQuat i y ∈ New.Ô F) (i : Fin 4) :
    ((N ^ 2 * Nx * Ny : ℕ) : New.𝔸f F) * coordQuat i (x * y) ∈ New.Ô F := by
  have hN : (N : New.𝔸f F) ∈ New.Ô F := by simp
  have h_mul := fun {p q} (hp : p ∈ New.Ô F) (hq : q ∈ New.Ô F) ↦ (New.Ô F).mul_mem hp hq
  have h_add := fun {p q} (hp : p ∈ New.Ô F) (hq : q ∈ New.Ô F) ↦ (New.Ô F).add_mem hp hq
  have h_sub := fun {p q} (hp : p ∈ New.Ô F) (hq : q ∈ New.Ô F) ↦ (New.Ô F).sub_mem hp hq
  simp only [map_mul, map_natCast] at ha hb
  dsimp only [coordQuat] at hx hy ⊢
  fin_cases i <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, add_zero, Nat.cast_mul, Nat.cast_pow]
  · convert h_sub (h_add (h_mul (h_mul hN hN) (h_mul (hx 0) (hy 0)))
      (h_add (h_mul (h_mul hN ha) (h_mul (hx 1) (hy 1))) (h_mul (h_mul hN hb) (h_mul (hx 2) (hy 2)))))
      (h_mul (h_mul ha hb) (h_mul (hx 3) (hy 3))) using 1; ring
  · convert h_add (h_mul (h_mul hN hN) (h_add (h_mul (hx 0) (hy 1)) (h_mul (hx 1) (hy 0))))
      (h_mul (h_mul hN hb) (h_sub (h_mul (hx 3) (hy 2)) (h_mul (hx 2) (hy 3)))) using 1; ring
  · convert h_add (h_mul (h_mul hN hN) (h_add (h_mul (hx 0) (hy 2)) (h_mul (hx 2) (hy 0))))
      (h_mul (h_mul hN ha) (h_sub (h_mul (hx 1) (hy 3)) (h_mul (hx 3) (hy 1)))) using 1; ring
  · convert h_add (h_mul (h_mul hN hN) (h_add (h_mul (hx 0) (hy 3)) (h_mul (hx 3) (hy 0))))
      (h_mul (h_mul hN hN) (h_sub (h_mul (hx 1) (hy 2)) (h_mul (hx 2) (hy 1)))) using 1; ring

/-- **Proper discontinuity & Hecke orbit finiteness**: for any compact `K₁, K₂ ⊆ ℍ` and adelic
`g₁, g₂, h`, `{γ ∈ D⁺ | g₂⁻¹ γ g₁ h ∈ K ∧ (γ • K₁) ∩ K₂ ≠ ∅}` is a finite union of `centralStab D K`-cosets. -/
theorem finite_doubleCoset_inter_compact {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (g₁ g₂ h : D.QuatAdelic) {K₁ K₂ : Set UpperHalfPlane} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ S : Finset (D.plusGroup τ₀), ∀ γ : D.plusGroup τ₀,
      g₂⁻¹ * D.diagEmb γ.1 * (g₁ * h) ∈ K →
      (∃ w ∈ K₁, D.toGL2Real τ₀ hsplit γ.1 • w ∈ K₂) →
      ∃ z ∈ centralStab D K, ∃ s ∈ S, γ.1 = centralUnit D z * s.1 := by
  classical
  by_cases hex : ∃ γ₀ : D.plusGroup τ₀, g₂⁻¹ * D.diagEmb γ₀.1 * (g₁ * h) ∈ K
  · obtain ⟨γ₀, hγ₀⟩ := hex
    obtain ⟨T, hT⟩ := exists_finset_ringOfIntegers_units_cosets_sq hKo
    let inc : (𝓞 F)ˣ →* Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
    obtain ⟨M₀, hM₀, hbasis⟩ : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ i : Fin 4, (M₀ : F) • quatBasis D i ∈ 𝒪.carrier := by
      choose n hn_pos hn_mem using fun i : Fin 4 ↦ (isQuatLattice_order 𝒪).2 (quatBasis D i)
      refine ⟨∏ i : Fin 4, n i, Finset.prod_pos fun i _ ↦ hn_pos i, fun i ↦ ?_⟩
      let m : ℕ := ∏ j ∈ Finset.univ.erase i, n j
      rw [show ((∏ j : Fin 4, n j : ℕ) : F) • quatBasis D i =
          algebraMap F D.Carrier ((m : 𝓞 F) : F) * (n i • quatBasis D i) by
        rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i), mul_comm,
          ← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul F (n i), smul_smul]; simp [m]]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hn_mem i)
    obtain ⟨⟨M₁, hM₁, hÔ⟩, _⟩ := exists_localOrder_bounds 𝒪
    obtain ⟨N₁, hN₁, hN₁_mem⟩ := New.exists_forall_mul_mem_Ô
      ![g₂.val.re, g₂.val.imI, g₂.val.imJ, g₂.val.imK,
        (g₁ * h)⁻¹.val.re, (g₁ * h)⁻¹.val.imI, (g₁ * h)⁻¹.val.imJ, (g₁ * h)⁻¹.val.imK]
    obtain ⟨N_ab, hN_ab, hN_ab_int⟩ := exists_pos_nat_mul_mem_int ![D.a, D.b]
    let N_coeff : ℕ := N_ab ^ 4 * N₁ ^ 2 * M₁
    let N_tot : ℕ := M₀ * N_coeff
    have hN_tot : 0 < N_tot := by positivity
    let φ := Classical.choice hsplit
    let E_ab : Fin 2 → Fin 2 → D.atInfPlace τ₀ := fun a b ↦ φ.symm (Matrix.single a b (1 : ℝ))
    let C_φ : ℝ := ∑ i : Fin 4, |quatFormCoeff D τ₀ i| *
      (∑ a : Fin 2, ∑ b : Fin 2, |quatCoordVec (E_ab a b) i|) ^ 2
    have h_fin (t : (𝓞 F)ˣ) : {γ' : D.plusGroup τ₀ | g₂⁻¹ * D.diagEmb γ'.1 * (g₁ * h) ∈ K ∧
        (∃ w ∈ K₁, D.toGL2Real τ₀ hsplit γ'.1 • w ∈ K₂) ∧
        D.nrd γ'.1.val = (inc t : F) * D.nrd γ₀.1.val}.Finite := by
      let d : F := (inc t : F) * D.nrd γ₀.1.val
      by_cases hd_pos : 0 < realEmb τ₀ d
      · obtain ⟨B, hB, hB_bd⟩ := gl2Real_entries_bounded_of_compact hd_pos hK₁ hK₂
        let R : ℝ := (N_tot : ℝ) * Real.sqrt (C_φ * B ^ 2 + ∑ τ : InfinitePlace F, |realEmb τ d|)
        refine ((finite_quatLattice_of_norm_le (isQuatLattice_order 𝒪) R).preimage
          (f := fun γ' : D.plusGroup τ₀ ↦ (N_tot : F) • γ'.1.val)
          (Set.injOn_of_injective fun x y hxy ↦
            Subtype.ext (Units.ext (smul_right_injective D.Carrier (Nat.cast_ne_zero.mpr hN_tot.ne') hxy)))).subset ?_
        · rintro γ' ⟨hγ'K, hcomp, hdnrd⟩
          let u' : D.QuatAdelic := g₂⁻¹ * D.diagEmb γ'.1 * (g₁ * h)
          have h_eq : (D.diagEmb γ'.1).val = g₂.val * u'.val * (g₁ * h)⁻¹.val := by
            have h1 : D.diagEmb γ'.1 = g₂ * u' * (g₁ * h)⁻¹ := by simp [u', mul_assoc]
            exact congrArg Units.val h1
          have ha_Ô : algebraMap F (New.𝔸f F) ((N_ab : F) * D.a) ∈ New.Ô F :=
            New.algebraMap_mem_Ô.mpr (hN_ab_int 0)
          have hb_Ô : algebraMap F (New.𝔸f F) ((N_ab : F) * D.b) ∈ New.Ô F :=
            New.algebraMap_mem_Ô.mpr (hN_ab_int 1)
          have hg₂_Ô (i : Fin 4) : (N₁ : New.𝔸f F) * coordQuat i g₂.val ∈ New.Ô F := by
            fin_cases i <;> [exact hN₁_mem 0; exact hN₁_mem 1; exact hN₁_mem 2; exact hN₁_mem 3]
          have hg₁_Ô (i : Fin 4) : (N₁ : New.𝔸f F) * coordQuat i (g₁ * h)⁻¹.val ∈ New.Ô F := by
            fin_cases i <;> [exact hN₁_mem 4; exact hN₁_mem 5; exact hN₁_mem 6; exact hN₁_mem 7]
          have hu'_Ô (i : Fin 4) : (M₁ : New.𝔸f F) * coordQuat i u'.val ∈ New.Ô F :=
            hÔ u'.val (fun v ↦ (hK hγ'K v).1) i
          have h_lat : (N_tot : F) • γ'.1.val ∈ 𝒪.carrier := by
            have hcoord_Ô (i : Fin 4) : (N_coeff : New.𝔸f F) * coordQuat i (D.diagEmb γ'.1).val ∈ New.Ô F := by
              rw [h_eq]
              have h1 := mul_coordQuat_mem_Ô ha_Ô hb_Ô hg₂_Ô hu'_Ô
              have h2 := mul_coordQuat_mem_Ô ha_Ô hb_Ô h1 hg₁_Ô i
              simpa [N_coeff, mul_assoc, pow_succ, mul_comm, mul_left_comm] using h2
            have hcoord_int (i : Fin 4) : IsIntegral ℤ ((N_coeff : F) * coordQuat i γ'.1.val) :=
              New.algebraMap_mem_Ô.mp <| by
                have hci : coordQuat i (D.diagEmb γ'.1).val = algebraMap F (New.𝔸f F) (coordQuat i γ'.1.val) := by
                  fin_cases i <;> rfl
                simpa [hci, map_mul, map_natCast] using hcoord_Ô i
            have hsum : (N_tot : F) • γ'.1.val = ∑ i : Fin 4,
                algebraMap F D.Carrier (((⟨(N_coeff : F) * coordQuat i γ'.1.val, hcoord_int i⟩ : 𝓞 F) : F)) *
                  ((M₀ : F) • quatBasis D i) := by
              have hq : γ'.1.val = ∑ i : Fin 4, coordQuat i γ'.1.val • quatBasis D i := by
                rw [Fin.sum_univ_four]; ext <;> simp [coordQuat, quatBasis]
              calc (N_tot : F) • γ'.1.val
                  = (M₀ : F) • ((N_coeff : F) • γ'.1.val) := by simp [N_tot, Nat.cast_mul, smul_smul]
                _ = ∑ i : Fin 4, ((N_coeff : F) * coordQuat i γ'.1.val) • ((M₀ : F) • quatBasis D i) := by
                      conv_lhs => rw [hq, Finset.smul_sum, Finset.smul_sum]
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      simp_rw [smul_smul]; congr 1; ring
                _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]
            rw [hsum]; exact 𝒪.carrier.sum_mem fun i _ ↦
              𝒪.carrier.mul_mem (𝒪.int_mem ⟨(N_coeff : F) * coordQuat i γ'.1.val, hcoord_int i⟩) (hbasis i)
          refine ⟨h_lat, ?_⟩
          have hdet : ((D.toGL2Real τ₀ hsplit γ'.1).det : ℝ) = realEmb τ₀ d := by
            dsimp only [d]; rw [← hdnrd]
            change (φ (quatMap (realEmb τ₀) γ'.1.val)).det = _
            rw [algEquiv_det_eq_quatNrd' φ]; simp [quatNrd, quatMap, QuatAlg.nrd]
          have hτ₀_bd : ∑ i : Fin 4, (quatRealCoords D γ'.1.val (τ₀, i)) ^ 2 ≤ C_φ * B ^ 2 := by
            let M := (D.toGL2Real τ₀ hsplit γ'.1).val
            have hM_le := hB_bd (D.toGL2Real τ₀ hsplit γ'.1) hdet hcomp
            have hM_sum : M = ∑ a : Fin 2, ∑ b : Fin 2, M a b • Matrix.single a b (1 : ℝ) := by
              ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single]
            have hφM : quatToReal D γ'.1.val τ₀ = ∑ a : Fin 2, ∑ b : Fin 2, M a b • E_ab a b := by
              apply φ.injective
              rw [show φ (quatToReal D γ'.1.val τ₀) = M from rfl, map_sum]
              simp_rw [map_sum, map_smul, E_ab, AlgEquiv.apply_symm_apply]; exact hM_sum
            have hcoord_le (i : Fin 4) : |quatCoordVec (quatToReal D γ'.1.val τ₀) i| ≤
                B * ∑ a : Fin 2, ∑ b : Fin 2, |quatCoordVec (E_ab a b) i| := by
              have hcv : quatCoordVec (quatToReal D γ'.1.val τ₀) i =
                  ∑ a : Fin 2, ∑ b : Fin 2, M a b * quatCoordVec (E_ab a b) i := by
                have h_add (p q : D.atInfPlace τ₀) : quatCoordVec (p + q) i = quatCoordVec p i + quatCoordVec q i := by
                  fin_cases i <;> rfl
                have h_smul (c : ℝ) (p : D.atInfPlace τ₀) : quatCoordVec (c • p) i = c * quatCoordVec p i := by
                  fin_cases i <;> rfl
                have h_sum {α : Type} (s : Finset α) (f : α → D.atInfPlace τ₀) :
                    quatCoordVec (∑ x ∈ s, f x) i = ∑ x ∈ s, quatCoordVec (f x) i := by
                  induction s using Finset.induction with
                  | empty => fin_cases i <;> rfl
                  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, h_add, ih]
                rw [hφM, h_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [h_sum]; exact Finset.sum_congr rfl fun b _ ↦ h_smul _ _
              rw [hcv, Finset.mul_sum]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
                rw [Finset.mul_sum]
                exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM_le a b) (abs_nonneg _)))
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsq : (quatRealCoords D γ'.1.val (τ₀, i)) ^ 2 =
                |quatFormCoeff D τ₀ i| * (quatCoordVec (quatToReal D γ'.1.val τ₀) i) ^ 2 := by
              change (Real.sqrt |quatFormCoeff D τ₀ i| * quatCoordVec (quatToReal D γ'.1.val τ₀) i) ^ 2 = _
              rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
            rw [hsq, mul_assoc (|quatFormCoeff D τ₀ i|), ← mul_pow, mul_comm _ B]
            have h_rhs_nn : 0 ≤ B * ∑ a : Fin 2, ∑ b : Fin 2, |quatCoordVec (E_ab a b) i| :=
              mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
              rw [abs_of_nonneg h_rhs_nn]; exact hcoord_le i)) (abs_nonneg _)
          have hram_bd (τ : InfinitePlace F) (hτ : τ ≠ τ₀) :
              ∑ i : Fin 4, (quatRealCoords D γ'.1.val (τ, i)) ^ 2 = realEmb τ d := by
            have hab := realEmb_a_b_neg_of_not_split (hindef.2 τ hτ)
            have hsign (i : Fin 4) : (SignType.sign (quatFormCoeff D τ i) : ℝ) = 1 := by
              fin_cases i <;> simp [quatFormCoeff]
              · rw [sign_pos (neg_pos.mpr hab.1)]; rfl
              · rw [sign_pos (neg_pos.mpr hab.2)]; rfl
              · rw [sign_pos (mul_pos_of_neg_of_neg hab.1 hab.2)]; rfl
            dsimp only [d]; rw [← hdnrd, ← quatRealForm_coords D τ γ'.1.val, quatRealForm]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [hsign i]
          have hnorm_sq : ‖quatRealCoords D γ'.1.val‖ ^ 2 ≤ C_φ * B ^ 2 + ∑ τ : InfinitePlace F, |realEmb τ d| := by
            rw [norm_sq_quatRealSpace, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀)]
            refine add_le_add hτ₀_bd ((Finset.sum_le_sum fun τ hτ ↦ ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _))
            rw [hram_bd τ (Finset.ne_of_mem_erase hτ)]; exact le_abs_self _
          have hsmul : quatRealCoords D ((N_tot : F) • γ'.1.val) = (N_tot : ℝ) • quatRealCoords D γ'.1.val := by
            have hq : quatToReal D ((N_tot : F) • γ'.1.val) = (N_tot : ℝ) • quatToReal D γ'.1.val := by
              ext τ : 1; simp [quatToReal, Algebra.smul_def, map_mul, map_natCast, quatMap]
            simpa [quatRealCoords, hq] using quatRealEncode_smul D (N_tot : ℝ) (quatToReal D γ'.1.val)
          rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N_tot)]
          exact mul_le_mul_of_nonneg_left
            ((Real.sqrt_sq (norm_nonneg (quatRealCoords D γ'.1.val))).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq))
            (Nat.cast_nonneg N_tot)
      · refine Set.finite_empty.subset fun γ' ⟨_, _, hdnrd⟩ ↦ ?_
        have hpos : 0 < realEmb τ₀ (D.nrd γ'.1.val) := γ'.2
        rw [hdnrd] at hpos; exact hd_pos hpos
    let S_set : Set (D.plusGroup τ₀) := ⋃ t ∈ T, {γ' : D.plusGroup τ₀ |
      g₂⁻¹ * D.diagEmb γ'.1 * (g₁ * h) ∈ K ∧ (∃ w ∈ K₁, D.toGL2Real τ₀ hsplit γ'.1 • w ∈ K₂) ∧
      D.nrd γ'.1.val = (inc t : F) * D.nrd γ₀.1.val}
    have hS_fin : S_set.Finite := T.finite_toSet.biUnion fun t _ ↦ h_fin t
    refine ⟨hS_fin.toFinset, fun γ hγK hcomp ↦ ?_⟩
    let u := g₂⁻¹ * D.diagEmb γ.1 * (g₁ * h)
    let u₀ := g₂⁻¹ * D.diagEmb γ₀.1 * (g₁ * h)
    let q : F := D.nrd γ.1.val * (D.nrd γ₀.1.val)⁻¹
    have hq_val (v : New.FinPlace F) : Valued.v (algebraMap F (New.LocField v) q) = 1 := by
      let nrdU : D.QuatAdelic →* (New.𝔸f F)ˣ := Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom
      have hu' : nrdU u = (nrdU g₂⁻¹ * nrdU (g₁ * h)) * nrdU (D.diagEmb γ.1) := by
        simp only [u, map_mul, map_inv]; rw [mul_right_comm]
      have hu₀' : nrdU u₀ = (nrdU g₂⁻¹ * nrdU (g₁ * h)) * nrdU (D.diagEmb γ₀.1) := by
        simp only [u₀, map_mul, map_inv]; rw [mul_right_comm]
      have hnrd_quot : nrdU (u * u₀⁻¹) = nrdU (D.diagEmb (γ.1 * γ₀.1⁻¹)) := by
        rw [map_mul, map_inv, hu', hu₀', mul_inv_rev,
          mul_comm (nrdU (D.diagEmb γ₀.1))⁻¹, mul_assoc (nrdU g₂⁻¹ * nrdU (g₁ * h)),
          mul_left_comm (nrdU (D.diagEmb γ.1)), ← mul_assoc (nrdU g₂⁻¹ * nrdU (g₁ * h)),
          mul_inv_cancel, one_mul]
        simp only [map_mul, map_inv]
      have hev (x : D.Carrierˣ) : (nrdU (D.diagEmb x)).val v = algebraMap F (New.LocField v) (D.nrd x.val) := by
        have h_val : quatNrd (quatMap (algebraMap F (New.𝔸f F)) x.val) = algebraMap F (New.𝔸f F) (D.nrd x.val) := by
          simp [quatNrd, quatMap, QuatAlg.nrd]
        exact congrArg (fun a : New.𝔸f F ↦ a v) h_val
      have h_eq : algebraMap F (New.LocField v) q =
          (quatNrd (D.evalAt v (⟨u, hγK⟩ : K).1).val) * (quatNrd (D.evalAt v (⟨u₀, hγ₀⟩ : K).1).val)⁻¹ := by
        have h_nrd_q : D.nrd (γ.1 * γ₀.1⁻¹).val = q := by
          simp only [q, Units.val_mul, map_mul]
          have hinv : D.nrd γ₀.1⁻¹.val = (D.nrd γ₀.1.val)⁻¹ := by
            have h1 : D.nrd γ₀.1.val * D.nrd γ₀.1⁻¹.val = 1 := by
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            exact eq_inv_of_mul_eq_one_right h1
          rw [hinv]
        have hinv_v : ((nrdU u₀)⁻¹.val v) = ((nrdU u₀).val v)⁻¹ :=
          eq_inv_of_mul_eq_one_left (congrArg (fun a : New.𝔸f F ↦ a v) (nrdU u₀).inv_val)
        rw [← h_nrd_q, ← hev (γ.1 * γ₀.1⁻¹), ← hnrd_quot, map_mul, map_inv, Units.val_mul]
        change (nrdU u).val v * (nrdU u₀)⁻¹.val v = quatNrd (D.evalAt v u).val * (quatNrd (D.evalAt v u₀).val)⁻¹
        rw [hinv_v]; rfl
      rw [h_eq, map_mul, map_inv₀, valued_quatNrd_eq_one_of_mem_adelicOrderUnits (hK hγK) v,
        valued_quatNrd_eq_one_of_mem_adelicOrderUnits (hK hγ₀) v, inv_one, mul_one]
    have hq_int : IsIntegral ℤ q := New.algebraMap_mem_Ô.mp (New.mem_Ô.mpr fun v ↦ (hq_val v).le)
    have hqinv_int : IsIntegral ℤ q⁻¹ := New.algebraMap_mem_Ô.mp (New.mem_Ô.mpr fun v ↦ by
      change Valued.v (algebraMap F (New.LocField v) q⁻¹) ≤ 1
      rw [map_inv₀, map_inv₀, hq_val v, inv_one])
    have hq_ne : q ≠ 0 := by
      have : 0 < realEmb τ₀ q := by
        simp only [q, map_mul, map_inv₀]; exact mul_pos γ.2 (inv_pos.mpr γ₀.2)
      exact fun h ↦ by simp [h] at this
    let uF : (𝓞 F)ˣ := ⟨⟨q, hq_int⟩, ⟨q⁻¹, hqinv_int⟩, Subtype.ext (mul_inv_cancel₀ hq_ne),
      Subtype.ext (inv_mul_cancel₀ hq_ne)⟩
    obtain ⟨z, hz, t, ht, huFt⟩ := hT uF
    let γ' : D.plusGroup τ₀ := ⟨(centralUnit D z)⁻¹ * γ.1,
      (D.plusGroup τ₀).mul_mem ((D.plusGroup τ₀).inv_mem (centralUnit_mem_plusGroup D τ₀ z)) γ.2⟩
    refine ⟨z, hz, γ', hS_fin.mem_toFinset.mpr (Set.mem_biUnion ht ⟨?_, ?_, ?_⟩), (mul_inv_cancel_left _ _).symm⟩
    · have heq : g₂⁻¹ * D.diagEmb γ'.1 * (g₁ * h) = D.diagEmb (centralUnit D z)⁻¹ * u := by
        simp only [γ', u, map_mul, map_inv]
        rw [mul_assoc g₂⁻¹ _, ← mul_assoc _ _ (g₁ * h), ← mul_assoc g₂⁻¹ _ (D.diagEmb γ.1),
          show g₂⁻¹ * (D.diagEmb (centralUnit D z))⁻¹ = (D.diagEmb (centralUnit D z))⁻¹ * g₂⁻¹ by
            have := centralUnit_comm D z⁻¹ g₂; simpa [map_inv] using eq_mul_inv_iff_mul_eq.mpr this,
          mul_assoc (D.diagEmb (centralUnit D z))⁻¹, mul_assoc]
      rw [heq]; exact K.mul_mem (K.inv_mem hz) hγK
    · rcases hcomp with ⟨w, hw1, hw2⟩
      refine ⟨w, hw1, ?_⟩
      simpa [γ', map_mul, map_inv, mul_smul, inv_smul_eq_iff.mpr (toGL2Real_centralUnit D τ₀ hsplit z _).symm] using hw2
    · have hinc : (inc uF : F) = q := rfl
      have hnrd_z : D.nrd (centralUnit D z)⁻¹.val = (z.val ^ 2)⁻¹ := by
        have h1 : D.nrd ((centralUnit D z)⁻¹.val * (centralUnit D z).val) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        rw [map_mul, nrd_centralUnit] at h1
        exact eq_inv_of_mul_eq_one_left h1
      have hzt : (z.val ^ 2)⁻¹ * q = (inc t : F) := by
        have huFt_val := congrArg Units.val huFt
        rw [hinc, Units.val_mul, Units.val_pow_eq_pow_val] at huFt_val
        rw [huFt_val, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 z.ne_zero), one_mul]
      calc D.nrd γ'.1.val
          = D.nrd (centralUnit D z)⁻¹.val * D.nrd γ.1.val := map_mul _ _ _
        _ = ((z.val ^ 2)⁻¹ * q) * D.nrd γ₀.1.val := by
              have hγ₀_nrd : D.nrd γ₀.1.val ≠ 0 := fun h ↦ by
                have h2 : 0 < realEmb τ₀ (D.nrd γ₀.1.val) := γ₀.2; rw [h, map_zero] at h2; exact lt_irrefl 0 h2
              rw [hnrd_z, mul_assoc ((z.val ^ 2)⁻¹)]; congr 1
              simp only [q]; rw [mul_assoc, inv_mul_cancel₀ hγ₀_nrd, mul_one]
        _ = (inc t : F) * D.nrd γ₀.1.val := by rw [hzt]
  · refine ⟨∅, fun γ hγ _ ↦ absurd ⟨γ, hγ⟩ hex⟩

end Lib.HilbertGalois.Carayol
