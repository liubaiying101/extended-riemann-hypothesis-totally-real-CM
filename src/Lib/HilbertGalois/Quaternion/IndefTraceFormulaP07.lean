module

public import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma indef_orbit_unfold_integral (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K)
    (μ : Measure UpperHalfPlane)
    (hunfold : ∀ G : UpperHalfPlane → ℂ, Integrable G volume →
      ∫ z : UpperHalfPlane,
        (∑' δ : indefProjGamma' D τ₀ K q.out, G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ =
        ∫ z : UpperHalfPlane, G z ∂volume)
    (γ₀ : D.plusGroup τ₀)
    (instConj : MulAction (indefProjGamma' D τ₀ K q.out) (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hinst_eq : instConj = indefProjGammaConjAction D τ₀ K q.out)
    (S₀ : Subgroup (indefProjGamma' D τ₀ K q.out))
    (hS₀_le : S₀ ≤ @MulAction.stabilizer _ _ _ instConj (QuotientGroup.mk γ₀))
    (hfin_idx : Finite (@MulAction.stabilizer _ _ _ instConj (QuotientGroup.mk γ₀) ⧸ S₀.subgroupOf _))
    (F_dom : UpperHalfPlane → ℂ) (hF_int : Integrable F_dom volume)
    (hF_sum : ∀ z : UpperHalfPlane,
      Summable (fun s : S₀ ↦ ‖F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ∧
      (∑' s : S₀, ‖F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)‖) ≤
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z‖ ∧
      (∑' s : S₀, F_dom ((D.toGL2Real τ₀ hsplit s.1.out.1.1) • z)) =
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ₀ z) :
    let _ := instConj
    let H := MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
      (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
    ∫ z : UpperHalfPlane,
        (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
              Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
                (QuotientGroup.mk γ₀)},
          indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ =
      (Nat.card (H ⧸ S₀.subgroupOf H) : ℂ)⁻¹ * ∫ z : UpperHalfPlane, F_dom z ∂volume := by
  subst hinst_eq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let H := MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
    (QuotientGroup.mk γ₀ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)
  let d : ℕ := Nat.card (H ⧸ S₀.subgroupOf H)
  let G : UpperHalfPlane → ℂ := fun z ↦ (d : ℂ)⁻¹ * F_dom z
  have hunf := hunfold G (hF_int.const_mul _)
  have hlhs : ∫ z : UpperHalfPlane,
      (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
          Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
              (QuotientGroup.mk γ₀)},
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ =
      ∫ z : UpperHalfPlane, (∑' δ : indefProjGamma' D τ₀ K q.out,
        G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (indef_orbit_tsum_eq D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q γ₀
        (indefProjGammaConjAction D τ₀ K q.out) rfl S₀ hS₀_le hfin_idx F_dom hF_sum z).symm)
  dsimp only
  rw [hlhs, hunf]
  exact integral_const_mul (d : ℂ)⁻¹ F_dom

lemma orbit_integral_eq_zero_of_central (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ}
    (hnc : ∀ γ ∈ D.centerUnits, ∀ g : D.QuatAdelic, φ (g⁻¹ * D.diagEmb γ * g) = 0)
    (q : IndefDoubleCoset D τ₀ K) (μ : Measure UpperHalfPlane)
    (γ₀ : D.plusGroup τ₀) (hγ₀_c : γ₀.1 ∈ D.centerUnits) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    ∫ z : UpperHalfPlane,
        (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
              Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
                (QuotientGroup.mk γ₀)},
          indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ = 0 := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  obtain ⟨a₀, ha₀⟩ := hγ₀_c
  have hzero (γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
      Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
        Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
          (QuotientGroup.mk γ₀)}) (z : UpperHalfPlane) :
      indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z = 0 := by
    obtain ⟨δ, hδ⟩ := Quotient.exact γ.2
    have hcomm : δ.out.1 * γ₀ * δ.out.1⁻¹ = γ₀ := by
      apply Subtype.ext; apply Units.ext
      have hc : (D.centerUnitsHom a₀).val * δ.out.1.1.val =
          δ.out.1.1.val * (D.centerUnitsHom a₀).val :=
        Algebra.commutes a₀.val δ.out.1.1.val
      change δ.out.1.1.val * γ₀.1.val * δ.out.1.1.inv = γ₀.1.val
      rw [← ha₀, ← hc, mul_assoc, δ.out.1.1.val_inv, mul_one]
    have hγ_mk : γ.1 = QuotientGroup.mk γ₀ := by
      rw [← hδ]; conv_lhs => arg 1; rw [← QuotientGroup.out_eq' δ]
      exact congrArg QuotientGroup.mk hcomm
    obtain ⟨z_c, hz_c⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) γ₀
    have hγ_out : γ.1.out = γ₀ * z_c.1 := by rw [hγ_mk]; exact hz_c
    obtain ⟨b₀, hb₀⟩ := z_c.2.1
    have hmem_c : γ.1.out.1 ∈ D.centerUnits := ⟨a₀ * b₀, by
      rw [map_mul, ha₀, hb₀]; exact (congrArg Subtype.val hγ_out).symm⟩
    rw [indefBergmanDiagTerm_eq_bergmanDiag1D, hnc _ hmem_c q.out]
    simp
  simp [hzero]

lemma diagGL_smul_uhpUTEquiv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 < a * b)
    (u t : ℝ) :
    TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb] • uhpUTEquiv (u, t) =
      uhpUTEquiv (u, t + Real.log (a / b)) := by
  let d := TauCeti.diagGL ![Units.mk0 a ha, Units.mk0 b hb]
  have hdet : 0 < (d.det : ℝ) := by simp [d, TauCeti.det_diagGL, Fin.prod_univ_two, hab]
  have hdiv_pos : 0 < a / b := by
    rcases mul_pos_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have hden : UpperHalfPlane.denom d (uhpUTEquiv (u, t)) = (b : ℂ) := by
    simp [d, UpperHalfPlane.denom]
  have hnum : UpperHalfPlane.num d (uhpUTEquiv (u, t)) = (a : ℂ) * (uhpUTEquiv (u, t) : ℂ) := by
    simp [d, UpperHalfPlane.num]
  rw [hnum, hden]
  have hre_ut : (uhpUTEquiv (u, t) : ℂ).re = u * Real.exp t := rfl
  have him_ut : (uhpUTEquiv (u, t) : ℂ).im = Real.exp t := rfl
  have hre_ut2 : (uhpUTEquiv (u, t + Real.log (a / b)) : ℂ).re = u * Real.exp (t + Real.log (a / b)) := rfl
  have him_ut2 : (uhpUTEquiv (u, t + Real.log (a / b)) : ℂ).im = Real.exp (t + Real.log (a / b)) := rfl
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre_ut, hre_ut2, Real.exp_add, Real.exp_log hdiv_pos]; ring
  · rw [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      him_ut, him_ut2, Real.exp_add, Real.exp_log hdiv_pos]; ring

lemma hypDistSq1D_uhpUT_zero_le {R u v : ℝ} (hR : 0 ≤ R)
    (h : hypDistSq1D (uhpUTEquiv (0, u)) (uhpUTEquiv (0, v)) ≤ R) :
    |u - v| ≤ Real.log (4 * R + 2) := by
  have heq : hypDistSq1D (uhpUTEquiv (0, u)) (uhpUTEquiv (0, v)) =
      (Real.exp (u - v) + Real.exp (v - u) - 2) / 4 := by
    have hnorm : ‖(uhpUTEquiv (0, u) : ℂ) - (uhpUTEquiv (0, v) : ℂ)‖ ^ 2 =
        (Real.exp u - Real.exp v) ^ 2 := by
      have hz : (uhpUTEquiv (0, u) : ℂ) - (uhpUTEquiv (0, v) : ℂ) =
          ((Real.exp u - Real.exp v : ℝ) : ℂ) * Complex.I := by
        have h1 : (uhpUTEquiv (0, u) : ℂ) = (Real.exp u : ℂ) * Complex.I := by
          apply Complex.ext
          · change (0 * Real.exp u) = ((Real.exp u : ℂ) * Complex.I).re
            rw [zero_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
          · change Real.exp u = ((Real.exp u : ℂ) * Complex.I).im
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        have h2 : (uhpUTEquiv (0, v) : ℂ) = (Real.exp v : ℂ) * Complex.I := by
          apply Complex.ext
          · change (0 * Real.exp v) = ((Real.exp v : ℂ) * Complex.I).re
            rw [zero_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
          · change Real.exp v = ((Real.exp v : ℂ) * Complex.I).im
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        rw [h1, h2]; push_cast; ring
      rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hypDistSq1D, hnorm]
    have him1 : (uhpUTEquiv (0, u)).im = Real.exp u := rfl
    have him2 : (uhpUTEquiv (0, v)).im = Real.exp v := rfl
    rw [him1, him2]
    have hexp : Real.exp (u - v) = Real.exp u / Real.exp v := Real.exp_sub u v
    have hexp' : Real.exp (v - u) = Real.exp v / Real.exp u := Real.exp_sub v u
    rw [hexp, hexp']
    field_simp [(Real.exp_pos u).ne', (Real.exp_pos v).ne']
    ring
  rw [heq] at h
  have h1 : Real.exp |u - v| ≤ 4 * R + 2 := by
    have h2 : Real.exp (u - v) + Real.exp (v - u) ≤ 4 * R + 2 := by linarith
    rcases le_or_gt 0 (u - v) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith [Real.exp_pos (v - u)]
    · rw [abs_of_neg hneg, neg_sub]
      linarith [Real.exp_pos (u - v)]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr h1

lemma finite_of_diagEmb_mem_compact_and_mat_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) {C_ad : Set D.QuatAdelic} (hC_ad : IsCompact C_ad)
    {c_max M_mat : ℝ} (_hc_max : 0 < c_max) (hM_nn : 0 ≤ M_mat) :
    {γ : D.Carrierˣ | D.diagEmb γ ∈ C_ad ∧
      (∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) ∧ realEmb τ (D.nrd γ.val) ≤ c_max) ∧
      (∀ r c : Fin 2, |(D.toGL2Real τ₀ hsplit γ).val r c| ≤ M_mat)}.Finite := by
  classical
  let _ := isTopologicalRing_adelicRing D
  let _ := continuousSMul_adelicRing D
  obtain ⟨τ₁, hτ₁_ne, _⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
  let U_ad : Set D.AdelicRing := quatHomeo D ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F)))
  have hU_ad_nhds : U_ad ∈ nhds (0 : D.AdelicRing) :=
    (IsOpen.preimage (quatHomeo D).continuous (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô)).mem_nhds
      fun k _ ↦ by rw [show quatHomeo D (0 : D.AdelicRing) k = 0 from (by fin_cases k <;> simp [quatHomeo])]; exact zero_mem _
  obtain ⟨N₀, hN₀, hN₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F (hC_ad.image Units.continuous_val) hU_ad_nhds
  let φ₀ := Classical.choice hsplit
  let Eij : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r c i j ↦ if i = r ∧ j = c then 1 else 0
  let C_φ0 : ℝ := ∑ r : Fin 2, ∑ c : Fin 2, max |(φ₀.symm (Eij r c)).re|
    (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|))
  let c_τ (τ : InfinitePlace F) : ℝ := min 1 (min (-realEmb τ D.a) (min (-realEmb τ D.b) (realEmb τ D.a * realEmb τ D.b)))
  have hc_pos_ram (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < c_τ τ.1 := by
    have hle : realEmb τ.1 D.a ≤ 0 ∧ realEmb τ.1 D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ.1] using hcurve.2 τ.1 τ.2
    have ha := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha); have hb := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
    exact lt_min zero_lt_one (lt_min (neg_pos.mpr ha) (lt_min (neg_pos.mpr hb) (mul_pos_of_neg_of_neg ha hb)))
  have hne_ram : (Finset.univ : Finset {τ : InfinitePlace F // τ ≠ τ₀}).Nonempty := ⟨⟨τ₁, hτ₁_ne⟩, Finset.mem_univ _⟩
  let c₀_ram := Finset.univ.inf' hne_ram fun τ ↦ c_τ τ.1
  have hc₀_pos : 0 < c₀_ram := (Finset.lt_inf'_iff hne_ram).mpr fun τ _ ↦ hc_pos_ram τ
  let B_bound : ℝ := (N₀ : ℝ) * max (M_mat * C_φ0) (√(c_max / c₀_ram))
  let A₀ : Set F := {y : F | IsIntegral ℤ y ∧ ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B_bound}
  have hA₀_fin : A₀.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ B_bound
  let S := {γ : D.Carrierˣ | D.diagEmb γ ∈ C_ad ∧
    (∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) ∧ realEmb τ (D.nrd γ.val) ≤ c_max) ∧
    (∀ r c : Fin 2, |(D.toGL2Real τ₀ hsplit γ).val r c| ≤ M_mat)}
  have hbd_fn (γ : D.Carrierˣ) (hγ : γ ∈ S) (x : F)
      (hx : x = γ.val.re ∨ x = γ.val.imI ∨ x = γ.val.imJ ∨ x = γ.val.imK) (φ : F →+* ℂ) :
      ‖φ ((N₀ : F) * x)‖ ≤ B_bound := by
    let τ := InfinitePlace.mk φ
    have hnorm : ‖φ ((N₀ : F) * x)‖ = (N₀ : ℝ) * |realEmb τ x| := by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      congr 1; rw [show ‖φ x‖ = τ x from rfl, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs]; rfl
    rw [hnorm]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N₀)
    by_cases hτ : τ = τ₀
    · rw [hτ]
      let A := (D.toGL2Real τ₀ hsplit γ).val
      have hA_entry : ∀ r c : Fin 2, |A r c| ≤ M_mat := hγ.2.2
      have hq_eq : quatMap (realEmb τ₀) γ.val = ∑ r : Fin 2, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c) := by
        have hmat : A = ∑ r : Fin 2, ∑ c : Fin 2, A r c • Eij r c := by
          ext i j; simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp [Eij]
        calc quatMap (realEmb τ₀) γ.val = φ₀.symm (φ₀ (quatMap (realEmb τ₀) γ.val)) := (φ₀.symm_apply_apply _).symm
          _ = φ₀.symm A := rfl
          _ = φ₀.symm (∑ r : Fin 2, ∑ c : Fin 2, A r c • Eij r c) := congrArg φ₀.symm hmat
          _ = ∑ r : Fin 2, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c) := by simp_rw [map_sum, map_smul]
      have hsum_le (f : D.atInfPlace τ₀ → ℝ) (hf_add : ∀ u v, f (u + v) = f u + f v)
          (hf_smul : ∀ (c : ℝ) u, f (c • u) = c * f u) (hf_le : ∀ r c, |f (φ₀.symm (Eij r c))| ≤
            max |(φ₀.symm (Eij r c)).re| (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|))) :
          |f (quatMap (realEmb τ₀) γ.val)| ≤ M_mat * C_φ0 := by
        rw [hq_eq]
        have hlin_sum : ∀ s : Finset (Fin 2), f (∑ r ∈ s, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c)) =
            ∑ r ∈ s, ∑ c : Fin 2, A r c * f (φ₀.symm (Eij r c)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using (show f 0 = 0 by have := hf_smul 0 0; simpa using this)
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, hf_add, ih, Finset.sum_insert ha]; congr 1
            clear ih ha; induction (Finset.univ : Finset (Fin 2)) using Finset.induction_on with
            | empty => simpa using (show f 0 = 0 by have := hf_smul 0 0; simpa using this)
            | @insert b t hb ih2 => rw [Finset.sum_insert hb, hf_add, hf_smul, ih2, Finset.sum_insert hb]
        rw [hlin_sum]
        calc |∑ r : Fin 2, ∑ c : Fin 2, A r c * f (φ₀.symm (Eij r c))|
            ≤ ∑ r : Fin 2, ∑ c : Fin 2, |A r c| * |f (φ₀.symm (Eij r c))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul]))
          _ ≤ ∑ r : Fin 2, ∑ c : Fin 2, M_mat * max |(φ₀.symm (Eij r c)).re|
                (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|)) :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
                mul_le_mul (hA_entry r c) (hf_le r c) (abs_nonneg _) hM_nn
          _ = M_mat * C_φ0 := by dsimp [C_φ0]; simp_rw [← Finset.mul_sum]
      have hcoord_le : |realEmb τ₀ x| ≤ M_mat * C_φ0 := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact hsum_le (fun q ↦ q.re) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ le_max_left _ _
        · exact hsum_le (fun q ↦ q.imI) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_left _ _).trans (le_max_right _ _)
        · exact hsum_le (fun q ↦ q.imJ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact hsum_le (fun q ↦ q.imK) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact hcoord_le.trans (le_max_left _ _)
    · have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hcurve.2 τ hτ
      have ha := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha); have hb := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      have ha' := (neg_pos.mpr ha).le; have hb' := (neg_pos.mpr hb).le; have hab' := (mul_pos_of_neg_of_neg ha hb).le
      have hre : realEmb τ (D.nrd γ.val) = (realEmb τ γ.val.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 +
          (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 := by
        simp [QuatAlg.nrd, quatNrd]; ring
      have hc₀_le : c₀_ram ≤ c_τ τ := Finset.inf'_le (fun τ' : {τ' // τ' ≠ τ₀} ↦ c_τ τ'.1) (Finset.mem_univ ⟨τ, hτ⟩)
      have hsq : c₀_ram * (realEmb τ x) ^ 2 ≤ c_max := by
        have hM := (hγ.2.1 τ).2
        rcases hx with rfl | rfl | rfl | rfl
        · have hc := hc₀_le.trans (min_le_left _ _); have h1 : (realEmb τ γ.val.re) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.re)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)); have h1 : (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imI)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); have h1 : (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imJ)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); have h1 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imK)]
      have habs : |realEmb τ x| ≤ √(c_max / c₀_ram) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_div_iff₀' hc₀_pos).mpr hsq)
      exact habs.trans (le_max_right _ _)
  let embed : D.Carrierˣ → F × F × F × F := fun γ ↦
    ((N₀ : F) * γ.val.re, (N₀ : F) * γ.val.imI, (N₀ : F) * γ.val.imJ, (N₀ : F) * γ.val.imK)
  have hinj : Function.Injective embed := fun γ₁ γ₂ h ↦ Units.ext (QuaternionAlgebra.ext
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg Prod.fst h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.1) h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.2.1) h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.2.2) h)))
  refine Set.Finite.of_finite_image ((hA₀_fin.prod (hA₀_fin.prod (hA₀_fin.prod hA₀_fin))).subset ?_) hinj.injOn
  rintro _ ⟨γ, hγ, rfl⟩
  have hN_int : IsIntegral ℤ ((N₀ : F) * γ.val.re) ∧ IsIntegral ℤ ((N₀ : F) * γ.val.imI) ∧
      IsIntegral ℤ ((N₀ : F) * γ.val.imJ) ∧ IsIntegral ℤ ((N₀ : F) * γ.val.imK) := by
    have hc (k : Fin 4) : quatHomeo D ((N₀ : New.𝔸f F) • (D.diagEmb γ : D.AdelicRing)) k ∈ New.Ô F :=
      hN₀_mem (D.diagEmb γ : D.AdelicRing) ⟨D.diagEmb γ, hγ.1, rfl⟩ k trivial
    refine ⟨New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_,
      New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_⟩
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 0
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 1
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 2
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 3
  exact ⟨⟨hN_int.1, hbd_fn γ hγ _ (Or.inl rfl)⟩, ⟨hN_int.2.1, hbd_fn γ hγ _ (Or.inr (Or.inl rfl))⟩,
    ⟨hN_int.2.2.1, hbd_fn γ hγ _ (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨hN_int.2.2.2, hbd_fn γ hγ _ (Or.inr (Or.inr (Or.inr rfl)))⟩⟩

end Lib.HilbertGalois.ITF
