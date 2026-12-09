module

public import Lib.HilbertModularForms.Petersson.PGL2Action
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

/-!
# Properness and orbit cutoffs for `PGammaAt U g` on `HilbertHalfSpace F`

Proves that `PGammaAt U g` acts properly on `HilbertHalfSpace F` for any compact subgroup
`U ≤ GL₂(𝔸ᶠ)` (`properSMul_PGammaAt_of_isCompact`) and therefore admits an orbit cutoff for
counting measure (`hasOrbitCutoff_PGammaAt_of_isCompact`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem finite_of_mul_mem_ringOfIntegers_of_abs_le (d : (𝓞 F)⁰) (R : ℝ) :
    {x : F | x * ((d : 𝓞 F) : F) ∈ Set.range (algebraMap (𝓞 F) F) ∧
      ∀ w : InfinitePlace F, |realEmb w x| ≤ R}.Finite := by
  have hd0 : ((d : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.2
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ |realEmb w ((d : 𝓞 F) : F)|
  have hfin := NumberField.Embeddings.finite_of_norm_le F ℂ (max 0 R * M)
  refine (hfin.preimage (fun x _ y _ h ↦ mul_right_cancel₀ hd0 h)).subset fun x ⟨⟨y, hy⟩, hx⟩ ↦ ⟨?_, fun φ ↦ ?_⟩
  · change IsIntegral ℤ (x * ((d : 𝓞 F) : F))
    rw [← hy]; exact NumberField.RingOfIntegers.isIntegral_coe y
  · change ‖φ (x * ((d : 𝓞 F) : F))‖ ≤ max 0 R * M
    let w := InfinitePlace.mk φ
    have h1 := InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)
    have hφ : φ (x * ((d : 𝓞 F) : F)) = (realEmb w (x * ((d : 𝓞 F) : F)) : ℂ) := by
      have h2 := congrFun (congrArg DFunLike.coe h1) (x * ((d : 𝓞 F) : F))
      simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using h2.symm
    rw [hφ, Complex.norm_real, Real.norm_eq_abs, map_mul, abs_mul]
    exact mul_le_mul ((hx w).trans (le_max_right 0 R))
      (Finset.le_sup' (fun w : InfinitePlace F ↦ |realEmb w ((d : 𝓞 F) : F)|) (Finset.mem_univ w))
      (abs_nonneg _) (le_max_left 0 R)

private theorem gl2Real_entry_bound {K₁ K₂ : Set UpperHalfPlane}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : GL (Fin 2) ℝ) (z : UpperHalfPlane),
      0 < (M.det : ℝ) → z ∈ K₂ → M • z ∈ K₁ →
      ∀ i j : Fin 2, |M i j| ≤ B * √(M.det : ℝ) := by
  rcases (K₁ ∪ K₂).eq_empty_or_nonempty with h_emp | hne
  · refine ⟨0, le_rfl, fun M z _ hz _ ↦ ?_⟩
    exact absurd (Set.eq_empty_iff_forall_notMem.mp h_emp z (Set.mem_union_right _ hz)) id
  obtain ⟨τ₁, -, hτ₁⟩ := (hK₁.union hK₂).exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨τ₂, -, hτ₂⟩ := (hK₁.union hK₂).exists_isMaxOn hne (UpperHalfPlane.continuous_coe.norm).continuousOn
  let y₀ : ℝ := τ₁.im
  let R₀ : ℝ := max 1 ‖(τ₂ : ℂ)‖
  have hy₀ : 0 < y₀ := τ₁.im_pos
  have hR₀ : 1 ≤ R₀ := le_max_left 1 _
  have him_ge : ∀ τ ∈ K₁ ∪ K₂, y₀ ≤ τ.im := fun τ hτ ↦ hτ₁ hτ
  have hnorm_le : ∀ τ ∈ K₁ ∪ K₂, ‖(τ : ℂ)‖ ≤ R₀ := fun τ hτ ↦ (hτ₂ hτ).trans (le_max_right 1 _)
  let C₀ : ℝ := √(R₀ / y₀) / y₀
  refine ⟨max C₀ ((R₀ + 1) * (R₀ * C₀ + √(R₀ / y₀))), by positivity, fun M z hdet hz hMz i j ↦ ?_⟩
  have hzim : y₀ ≤ z.im := him_ge z (Set.mem_union_right _ hz)
  have hz1im : y₀ ≤ (M • z).im := him_ge (M • z) (Set.mem_union_left _ hMz)
  have hzn : ‖(z : ℂ)‖ ≤ R₀ := hnorm_le z (Set.mem_union_right _ hz)
  have hz1n : ‖((M • z : UpperHalfPlane) : ℂ)‖ ≤ R₀ := hnorm_le (M • z) (Set.mem_union_left _ hMz)
  have hnsq : Complex.normSq (UpperHalfPlane.denom M z) ≤ (M.det : ℝ) * (R₀ / y₀) := by
    have him := UpperHalfPlane.im_smul_eq_div_normSq M z
    rw [abs_of_pos hdet] at him
    have hpos := UpperHalfPlane.normSq_denom_pos M z.im_ne_zero
    have h1 : Complex.normSq (UpperHalfPlane.denom M z) = (M.det : ℝ) * z.im / (M • z).im := by
      rw [him]; field_simp
    rw [h1, mul_div_assoc]
    have hzim_le : z.im ≤ R₀ := (Complex.abs_im_le_norm (z : ℂ)).trans hzn |>.trans' (le_abs_self _)
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hzim_le hy₀ hz1im) hdet.le
  have hden_norm : ‖UpperHalfPlane.denom M z‖ ≤ √((M.det : ℝ) * (R₀ / y₀)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt hnsq
  have hnum_norm : ‖UpperHalfPlane.num M z‖ ≤ R₀ * √((M.det : ℝ) * (R₀ / y₀)) := by
    have hcoe := UpperHalfPlane.coe_smul_of_det_pos hdet z
    have hdiv : UpperHalfPlane.num M z = ((M • z : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom M z := by
      rw [hcoe, div_mul_cancel₀ _ (UpperHalfPlane.denom_ne_zero M z)]
    rw [hdiv, norm_mul]
    exact mul_le_mul hz1n hden_norm (norm_nonneg _) (by positivity)
  have hre_le : |z.re| ≤ R₀ := (Complex.abs_re_le_norm (z : ℂ)).trans hzn
  have hden_im : (UpperHalfPlane.denom M z).im = M 1 0 * z.im := by simp [UpperHalfPlane.denom]
  have hc : |M 1 0| ≤ C₀ * √(M.det : ℝ) := by
    have h1 : |M 1 0| * z.im = |(UpperHalfPlane.denom M z).im| := by
      rw [hden_im, abs_mul, abs_of_pos z.im_pos]
    have h2 : |(UpperHalfPlane.denom M z).im| ≤ ‖UpperHalfPlane.denom M z‖ := Complex.abs_im_le_norm _
    calc |M 1 0| ≤ ‖UpperHalfPlane.denom M z‖ / z.im := (le_div_iff₀ z.im_pos).mpr (h1 ▸ h2)
      _ ≤ √((M.det : ℝ) * (R₀ / y₀)) / y₀ := div_le_div₀ (by positivity) hden_norm hy₀ hzim
      _ = C₀ * √(M.det : ℝ) := by rw [Real.sqrt_mul hdet.le]; dsimp [C₀]; ring
  have hd : |M 1 1| ≤ (R₀ * C₀ + √(R₀ / y₀)) * √(M.det : ℝ) := by
    have hre : (UpperHalfPlane.denom M z).re = M 1 0 * z.re + M 1 1 := by simp [UpperHalfPlane.denom]
    have h1 : |M 1 1| ≤ |(UpperHalfPlane.denom M z).re| + |M 1 0| * |z.re| := by
      have htri : |M 1 1| ≤ |M 1 0 * z.re + M 1 1| + |-(M 1 0 * z.re)| := by
        simpa [add_neg_cancel_comm] using abs_add_le (M 1 0 * z.re + M 1 1) (-(M 1 0 * z.re))
      simpa [← hre, abs_neg, abs_mul] using htri
    calc |M 1 1| ≤ ‖UpperHalfPlane.denom M z‖ + |M 1 0| * |z.re| :=
          h1.trans (add_le_add (Complex.abs_re_le_norm _) le_rfl)
      _ ≤ √((M.det : ℝ) * (R₀ / y₀)) + (C₀ * √(M.det : ℝ)) * R₀ :=
          add_le_add hden_norm (mul_le_mul hc hre_le (abs_nonneg _) (by positivity))
      _ = (R₀ * C₀ + √(R₀ / y₀)) * √(M.det : ℝ) := by rw [Real.sqrt_mul hdet.le]; ring
  have ha : |M 0 0| ≤ R₀ * C₀ * √(M.det : ℝ) := by
    have him : (UpperHalfPlane.num M z).im = M 0 0 * z.im := by simp [UpperHalfPlane.num]
    have h1 : |M 0 0| * z.im = |(UpperHalfPlane.num M z).im| := by
      rw [him, abs_mul, abs_of_pos z.im_pos]
    calc |M 0 0| ≤ ‖UpperHalfPlane.num M z‖ / z.im :=
          (le_div_iff₀ z.im_pos).mpr (h1 ▸ Complex.abs_im_le_norm _)
      _ ≤ (R₀ * √((M.det : ℝ) * (R₀ / y₀))) / y₀ := div_le_div₀ (by positivity) hnum_norm hy₀ hzim
      _ = R₀ * C₀ * √(M.det : ℝ) := by rw [Real.sqrt_mul hdet.le]; dsimp [C₀]; ring
  have hb : |M 0 1| ≤ (R₀ * (R₀ * C₀ + √(R₀ / y₀))) * √(M.det : ℝ) := by
    have hre : (UpperHalfPlane.num M z).re = M 0 0 * z.re + M 0 1 := by simp [UpperHalfPlane.num]
    have h1 : |M 0 1| ≤ ‖UpperHalfPlane.num M z‖ + |M 0 0| * |z.re| := by
      have htri : |M 0 1| ≤ |M 0 0 * z.re + M 0 1| + |-(M 0 0 * z.re)| := by
        simpa [add_neg_cancel_comm] using abs_add_le (M 0 0 * z.re + M 0 1) (-(M 0 0 * z.re))
      have htri' : |M 0 1| ≤ |(UpperHalfPlane.num M z).re| + |M 0 0| * |z.re| := by
        simpa [← hre, abs_neg, abs_mul] using htri
      exact htri'.trans (add_le_add (Complex.abs_re_le_norm _) le_rfl)
    calc |M 0 1| ≤ R₀ * √((M.det : ℝ) * (R₀ / y₀)) + (R₀ * C₀ * √(M.det : ℝ)) * R₀ :=
          h1.trans (add_le_add hnum_norm (mul_le_mul ha hre_le (abs_nonneg _) (by positivity)))
      _ = (R₀ * (R₀ * C₀ + √(R₀ / y₀))) * √(M.det : ℝ) := by rw [Real.sqrt_mul hdet.le]; ring
  have hr_nn : 0 ≤ √(M.det : ℝ) := Real.sqrt_nonneg _
  have h1_le : C₀ ≤ max C₀ ((R₀ + 1) * (R₀ * C₀ + √(R₀ / y₀))) := le_max_left _ _
  have h2_le : R₀ * C₀ ≤ max C₀ ((R₀ + 1) * (R₀ * C₀ + √(R₀ / y₀))) :=
    (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_mul_of_one_le_left (by positivity) (by linarith))).trans (le_max_right _ _)
  have h3_le : R₀ * C₀ + √(R₀ / y₀) ≤ max C₀ ((R₀ + 1) * (R₀ * C₀ + √(R₀ / y₀))) :=
    (le_mul_of_one_le_left (by positivity) (by linarith)).trans (le_max_right _ _)
  have h4_le : R₀ * (R₀ * C₀ + √(R₀ / y₀)) ≤ max C₀ ((R₀ + 1) * (R₀ * C₀ + √(R₀ / y₀))) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (le_max_right _ _)
  fin_cases i <;> fin_cases j
  · exact ha.trans (mul_le_mul_of_nonneg_right h2_le hr_nn)
  · exact hb.trans (mul_le_mul_of_nonneg_right h4_le hr_nn)
  · exact hc.trans (mul_le_mul_of_nonneg_right h1_le hr_nn)
  · exact hd.trans (mul_le_mul_of_nonneg_right h3_le hr_nn)

open scoped Pointwise in
private theorem finite_PGammaAt_inter_compact {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {K₁ K₂ : Set (HilbertHalfSpace F)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {q : PGammaAt U g | ∃ z ∈ K₂, q • z ∈ K₁}.Finite := by
  classical
  let C : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := (fun x ↦ g * x * g⁻¹) '' (U : Set _)
  have hC : IsCompact C := hcpt.image (by fun_prop)
  have hK1_open : IsOpen (K1 (F := F) 1 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    simpa [K1, Ideal.one_eq_top] using isOpen_level1 F (R := 𝓞 F) top_ne_bot
  have hK1_cpt : IsCompact (K1 (F := F) 1 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    simpa [K1, Ideal.one_eq_top] using isCompact_level1 F (R := 𝓞 F) ⊤
  obtain ⟨T, hTC⟩ := hC.elim_finite_subcover (fun y ↦ (y * ·) '' (K1 (F := F) 1 : Set _))
    (fun y ↦ (Homeomorph.mulLeft y).isOpenMap _ hK1_open)
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 1, one_mem _, mul_one y⟩
  let I_set := T.image fun t ↦ toFractionalIdeal t.det
  let a_fn (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Fˣ :=
    Classical.epsilon fun a : Fˣ ↦ NumberField.IsTotallyPositive (a : F) ∧ toPrincipalIdeal (𝓞 F) F a = I
  let D_fin : Set Fˣ := ⋃ (I ∈ I_set) (ζ : NumberField.Units.torsion F)
      (b : Fin (NumberField.Units.rank F) → Bool),
    {a_fn I * Units.map (algebraMap (𝓞 F) F).toMonoidHom
      (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ (if b i then (1 : ℤ) else 0))}
  have hD_fin : D_fin.Finite := Finset.finite_toSet _ |>.biUnion fun _ _ ↦
    Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
  have hC'_cpt : IsCompact ((K1 (F := F) 1 : Set _) * C) := hK1_cpt.mul hC
  have hS_cpt : IsCompact (⋃ (i : Fin 2) (j : Fin 2),
      (fun x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (x : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ''
        ((K1 (F := F) 1 : Set _) * C)) :=
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
      hC'_cpt.image (Units.continuous_val.matrix_elem i j)
  obtain ⟨d, hd0, hd_mem⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact hS_cpt
  choose Bw hBw0 hBw using fun w : InfinitePlace F ↦
    gl2Real_entry_bound (hK₁.image (continuous_apply w)) (hK₂.image (continuous_apply w))
  let R : ℝ := ∑ a ∈ hD_fin.toFinset, ∑ w : InfinitePlace F, Bw w * √|realEmb w (a : F)|
  have hR : ∀ (a : Fˣ) (w : InfinitePlace F), a ∈ D_fin → Bw w * √|realEmb w (a : F)| ≤ R := fun a w ha ↦
    (Finset.single_le_sum (f := fun v ↦ Bw v * √|realEmb v (a : F)|)
      (fun v _ ↦ mul_nonneg (hBw0 v) (Real.sqrt_nonneg _)) (Finset.mem_univ w)).trans
      (Finset.single_le_sum (f := fun a' : Fˣ ↦ ∑ v : InfinitePlace F, Bw v * √|realEmb v (a' : F)|)
        (fun a' _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hBw0 v) (Real.sqrt_nonneg _))
        (hD_fin.mem_toFinset.mpr ha))
  let E_fin := {x : F | x * ((d : 𝓞 F) : F) ∈ Set.range (algebraMap (𝓞 F) F) ∧
    ∀ w : InfinitePlace F, |realEmb w x| ≤ R}
  have hE_fin : E_fin.Finite := finite_of_mul_mem_ringOfIntegers_of_abs_le ⟨d, hd0⟩ R
  let M_fin : Set (GL (Fin 2) F) :=
    {γ' : GL (Fin 2) F | ∀ i j : Fin 2, (γ' : Matrix (Fin 2) (Fin 2) F) i j ∈ E_fin}
  have hM_fin : M_fin.Finite :=
    ((Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hE_fin).preimage
      (f := fun γ' : GL (Fin 2) F ↦ (γ' : Matrix (Fin 2) (Fin 2) F))
      (fun _ _ _ _ h ↦ Units.ext h)).subset fun γ' h ↦ fun i _ j _ ↦ h i j
  refine ((hM_fin.image pgl2Mk).preimage Subtype.coe_injective.injOn).subset fun q hq ↦ ?_
  obtain ⟨z, hzK₂, hqzK₁⟩ := hq
  obtain ⟨γ, hγ, hγq⟩ := q.2
  have hdiagC : diagEmb γ ∈ C := by obtain ⟨v, hv, hvg⟩ := hγ.2; exact ⟨v, hv, hvg⟩
  obtain ⟨t, htT, k, hkK1, htk⟩ := Set.mem_iUnion₂.mp (hTC hdiagC)
  have hdet_eq : toPrincipalIdeal (𝓞 F) F γ.det = toFractionalIdeal t.det := by
    have hk_det : k.det ∈ integralUnits (𝓞 F) F := by
      rw [← det_K1 (F := F) 1]; exact Subgroup.mem_map_of_mem _ hkK1
    have hk1 : toFractionalIdeal k.det = 1 := (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hk_det
    have hdiag_det : (diagEmb γ).det = unitEmbedding (𝓞 F) F γ.det := by
      rw [diagEmb, Matrix.GeneralLinearGroup.map_det]; rfl
    rw [← toFractionalIdeal_unitEmbedding (R := 𝓞 F) (K := F) γ.det, ← hdiag_det, ← htk, map_mul,
      map_mul, hk1, mul_one]
  have ha_ex : ∃ a : Fˣ, NumberField.IsTotallyPositive (a : F) ∧
      toPrincipalIdeal (𝓞 F) F a = toFractionalIdeal t.det :=
    ⟨γ.det, mem_GL2Plus_iff.mp hγ.1, hdet_eq⟩
  obtain ⟨ha_pos, ha_id⟩ := Classical.epsilon_spec ha_ex
  set a₀ := a_fn (toFractionalIdeal t.det)
  obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (γ.det * a₀⁻¹)).mp (by
    rw [map_mul, map_inv, hdet_eq, ha_id, mul_inv_cancel])
  obtain ⟨⟨⟨ζ, hζ⟩, e⟩, he, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
  let ε : (𝓞 F)ˣ := ∏ i, NumberField.Units.fundSystem F i ^ (e i / 2)
  let b : Fin (NumberField.Units.rank F) → Bool := fun i ↦ decide (e i % 2 = 1)
  let s : (𝓞 F)ˣ := ζ * ∏ i, NumberField.Units.fundSystem F i ^ (if b i then (1 : ℤ) else 0)
  have hu_eq : u = s * ε ^ 2 := by
    have hmod : ∀ i, e i = (if b i then (1 : ℤ) else 0) + 2 * (e i / 2) := fun i ↦ by
      have h02 : 0 ≤ e i % 2 := Int.emod_nonneg (e i) two_ne_zero
      have h2 : e i % 2 < 2 := Int.emod_lt_of_pos (e i) zero_lt_two
      have hdiv := (Int.emod_add_mul_ediv (e i) 2).symm
      dsimp only [b]; split_ifs with hb
      · rw [decide_eq_true_eq.mp hb] at hdiv; exact hdiv
      · have hne : e i % 2 ≠ 1 := by simpa using hb
        have h0 : e i % 2 = 0 := by omega
        rw [h0] at hdiv; exact hdiv
    calc u = ζ * ∏ i, NumberField.Units.fundSystem F i ^ e i := he
      _ = ζ * ∏ i, ((if b i then NumberField.Units.fundSystem F i else 1) *
            (NumberField.Units.fundSystem F i ^ (e i / 2)) ^ 2) := by
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hmod i]
          rw [zpow_add, mul_comm (2 : ℤ), zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          split_ifs <;> simp
      _ = s * ε ^ 2 := by
          dsimp only [s, ε]
          rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc]
          congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε⁻¹
  let γ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) εF * γ
  have hγ'pgl : pgl2Mk γ' = q.1 := by
    have hsc_c : pgl2Mk (Matrix.GeneralLinearGroup.scalar (Fin 2) εF) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun M ↦ by
        ext i j; simp [Matrix.scalar_apply, mul_comm])
    rw [← hγq, map_mul, hsc_c, one_mul]
  have hγ'det : γ'.det = a₀ * Units.map (algebraMap (𝓞 F) F).toMonoidHom s := by
    have h1 : γ.det = a₀ * Units.map (algebraMap (𝓞 F) F).toMonoidHom u :=
      calc γ.det = a₀ * (γ.det * a₀⁻¹) := by
            rw [mul_comm γ.det a₀⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = a₀ * Units.map (algebraMap (𝓞 F) F).toMonoidHom u := congrArg (a₀ * ·) hu.symm
    simp only [γ', map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, εF, h1,
      hu_eq, map_inv, map_pow]
    rw [mul_comm (Units.map _ s), mul_left_comm a₀, inv_mul_cancel_left]
  have hγ'det_mem : γ'.det ∈ D_fin := by
    rw [hγ'det]
    exact Set.mem_iUnion₂.mpr ⟨toFractionalIdeal t.det, Finset.mem_image_of_mem _ htT,
      Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, Set.mem_iUnion.mpr ⟨b, Set.mem_singleton _⟩⟩⟩
  have hγ'pos : γ' ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show (γ'.det : F) = (εF : F) ^ 2 * γ.det by
      simp [γ', Matrix.GeneralLinearGroup.det_scalar], NumberField.isTotallyPositive_iff]
    intro w hw; rw [map_mul, map_pow]
    exact mul_pos (sq_pos_iff.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr εF.ne_zero))
      (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ.1) w hw)
  have hdiagC' : diagEmb γ' ∈ (K1 (F := F) 1 : Set _) * C := by
    refine ⟨diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) εF), ?_, diagEmb γ, hdiagC, (map_mul _ _ _).symm⟩
    have hsc : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) εF) =
        scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε⁻¹) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagEmb, scalarGL, εF, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [hsc]
    refine scalarGL_mem_K1_of_sub_one_mem 1 ?_ (by simp [Ideal.one_eq_top, completedIdeal_top])
    rw [← range_units_map_val_eq_integralUnits, map_inv]
    exact Subgroup.inv_mem _ ⟨Units.map (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)).toMonoidHom ε, rfl⟩
  refine ⟨γ', fun i j ↦ ⟨?_, fun w ↦ ?_⟩, hγ'pgl⟩
  · have hmul := hd_mem ((diagEmb γ' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j)
      (Set.mem_iUnion₂.mpr ⟨i, j, diagEmb γ', hdiagC', rfl⟩)
    change ((γ' : Matrix (Fin 2) (Fin 2) F) i j * ((d : 𝓞 F) : F)) ∈ (algebraMap (𝓞 F) F).range
    rw [← algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F), map_mul,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] d]
    exact hmul
  · have hpos_w : 0 < realEmb w (γ'.det : F) :=
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ'pos) w (IsTotallyReal.isReal w)
    have hdetw_eq : ((toGLReal w γ').det : ℝ) = realEmb w (γ'.det : F) := by
      simp [toGLReal, RingHom.map_det]
    have hγ'zK₁ : γ' • z ∈ K₁ := by
      have h1 : γ' • z = γ • z := by
        rw [show γ' = Matrix.GeneralLinearGroup.scalar (Fin 2) εF * γ from rfl, mul_smul]
        exact smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ by
          ext i j; simp [Matrix.scalar_apply, mul_comm]) _
      rwa [h1, ← pgl2Mk_smul, hγq]
    have hbd := hBw w (toGLReal w γ') (z w) (hdetw_eq ▸ hpos_w) ⟨z, hzK₂, rfl⟩ ⟨γ' • z, hγ'zK₁, rfl⟩ i j
    rw [hdetw_eq] at hbd
    have hR' := hR γ'.det w hγ'det_mem; rw [abs_of_pos hpos_w] at hR'
    simpa [toGLReal] using hbd.trans hR'

theorem properSMul_PGammaAt_of_isCompact {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    @ProperSMul (PGammaAt U g) (HilbertHalfSpace F) ⊥ _ _ _ := by
  let _ : TopologicalSpace (PGammaAt U g) := ⊥
  have : DiscreteTopology (PGammaAt U g) := ⟨rfl⟩
  have : ContinuousSMul (PGammaAt U g) (HilbertHalfSpace F) :=
    ⟨continuous_prod_of_discrete_left.mpr fun q ↦ continuous_pi fun w ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2
      have hact : ∀ z : HilbertHalfSpace F, (q • z) w = toGLReal w γ • z w := fun z ↦ by
        change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, smul_apply]
      simp_rw [hact]; exact (continuous_const_smul (toGLReal w γ)).comp (continuous_apply w)⟩
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr ⟨inferInstance, fun 𝒰 x₁ x₂ h ↦ ?_⟩
  obtain ⟨K₁, hK₁_cpt, hK₁_mem⟩ := exists_compact_mem_nhds x₁
  obtain ⟨K₂, hK₂_cpt, hK₂_mem⟩ := exists_compact_mem_nhds x₂
  have hfin := finite_PGammaAt_inter_compact hcpt g hK₁_cpt hK₂_cpt
  have hmem : Prod.fst ⁻¹' {q : PGammaAt U g | ∃ z ∈ K₂, q • z ∈ K₁} ∈ 𝒰 :=
    Filter.mem_of_superset (h (prod_mem_nhds hK₁_mem hK₂_mem)) fun ⟨_, z⟩ ⟨hqz, hz⟩ ↦ ⟨z, hz, hqz⟩
  have hmem' : (⋃ q ∈ hfin.toFinset, Prod.fst ⁻¹' ({q} : Set (PGammaAt U g))) ∈ 𝒰 :=
    Filter.mem_of_superset hmem fun ⟨q, _⟩ hq ↦ Set.mem_iUnion₂.mpr ⟨q, hfin.mem_toFinset.mpr hq, rfl⟩
  obtain ⟨q, _, hq⟩ := (𝒰.finite_biUnion_mem_iff (Finset.finite_toSet hfin.toFinset)).mp hmem'
  exact ⟨q, by rw [nhds_discrete]; exact fun s hs ↦ Filter.mem_of_superset hq (Set.singleton_subset_iff.mpr hs)⟩

theorem hasOrbitCutoff_PGammaAt_of_isCompact {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    @HasOrbitCutoff (PGammaAt U g) ⊤ (@Measure.count (PGammaAt U g) ⊤)
      (HilbertHalfSpace F) _ _ := by
  let _ : TopologicalSpace (PGammaAt U g) := ⊥
  have : DiscreteTopology (PGammaAt U g) := ⟨rfl⟩
  let _ : MeasurableSpace (PGammaAt U g) := ⊤
  have : Countable (PGammaAt U g) := countable_PGammaAt U g
  have : MeasurableSMul₂ (PGammaAt U g) (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w γ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w γ)).measurable.comp (measurable_pi_apply w)⟩
  have : ProperSMul (PGammaAt U g) (HilbertHalfSpace F) := properSMul_PGammaAt_of_isCompact hcpt g
  exact MeasureTheory.hasOrbitCutoff_of_properSMul

end Lib.HilbertModularForms
