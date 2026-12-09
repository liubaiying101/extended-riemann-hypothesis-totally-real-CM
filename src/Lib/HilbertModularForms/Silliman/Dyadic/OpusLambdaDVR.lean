module

public import Lib.HilbertModularForms.Silliman.DyadicHiAlgHelper
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Tactic.TypeStar

/-!
# Opus `λ/c` DVR Reduction for `dyadicHiRingOver`

Proves `exists_dvr_functional_of_notMem_span` and instantiates it as
`dyadic_opus_lambda_reduction`: if `xK = Φ(Θ^#) / 2^g ∉ Φ(R₁)`, there exist `μ` and `c ≠ 0`
such that `(∑ χ, μ χ * xK χ) / c = 1` and `(∑ χ, μ χ * Φ r χ) / c ∈ maximalIdeal O'` for
all `r : R₁`, bypassing all `B₂` non-DVR algebra.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open IsLocalRing NumberField TauCeti.GlobalNumberFields Lib.BrumerStark
  Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

/-- **Core DVR dual-functional lemma (Opus `λ/c` reduction):**
Let `O` be a DVR with fraction field `K`, `ι` a finite type, `M ⊆ (ι → K)` a finitely generated
`O`-submodule, and `x ∈ (ι → K)` with `x ∉ M` and `r • x ∈ M` for some nonzero `r ∈ O`.
Then there exist `μ : ι → K` and `c : K` (`c ≠ 0`) such that the `K`-linear functional
`lam(v) = ∑ i, μ i * v i` satisfies:
1. `lam x / c = 1`, and
2. `∀ m ∈ M, ∃ a ∈ maximalIdeal O, lam m / c = algebraMap O K a`. -/
theorem exists_dvr_functional_of_notMem_span
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ι : Type*} [Fintype ι]
    (M : Submodule O (ι → FractionRing O)) [Module.Finite O M]
    {x : ι → FractionRing O} (hx_not : x ∉ M)
    (hx_tors : ∃ r : O, r ≠ 0 ∧ (algebraMap O (FractionRing O) r) • x ∈ M) :
    ∃ (μ : ι → FractionRing O) (c : FractionRing O), c ≠ 0 ∧
      (∑ i : ι, μ i * x i) / c = 1 ∧
      ∀ m ∈ M, ∃ a ∈ maximalIdeal O, (∑ i : ι, μ i * m i) / c = algebraMap O (FractionRing O) a := by
  classical
  let K := FractionRing O
  have : Module.IsTorsionFree O M := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r ⟨m, hm⟩ hrm ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · right
      apply Subtype.ext
      funext i
      have hi : algebraMap O K r * m i = 0 := by
        have := congrFun (congrArg Subtype.val hrm) i
        simpa [Algebra.smul_def] using this
      exact (mul_eq_zero.mp hi).resolve_left
        (fun h0 ↦ hr0 (IsFractionRing.injective O K (h0.trans (map_zero _).symm)))
  have : Module.Free O M := Module.free_of_finite_type_torsion_free'
  let J := Module.Free.ChooseBasisIndex O M
  let b : Module.Basis J O M := Module.Free.chooseBasis O M
  let v : J → (ι → K) := fun j ↦ (b j).1
  have hv_lin : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hden : ∀ k ∈ s, ∃ a d : O, d ≠ 0 ∧ algebraMap O K d * g k = algebraMap O K a := by
      intro k _
      obtain ⟨⟨a, ⟨d, hd⟩⟩, hgk⟩ := IsLocalization.surj O⁰ (g k)
      exact ⟨a, d, nonZeroDivisors.ne_zero hd, by rw [mul_comm]; exact hgk⟩
    choose a d hd0 had using fun k : s ↦ hden k.1 k.2
    let D : O := ∏ k : s, d k
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd0 k
    let a' (k : s) : O := a k * ∏ l ∈ Finset.univ.erase k, d l
    have ha'_eq (k : s) : algebraMap O K (a' k) = algebraMap O K D * g k := by
      dsimp only [a', D]
      rw [map_mul, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k), map_mul,
        mul_assoc, mul_comm (algebraMap O K (∏ l ∈ Finset.univ.erase k, d l)), ← mul_assoc,
        had k, mul_comm]
    have hsum0 : ∑ k ∈ s.attach, a' k • b k.1 = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have hscale : ∑ k ∈ s.attach, algebraMap O K (a' k) • v k.1 =
          algebraMap O K D • ∑ k ∈ s, g k • v k := by
        rw [Finset.smul_sum, ← Finset.sum_attach s (fun k ↦ algebraMap O K D • (g k • v k))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ha'_eq k, smul_smul]
      have hcoe : (∑ k ∈ s.attach, ((a' k • b k.1 : M) : ι → K)) =
          ∑ k ∈ s.attach, algebraMap O K (a' k) • v k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ext i; simp [K, Algebra.smul_def, v]
      rw [hcoe, hscale, hg, smul_zero]
    have hlinO := linearIndependent_iff'.mp b.linearIndependent s
      (fun k ↦ if hk : k ∈ s then a' ⟨k, hk⟩ else 0)
    have hsumO : ∑ k ∈ s, (if hk : k ∈ s then a' ⟨k, hk⟩ else 0) • b k = 0 := by
      rw [← Finset.sum_attach s]
      simpa using hsum0
    have haj0 : a' ⟨j, hj⟩ = 0 := by
      have := hlinO hsumO j hj
      simpa [hj] using this
    have hDg : algebraMap O K D * g j = 0 := by
      rw [← ha'_eq ⟨j, hj⟩, haj0, map_zero]
    exact (mul_eq_zero.mp hDg).resolve_left
      (fun h0 ↦ hD0 (IsFractionRing.injective O K (h0.trans (map_zero _).symm)))
  let W : Submodule K (ι → K) := Submodule.span K (Set.range v)
  let bW : Module.Basis J K W := Module.Basis.span hv_lin
  have hmW : ∀ m ∈ M, m ∈ W := fun m hm ↦ by
    have hrep : (⟨m, hm⟩ : M) = ∑ j : J, (b.repr ⟨m, hm⟩ j) • b j := (b.sum_repr ⟨m, hm⟩).symm
    have hm_eq : m = ∑ j : J, (algebraMap O K (b.repr ⟨m, hm⟩ j)) • v j := by
      have hval := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      ext i; simp [K, Algebra.smul_def, v]
    rw [hm_eq]
    exact Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨r, hr0, hrx⟩ := hx_tors
  have hrK : algebraMap O K r ≠ 0 :=
    fun h0 ↦ hr0 (IsFractionRing.injective O K (h0.trans (map_zero _).symm))
  have hxW : x ∈ W := by
    have h1 : (algebraMap O K r) • x ∈ W := hmW _ hrx
    have h2 := Submodule.smul_mem W (algebraMap O K r)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hrK, one_smul] at h2
  have hex : ∃ j₀ : J, bW.repr ⟨x, hxW⟩ j₀ ∉ Set.range (algebraMap O K) := by
    by_contra hall
    push Not at hall
    choose a ha using hall
    have hx_eq : x = ∑ j : J, (a j) • (b j).1 := by
      have h1 := congrArg Subtype.val (bW.sum_repr ⟨x, hxW⟩).symm
      rw [Submodule.coe_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hbj : (bW j : ι → K) = v j := by
        dsimp only [bW]; rw [Module.Basis.span_apply]
      change (bW.repr ⟨x, hxW⟩ j) • (bW j : ι → K) = _
      rw [hbj, ← ha j]
      ext i; simp [K, Algebra.smul_def, v]
    apply hx_not
    rw [hx_eq]
    exact Submodule.sum_mem M fun j _ ↦ Submodule.smul_mem M (a j) (b j).2
  obtain ⟨j₀, hj₀⟩ := hex
  let c : K := bW.repr ⟨x, hxW⟩ j₀
  have hc0 : c ≠ 0 := fun h0 ↦ hj₀ ⟨0, by rw [map_zero]; exact h0.symm⟩
  have hc_inv : ∃ d ∈ maximalIdeal O, algebraMap O K d = c⁻¹ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hcq⟩ := IsLocalization.surj O⁰ c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hp0 : p ≠ 0 := fun h0 ↦ hc0 <| by
      have hqK : algebraMap O K q ≠ 0 := fun h ↦ hq0 (IsFractionRing.injective O K (h.trans (map_zero _).symm))
      rw [h0, map_zero] at hcq
      exact (mul_eq_zero.mp hcq).resolve_right hqK
    obtain ⟨np, up, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
    obtain ⟨nq, uq, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hϖ
    have hlt : np < nq := by
      by_contra hle; push Not at hle
      apply hj₀
      refine ⟨(up * uq⁻¹ : Oˣ) * ϖ ^ (np - nq), ?_⟩
      have hqK : algebraMap O K ((uq : O) * ϖ ^ nq) ≠ 0 :=
        fun h ↦ hq0 (IsFractionRing.injective O K (h.trans (map_zero _).symm))
      apply mul_right_cancel₀ hqK
      rw [hcq, ← map_mul]
      congr 1
      calc ((up * uq⁻¹ : Oˣ) : O) * ϖ ^ (np - nq) * ((uq : O) * ϖ ^ nq)
          = (up : O) * ((uq⁻¹ : Oˣ) * (uq : O)) * (ϖ ^ (np - nq) * ϖ ^ nq) := by
              simp only [Units.val_mul]; ring
        _ = (up : O) * ϖ ^ np := by
              rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hle]
    let d : O := ((uq * up⁻¹ : Oˣ) : O) * ϖ ^ (nq - np)
    have hd_mem : d ∈ maximalIdeal O := by
      have hϖ_mem : ϖ ∈ maximalIdeal O := (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
      have hpow_mem : ϖ ^ (nq - np) ∈ maximalIdeal O := by
        rw [show nq - np = (nq - np - 1) + 1 by omega, pow_succ]
        exact Ideal.mul_mem_left _ _ hϖ_mem
      exact Ideal.mul_mem_left _ _ hpow_mem
    refine ⟨d, hd_mem, ?_⟩
    have hpK : algebraMap O K ((up : O) * ϖ ^ np) ≠ 0 :=
      fun h ↦ hp0 (IsFractionRing.injective O K (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ hc0
    rw [mul_inv_cancel₀ hc0]
    apply mul_right_cancel₀ hpK
    rw [one_mul, mul_assoc, ← map_mul]
    have hmul : d * ((up : O) * ϖ ^ np) = (uq : O) * ϖ ^ nq := by
      dsimp only [d]
      calc ((uq * up⁻¹ : Oˣ) : O) * ϖ ^ (nq - np) * ((up : O) * ϖ ^ np)
          = (uq : O) * ((up⁻¹ : Oˣ) * (up : O)) * (ϖ ^ (nq - np) * ϖ ^ np) := by
              simp only [Units.val_mul]; ring
        _ = (uq : O) * ϖ ^ nq := by
              rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hmul, hcq]
  let lamW : W →ₗ[K] K := (Finsupp.lapply j₀).comp bW.repr.toLinearMap
  obtain ⟨lam, hlam⟩ := lamW.exists_extend
  let μ : ι → K := fun i ↦ lam (Pi.single i 1)
  have hlam_eq (y : ι → K) : lam y = ∑ i : ι, μ i * y i := by
    have hy : y = ∑ i : ι, y i • Pi.single i (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hlam_x : lam x = c := LinearMap.congr_fun hlam ⟨x, hxW⟩
  have hlam_m (m : ι → K) (hm : m ∈ M) : ∃ a : O, lam m = algebraMap O K a := by
    have hrep : (⟨m, hm⟩ : M) = ∑ j : J, (b.repr ⟨m, hm⟩ j) • b j := (b.sum_repr ⟨m, hm⟩).symm
    have hm_eq : (⟨m, hmW m hm⟩ : W) = ∑ j : J, (algebraMap O K (b.repr ⟨m, hm⟩ j)) • bW j := by
      apply Subtype.ext
      have hval := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at hval
      rw [Submodule.coe_sum]
      refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hbj : (bW j : ι → K) = v j := by
        dsimp only [bW]; rw [Module.Basis.span_apply]
      change ((b.repr ⟨m, hm⟩ j • b j : M) : ι → K) = (algebraMap O K (b.repr ⟨m, hm⟩ j)) • (bW j : ι → K)
      rw [hbj]; ext i; simp [K, Algebra.smul_def, v]
    have h1 := LinearMap.congr_fun hlam ⟨m, hmW m hm⟩
    change lam m = lamW ⟨m, hmW m hm⟩ at h1
    rw [h1, hm_eq, map_sum]
    refine ⟨b.repr ⟨m, hm⟩ j₀, ?_⟩
    rw [Finset.sum_eq_single j₀]
    · simp [lamW, bW, Algebra.smul_def]
    · intro j _ hne; simp [lamW, bW, hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  obtain ⟨d, hd_mem, hd_eq⟩ := hc_inv
  refine ⟨μ, c, hc0, ?_, fun m hm ↦ ?_⟩
  · rw [← hlam_eq, hlam_x, div_self hc0]
  · obtain ⟨a, ha⟩ := hlam_m m hm
    refine ⟨a * d, Ideal.mul_mem_left _ a hd_mem, ?_⟩
    rw [← hlam_eq, ha, div_eq_mul_inv, ← hd_eq, map_mul]

/-- **Application to `dyadicHiRingOver`:**
If `xK = Φ(Θ^#) / 2^g ∉ B₁ = Φ(R₁)`, Opus's `λ/c` reduction produces `μ : dyadicHiChars D O' → K`
and `c ≠ 0` such that `∑ χ, (μ χ / c) • W₁(χ)` has `∞`-constant term `1` and all positive
`∞`-coefficients in `maximalIdeal O'`. -/
theorem dyadic_opus_lambda_reduction
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[2] O']
    [Module.Finite ℤ_[2] O'] :
    let R₁ : Type := dyadicHiRingOver F H O' D.τ
    let K : Type := FractionRing O'
    let Φ := dyadicHiJointEvalK D O'
    let B₁ : Submodule O' (dyadicHiChars D O' → K) := LinearMap.range Φ.toLinearMap
    let xK : dyadicHiChars D O' → K :=
      fun χ ↦ Φ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O' D.τ) Θ_sharp) χ /
        (2 : K) ^ Module.finrank ℚ F
    xK ∉ B₁ →
    ∃ (μ : dyadicHiChars D O' → K) (c : K), c ≠ 0 ∧
      let _ := Fintype.ofFinite (dyadicHiChars D O')
      (∑ χ : dyadicHiChars D O', μ χ * xK χ) / c = 1 ∧
      ∀ r : R₁, ∃ a ∈ maximalIdeal O',
        (∑ χ : dyadicHiChars D O', μ χ * Φ r χ) / c = algebraMap O' K a := by
  intro R₁ K Φ B₁ xK hnot
  let _ := Fintype.ofFinite (dyadicHiChars D O')
  have hfinR₁ : Module.Finite O' R₁ := by
    have : Module.Finite ℤ_[2] R₁ := moduleFinite_dyadicHiRingOver_padicInt O' D.τ
    exact Module.Finite.of_restrictScalars_finite ℤ_[2] O' R₁
  have : Module.Finite O' B₁ := Module.Finite.range Φ.toLinearMap
  have h2O : (2 : O') ^ Module.finrank ℚ F ≠ 0 := by
    have h2 : (2 : O') ≠ 0 := fun h0 ↦
      (by norm_num : (2 : ℤ_[2]) ≠ 0)
        (Ribet.algebraMap_padicInt_injective_of_dvr (O := O') (by rw [map_ofNat, map_zero]; exact h0))
    exact pow_ne_zero _ h2
  have h2K : (2 : K) ^ Module.finrank ℚ F ≠ 0 := fun h0 ↦
    h2O (IsFractionRing.injective O' K (by simpa [map_pow, map_ofNat] using h0))
  have htors : ∃ r : O', r ≠ 0 ∧ (algebraMap O' K r) • xK ∈ B₁ := by
    refine ⟨(2 : O') ^ Module.finrank ℚ F, h2O,
      ⟨algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp, ?_⟩⟩
    funext χ
    change Φ (algebraMap _ R₁ Θ_sharp) χ =
      algebraMap O' K ((2 : O') ^ Module.finrank ℚ F) *
        (Φ (algebraMap _ R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F)
    rw [map_pow, map_ofNat, mul_div_cancel₀ _ h2K]
  obtain ⟨μ, c, hc0, h1, hm⟩ := exists_dvr_functional_of_notMem_span B₁ hnot htors
  exact ⟨μ, c, hc0, h1, fun r ↦ hm (Φ r) ⟨r, rfl⟩⟩

end Lib.HilbertModularForms.Silliman.Dyadic
