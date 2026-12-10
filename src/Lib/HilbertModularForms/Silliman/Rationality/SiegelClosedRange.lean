module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Lib.HilbertModularForms.Silliman.Rationality.SiegelSubgroupHelpers
import Mathlib.Tactic.TypeStar

/-!
# Siegel Sequential Compactness / Cusp-Escape Dichotomy and Closedness of `Φ(ℍ^F)`

Using the finite Siegel cover (`exists_finite_siegel_cover_principal`) and Dirichlet totally
positive unit balancing (`exists_totallyPositiveUnit_balance`), proves:
1. `exists_subseq_compact_or_cusp_escape`: for any finite-index subgroup `Γ₀ ≤ GammaPrincipal P 𝔪 c`
   and any sequence `τ : ℕ → HilbertHalfSpace F`, passing to a strictly increasing subsequence `φ`
   there exist a fixed `δ ∈ GL2Plus F` and `γ : ℕ → Γ₀` such that `z n := (δ * γ n) • τ (φ n)`
   either converges to a point `z_lim ∈ HilbertHalfSpace F` or tends to `atImInfty`.
2. `mem_range_of_tendsto_of_gamma_invariant_cusp_escape`: if `Φ : HilbertHalfSpace F → X` into a
   `T2` space is continuous, `Γ₀`-invariant, and never accumulates in `U ⊆ X` along `δ⁻¹ • z n`
   (`z n → atImInfty`), then every sequential limit in `U` of `Φ(τ n)` lies in `Set.range Φ`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped Classical Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Siegel Sequential Compactness / Cusp-Escape Dichotomy on `ℍ^F`:**
for any finite-index subgroup `Γ₀ ≤ GammaPrincipal P 𝔪 c` and any sequence `τ : ℕ → ℍ^F`, there
exist a strictly increasing `φ : ℕ → ℕ`, a fixed `δ ∈ GL2Plus F`, and `γ : ℕ → Γ₀` such that
`z n := (δ * γ n) • τ (φ n)` either converges in `ℍ^F` or tends to `atImInfty`. -/
theorem exists_subseq_compact_or_cusp_escape (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Γ₀ : Subgroup (GL (Fin 2) F)}
    (hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    (τ : ℕ → HilbertHalfSpace F) :
    ∃ (φ : ℕ → ℕ) (δ : GL (Fin 2) F) (γ : ℕ → GL (Fin 2) F),
      StrictMono φ ∧ δ ∈ GL2Plus F ∧ (∀ n, γ n ∈ Γ₀) ∧
      ((∃ z_lim : HilbertHalfSpace F, Tendsto (fun n ↦ (δ * γ n) • τ (φ n)) atTop (𝓝 z_lim)) ∨
        Tendsto (fun n ↦ (δ * γ n) • τ (φ n)) atTop (atImInfty (F := F))) := by
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover_principal P 𝔪
  choose g hg h hh u hu hgu hy_im using fun n ↦ hcov (τ n) (componentRep P c)
  obtain ⟨h₀, φ₁, hφ₁_mono, hφ₁_eq⟩ := exists_strictMono_const_of_finite (fun n ↦ (⟨h n, hh n⟩ : H))
  let g₀ := g (φ₁ 0)
  have hγ₁_mem (n : ℕ) : g₀⁻¹ * g (φ₁ n) ∈ GammaPrincipal P 𝔪 c := by
    refine ⟨mul_mem (inv_mem_GL2Plus (hg (φ₁ 0))) (hg (φ₁ n)),
      (u (φ₁ 0))⁻¹ * u (φ₁ n), mul_mem (inv_mem (hu (φ₁ 0))) (hu (φ₁ n)), ?_⟩
    have h0 := hgu (φ₁ 0); have hn := hgu (φ₁ n)
    have hh_eq : h (φ₁ n) = h (φ₁ 0) :=
      (congrArg Subtype.val (hφ₁_eq n)).trans (congrArg Subtype.val (hφ₁_eq 0)).symm
    rw [hh_eq] at hn
    have hcomp : diagEmb (g₀⁻¹ * g (φ₁ n)) * componentRep P c =
        componentRep P c * ((u (φ₁ 0))⁻¹ * u (φ₁ n)) := by
      have h1 : (diagEmb g₀)⁻¹ * (diagEmb (g (φ₁ n)) * componentRep P c) =
          (diagEmb g₀)⁻¹ * (h (φ₁ 0) * u (φ₁ n)) := congrArg ((diagEmb g₀)⁻¹ * ·) hn
      have h2 : (diagEmb g₀)⁻¹ * h (φ₁ 0) = componentRep P c * (u (φ₁ 0))⁻¹ := by
        have := congrArg (fun x ↦ (diagEmb g₀)⁻¹ * x * (u (φ₁ 0))⁻¹) h0
        simpa [g₀, mul_assoc] using this.symm
      calc diagEmb (g₀⁻¹ * g (φ₁ n)) * componentRep P c
          = (diagEmb g₀)⁻¹ * (diagEmb (g (φ₁ n)) * componentRep P c) := by
              simp [map_mul, map_inv, mul_assoc]
        _ = (diagEmb g₀)⁻¹ * (h (φ₁ 0) * u (φ₁ n)) := h1
        _ = ((diagEmb g₀)⁻¹ * h (φ₁ 0)) * u (φ₁ n) := by group
        _ = componentRep P c * ((u (φ₁ 0))⁻¹ * u (φ₁ n)) := by rw [h2]; group
    change componentRep P c * ((u (φ₁ 0))⁻¹ * u (φ₁ n)) * (componentRep P c)⁻¹ = _
    rw [← hcomp]; group
  have : Finite (GammaPrincipal P 𝔪 c ⧸ Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)) :=
    Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨_, φ₂, hφ₂_mono, hφ₂_eq⟩ := exists_strictMono_const_of_finite
    (fun n ↦ QuotientGroup.mk (s := Γ₀.subgroupOf (GammaPrincipal P 𝔪 c))
      ⟨g₀⁻¹ * g (φ₁ n), hγ₁_mem n⟩)
  let α₀ : GL (Fin 2) F := g₀⁻¹ * g (φ₁ (φ₂ 0))
  let δ₁ : GL (Fin 2) F := g₀ * α₀
  have hδ₁_pos : δ₁ ∈ GL2Plus F := mul_mem (hg (φ₁ 0)) (hγ₁_mem (φ₂ 0)).1
  let γ₂ (n : ℕ) : GL (Fin 2) F := α₀⁻¹ * (g₀⁻¹ * g (φ₁ (φ₂ n)))
  have hγ₂_mem (n : ℕ) : γ₂ n ∈ Γ₀ := by
    have hq : QuotientGroup.mk (s := Γ₀.subgroupOf (GammaPrincipal P 𝔪 c))
        ⟨g₀⁻¹ * g (φ₁ (φ₂ n)), hγ₁_mem (φ₂ n)⟩ =
        QuotientGroup.mk ⟨α₀, hγ₁_mem (φ₂ 0)⟩ := (hφ₂_eq n).trans (hφ₂_eq 0).symm
    have hm := QuotientGroup.eq.mp hq.symm
    exact hm
  have hδ₁_eq (n : ℕ) : δ₁ * γ₂ n = g (φ₁ (φ₂ n)) := by dsimp [δ₁, γ₂, α₀]; group
  let z₁ (n : ℕ) : HilbertHalfSpace F := (δ₁ * γ₂ n) • τ (φ₁ (φ₂ n))
  have hz₁_im (n : ℕ) (w : InfinitePlace F) : y₀ ≤ (z₁ n w).im := by
    rw [show z₁ n = g (φ₁ (φ₂ n)) • τ (φ₁ (φ₂ n)) by simp [z₁, hδ₁_eq]]
    exact hy_im (φ₁ (φ₂ n)) w
  let prodIm (n : ℕ) : ℝ := ∏ v : InfinitePlace F, (z₁ n v).im
  by_cases hbdd : BddAbove (Set.range prodIm)
  · rcases hbdd with ⟨M_prod, hM_prod⟩
    let M_hi : ℝ := max y₀ (M_prod / y₀ ^ (Fintype.card (InfinitePlace F) - 1))
    have hz₁_hi (n : ℕ) (w : InfinitePlace F) : (z₁ n w).im ≤ M_hi := by
      have hprod_ge : (z₁ n w).im * y₀ ^ (Fintype.card (InfinitePlace F) - 1) ≤ prodIm n := by
        dsimp only [prodIm]
        rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ (z₁ n v).im) (Finset.mem_univ w)]
        refine mul_le_mul_of_nonneg_left ?_ (z₁ n w).im_pos.le
        calc y₀ ^ (Fintype.card (InfinitePlace F) - 1)
            = ∏ _v ∈ Finset.univ.erase w, y₀ := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
          _ ≤ ∏ v ∈ Finset.univ.erase w, (z₁ n v).im :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hy₀.le) fun v _ ↦ hz₁_im n v
      have hdiv : (z₁ n w).im ≤ M_prod / y₀ ^ (Fintype.card (InfinitePlace F) - 1) := by
        rw [le_div_iff₀ (pow_pos hy₀ _)]
        exact hprod_ge.trans (hM_prod ⟨n, rfl⟩)
      exact hdiv.trans (le_max_right _ _)
    obtain ⟨Q, hQ_pos, hQ_mem⟩ := exists_conj_horz_nat P 𝔪 c hΓ₀_le hδ₁_pos
    obtain ⟨R_re, hR_re⟩ := exists_horz_shift_bounded (F := F) Q hQ_pos
    choose a ha_bd using fun n ↦ hR_re (fun w ↦ (z₁ n w).re)
    let γ_h (n : ℕ) : GL (Fin 2) F :=
      δ₁⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((Q : 𝓞 F) * a n)) * δ₁
    let z_box (n : ℕ) : HilbertHalfSpace F := (δ₁ * (γ_h n * γ₂ n)) • τ (φ₁ (φ₂ n))
    have hz_box_eq (n : ℕ) : z_box n =
        Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((Q : 𝓞 F) * a n)) • z₁ n := by
      dsimp only [z_box, z₁, γ_h]
      rw [← mul_smul]; congr 1; group
    let K_box : Set (InfinitePlace F → ℂ) :=
      Set.univ.pi fun _ ↦ {z : ℂ | |z.re| ≤ R_re ∧ y₀ ≤ z.im ∧ z.im ≤ M_hi}
    have hK_cpt : IsCompact K_box := isCompact_univ_pi fun _ ↦ by
      have hsub : {z : ℂ | |z.re| ≤ R_re ∧ y₀ ≤ z.im ∧ z.im ≤ M_hi} =
          Complex.equivRealProdCLM.symm '' (Set.Icc (-R_re) R_re ×ˢ Set.Icc y₀ M_hi) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
        · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4]
      rw [hsub]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hz_mem_K (n : ℕ) : (fun w ↦ (z_box n w : ℂ)) ∈ K_box := fun w _ ↦ by
      rw [hz_box_eq n]
      have hri := upperRightHom_smul_re_im (algebraMap (𝓞 F) F ((Q : 𝓞 F) * a n)) (z₁ n) w
      refine ⟨?_, ?_, ?_⟩
      · change |((Matrix.GeneralLinearGroup.upperRightHom _ • z₁ n) w).re| ≤ R_re
        rw [hri.1]; exact ha_bd n w
      · change y₀ ≤ ((Matrix.GeneralLinearGroup.upperRightHom _ • z₁ n) w).im
        rw [hri.2]; exact hz₁_im n w
      · change ((Matrix.GeneralLinearGroup.upperRightHom _ • z₁ n) w).im ≤ M_hi
        rw [hri.2]; exact hz₁_hi n w
    obtain ⟨z_c, hz_cK, φ₃, hφ₃_mono, hφ₃_tend⟩ := hK_cpt.tendsto_subseq hz_mem_K
    let z_lim : HilbertHalfSpace F := fun w ↦ ⟨z_c w, lt_of_lt_of_le hy₀ (hz_cK w trivial).2.1⟩
    refine ⟨fun n ↦ φ₁ (φ₂ (φ₃ n)), δ₁, fun n ↦ γ_h (φ₃ n) * γ₂ (φ₃ n),
      hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono), hδ₁_pos,
      fun n ↦ mul_mem (hQ_mem (a (φ₃ n))) (hγ₂_mem (φ₃ n)), Or.inl ⟨z_lim, ?_⟩⟩
    rw [tendsto_pi_nhds]
    intro w
    exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
      ((tendsto_pi_nhds.mp hφ₃_tend) w)
  · obtain ⟨φ₃, hφ₃_mono, hφ₃_atTop⟩ := exists_strictMono_tendsto_atTop_of_not_bddAbove hbdd
    obtain ⟨c_bal, hc_bal, hbal⟩ := exists_totallyPositiveUnit_balance F
    choose ε hε_pos hε_bd using fun n ↦ hbal (fun w ↦ (z₁ (φ₃ n) w).im) (fun w ↦ (z₁ (φ₃ n) w).im_pos)
    obtain ⟨U, hU_fi, hU_mem⟩ := exists_conj_unit_subgp_finiteIndex P 𝔪 c hΓ₀_le hδ₁_pos
    have : Finite (NumberField.totallyPositiveIntegerUnits (K := F) ⧸ U) :=
      Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨_, φ₄, hφ₄_mono, hφ₄_eq⟩ := exists_strictMono_const_of_finite
      (fun n ↦ QuotientGroup.mk (s := U) ⟨ε n, hε_pos n⟩)
    let ε₀ : NumberField.totallyPositiveIntegerUnits (K := F) := ⟨ε (φ₄ 0), hε_pos (φ₄ 0)⟩
    let u_n (n : ℕ) : NumberField.totallyPositiveIntegerUnits (K := F) :=
      ε₀⁻¹ * ⟨ε (φ₄ n), hε_pos (φ₄ n)⟩
    have hu_n_mem (n : ℕ) : u_n n ∈ U :=
      QuotientGroup.eq.mp ((hφ₄_eq n).trans (hφ₄_eq 0).symm).symm
    let γ_u (n : ℕ) : GL (Fin 2) F :=
      δ₁⁻¹ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u_n n).1) 1 * δ₁
    refine ⟨fun n ↦ φ₁ (φ₂ (φ₃ (φ₄ n))), δ₁, fun n ↦ γ_u n * γ₂ (φ₃ (φ₄ n)),
      hφ₁_mono.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)), hδ₁_pos,
      fun n ↦ mul_mem (hU_mem (u_n n) (hu_n_mem n)) (hγ₂_mem (φ₃ (φ₄ n))), Or.inr ?_⟩
    rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
    intro w
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have hε₀_pos : 0 < realEmb w ((ε₀.1 : 𝓞 F) : F) :=
      (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp ε₀.2)) w
        (IsTotallyReal.isReal w)
    let g_dim : ℝ := Fintype.card (InfinitePlace F)
    have hg_pos : 0 < g_dim := Nat.cast_pos.mpr Fintype.card_pos
    let thresh : ℝ := (max 1 (B * realEmb w ((ε₀.1 : 𝓞 F) : F) / c_bal)) ^ (Fintype.card (InfinitePlace F))
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp (hφ₃_atTop.comp hφ₄_mono.tendsto_atTop)) thresh
    refine ⟨N, fun n hn ↦ ?_⟩
    have hact : (δ₁ * (γ_u n * γ₂ (φ₃ (φ₄ n)))) • τ (φ₁ (φ₂ (φ₃ (φ₄ n)))) =
        diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u_n n).1) 1 • z₁ (φ₃ (φ₄ n)) := by
      dsimp only [z₁, γ_u]; rw [← mul_smul]; congr 1; group
    change B ≤ (((δ₁ * (γ_u n * γ₂ (φ₃ (φ₄ n)))) • τ (φ₁ (φ₂ (φ₃ (φ₄ n))))) w).im
    rw [hact, diagGLF_unit_smul_im (u_n n).1 (u_n n).2]
    have hu_emb : realEmb w (((u_n n).1 : 𝓞 F) : F) =
        (realEmb w ((ε₀.1 : 𝓞 F) : F))⁻¹ * realEmb w ((ε (φ₄ n) : 𝓞 F) : F) := by
      have h1 : ((u_n n).1 : 𝓞 F) * (ε₀.1 : 𝓞 F) = (ε (φ₄ n) : 𝓞 F) := by
        change ((ε₀.1⁻¹ * ε (φ₄ n) : (𝓞 F)ˣ) : 𝓞 F) * (ε₀.1 : 𝓞 F) = _
        rw [← Units.val_mul, mul_comm ε₀.1⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have h2 := congrArg (fun x : 𝓞 F ↦ realEmb w (x : F)) h1
      simp only [map_mul] at h2
      rw [← h2]; field_simp [hε₀_pos.ne']
    rw [hu_emb, mul_assoc]
    have hprod_ge : thresh ≤ prodIm (φ₃ (φ₄ n)) := hN n hn
    have hbase_ge : max 1 (B * realEmb w ((ε₀.1 : 𝓞 F) : F) / c_bal) ≤
        (prodIm (φ₃ (φ₄ n))) ^ (1 / g_dim) := by
      have hpos_m : 0 ≤ max 1 (B * realEmb w ((ε₀.1 : 𝓞 F) : F) / c_bal) :=
        le_trans zero_le_one (le_max_left _ _)
      have hpow_le := Real.rpow_le_rpow (pow_nonneg hpos_m _) hprod_ge (by positivity : (0 : ℝ) ≤ 1 / g_dim)
      have hlhs : thresh ^ (1 / g_dim) = max 1 (B * realEmb w ((ε₀.1 : 𝓞 F) : F) / c_bal) := by
        dsimp only [thresh, g_dim]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_m, mul_one_div_cancel hg_pos.ne', Real.rpow_one]
      exact hlhs ▸ hpow_le
    have hstep1 : c_bal * (prodIm (φ₃ (φ₄ n))) ^ (1 / g_dim) ≤
        realEmb w ((ε (φ₄ n) : 𝓞 F) : F) * (z₁ (φ₃ (φ₄ n)) w).im := hε_bd (φ₄ n) w
    have hstep2 : B * realEmb w ((ε₀.1 : 𝓞 F) : F) ≤ c_bal * (prodIm (φ₃ (φ₄ n))) ^ (1 / g_dim) := by
      have := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hbase_ge) hc_bal.le
      rwa [mul_div_cancel₀ _ hc_bal.ne'] at this
    calc B = (realEmb w ((ε₀.1 : 𝓞 F) : F))⁻¹ * (B * realEmb w ((ε₀.1 : 𝓞 F) : F)) := by
            field_simp [hε₀_pos.ne']
      _ ≤ (realEmb w ((ε₀.1 : 𝓞 F) : F))⁻¹ * (realEmb w ((ε (φ₄ n) : 𝓞 F) : F) * (z₁ (φ₃ (φ₄ n)) w).im) :=
            mul_le_mul_of_nonneg_left (hstep2.trans hstep1) (inv_nonneg.mpr hε₀_pos.le)

/-- **Closedness of `Set.range Φ ∩ U` in `U`:**
if `Φ : ℍ^F → X` into a `T2` space is continuous, `Γ₀`-invariant, and never accumulates
inside `U ⊆ X` along `δ⁻¹ • z n` for `z n → atImInfty`, then any sequential limit in `U`
of `Φ(τ n)` lies in `Set.range Φ`. -/
theorem mem_range_of_tendsto_of_gamma_invariant_cusp_escape
    (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {Γ₀ : Subgroup (GL (Fin 2) F)} (hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
    (Φ : HilbertHalfSpace F → X) (hΦ_cont : Continuous Φ)
    (hΦ_inv : ∀ γ ∈ Γ₀, ∀ τ : HilbertHalfSpace F, Φ (γ • τ) = Φ τ)
    (hcusp_escape : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F,
      Tendsto z atTop (atImInfty (F := F)) →
      ∀ y ∈ U, ¬ Tendsto (fun n ↦ Φ (δ⁻¹ • z n)) atTop (𝓝 y))
    {τ : ℕ → HilbertHalfSpace F} {y : X} (hyU : y ∈ U)
    (htend : Tendsto (fun n ↦ Φ (τ n)) atTop (𝓝 y)) :
    y ∈ Set.range Φ := by
  obtain ⟨φ, δ, γ, hφ_mono, hδ_pos, hγ_mem, hcase⟩ :=
    exists_subseq_compact_or_cusp_escape P 𝔪 c hΓ₀_le τ
  have hΦ_eq (n : ℕ) : Φ (δ⁻¹ • ((δ * γ n) • τ (φ n))) = Φ (τ (φ n)) := by
    rw [← mul_smul, show δ⁻¹ * (δ * γ n) = γ n by group, hΦ_inv (γ n) (hγ_mem n)]
  have htend_sub : Tendsto (fun n ↦ Φ (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop (𝓝 y) := by
    simp_rw [hΦ_eq]
    exact htend.comp hφ_mono.tendsto_atTop
  rcases hcase with ⟨z_lim, hz_lim⟩ | hinf
  · have hact_cont : Continuous (fun z : HilbertHalfSpace F ↦ δ⁻¹ • z) :=
      continuous_pi fun w ↦ (continuous_const_smul (toGLReal w δ⁻¹)).comp (continuous_apply w)
    have hlim : Tendsto (fun n ↦ Φ (δ⁻¹ • ((δ * γ n) • τ (φ n)))) atTop (𝓝 (Φ (δ⁻¹ • z_lim))) :=
      (hΦ_cont.comp hact_cont).continuousAt.tendsto.comp hz_lim
    exact ⟨δ⁻¹ • z_lim, tendsto_nhds_unique hlim htend_sub⟩
  · exact (hcusp_escape δ hδ_pos _ hinf y hyU htend_sub).elim

end Lib.HilbertModularForms.Silliman.Rationality
