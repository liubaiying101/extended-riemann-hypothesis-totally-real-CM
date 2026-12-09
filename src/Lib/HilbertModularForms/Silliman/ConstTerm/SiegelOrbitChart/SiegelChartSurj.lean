module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.AugBaseCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.MeromSheetSurj
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartSurjAlg
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.AugSchemeSide
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveForm
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormAlgebra
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormTransfer

/-!
# Generic Point Surjectivity of `tb.η₀` onto `Spec B_ℂ` (`SiegelChartSurj`)

`exists_point_surj_poly`: combines `exists_merom_sheet_surj` (on `AugBaseCoords`) with
`exists_point_lift_poly` and `exists_thetaRatioB_toFrac` to show that off a nonzero base
polynomial `G_sec ∈ ℂ[T₁..T_g]`, every `ℂ`-point `p : B_ℂ →ₐ[ℂ] ℂ` lies in the image of `tb.η₀`
on `{Δ ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section PointSurj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma mod_ratio_smul_eq {Γ : Subgroup (GL (Fin 2) F)} {w : ℤ}
    {num den : HolomorphicHalfSpaceRing F}
    (hnum : num ∈ classicalSubgroupSubmodule Γ w)
    (hden : den ∈ classicalSubgroupSubmodule Γ w)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) {τ : HilbertHalfSpace F} (hτ : den.1 τ ≠ 0) :
    den.1 (γ • τ) ≠ 0 ∧ num.1 (γ • τ) / den.1 (γ • τ) = num.1 τ / den.1 τ := by
  have hd : automorphyFactor w γ τ * den.1 (γ • τ) = den.1 τ :=
    congrFun ((mem_classicalSubgroupForms_iff.mp (mem_classicalSubgroupSubmodule_iff.mp hden)).1 γ hγ) τ
  have hn : automorphyFactor w γ τ * num.1 (γ • τ) = num.1 τ :=
    congrFun ((mem_classicalSubgroupForms_iff.mp (mem_classicalSubgroupSubmodule_iff.mp hnum)).1 γ hγ) τ
  have hd_ne : den.1 (γ • τ) ≠ 0 := fun h0 ↦ hτ (by rw [← hd, h0, mul_zero])
  refine ⟨hd_ne, ?_⟩
  rw [← hn, ← hd, mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl w γ τ)]

private lemma submod_of_cmf {Γ : Subgroup (GL (Fin 2) F)} {w : ℤ} {f : HilbertHalfSpace F → ℂ}
    (hf : SiegelAlgebraicity.ClassicalModularForm Γ w f) :
    (⟨f, hf.1⟩ : HolomorphicHalfSpaceRing F) ∈ classicalSubgroupSubmodule Γ w :=
  mem_classicalSubgroupSubmodule_iff.mpr (mem_classicalSubgroupForms_iff.mpr ⟨hf.2.1, hf.1, hf.2.2⟩)

private lemma submod_anti {Γ₁ Γ₂ : Subgroup (GL (Fin 2) F)} (h : Γ₁ ≤ Γ₂) {w : ℤ}
    {f : HolomorphicHalfSpaceRing F} (hf : f ∈ classicalSubgroupSubmodule Γ₂ w) :
    f ∈ classicalSubgroupSubmodule Γ₁ w :=
  mem_classicalSubgroupSubmodule_iff.mpr
    (classicalSubgroupForms_anti h w (mem_classicalSubgroupSubmodule_iff.mp hf))

/-- Off a nonzero base polynomial `G_sec ∈ ℂ[T₁..T_g]`, every `ℂ`-point `p : B_ℂ →ₐ[ℂ] ℂ` lies in
the image of `tb.η₀` restricted to `{Δ_form ≠ 0}`. -/
theorem exists_point_surj_poly {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (abc : AugBaseCoords P c_star M_core)
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    (nb : NoetherBData P B_ℂ qExpB tb)
    {w₀ : ℕ} (hw₀ : 0 < w₀) (Δ_form : HolomorphicHalfSpaceRing F)
    (hΔ_mem : Δ_form ∈ classicalSubgroupSubmodule (GammaPrincipal P M_core c_star) (w₀ : ℤ))
    (hΔ_ne : Δ_form ≠ 0) (hΔ_imp : ∀ τ, Δ_form.1 τ ≠ 0 → tb.Δ₀_Fn τ ≠ 0) :
    ∃ G_sec : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ, G_sec ≠ 0 ∧
      ∀ (t : Fin (Module.finrank ℚ F) → ℂ), MvPolynomial.eval t G_sec ≠ 0 →
        ∀ p : B_ℂ →ₐ[ℂ] ℂ, (∀ Q, p (nb.ι_poly Q) = MvPolynomial.eval t Q) →
          ∃ (τ₀ : HilbertHalfSpace F) (hΔτ₀ : Δ_form.1 τ₀ ≠ 0),
            tb.η₀ τ₀ (hΔ_imp τ₀ hΔτ₀) = p := by
  classical
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let g := Fintype.card (InfinitePlace F)
  let e_g : Fin g ≃ Fin (Module.finrank ℚ F) := finCongr card_infinitePlace_eq_finrank_q
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let ιH : HolomorphicHalfSpaceRing F →+* L := algebraMap (HolomorphicHalfSpaceRing F) L
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let Γ₀ := GammaPrincipal P abc.M_sub c_star
  have hΓ₀_core : Γ₀ ≤ GammaPrincipal P M_core c_star := gammaPrincipal_mono P abc.hM_sub c_star
  have hΓ₀_one : Γ₀ ≤ GammaPrincipal P 1 c_star := gammaPrincipal_le_one P abc.M_sub c_star
  have _ : (Γ₀.subgroupOf (GammaPrincipal P 1 c_star)).FiniteIndex :=
    finiteIndex_gammaPrincipal_in_one P abc.M_sub c_star
  have hgrowth : HasSubpolyGrowth Γ₀ := hasSubpolyGrowth_gammaPrincipal P abc.M_sub c_star
  let w_tb : ℕ := 4 * tb.w₁
  let w_sum : ℕ := abc.w_aug + w_tb
  have hw_sum : 0 < w_sum := Nat.add_pos_left abc.hw_aug _
  let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ₀_ne : Δ₀_f ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  have hΔ₀_mem : Δ₀_f ∈ classicalSubgroupSubmodule Γ₀ (w_tb : ℤ) :=
    submod_anti hΓ₀_core (submod_of_cmf tb.hΔ₀_mod)
  let N'_f (a : Fin tb.N_gen) : HolomorphicHalfSpaceRing F := ⟨tb.N'_Fn a, (tb.hN'_mod a).1⟩
  have hN'_mem (a) : N'_f a ∈ classicalSubgroupSubmodule Γ₀ (w_tb : ℤ) :=
    submod_anti hΓ₀_core (submod_of_cmf (tb.hN'_mod a))
  let N₀_f (k : Fin g) : HolomorphicHalfSpaceRing F := ⟨nb.N₀_Fn (e_g k), (nb.hN₀_mod (e_g k)).1⟩
  have hN₀_mem (k) : N₀_f k ∈ classicalSubgroupSubmodule Γ₀ (w_tb : ℤ) :=
    submod_anti hΓ₀_core (submod_of_cmf (nb.hN₀_mod (e_g k)))
  have hmul_sum {p₁ p₂ : HolomorphicHalfSpaceRing F}
      (hp₁ : p₁ ∈ classicalSubgroupSubmodule Γ₀ (abc.w_aug : ℤ))
      (hp₂ : p₂ ∈ classicalSubgroupSubmodule Γ₀ (w_tb : ℤ)) :
      p₁ * p₂ ∈ classicalSubgroupSubmodule Γ₀ (w_sum : ℤ) := by
    simpa only [w_sum, Nat.cast_add] using classicalSubgroupSubmodule_mul_mem hp₁ hp₂
  let u₀ := abc.f₀ * Δ₀_f
  have hu₀_mem := hmul_sum abc.hf₀_mem hΔ₀_mem
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero abc.hf₀_ne hΔ₀_ne
  let u_x (k : Fin g) := abc.f_basis k * Δ₀_f
  let u_y (a : Fin tb.N_gen) := abc.f₀ * N'_f a
  let u_t (k : Fin g) := abc.f₀ * N₀_f k
  have hf₀L : ιH abc.f₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr abc.hf₀_ne
  have hΔ₀L : ιH Δ₀_f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hΔ₀_ne
  let x (k : Fin g) : L := ιH (abc.f_basis k) / ιH abc.f₀
  let y_gen (a : Fin tb.N_gen) : L := ιH (N'_f a) / ιH Δ₀_f
  let t_L (k : Fin g) : L := ιH (N₀_f k) / ιH Δ₀_f
  have hux (k) : ιH (u_x k) / ιH u₀ = x k := by
    simp only [u_x, u₀, map_mul]; exact mul_div_mul_right _ _ hΔ₀L
  have huy (a) : ιH (u_y a) / ιH u₀ = y_gen a := by
    simp only [u_y, u₀, map_mul]; exact mul_div_mul_left _ _ hf₀L
  have hut (k) : ιH (u_t k) / ιH u₀ = t_L k := by
    simp only [u_t, u₀, map_mul]; exact mul_div_mul_left _ _ hf₀L
  have hy_alg (a : Fin tb.N_gen) : ∃ Q : (MvPolynomial (Fin g) ℂ)[X], Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ L) x) (y_gen a) = 0 := by
    obtain ⟨Q, hQ_ne, hQ_ev⟩ := exists_algDep_classicalSubgroup hgrowth hw_sum one_pos hu₀_mem hu₀_ne
      u_x (fun k ↦ hmul_sum (abc.hf_mem k) hΔ₀_mem)
      (num := u_y a) (by simpa only [one_mul] using hmul_sum abc.hf₀_mem (hN'_mem a))
    rw [pow_one, huy a, show (fun k ↦ ιH (u_x k) / ιH u₀) = x from funext hux] at hQ_ev
    exact ⟨Q, hQ_ne, hQ_ev⟩
  obtain ⟨ψ, hψ_inj, hψ_gen, hψ_coord⟩ := exists_thetaRatioB_toFrac hqExpB_inj hqExpB_alg tb
  have hψ_t (k : Fin g) : ψ (nb.ι_poly (MvPolynomial.X (e_g k))) = t_L k :=
    hψ_coord (nb.ι_poly (MvPolynomial.X (e_g k))) (N₀_f k) fun τ hτ ↦ nb.hη₀_coord τ hτ (e_g k)
  have hx_alg (k : Fin g) : ∃ Q : (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ)[X], Q ≠ 0 ∧
      Q.eval₂ (ψ.comp nb.ι_poly).toRingHom (x k) = 0 := by
    obtain ⟨Q, hQ_ne, hQ_ev⟩ := exists_algDep_classicalSubgroup hgrowth hw_sum one_pos hu₀_mem hu₀_ne
      u_t (fun j ↦ hmul_sum abc.hf₀_mem (hN₀_mem j))
      (num := u_x k) (by simpa only [one_mul] using hmul_sum (abc.hf_mem k) hΔ₀_mem)
    rw [pow_one, hux k, show (fun j ↦ ιH (u_t j) / ιH u₀) = t_L from funext hut] at hQ_ev
    let ren : MvPolynomial (Fin g) ℂ →+* MvPolynomial (Fin (Module.finrank ℚ F)) ℂ :=
      (MvPolynomial.rename e_g).toRingHom
    have hren_inj : Function.Injective ren := MvPolynomial.rename_injective e_g e_g.injective
    refine ⟨Q.map ren, fun h0 ↦ hQ_ne (Polynomial.map_injective ren hren_inj (h0.trans (Polynomial.map_zero _).symm)), ?_⟩
    rw [Polynomial.eval₂_map]
    have hcmp : (ψ.comp nb.ι_poly).toRingHom.comp ren = MvPolynomial.eval₂Hom (algebraMap ℂ L) t_L := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, ren, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        exact (MvPolynomial.eval₂Hom_C _ _ c).symm
      · intro j; simp only [RingHom.comp_apply, ren, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, AlgHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact hψ_t j
    rw [hcmp]; exact hQ_ev
  obtain ⟨α, R, D_a, N_a, hα_adj, hR_monic, hR_pos, hR_irred, hR_α, hDN⟩ :=
    exists_primitive_integral_poly_eval₂ x abc.hx_indep y_gen hy_alg
  have hα_u : α ∈ Algebra.adjoin ℂ (Set.range fun s : Fin g ⊕ Fin tb.N_gen ↦
      ιH (Sum.elim u_x u_y s) / ιH u₀) := by
    refine (Algebra.adjoin_mono ?_) hα_adj
    rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Sum.inl k, hux k⟩
    · exact ⟨Sum.inr a, huy a⟩
  obtain ⟨m, A_num, hA_mem, hA_eq⟩ := exists_form_of_mem_ratio_adjoin hu₀_mem hu₀_ne
    (Sum.elim u_x u_y) (fun s ↦ by cases s with
      | inl k => exact hmul_sum (abc.hf_mem k) hΔ₀_mem
      | inr a => exact hmul_sum abc.hf₀_mem (hN'_mem a)) hα_u
  let D_α : HolomorphicHalfSpaceRing F := u₀ ^ m
  have hD_α_mem : D_α ∈ classicalSubgroupSubmodule Γ₀ ((m * w_sum : ℕ) : ℤ) :=
    classicalSubgroupSubmodule_natMul_pow_mem hu₀_mem m
  -- Bad-locus polynomial for `Δ_form = 0` over `x = f_basis / f₀`.
  have hΔ_pow_mem : Δ_form ^ abc.w_aug ∈ classicalSubgroupSubmodule Γ₀ ((w₀ * abc.w_aug : ℕ) : ℤ) := by
    have h := classicalSubgroupSubmodule_natMul_pow_mem (submod_anti hΓ₀_core hΔ_mem) abc.w_aug
    rwa [mul_comm abc.w_aug w₀] at h
  obtain ⟨B_Δ, hB_Δ, hB_Δ_z⟩ := exists_badLocus_poly_classicalSubgroup hgrowth abc.hw_aug hw₀
    abc.hf₀_mem abc.hf₀_ne abc.f_basis abc.hf_mem hΔ_pow_mem (pow_ne_zero abc.w_aug hΔ_ne)
  let B_D : MvPolynomial (Fin g) ℂ := ∏ a : Fin tb.N_gen, D_a a
  have hB_D : B_D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hDN a).1
  let B_bad : MvPolynomial (Fin g) ℂ := abc.B_cusp * abc.B_imm * B_Δ * B_D
  have hB_bad : B_bad ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero abc.hB_cusp abc.hB_imm) hB_Δ) hB_D
  let G_x : MvPolynomial (Fin g) ℂ := monicDiscriminant R R.natDegree * B_bad
  have hG_x : G_x ≠ 0 :=
    mul_ne_zero (monicDiscriminant_ne_zero_of_separable hR_monic rfl hR_irred.separable) hB_bad
  have hsplit_Gx {v : Fin g → ℂ} (hv : MvPolynomial.eval v G_x ≠ 0) :
      MvPolynomial.eval v abc.B_cusp ≠ 0 ∧ MvPolynomial.eval v abc.B_imm ≠ 0 ∧
      MvPolynomial.eval v B_Δ ≠ 0 ∧ ∀ a, MvPolynomial.eval v (D_a a) ≠ 0 := by
    dsimp only [G_x, B_bad, B_D] at hv
    simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hv
    exact ⟨hv.2.1.1.1, hv.2.1.1.2, hv.2.1.2, fun a ↦ hv.2.2 a (Finset.mem_univ a)⟩
  have hΔ_of_Gx {τ} (hf₀τ : abc.f₀.1 τ ≠ 0)
      (hGτ : MvPolynomial.eval (fun k ↦ (abc.f_basis k).1 τ / abc.f₀.1 τ) G_x ≠ 0) :
      Δ_form.1 τ ≠ 0 := fun h0 ↦
    (hsplit_Gx hGτ).2.2.1 (hB_Δ_z τ hf₀τ (by change (Δ_form.1 τ) ^ abc.w_aug = 0; rw [h0, zero_pow abc.hw_aug.ne']))
  -- Pointwise transfer of `R(x, α) = 0` and `D_a(x) * y_gen a = N_a(x, α)` on `{u₀ ≠ 0}`.
  have htransfer {τ} (hf₀τ : abc.f₀.1 τ ≠ 0) (hΔ₀τ : tb.Δ₀_Fn τ ≠ 0) :
      (R.map (MvPolynomial.eval (fun k ↦ (abc.f_basis k).1 τ / abc.f₀.1 τ))).eval
          (A_num.1 τ / D_α.1 τ) = 0 ∧
      ∀ a, MvPolynomial.eval (fun k ↦ (abc.f_basis k).1 τ / abc.f₀.1 τ) (D_a a) *
          (tb.N'_Fn a τ / tb.Δ₀_Fn τ) =
        ((N_a a).map (MvPolynomial.eval (fun k ↦ (abc.f_basis k).1 τ / abc.f₀.1 τ))).eval
          (A_num.1 τ / D_α.1 τ) := by
    have hu₀τ : u₀.1 τ ≠ 0 := mul_ne_zero hf₀τ hΔ₀τ
    let x_l (k : Fin g) : Localization.Away u₀ := ratioMk u₀ (u_x k) 1
    let y_l (a : Fin tb.N_gen) : Localization.Away u₀ := ratioMk u₀ (u_y a) 1
    let α_l : Localization.Away u₀ := ratioMk u₀ A_num m
    let ev_l : MvPolynomial (Fin g) ℂ →+* Localization.Away u₀ :=
      (MvPolynomial.aeval (R := ℂ) x_l).toRingHom
    have htoF_ev : (ratioLocToFrac hu₀_ne).toRingHom.comp ev_l =
        MvPolynomial.eval₂Hom (algebraMap ℂ L) x := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, ev_l, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C, AlgHom.commutes]; rfl
      · intro k; simp only [RingHom.comp_apply, ev_l, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', x_l, ratioLocToFrac_ratioMk, pow_one]
        exact hux k
    have htoF_α : ratioLocToFrac hu₀_ne α_l = α := by
      dsimp only [α_l]
      rw [ratioLocToFrac_ratioMk,
        div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (pow_ne_zero m hu₀_ne))]
      exact hA_eq
    have hev_ev : (ratioLocEval hu₀τ).toRingHom.comp ev_l =
        MvPolynomial.eval (fun k ↦ (abc.f_basis k).1 τ / abc.f₀.1 τ) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev_l]
      · intro k; simp only [RingHom.comp_apply, ev_l, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, x_l, ratioLocEval_ratioMk, pow_one, MvPolynomial.eval_X]
        change ((abc.f_basis k).1 τ * tb.Δ₀_Fn τ) / (abc.f₀.1 τ * tb.Δ₀_Fn τ) = _
        exact mul_div_mul_right _ _ hΔ₀τ
    have hev_α : ratioLocEval hu₀τ α_l = A_num.1 τ / D_α.1 τ := ratioLocEval_ratioMk hu₀τ A_num m
    refine ⟨?_, fun a ↦ ?_⟩
    · have hR_l : R.eval₂ ev_l α_l = 0 := ratioLocToFrac_injective hu₀_ne <| by
        rw [map_zero]
        change (ratioLocToFrac hu₀_ne).toRingHom (R.eval₂ ev_l α_l) = 0
        rw [Polynomial.hom_eval₂, htoF_ev]
        exact (congrArg (R.eval₂ _) htoF_α).trans hR_α
      have h1 := congrArg (ratioLocEval hu₀τ).toRingHom hR_l
      rw [map_zero, Polynomial.hom_eval₂, hev_ev, ← Polynomial.eval_map] at h1
      have hαl : (ratioLocEval hu₀τ).toRingHom α_l = A_num.1 τ / D_α.1 τ := hev_α
      rwa [hαl] at h1
    · have hDN_l : ev_l (D_a a) * y_l a = (N_a a).eval₂ ev_l α_l :=
        ratioLocToFrac_injective hu₀_ne <| by
          change (ratioLocToFrac hu₀_ne).toRingHom (ev_l (D_a a) * ratioMk u₀ (u_y a) 1) =
            (ratioLocToFrac hu₀_ne).toRingHom ((N_a a).eval₂ ev_l α_l)
          rw [map_mul, ← RingHom.comp_apply _ ev_l, htoF_ev, Polynomial.hom_eval₂, htoF_ev]
          have hyl : (ratioLocToFrac hu₀_ne).toRingHom (ratioMk u₀ (u_y a) 1) = y_gen a := by
            change ratioLocToFrac hu₀_ne (ratioMk u₀ (u_y a) 1) = y_gen a
            rw [ratioLocToFrac_ratioMk, pow_one]; exact huy a
          have hαl : (ratioLocToFrac hu₀_ne).toRingHom α_l = α := htoF_α
          rw [hyl, hαl]; exact (hDN a).2
      have h1 := congrArg (ratioLocEval hu₀τ).toRingHom hDN_l
      change (ratioLocEval hu₀τ).toRingHom (ev_l (D_a a) * ratioMk u₀ (u_y a) 1) =
        (ratioLocEval hu₀τ).toRingHom ((N_a a).eval₂ ev_l α_l) at h1
      rw [map_mul, ← RingHom.comp_apply _ ev_l, hev_ev, Polynomial.hom_eval₂, hev_ev,
        ← Polynomial.eval_map] at h1
      have hyl : (ratioLocEval hu₀τ).toRingHom (ratioMk u₀ (u_y a) 1) = tb.N'_Fn a τ / tb.Δ₀_Fn τ := by
        change ratioLocEval hu₀τ (ratioMk u₀ (u_y a) 1) = _
        rw [ratioLocEval_ratioMk, pow_one]; exact mul_div_mul_left _ _ hf₀τ
      have hαl : (ratioLocEval hu₀τ).toRingHom α_l = A_num.1 τ / D_α.1 τ := hev_α
      rwa [hyl, hαl] at h1
  have hsurj := exists_merom_sheet_surj P 1 c_star hΓ₀_one abc.hno_common
    (fun γ hγ τ hτ ↦ ⟨(mod_ratio_smul_eq abc.hf₀_mem abc.hf₀_mem hγ hτ).1,
      fun k ↦ (mod_ratio_smul_eq (abc.hf_mem k) abc.hf₀_mem hγ hτ).2⟩)
    A_num D_α
    (fun γ hγ τ _ hDτ ↦ mod_ratio_smul_eq hA_mem hD_α_mem hγ hDτ)
    hR_pos R hR_monic rfl hR_irred B_bad hB_bad
    (fun τ hf₀τ hGτ ↦ pow_ne_zero m (mul_ne_zero hf₀τ (hΔ_imp τ (hΔ_of_Gx hf₀τ hGτ))))
    (fun τ hf₀τ _ hGτ ↦ (htransfer hf₀τ (hΔ_imp τ (hΔ_of_Gx hf₀τ hGτ))).1)
    (fun τ hf₀τ hGτ ↦ abc.himm τ hf₀τ (hsplit_Gx hGτ).2.1)
    (exists_eval_ne_zero_of_algIndep abc.hf₀_ne abc.hx_indep hG_x)
    (fun δ hδ z hz v hv ↦ abc.hcusp δ hδ z hz v (hsplit_Gx hv).1)
  have hGx_L_ne : MvPolynomial.aeval x G_x ≠ 0 :=
    (map_ne_zero_iff _ abc.hx_indep).mpr hG_x
  have hy_eq : y_gen = ψ ∘ tb.x_gen := funext fun a ↦ (hψ_gen a).symm
  obtain ⟨G_sec, hG_sec_ne, hlift⟩ := exists_point_lift_poly nb.ι_poly nb.hι_inj nb.hfin_poly
    ψ hψ_inj tb.x_gen x hx_alg α (hy_eq ▸ hα_adj) G_x hGx_L_ne R hR_α D_a N_a
    (fun a ↦ by rw [hψ_gen a]; exact (hDN a).2)
  refine ⟨G_sec, hG_sec_ne, fun t ht p hp ↦ ?_⟩
  obtain ⟨x₀, α₀, hGx₀, hR₀, hDN₀⟩ := hlift p (by rw [hp G_sec]; exact ht)
  obtain ⟨τ₀, hf₀τ₀, _, hxτ₀, hατ₀⟩ := hsurj x₀ hGx₀ α₀ hR₀
  have hΔτ₀ : Δ_form.1 τ₀ ≠ 0 := hΔ_of_Gx hf₀τ₀ (by rwa [hxτ₀])
  have hΔ₀τ₀ : tb.Δ₀_Fn τ₀ ≠ 0 := hΔ_imp τ₀ hΔτ₀
  refine ⟨τ₀, hΔτ₀, AlgHom.ext fun b ↦ ?_⟩
  have hb : b ∈ Algebra.adjoin ℂ (Set.range tb.x_gen) := tb.hx_adjoin ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem _ h =>
    rcases h with ⟨a, rfl⟩
    have htr := (htransfer hf₀τ₀ hΔ₀τ₀).2 a
    rw [hxτ₀, hατ₀] at htr
    rw [tb.hη₀_gen τ₀ hΔ₀τ₀ a]
    exact mul_left_cancel₀ ((hsplit_Gx hGx₀).2.2.2 a) (htr.trans (hDN₀ a).symm)
  | algebraMap c => exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]

end PointSurj

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
