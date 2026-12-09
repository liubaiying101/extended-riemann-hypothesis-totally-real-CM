module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Carayol.CarayolSimilDecompAux
import Lib.HilbertGalois.Carayol.CarayolSimilFactor
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

structure CarayolDecomp (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (S_E : Finset (New.𝔸f (cmCompositum F d))ˣ) (S_D : Finset D.QuatAdelic)
    (K_E : Subgroup (New.𝔸f (cmCompositum F d))ˣ) (K_D : Subgroup D.QuatAdelic)
    (g : carayolSimilAdelic D d) where
  α : (cmCompositum F d)ˣ
  β : D.plusGroup τ₀
  s_E : (New.𝔸f (cmCompositum F d))ˣ
  hs_E : s_E ∈ S_E
  s_D : D.QuatAdelic
  hs_D : s_D ∈ S_D
  k_E : (New.𝔸f (cmCompositum F d))ˣ
  hk_E : k_E ∈ K_E
  k_D : D.QuatAdelic
  hk_D : k_D ∈ K_D
  c : ℚ
  hc : 0 < c
  ε : (New.Ô ℚ)ˣ
  n_α : Fˣ
  hn_α : algebraMap F (cmCompositum F d) n_α = α.val * star α.val
  hg_eq : g.1 = Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom
    (Units.map (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d))).toMonoidHom α *
     Units.map (quatMap (algebraMap F (cmCompositum F d))).toMonoidHom β.1) *
    (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom s_E *
      carayolQuatInclAdelic D (cmCompositum F d) s_D) *
    (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom k_E *
      carayolQuatInclAdelic D (cmCompositum F d) k_D)
  hnorm_eq : New.finAdeleIncl F (cmCompositum F d) (algebraMap F (New.𝔸f F) (n_α.val * quatNrd β.1.val)) *
    (s_E.val * star s_E.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd s_D.val)) *
    (k_E.val * star k_E.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd k_D.val)) =
    New.finAdeleIncl ℚ (cmCompositum F d) ((c : New.𝔸f ℚ) * ε.val)

lemma carayolSimil_decomp_doubleCoset {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (hF : ∀ r : F, star (algebraMap F (cmCompositum F d) r) = algebraMap F (cmCompositum F d) r)
    {S_E : Finset (New.𝔸f (cmCompositum F d))ˣ} {K_E : Subgroup (New.𝔸f (cmCompositum F d))ˣ}
    (hS_E : ∀ e : (New.𝔸f (cmCompositum F d))ˣ, ∃ (α : (cmCompositum F d)ˣ)
      (s : (New.𝔸f (cmCompositum F d))ˣ) (_ : s ∈ S_E) (k : (New.𝔸f (cmCompositum F d))ˣ) (_ : k ∈ K_E),
      e = Units.map (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).toMonoidHom α * s * k)
    {S_D : Finset D.QuatAdelic} {K_D : Subgroup D.QuatAdelic}
    (hS_D : ∀ q : D.QuatAdelic, ∃ (β : D.plusGroup τ₀) (s : D.QuatAdelic) (_ : s ∈ S_D)
      (k : D.QuatAdelic) (_ : k ∈ K_D), q = D.diagEmb β.1 * s * k)
    (g : carayolSimilAdelic D d) :
    Nonempty (CarayolDecomp D τ₀ d S_E S_D K_E K_D g) := by
  let E := cmCompositum F d
  let ιE : (New.𝔸f E)ˣ →* carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom
  let ιD : D.QuatAdelic →* carayolAdelicUnits D E := carayolQuatInclAdelic D E
  obtain ⟨e, q, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  obtain ⟨α, s_E, hs_E, k_E, hk_E, he⟩ := hS_E e
  obtain ⟨β, s_D, hs_D, k_D, hk_D, hq⟩ := hS_D q
  obtain ⟨c, ε, hc_pos, hscale⟩ := g.property
  have hinv : star (α.val * star α.val) = α.val * star α.val := by rw [star_mul, star_star, mul_comm]
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have : Algebra.IsQuadraticExtension F E := ⟨cmCompositum_finrank_eq_two F hd⟩
  have hmem : α.val * star α.val ∈ NumberField.maximalRealSubfield E :=
    (NumberField.IsCMField.complexConj_eq_self_iff E (α.val * star α.val)).mp hinv
  let n_α_val : F := (NumberField.CMExtension.equivMaximalRealSubfield F E).symm ⟨_, hmem⟩
  have hn_α_val : algebraMap F E n_α_val = α.val * star α.val :=
    NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply F E ⟨_, hmem⟩
  have hne : n_α_val ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hn_α_val
    exact mul_ne_zero α.ne_zero (star_ne_zero.mpr α.ne_zero) hn_α_val.symm
  let n_α : Fˣ := Units.mk0 n_α_val hne
  have hn_α : algebraMap F E n_α = α.val * star α.val := hn_α_val
  refine ⟨⟨α, β, s_E, hs_E, s_D, hs_D, k_E, hk_E, k_D, hk_D, c, hc_pos, ε, n_α, hn_α, ?_, ?_⟩⟩
  · have hιE_cent (r : (New.𝔸f E)ˣ) (z : carayolAdelicUnits D E) : ιE r * z = z * ιE r := by
      ext1; rcases z.val with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [ιE, carayolCMInclAdelic] <;> ring
    have hdiagE : ιE (Units.map (algebraMap E (New.𝔸f E)).toMonoidHom α) =
        Units.map (carayolDiagEmbE D E).toMonoidHom
          (Units.map (algebraMap E (carayolAlg D E)).toMonoidHom α) := by
      ext1; rfl
    have hdiagD : ιD (D.diagEmb β.1) = Units.map (carayolDiagEmbE D E).toMonoidHom
        (Units.map (quatMap (algebraMap F E)).toMonoidHom β.1) := by
      ext1
      have hcomp (r : F) : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) r) =
          algebraMap E (New.𝔸f E) (algebraMap F E r) :=
        New.adeleMap_algebraMap (algebraMap F E) r
      refine QuaternionAlgebra.ext (hcomp _) (hcomp _) (hcomp _) (hcomp _)
    change g.1 = ιE e * ιD q at hg
    rw [hg, he, hq, map_mul, map_mul, map_mul, map_mul]
    change ιE (Units.map (algebraMap E (New.𝔸f E)).toMonoidHom α) * ιE s_E * ιE k_E *
      (ιD (D.diagEmb β.1) * ιD s_D * ιD k_D) =
      Units.map (carayolDiagEmbE D E).toMonoidHom
        (Units.map (algebraMap E (carayolAlg D E)).toMonoidHom α *
         Units.map (quatMap (algebraMap F E)).toMonoidHom β.1) *
        (ιE s_E * ιD s_D) * (ιE k_E * ιD k_D)
    rw [map_mul (Units.map (carayolDiagEmbE D E).toMonoidHom), ← hdiagE, ← hdiagD]
    have hc1 (r : (New.𝔸f E)ˣ) (x : D.QuatAdelic) : ιE r * ιD x = ιD x * ιE r := hιE_cent r _
    have hc2 (r : (New.𝔸f E)ˣ) (x : D.QuatAdelic) (z : carayolAdelicUnits D E) :
        ιE r * (ιD x * z) = ιD x * (ιE r * z) := by rw [← mul_assoc, hιE_cent, mul_assoc]
    simp only [mul_assoc, hc1, hc2]
  · have h1 := carayolSimil_nrd_prod hF e q
    rw [← hg] at h1
    have h2 := congrArg QuaternionAlgebra.re (hscale.symm.trans h1)
    have he' : e.val = algebraMap E (New.𝔸f E) α.val * s_E.val * k_E.val := by rw [he]; rfl
    have he_star : e.val * star e.val =
        algebraMap E (New.𝔸f E) (α.val * star α.val) * (s_E.val * star s_E.val) *
          (k_E.val * star k_E.val) := by
      rw [he', star_mul, star_mul, New.star_algebraMap_finAdele, map_mul]; ring
    have hq_diag : quatNrd (D.diagEmb β.1).val = algebraMap F (New.𝔸f F) (quatNrd β.1.val) := by
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) β.1.val) = _
      generalize β.1.val = b; rcases b with ⟨_, _, _, _⟩
      simp [quatNrd, quatMap]
    have hq_nrd : quatNrd q.val = algebraMap F (New.𝔸f F) (quatNrd β.1.val) *
        quatNrd s_D.val * quatNrd k_D.val := by
      rw [hq]; simp only [Units.val_mul, map_mul, hq_diag]
    have h_eq : New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val) =
        e.val * star e.val * New.finAdeleIncl F E (quatNrd q.val) := by
      simpa [carayolCMInclAdelic] using h2
    rw [h_eq, he_star, hq_nrd, ← hn_α]
    simp only [map_mul, New.adeleMap_algebraMap]
    ring

lemma doubleCoset_k_eq {G E₁ E₂ : Type*} [Group G] [Group E₁] [Group E₂]
    (ιE : E₁ →* G) (ιD : E₂ →* G) (hcent : ∀ r z, ιE r * z = z * ιE r)
    (s g γ Gs Gg P : G) (wU kEs kEg : E₁) (kDs kDg : E₂)
    (hs : s = Gs * P * (ιE kEs * ιD kDs))
    (hg : g = Gg * P * (ιE kEg * ιD kDg))
    (hγ : γ = ιE wU⁻¹ * Gg * Gs⁻¹) :
    s⁻¹ * γ⁻¹ * g = ιE (kEs⁻¹ * wU * kEg) * ιD (kDs⁻¹ * kDg) := by
  have hmid : γ⁻¹ = Gs * (Gg⁻¹ * ιE wU) := by
    rw [hγ, mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, inv_inv]
  have h_in : P⁻¹ * (Gs⁻¹ * (Gs * (Gg⁻¹ * ιE wU)) * (Gg * P)) = ιE wU := by
    rw [← mul_assoc Gs⁻¹, inv_mul_cancel, one_mul, mul_assoc Gg⁻¹ (ιE wU), ← mul_assoc (ιE wU),
      hcent wU Gg, mul_assoc Gg, ← mul_assoc Gg⁻¹, inv_mul_cancel, one_mul,
      hcent wU P, ← mul_assoc, inv_mul_cancel, one_mul]
  have hd₁ (x : E₂) (r : E₁) : ιD x * ιE r = ιE r * ιD x := (hcent r (ιD x)).symm
  have hd₂ (x : E₂) (r : E₁) (z : G) : ιD x * (ιE r * z) = ιE r * (ιD x * z) := by
    rw [← mul_assoc, (hcent r _).symm, mul_assoc]
  calc s⁻¹ * γ⁻¹ * g
      = ((ιE kEs * ιD kDs)⁻¹ * P⁻¹ * Gs⁻¹) * (Gs * (Gg⁻¹ * ιE wU)) * (Gg * P * (ιE kEg * ιD kDg)) := by
        rw [hs, hg, hmid, mul_inv_rev, mul_inv_rev, mul_inv_rev, ← mul_assoc]; simp only [mul_assoc]
    _ = (ιE kEs * ιD kDs)⁻¹ * (P⁻¹ * (Gs⁻¹ * (Gs * (Gg⁻¹ * ιE wU)) * (Gg * P))) * (ιE kEg * ιD kDg) := by
        simp only [mul_assoc]
    _ = (ιE kEs * ιD kDs)⁻¹ * ιE wU * (ιE kEg * ιD kDg) := by rw [h_in]
    _ = ιE (kEs⁻¹ * wU * kEg) * ιD (kDs⁻¹ * kDg) := by
        simp only [mul_inv_rev, map_mul, ← map_inv, mul_assoc, hd₁, hd₂]

omit [IsTotallyReal F] in
lemma continuous_carayolAdelicUnits_mul (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] :
    Continuous (fun p : carayolAdelicUnits D (cmCompositum F d) ×
      carayolAdelicUnits D (cmCompositum F d) ↦ p.1 * p.2) := by
  have : ContinuousMul (carayolAdelicAlg D (cmCompositum F d)) :=
    ⟨continuous_carayolAdelicAlg_mul D (cmCompositum F d)⟩
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk
    ((continuous_fst.comp (Units.isInducing_embedProduct.continuous.comp continuous_fst)).mul
     (continuous_fst.comp (Units.isInducing_embedProduct.continuous.comp continuous_snd)))
    (MulOpposite.continuous_op.comp
      ((MulOpposite.continuous_unop.comp (continuous_snd.comp
        (Units.isInducing_embedProduct.continuous.comp continuous_snd))).mul
       (MulOpposite.continuous_unop.comp (continuous_snd.comp
        (Units.isInducing_embedProduct.continuous.comp continuous_fst)))))

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolSimil_mul_nhds {G : Type*} [Group G] [TopologicalSpace G]
    (hcmul : Continuous (fun p : G × G ↦ p.1 * p.2))
    {W : Set G} (hW_open : IsOpen W) (h1W : (1 : G) ∈ W) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a * b ∈ W := by
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hV_sub⟩ :=
    isOpen_prod_iff.mp (hW_open.preimage hcmul) 1 1 (by simpa using h1W)
  exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h1V₁, h1V₂⟩, fun a ha b hb ↦ @hV_sub (a, b) ⟨ha.1, hb.2⟩⟩

private lemma carayolSimil_congr_in_open {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V : Set (carayolAdelicUnits D (cmCompositum F d))} (hV : IsOpen V)
    (h1V : (1 : carayolAdelicUnits D (cmCompositum F d)) ∈ V) :
    ∃ M₀ : ℕ, M₀ ≠ 0 ∧ ∀ u : carayolAdelicUnits D (cmCompositum F d),
      (∃ y ∈ adelicCarayolOrder 𝒪 d, u.val = 1 + (M₀ : ℤ) • y) →
      (∃ y' ∈ adelicCarayolOrder 𝒪 d, u⁻¹.val = 1 + (M₀ : ℤ) • y') → u ∈ V := by
  obtain ⟨U_prod, hU_prod, hU_eq⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hV
  have h1_prod : (1, MulOpposite.op (1 : carayolAdelicAlg D (cmCompositum F d))) ∈ U_prod := by
    change Units.embedProduct (carayolAdelicAlg D (cmCompositum F d)) 1 ∈ U_prod
    rw [← Set.mem_preimage, hU_eq]; exact h1V
  obtain ⟨U₁, U₂', hU₁, hU₂', h1U₁, h1U₂', hU_sub⟩ :=
    isOpen_prod_iff.mp hU_prod 1 (MulOpposite.op (1 : carayolAdelicAlg D (cmCompositum F d))) h1_prod
  let U₀ : Set (carayolAdelicAlg D (cmCompositum F d)) := U₁ ∩ (MulOpposite.op ⁻¹' U₂')
  let eqv := QuaternionAlgebra.equivTuple
    (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.a) 0
    (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.b)
  have h_eqv_cont : Continuous eqv := continuous_induced_dom
  have h_symm_cont : Continuous eqv.symm := continuous_induced_rng.mpr <| by
    rw [show ⇑eqv ∘ ⇑eqv.symm = id from funext eqv.apply_symm_apply]; exact continuous_id
  let U_pi : Set (Fin 4 → New.𝔸f (cmCompositum F d)) :=
    (fun v : Fin 4 → New.𝔸f (cmCompositum F d) ↦ eqv.symm (eqv 1 + v)) ⁻¹' U₀
  have hU_pi_nhds : U_pi ∈ nhds (0 : Fin 4 → New.𝔸f (cmCompositum F d)) :=
    ((hU₁.inter (hU₂'.preimage MulOpposite.continuous_op)).preimage
      (h_symm_cont.comp (continuous_const.add continuous_id))).mem_nhds
      ⟨by change eqv.symm (eqv 1 + 0) ∈ U₁; rwa [add_zero, eqv.symm_apply_apply],
       by change MulOpposite.op (eqv.symm (eqv 1 + 0)) ∈ U₂'; rwa [add_zero, eqv.symm_apply_apply]⟩
  obtain ⟨M₀, hM₀_ne, hM₀⟩ := New.exists_natCast_smul_mem_of_isCompact (cmCompositum F d)
    (M := Fin 4 → New.𝔸f (cmCompositum F d))
    ((isCompact_adelicCarayolOrder 𝒪 d).image h_eqv_cont) hU_pi_nhds
  refine ⟨M₀, hM₀_ne, fun u ⟨y, hy, hy_eq⟩ ⟨y', hy', hy'_eq⟩ ↦ ?_⟩
  have h_add_smul (z : carayolAdelicAlg D (cmCompositum F d)) (hz : z ∈ adelicCarayolOrder 𝒪 d) :
      1 + (M₀ : ℤ) • z ∈ U₀ := by
    have hm := hM₀ (eqv z) ⟨z, hz, rfl⟩
    have heq : eqv.symm (eqv 1 + (M₀ : New.𝔸f (cmCompositum F d)) • eqv z) = 1 + (M₀ : ℤ) • z := by
      apply eqv.injective; rw [eqv.apply_symm_apply]; funext i
      fin_cases i <;> simp [eqv, QuaternionAlgebra.equivTuple, zsmul_eq_mul]
    exact heq ▸ hm
  have hu1 : u.val ∈ U₁ := (hy_eq ▸ h_add_smul y hy).1
  have hu2 : MulOpposite.op u⁻¹.val ∈ U₂' := (hy'_eq ▸ h_add_smul y' hy').2
  have hmem : Units.embedProduct (carayolAdelicAlg D (cmCompositum F d)) u ∈ U_prod :=
    hU_sub (show (u.val, MulOpposite.op u⁻¹.val) ∈ U₁ ×ˢ U₂' from ⟨hu1, hu2⟩)
  have hpre : u ∈ Units.embedProduct (carayolAdelicAlg D (cmCompositum F d)) ⁻¹' U_prod := hmem
  rwa [hU_eq] at hpre

lemma carayolSimil_shrink_nhds {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K' : Subgroup (carayolSimilAdelic D d)} (hK' : IsOpen (K' : Set (carayolSimilAdelic D d))) :
    ∃ (W V : Set (carayolAdelicUnits D (cmCompositum F d))) (M₀ : ℕ),
      M₀ ≠ 0 ∧ (∀ u : carayolSimilAdelic D d, u ∈ K' ↔ u.1 ∈ W) ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b ∈ W) ∧
      (∀ u : carayolAdelicUnits D (cmCompositum F d),
        (∃ y ∈ adelicCarayolOrder 𝒪 d, u.val = 1 + (M₀ : ℤ) • y) →
        (∃ y' ∈ adelicCarayolOrder 𝒪 d, u⁻¹.val = 1 + (M₀ : ℤ) • y') → u ∈ V) := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hK'
  have h1W : (1 : carayolAdelicUnits D (cmCompositum F d)) ∈ W := by
    have h1K' : (1 : carayolSimilAdelic D d) ∈ (K' : Set (carayolSimilAdelic D d)) := K'.one_mem
    rwa [← hW_eq] at h1K'
  obtain ⟨V, hV_open, h1V, hVV⟩ := carayolSimil_mul_nhds (continuous_carayolAdelicUnits_mul D d) hW_open h1W
  obtain ⟨M₀, hM₀_ne, hM₀⟩ := carayolSimil_congr_in_open 𝒪 d hV_open h1V
  exact ⟨W, V, M₀, hM₀_ne, fun u ↦ by change u ∈ (K' : Set _) ↔ u.1 ∈ W; rw [← hW_eq]; rfl,
    hVV, hM₀⟩

end Lib.HilbertGalois.Carayol
