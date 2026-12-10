module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CuspAdelicLocal
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Adelic Cusp Equality from Row Congruence (`CuspAdelicCong`)

Proves `adelicCusp_eq_of_row_congr` from `exists_local_s_of_row_congr` via strong approximation
(`IsDedekindDomain.FiniteAdeleRing.denseRange_algebraMap`) and `Gamma P 𝔫 c₀` reduction.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CuspAdelicCong

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Openness of `finiteAdelicIdeal I` in `𝔸ᶠ[𝓞 F, F]`. -/
private lemma isOpen_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsOpen (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  have heq : (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]) =
      (fun x : 𝔸ᶠ[𝓞 F, F] ↦ (t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 * x) ⁻¹'
        (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F]) := by
    ext x; exact mem_finiteAdelicIdeal_iff t ht
  rw [heq]
  exact (IsDedekindDomain.FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).preimage
    (continuous_const.mul continuous_id)

omit [NumberField.IsTotallyReal F] in
/-- Case `γ = 1` of `adelicCusp_eq_of_row_congr`: builds `s ∈ F` via strong approximation so that
`g₁ * [[lam⁻¹, s], [0, lam Δ₂ / Δ₁]] * g₂⁻¹ ∈ Gamma P 𝔫 c₀`. -/
private lemma adelicCusp_eq_of_row_congr_one {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    {lam : F} (hlam0 : lam ≠ 0)
    (hb_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam * (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F))
    (hrow : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0) ((g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
        (lam * -(g₂ : Matrix (Fin 2) (Fin 2) F) 1 0, lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0)) :
    mkAdelicCusp 𝔫 (diagEmb g₁⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 (diagEmb g₂⁻¹ * componentRep P c₀) := by
  let x₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0
  let β₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1
  let y₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1
  let x₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0
  let β₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 0 1
  let y₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ₁ : F := (g₁.det : F)
  let Δ₂ : F := (g₂.det : F)
  have hΔ₁ : Δ₁ ≠ 0 := g₁.det.ne_zero
  have hΔ₂ : Δ₂ ≠ 0 := g₂.det.ne_zero
  let t : F := lam * Δ₂ / Δ₁
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero hlam0 hΔ₂) hΔ₁
  -- Affine matrix family `A(s) = g₁ * [[lam⁻¹, s], [0, t]] * g₂⁻¹ = A₀ + s • R`.
  let A₀ : Matrix (Fin 2) (Fin 2) F :=
    (g₁ : Matrix (Fin 2) (Fin 2) F) * !![lam⁻¹, 0; 0, t] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let R : Matrix (Fin 2) (Fin 2) F :=
    (g₁ : Matrix (Fin 2) (Fin 2) F) * !![0, 1; 0, 0] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let I00 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1
  let I01 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P c₀
  let I10 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫
  let I11 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔫
  -- Local ideles for `periodIdeal P c₀`, `𝔟₁`, and `𝔫`.
  let t_p : 𝔸ᶠ[𝓞 F, F]ˣ := P.ϖ c₀
  have ht_p : toFractionalIdeal t_p = periodIdeal P c₀ := P.toFractionalIdeal_ϖ c₀
  obtain ⟨t_b, ht_b⟩ := toFractionalIdeal_surjective (cuspB P ⟨g₁, hg₁, c₀⟩)
  obtain ⟨t_n, ht_n⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  have hloc := fun v ↦ exists_local_s_of_row_congr hg₁ hg₂ hlam0 hb_eq hrow ht_b ht_n v
  -- Package `s_v` into a finite adele `s_adele` (setting `s_v = 0` wherever `A₀` already works!).
  have hA₀_good : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      A₀.map (algebraMap F (v.adicCompletion F)) 0 0 ∈ v.adicCompletionIntegers F ∧
      (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * A₀.map (algebraMap F (v.adicCompletion F)) 0 1 ∈ v.adicCompletionIntegers F ∧
      (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * A₀.map (algebraMap F (v.adicCompletion F)) 1 0 ∈ v.adicCompletionIntegers F ∧
      (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (A₀.map (algebraMap F (v.adicCompletion F)) 1 1 - 1) ∈ v.adicCompletionIntegers F := by
    have h0 := (algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 0 0)).2
    have h1 := ((t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 * algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 0 1)).2
    have h2 := ((t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 * algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 1 0)).2
    have h3 := ((t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 * (algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 1 1) - 1)).2
    filter_upwards [h0, h1, h2, h3] with v hv0 hv1 hv2 hv3
    exact ⟨hv0, hv1, hv2, hv3⟩
  let s_fun : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦
    open Classical in
    if A₀.map (algebraMap F (v.adicCompletion F)) 0 0 ∈ v.adicCompletionIntegers F ∧
       (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * A₀.map (algebraMap F (v.adicCompletion F)) 0 1 ∈ v.adicCompletionIntegers F ∧
       (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * A₀.map (algebraMap F (v.adicCompletion F)) 1 0 ∈ v.adicCompletionIntegers F ∧
       (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (A₀.map (algebraMap F (v.adicCompletion F)) 1 1 - 1) ∈ v.adicCompletionIntegers F
    then 0 else (hloc v).choose
  let s_adele : 𝔸ᶠ[𝓞 F, F] := ⟨s_fun, by
    filter_upwards [hA₀_good] with v hv
    dsimp only [s_fun]; split_ifs
    exact (v.adicCompletionIntegers F).zero_mem⟩
  -- Define the open set `U_open ⊆ 𝔸ᶠ[𝓞 F, F]` of all `s` whose `A₀ + s R` satisfies the 4 ideal memberships.
  let U_open : Set 𝔸ᶠ[𝓞 F, F] :=
    {s | algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 0 0) + s * algebraMap F 𝔸ᶠ[𝓞 F, F] (R 0 0) ∈ finiteAdelicIdeal I00 ∧
         algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 0 1) + s * algebraMap F 𝔸ᶠ[𝓞 F, F] (R 0 1) ∈ finiteAdelicIdeal I01 ∧
         algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 1 0) + s * algebraMap F 𝔸ᶠ[𝓞 F, F] (R 1 0) ∈ finiteAdelicIdeal I10 ∧
         algebraMap F 𝔸ᶠ[𝓞 F, F] (A₀ 1 1) + s * algebraMap F 𝔸ᶠ[𝓞 F, F] (R 1 1) - 1 ∈ finiteAdelicIdeal I11}
  have hU_open : IsOpen U_open := by
    have hc (a b : F) : Continuous (fun s : 𝔸ᶠ[𝓞 F, F] ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] a + s * algebraMap F 𝔸ᶠ[𝓞 F, F] b) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact ((isOpen_finiteAdelicIdeal I00).preimage (hc _ _)).inter <|
      ((isOpen_finiteAdelicIdeal I01).preimage (hc _ _)).inter <|
      ((isOpen_finiteAdelicIdeal I10).preimage (hc _ _)).inter <|
      ((isOpen_finiteAdelicIdeal I11).preimage ((hc _ _).sub continuous_const))
  have hs_mem : s_adele ∈ U_open := by
    have hpt (v : HeightOneSpectrum (𝓞 F)) :
        let Av := A₀.map (algebraMap F (v.adicCompletion F)) + s_fun v • R.map (algebraMap F (v.adicCompletion F))
        Av 0 0 ∈ v.adicCompletionIntegers F ∧
        (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * Av 0 1 ∈ v.adicCompletionIntegers F ∧
        (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * Av 1 0 ∈ v.adicCompletionIntegers F ∧
        (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (Av 1 1 - 1) ∈ v.adicCompletionIntegers F := by
      dsimp only [s_fun]; split_ifs with h0
      · simpa using h0
      · exact (hloc v).choose_spec
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ) (map_one _)]
      refine mem_integralAdeles.mpr fun v ↦ ?_
      change (1 : v.adicCompletion F) * (algebraMap F (v.adicCompletion F) (A₀ 0 0) +
        s_fun v * algebraMap F (v.adicCompletion F) (R 0 0)) ∈ v.adicCompletionIntegers F
      rw [one_mul]; exact (hpt v).1
    · rw [mem_finiteAdelicIdeal_iff t_p ht_p]
      refine mem_integralAdeles.mpr fun v ↦ ?_
      change (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (algebraMap F (v.adicCompletion F) (A₀ 0 1) +
        s_fun v * algebraMap F (v.adicCompletion F) (R 0 1)) ∈ v.adicCompletionIntegers F
      exact (hpt v).2.1
    · rw [mem_finiteAdelicIdeal_iff (t_p⁻¹ * t_n) (by rw [map_mul, map_inv, ht_p, ht_n])]
      refine mem_integralAdeles.mpr fun v ↦ ?_
      change ((t_p⁻¹ * t_n)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (algebraMap F (v.adicCompletion F) (A₀ 1 0) +
        s_fun v * algebraMap F (v.adicCompletion F) (R 1 0)) ∈ v.adicCompletionIntegers F
      have hinv : ((t_p⁻¹ * t_n)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v =
          (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v := by
        rw [mul_inv_rev, inv_inv, mul_comm]; rfl
      rw [hinv]; exact (hpt v).2.2.1
    · rw [mem_finiteAdelicIdeal_iff t_n ht_n]
      refine mem_integralAdeles.mpr fun v ↦ ?_
      change (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (algebraMap F (v.adicCompletion F) (A₀ 1 1) +
        s_fun v * algebraMap F (v.adicCompletion F) (R 1 1) - 1) ∈ v.adicCompletionIntegers F
      exact (hpt v).2.2.2
  -- Strong approximation: pick `s ∈ F` with `algebraMap F 𝔸ᶠ s ∈ U_open`.
  obtain ⟨s, hsU⟩ :=
    (IsDedekindDomain.FiniteAdeleRing.denseRange_algebraMap (𝓞 F) F).exists_mem_open hU_open ⟨s_adele, hs_mem⟩
  let Bmat : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![lam⁻¹, s; 0, t] (by
    simp [Matrix.det_fin_two, inv_ne_zero hlam0, ht0])
  have hB_borel : Bmat ∈ BorelPlus F := by
    rw [mem_BorelPlus_iff, mem_GL2Plus_iff]
    refine ⟨?_, by simp [Bmat]⟩
    have hdetB : (Bmat.det : F) = Δ₂ / Δ₁ := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]; simp [Bmat, Matrix.det_fin_two, t]
      field_simp [hlam0, hΔ₁]
    rw [hdetB, div_eq_mul_inv]
    exact (mem_GL2Plus_iff.mp hg₂).mul (mem_GL2Plus_iff.mp hg₁).inv
  let Amat : GL (Fin 2) F := g₁ * Bmat * g₂⁻¹
  have hA_eq : (Amat : Matrix (Fin 2) (Fin 2) F) = A₀ + s • R := by
    have hBs : (Bmat : Matrix (Fin 2) (Fin 2) F) = !![lam⁻¹, 0; 0, t] + s • !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat]
    change (g₁ : Matrix (Fin 2) (Fin 2) F) * (Bmat : Matrix (Fin 2) (Fin 2) F) *
        ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = A₀ + s • R
    rw [hBs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hA_det : Amat.det = 1 := by
    apply Units.ext
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    have hdetB : (Bmat.det : F) = Δ₂ / Δ₁ := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]; simp [Bmat, Matrix.det_fin_two, t]
      field_simp [hlam0, hΔ₁]
    rw [hdetB]; change Δ₁ * (Δ₂ / Δ₁) * Δ₂⁻¹ = 1; field_simp [hΔ₁, hΔ₂]
  have hA_gamma : Amat ∈ Gamma P 𝔫 c₀ := by
    rw [mem_Gamma_iff]
    refine ⟨(GL2Plus F).mul_mem ((GL2Plus F).mul_mem hg₁ hB_borel.1) ((GL2Plus F).inv_mem hg₂), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (algebraMap_mem_finiteAdelicIdeal_iff I00 (Amat 0 0)).mp (by
        rw [hA_eq]; simpa [map_add, map_mul, mul_comm] using hsU.1)
      exact h
    · have h := (algebraMap_mem_finiteAdelicIdeal_iff I01 (Amat 0 1)).mp (by
        rw [hA_eq]; simpa [map_add, map_mul, mul_comm] using hsU.2.1)
      exact h
    · have h := (algebraMap_mem_finiteAdelicIdeal_iff I10 (Amat 1 0)).mp (by
        rw [hA_eq]; simpa [map_add, map_mul, mul_comm] using hsU.2.2.1)
      simpa [I10, Units.val_mul, FractionalIdeal.coe_mk0] using h
    · have hsub : (Amat : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h := (algebraMap_mem_finiteAdelicIdeal_iff I11 (Amat 1 1 - 1)).mp (by
          rw [hA_eq]; simpa [map_sub, map_add, map_mul, mul_comm] using hsU.2.2.2)
        simpa [I11, FractionalIdeal.coe_mk0] using h
      have h1 : (Amat : Matrix (Fin 2) (Fin 2) F) 1 1 = ((Amat : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) + 1 := by ring
      rw [h1]
      exact Submodule.add_mem _ (FractionalIdeal.coeIdeal_le_one hsub) (FractionalIdeal.one_mem_one _)
    · have h := (algebraMap_mem_finiteAdelicIdeal_iff I11 (Amat 1 1 - 1)).mp (by
        rw [hA_eq]; simpa [map_sub, map_add, map_mul, mul_comm] using hsU.2.2.2)
      simpa [I11, FractionalIdeal.coe_mk0] using h
    · exact ⟨1, by rw [map_one, hA_det]⟩
  obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_map.mp hA_gamma.2
  have heq : diagEmb g₂⁻¹ * componentRep P c₀ =
      diagEmb Bmat⁻¹ * (diagEmb g₁⁻¹ * componentRep P c₀) * u := by
    have hconj : diagEmb Amat = componentRep P c₀ * u * (componentRep P c₀)⁻¹ := hu_eq.symm
    have h1 : diagEmb g₁ * (diagEmb Bmat * (diagEmb g₂⁻¹ * componentRep P c₀)) = componentRep P c₀ * u := by
      have := congrArg (· * componentRep P c₀) hconj
      rw [show Amat = g₁ * (Bmat * g₂⁻¹) by simp [Amat, mul_assoc], map_mul, map_mul] at this
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using this
    have h2 := congrArg (fun z ↦ diagEmb Bmat⁻¹ * (diagEmb g₁⁻¹ * z)) h1
    rw [← mul_assoc (diagEmb g₁⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul,
      ← mul_assoc (diagEmb Bmat⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul] at h2
    simpa only [mul_assoc] using h2
  exact Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨Bmat⁻¹, (BorelPlus F).inv_mem hB_borel, u, hu, heq⟩

omit [NumberField.IsTotallyReal F] in
/-- Full strong-approximation cusp equality lemma for `γ ∈ Gamma P 𝔫 c₀`. -/
theorem adelicCusp_eq_of_row_congr {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀) {lam : F} (hlam0 : lam ≠ 0)
    (hb_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam * (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F))
    (hrow : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
          (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0)
        (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 +
          (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1)
        (lam * -(g₂ : Matrix (Fin 2) (Fin 2) F) 1 0, lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0)) :
    mkAdelicCusp 𝔫 (diagEmb g₁⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 (diagEmb g₂⁻¹ * componentRep P c₀) := by
  let g₁' : GL (Fin 2) F := γ⁻¹ * g₁
  have hg₁' : g₁' ∈ GL2Plus F := (GL2Plus F).mul_mem ((GL2Plus F).inv_mem hγ.1) hg₁
  -- `g₁'` defines the same `AdelicCusp F 𝔫` as `g₁`.
  have hcusp_g1' : mkAdelicCusp 𝔫 (diagEmb g₁⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 (diagEmb g₁'⁻¹ * componentRep P c₀) := by
    obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_map.mp hγ.2
    refine Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨1, one_mem _, u, hu, ?_⟩
    have hconj : diagEmb γ * componentRep P c₀ = componentRep P c₀ * u := by
      have := congrArg (· * componentRep P c₀) hu_eq.symm
      simpa [mul_assoc] using this
    simp only [g₁', mul_inv_rev, inv_inv, map_mul, map_one, one_mul, mul_assoc, hconj]
  -- Relate `(-y₁', x₁')` to `Δ_γ⁻¹ * (-y₁, x₁) * γ` where `Δ_γ ∈ (𝓞 F)ˣ`.
  obtain ⟨u_det, hu_det⟩ := (mem_Gamma_iff P 𝔫 c₀).mp hγ |>.2.2.2.2.2.2
  let Δγ : F := (γ.det : F)
  have hΔγ0 : Δγ ≠ 0 := γ.det.ne_zero
  have hspan_Δγ : FractionalIdeal.spanSingleton (𝓞 F)⁰ Δγ = 1 := by
    have hval : Δγ = ((u_det : 𝓞 F) : F) := by
      change (γ.det : F) = _; rw [← hu_det]; rfl
    rw [hval, ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u_det.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hrow_g1' :
      (-(g₁' : Matrix (Fin 2) (Fin 2) F) 1 0 =
        Δγ⁻¹ * (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
          (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0)) ∧
      ((g₁' : Matrix (Fin 2) (Fin 2) F) 0 0 =
        Δγ⁻¹ * (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 +
          (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1)) := by
    have hγ_inv : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        Δγ⁻¹ • !![(γ : Matrix (Fin 2) (Fin 2) F) 1 1, -(γ : Matrix (Fin 2) (Fin 2) F) 0 1;
                  -(γ : Matrix (Fin 2) (Fin 2) F) 1 0, (γ : Matrix (Fin 2) (Fin 2) F) 0 0] := by
      have hdetγ : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
          (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = Δγ := by
        rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
      have hmul : (γ : Matrix (Fin 2) (Fin 2) F) *
          (Δγ⁻¹ • !![(γ : Matrix (Fin 2) (Fin 2) F) 1 1, -(γ : Matrix (Fin 2) (Fin 2) F) 0 1;
                     -(γ : Matrix (Fin 2) (Fin 2) F) 1 0, (γ : Matrix (Fin 2) (Fin 2) F) 0 0]) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · calc _ = ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
                (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * Δγ⁻¹ := by ring
            _ = 1 := by rw [hdetγ, mul_inv_cancel₀ hΔγ0]
        · ring
        · ring
        · calc _ = ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
                (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * Δγ⁻¹ := by ring
            _ = 1 := by rw [hdetγ, mul_inv_cancel₀ hΔγ0]
      have h1 := congrArg (((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ·) hmul
      rw [← Matrix.mul_assoc, show ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (γ : Matrix (Fin 2) (Fin 2) F) = 1 from by
        change ((γ⁻¹ * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1; rw [inv_mul_cancel]; rfl,
        Matrix.one_mul, Matrix.mul_one] at h1
      exact h1.symm
    constructor <;>
      · simp only [g₁', Units.val_mul, hγ_inv, Matrix.smul_apply,
          Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  -- `cuspB P ⟨g₁', hg₁', c₀⟩ = cuspB P ⟨g₁, hg₁, c₀⟩` since `γ ∈ Gamma P 𝔫 c₀` preserves `x 𝓞_F + y periodIdeal`.
  have hb_g1' : (cuspB P ⟨g₁', hg₁', c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle_fwd (g : GL (Fin 2) F) (hg : g ∈ GL2Plus F) (h : GL (Fin 2) F) (hh : h ∈ Gamma P 𝔫 c₀) :
        (cuspB P ⟨h * g, (GL2Plus F).mul_mem hh.1 hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) ≤
          (cuspB P ⟨g, hg, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨-, h00, h01, h10, h11, -, -⟩ := (mem_Gamma_iff P 𝔫 c₀).mp hh
      refine sup_le ?_ ?_
      · rw [FractionalIdeal.spanSingleton_le_iff_mem]
        change ((h * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ _
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine Submodule.add_mem _ ?_ ?_
        · rw [mul_comm]
          have hm := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 0 0)) h00
          rw [mul_one] at hm; exact Submodule.mem_sup_left hm
        · rw [mul_comm]; exact Submodule.mem_sup_right
            (FractionalIdeal.mul_mem_mul
              (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 1 0)) h01)
      · rw [FractionalIdeal.mul_le]; intro a ha b hb
        rw [FractionalIdeal.mem_spanSingleton] at ha; obtain ⟨r, rfl⟩ := ha
        rw [Algebra.smul_def, mul_assoc]
        refine Submodule.smul_mem _ r ?_
        change ((h * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 * b ∈ _
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_mul]
        refine Submodule.add_mem _ ?_ ?_
        · have h10' : (h : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((periodIdeal P c₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
            have := mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
              (FractionalIdeal.zero_le ((periodIdeal P c₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
            rw [mul_one] at this; exact this h10
          have hprod : (h : Matrix (Fin 2) (Fin 2) F) 1 0 * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            have hm := FractionalIdeal.mul_mem_mul h10' hb
            change _ ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) at hm
            rwa [inv_mul_cancel₀ (Units.ne_zero _)] at hm
          rw [show (h : Matrix (Fin 2) (Fin 2) F) 1 0 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 * b =
              (g : Matrix (Fin 2) (Fin 2) F) 0 0 * ((h : Matrix (Fin 2) (Fin 2) F) 1 0 * b) by ring]
          have hm := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 0 0)) hprod
          rw [mul_one] at hm; exact Submodule.mem_sup_left hm
        · rw [show (h : Matrix (Fin 2) (Fin 2) F) 1 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0 * b =
              ((g : Matrix (Fin 2) (Fin 2) F) 1 0 * b) * (h : Matrix (Fin 2) (Fin 2) F) 1 1 by ring]
          have hm := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mul_mem_mul
              (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 1 0)) hb) h11
          rw [mul_one] at hm; exact Submodule.mem_sup_right hm
    refine le_antisymm (hle_fwd g₁ hg₁ γ⁻¹ ((Gamma P 𝔫 c₀).inv_mem hγ)) ?_
    have h2 := hle_fwd g₁' hg₁' γ hγ
    simpa [g₁', mul_inv_cancel_left] using h2
  have hΔγ_inv_eq : Δγ⁻¹ = algebraMap (𝓞 F) F ((u_det⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
    have hval : Δγ = algebraMap (𝓞 F) F (u_det : 𝓞 F) := (congrArg Units.val hu_det).symm
    have hm : Δγ * algebraMap (𝓞 F) F ((u_det⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
      rw [hval, ← map_mul, Units.mul_inv, map_one]
    exact inv_eq_of_mul_eq_one_right hm
  have hspan_Δγ_inv : FractionalIdeal.spanSingleton (𝓞 F)⁰ Δγ⁻¹ = 1 := by
    rw [hΔγ_inv_eq, ← FractionalIdeal.coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr u_det⁻¹.isUnit, FractionalIdeal.coeIdeal_top]
  have hlam'_ne : Δγ⁻¹ * lam ≠ 0 := mul_ne_zero (inv_ne_zero hΔγ0) hlam0
  have hb_eq' : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Δγ⁻¹ * lam) *
      (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspB P ⟨g₁', hg₁', c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [map_mul, hspan_Δγ_inv, one_mul, hb_eq, hb_g1']
  have hrow' : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁', hg₁', c₀⟩)
      (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁', hg₁', c₀⟩)
      (-(g₁' : Matrix (Fin 2) (Fin 2) F) 1 0) ((g₁' : Matrix (Fin 2) (Fin 2) F) 0 0)
      ((Δγ⁻¹ * lam) * -(g₂ : Matrix (Fin 2) (Fin 2) F) 1 0, (Δγ⁻¹ * lam) * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
    have hscale {I : FractionalIdeal (𝓞 F)⁰ F} {z : F} (hz : z ∈ I) : Δγ⁻¹ * z ∈ I := by
      rw [hΔγ_inv_eq, ← Algebra.smul_def]
      exact (I : Submodule (𝓞 F) F).smul_mem ((u_det⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hz
    have hbg : cuspB P ⟨g₁', hg₁', c₀⟩ = cuspB P ⟨g₁, hg₁, c₀⟩ := Units.ext hb_g1'
    rw [hbg, hrow_g1'.1, hrow_g1'.2]
    refine ⟨?_, ?_⟩
    · have := hscale hrow.1; convert this using 1; ring
    · have := hscale hrow.2; convert this using 1; ring
  exact hcusp_g1'.trans (adelicCusp_eq_of_row_congr_one hg₁' hg₂ hlam'_ne hb_eq' hrow')

end CuspAdelicCong

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
