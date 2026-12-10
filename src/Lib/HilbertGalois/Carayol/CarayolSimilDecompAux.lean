module

public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma finite_unit_mod_congr_sq (F : Type) [Field F] [NumberField F] {M₀ : ℕ} (hM₀ : 0 < M₀) :
    let I_M : Ideal (𝓞 F) := Ideal.span {((M₀ : ℤ) : 𝓞 F)}
    let U_K : Subgroup (𝓞 F)ˣ := MonoidHom.ker (Units.map (Ideal.Quotient.mk I_M).toMonoidHom)
    Finite ((𝓞 F)ˣ ⧸ U_K.map (powMonoidHom 2)) := by
  intro I_M U_K
  let qMod : (𝓞 F)ˣ →* (𝓞 F ⧸ I_M)ˣ := Units.map (Ideal.Quotient.mk I_M).toMonoidHom
  have hU_K_fin : Finite ((𝓞 F)ˣ ⧸ U_K) := by
    obtain ⟨S, hS⟩ := (inferInstance : Module.Finite ℤ (𝓞 F)).fg_top
    have hsurj : Function.Surjective (fun c : S → Fin M₀ ↦
        Ideal.Quotient.mk I_M (∑ g : S, ((c g : ℕ) : ℤ) • g.1)) := by
      intro q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hS ▸ Submodule.mem_top : x ∈ _)
      have hx_eq : x = ∑ g : S, c g.1 • g.1 := by simpa [← Finset.sum_coe_sort S] using hc.symm
      have hlt (z : ℤ) : (z % (M₀ : ℤ)).natAbs < M₀ := by
        have := Int.emod_lt_of_pos z (by positivity : (0 : ℤ) < M₀)
        have := Int.emod_nonneg z (by positivity : (M₀ : ℤ) ≠ 0)
        omega
      refine ⟨fun g ↦ ⟨(c g.1 % (M₀ : ℤ)).natAbs, hlt _⟩, ?_⟩
      rw [Ideal.Quotient.eq]
      have hterm (g : 𝓞 F) : (((c g % (M₀ : ℤ)).natAbs : ℤ) - c g) = (M₀ : ℤ) * (-(c g / (M₀ : ℤ))) := by
        have hnn := Int.emod_nonneg (c g) (by positivity : (M₀ : ℤ) ≠ 0)
        rw [Int.natAbs_of_nonneg hnn]; linarith [Int.emod_add_mul_ediv (c g) (M₀ : ℤ)]
      have hdiff : (∑ g : S, (((c g.1 % (M₀ : ℤ)).natAbs : ℤ)) • g.1) - x =
          ((M₀ : ℤ) : 𝓞 F) * (-∑ g : S, (c g.1 / (M₀ : ℤ)) • g.1) := by
        rw [hx_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← sub_smul, zsmul_eq_mul, mul_neg, zsmul_eq_mul, hterm, Int.cast_mul, Int.cast_neg,
          Int.cast_natCast]; ring
      rw [hdiff]; exact Ideal.mul_mem_right _ I_M (Ideal.subset_span rfl)
    have _ : Finite (𝓞 F ⧸ I_M) := Finite.of_surjective _ hsurj
    exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange qMod).injective
  let sq : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2
  have hf2_surj : Function.Surjective (fun p : NumberField.Units.torsion F ×
      (Fin (NumberField.Units.rank F) → Fin 2) ↦
      (QuotientGroup.mk (p.1.1 * ∏ i, NumberField.Units.fundSystem F i ^ (p.2 i : ℕ)) :
        (𝓞 F)ˣ ⧸ sq.range)) := by
    intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨ζ, k⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
    refine ⟨(ζ, fun i ↦ ⟨(k i % 2).natAbs, by omega⟩), ?_⟩
    rw [QuotientGroup.eq]
    refine ⟨(∏ i, NumberField.Units.fundSystem F i ^ (k i / 2)), ?_⟩
    have hdecomp : (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ ((⟨(k i % 2).natAbs, by omega⟩ : Fin 2) : ℕ))⁻¹ * x =
        (∏ i, NumberField.Units.fundSystem F i ^ (k i / 2)) ^ 2 := by
      dsimp only at hx
      calc (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ ((⟨(k i % 2).natAbs, by omega⟩ : Fin 2) : ℕ))⁻¹ * x
          = ((∏ i, NumberField.Units.fundSystem F i ^ ((⟨(k i % 2).natAbs, by omega⟩ : Fin 2) : ℕ))⁻¹ * (ζ.1)⁻¹) *
              (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ k i) := by rw [hx, mul_inv_rev]
        _ = (∏ i, NumberField.Units.fundSystem F i ^ ((⟨(k i % 2).natAbs, by omega⟩ : Fin 2) : ℕ))⁻¹ *
              ((ζ.1)⁻¹ * ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ k i) := by simp only [mul_assoc]
        _ = (∏ i, NumberField.Units.fundSystem F i ^ ((⟨(k i % 2).natAbs, by omega⟩ : Fin 2) : ℕ))⁻¹ *
              ∏ i, NumberField.Units.fundSystem F i ^ k i := by rw [inv_mul_cancel, one_mul]
        _ = (∏ i, NumberField.Units.fundSystem F i ^ (k i / 2)) ^ 2 := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hnat : ((k i % 2).natAbs : ℤ) = k i % 2 := Int.natAbs_of_nonneg (Int.emod_nonneg _ (by omega))
            rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast, ← zpow_mul]
            congr 1; dsimp only; rw [hnat]; push_cast; linarith [Int.emod_add_mul_ediv (k i) 2]
    simpa only [sq, powMonoidHom_apply] using hdecomp.symm
  have _ : Finite ((𝓞 F)ˣ ⧸ sq.range) := Finite.of_surjective _ hf2_surj
  refine Finite.of_surjective (fun p : ((𝓞 F)ˣ ⧸ sq.range) × ((𝓞 F)ˣ ⧸ U_K) ↦
      (QuotientGroup.mk (p.1.out * p.2.out ^ 2) : (𝓞 F)ˣ ⧸ U_K.map sq)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  let a : (𝓞 F)ˣ ⧸ sq.range := QuotientGroup.mk x
  obtain ⟨w, hw⟩ := QuotientGroup.eq.mp (Quotient.out_eq a)
  let b : (𝓞 F)ˣ ⧸ U_K := QuotientGroup.mk w
  have hb : b.out⁻¹ * w ∈ U_K := QuotientGroup.eq.mp (Quotient.out_eq b)
  refine ⟨(a, b), QuotientGroup.eq.mpr ⟨b.out⁻¹ * w, hb, ?_⟩⟩
  change ((b.out⁻¹ * w) ^ 2) = (a.out * b.out ^ 2)⁻¹ * x
  rw [mul_pow, show w ^ 2 = a.out⁻¹ * x from hw]
  simp only [inv_pow, mul_inv_rev]; rw [← mul_assoc, mul_comm (b.out ^ 2)⁻¹ a.out⁻¹]

omit [IsTotallyReal F] in
lemma simil_doubleCoset_diff_unit {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (sE : (New.𝔸f (cmCompositum F d))ˣ) (sD : D.QuatAdelic)
    (t₁ t₂ : Fˣ) (c₁ c₂ : ℚ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ε₁ ε₂ : (New.Ô ℚ)ˣ)
    (kE₁ kE₂ : (New.𝔸f (cmCompositum F d))ˣ)
    (hkE₁ : kE₁.val ∈ New.Ô (cmCompositum F d) ∧ kE₁⁻¹.val ∈ New.Ô (cmCompositum F d))
    (hkE₂ : kE₂.val ∈ New.Ô (cmCompositum F d) ∧ kE₂⁻¹.val ∈ New.Ô (cmCompositum F d))
    (kD₁ kD₂ : D.QuatAdelic)
    (hkD₁ : quatNrd kD₁.val ∈ New.Ô F ∧ quatNrd kD₁⁻¹.val ∈ New.Ô F)
    (hkD₂ : quatNrd kD₂.val ∈ New.Ô F ∧ quatNrd kD₂⁻¹.val ∈ New.Ô F)
    (h₁ : New.finAdeleIncl F (cmCompositum F d) (algebraMap F (New.𝔸f F) t₁.val) *
      (sE.val * star sE.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd sD.val)) *
      (kE₁.val * star kE₁.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd kD₁.val)) =
      New.finAdeleIncl ℚ (cmCompositum F d) ((c₁ : New.𝔸f ℚ) * ε₁.val))
    (h₂ : New.finAdeleIncl F (cmCompositum F d) (algebraMap F (New.𝔸f F) t₂.val) *
      (sE.val * star sE.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd sD.val)) *
      (kE₂.val * star kE₂.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd kD₂.val)) =
      New.finAdeleIncl ℚ (cmCompositum F d) ((c₂ : New.𝔸f ℚ) * ε₂.val)) :
    ∃ u : (𝓞 F)ˣ, (u : F) = (t₁.val / algebraMap ℚ F c₁) / (t₂.val / algebraMap ℚ F c₂) := by
  let E := cmCompositum F d
  have hst_mem (z : New.𝔸f E) (hz : z ∈ New.Ô E) : star z ∈ New.Ô E := New.mem_Ô.mpr fun w ↦ by
    rw [New.v_star_apply]; exact New.mem_Ô.mp hz (star w)
  have h_id (A B : Fˣ) (cA cB : ℚ) (hcA : 0 < cA) (hcB : 0 < cB)
      (εA εB : (New.Ô ℚ)ˣ) (kEA kEB : (New.𝔸f E)ˣ)
      (hkEA : kEA.val ∈ New.Ô E ∧ kEA⁻¹.val ∈ New.Ô E)
      (hkEB : kEB.val ∈ New.Ô E ∧ kEB⁻¹.val ∈ New.Ô E)
      (kDA kDB : D.QuatAdelic)
      (hkDA : quatNrd kDA.val ∈ New.Ô F ∧ quatNrd kDA⁻¹.val ∈ New.Ô F)
      (hkDB : quatNrd kDB.val ∈ New.Ô F ∧ quatNrd kDB⁻¹.val ∈ New.Ô F)
      (hA : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) A.val) *
        (sE.val * star sE.val * New.finAdeleIncl F E (quatNrd sD.val)) *
        (kEA.val * star kEA.val * New.finAdeleIncl F E (quatNrd kDA.val)) =
        New.finAdeleIncl ℚ E ((cA : New.𝔸f ℚ) * εA.val))
      (hB : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) B.val) *
        (sE.val * star sE.val * New.finAdeleIncl F E (quatNrd sD.val)) *
        (kEB.val * star kEB.val * New.finAdeleIncl F E (quatNrd kDB.val)) =
        New.finAdeleIncl ℚ E ((cB : New.𝔸f ℚ) * εB.val)) :
      IsIntegral ℤ ((A.val / algebraMap ℚ F cA) / (B.val / algebraMap ℚ F cB)) := by
    refine New.algebraMap_mem_Ô.mp ((New.adeleMap_mem_Ô (f := algebraMap F E)).mp ?_)
    have hdiv_ne (r : Fˣ) (c : ℚ) (hc : 0 < c) : r.val / algebraMap ℚ F c ≠ 0 :=
      div_ne_zero r.ne_zero (by simp [hc.ne'])
    let uF (r : Fˣ) (c : ℚ) (hc : 0 < c) : (New.𝔸f E)ˣ :=
      ((Ne.isUnit ((map_ne_zero (algebraMap F E)).mpr (hdiv_ne r c hc))).map
        (algebraMap E (New.𝔸f E))).unit
    let uQ (c : ℚ) (hc : 0 < c) : (New.𝔸f E)ˣ :=
      ((Ne.isUnit ((map_ne_zero (algebraMap ℚ E)).mpr hc.ne')).map
        (algebraMap E (New.𝔸f E))).unit
    have huQ (r : Fˣ) (c : ℚ) (hc : 0 < c) :
        (uF r c hc * uQ c hc).val = New.finAdeleIncl F E (algebraMap F (New.𝔸f F) r.val) := by
      change algebraMap E (New.𝔸f E) (algebraMap F E (r.val / algebraMap ℚ F c)) *
        algebraMap E (New.𝔸f E) (algebraMap ℚ E c) = _
      rw [← map_mul, show algebraMap F E (r.val / algebraMap ℚ F c) * algebraMap ℚ E c = algebraMap F E r.val by
          rw [map_div₀, IsScalarTower.algebraMap_eq ℚ F E]; exact div_mul_cancel₀ _ (by simp [hc.ne']),
        New.adeleMap_algebraMap (algebraMap F E)]
    let uSt (x : (New.𝔸f E)ˣ) : (New.𝔸f E)ˣ :=
      x * Units.map starRingAut.toMonoidHom x
    let uNr (q : D.QuatAdelic) : (New.𝔸f E)ˣ :=
      Units.map (New.finAdeleIncl F E).toMonoidHom
        (Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom q)
    let uM : (New.𝔸f E)ˣ := uSt sE * uNr sD
    let uε (ε : (New.Ô ℚ)ˣ) : (New.𝔸f E)ˣ :=
      (ε.map (New.Ô ℚ).subtype.toMonoidHom).map (New.finAdeleIncl ℚ E).toMonoidHom
    have hEq (r : Fˣ) (c : ℚ) (hc : 0 < c) (ε : (New.Ô ℚ)ˣ) (kE : (New.𝔸f E)ˣ) (kD : D.QuatAdelic)
        (h : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) r.val) *
          (sE.val * star sE.val * New.finAdeleIncl F E (quatNrd sD.val)) *
          (kE.val * star kE.val * New.finAdeleIncl F E (quatNrd kD.val)) =
          New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val)) :
        uF r c hc * uM * (uSt kE * uNr kD) = uε ε := Units.ext <| by
      rw [← huQ r c hc] at h
      have h' : (uQ c hc).val * (uF r c hc * uM * (uSt kE * uNr kD)).val = (uQ c hc).val * (uε ε).val := by
        have huSt (x : (New.𝔸f E)ˣ) : (uSt x).val = x.val * star x.val := rfl
        have huNr (q : D.QuatAdelic) : (uNr q).val = New.finAdeleIncl F E (quatNrd q.val) := rfl
        calc (uQ c hc).val * (uF r c hc * uM * (uSt kE * uNr kD)).val
            = (uF r c hc * uQ c hc).val *
                (sE.val * star sE.val * New.finAdeleIncl F E (quatNrd sD.val)) *
                (kE.val * star kE.val * New.finAdeleIncl F E (quatNrd kD.val)) := by
              simp only [Units.val_mul, uM, huSt, huNr]; ring
          _ = New.finAdeleIncl ℚ E ((c : New.𝔸f ℚ) * ε.val) := h
          _ = (uQ c hc).val * (uε ε).val := by
              have hQc : (uQ c hc).val = New.finAdeleIncl ℚ E (c : New.𝔸f ℚ) := by
                change algebraMap E (New.𝔸f E) (algebraMap ℚ E c) = _
                exact (New.adeleMap_algebraMap (algebraMap ℚ E) c).symm
              rw [hQc]; change _ = New.finAdeleIncl ℚ E (c : New.𝔸f ℚ) * New.finAdeleIncl ℚ E ε.val
              rw [← map_mul]
      have := congrArg ((uQ c hc)⁻¹.val * ·) h'
      simpa [← mul_assoc, ← Units.val_mul] using this
    have hEqA := hEq A cA hcA εA kEA kDA hA
    have hEqB := hEq B cB hcB εB kEB kDB hB
    have hratio : uF A cA hcA * (uF B cB hcB)⁻¹ =
        uε (εA * εB⁻¹) * (uSt kEB * uSt kEA⁻¹) * (uNr kDB * uNr kDA⁻¹) := by
      have hst_inv (k : (New.𝔸f E)ˣ) : (uSt k)⁻¹ = uSt k⁻¹ := by
        simp only [uSt, mul_inv, map_inv]
      have hnr_inv (q : D.QuatAdelic) : (uNr q)⁻¹ = uNr q⁻¹ := by simp only [uNr, map_inv]
      have h1 := eq_mul_inv_of_mul_eq hEqA
      have h2 := eq_mul_inv_of_mul_eq hEqB
      have hmid : (uε εA * (uSt kEA * uNr kDA)⁻¹) * (uε εB * (uSt kEB * uNr kDB)⁻¹)⁻¹ =
          (uε εA * (uε εB)⁻¹) * ((uSt kEB * uNr kDB) * (uSt kEA * uNr kDA)⁻¹) := by
        rw [mul_inv_rev (uε εB), inv_inv, mul_comm (uSt kEB * uNr kDB) (uε εB)⁻¹,
          mul_mul_mul_comm (uε εA), mul_comm (uSt kEA * uNr kDA)⁻¹]
      have huε_inv : uε εA * (uε εB)⁻¹ = uε (εA * εB⁻¹) := by simp only [uε, map_mul, map_inv]
      rw [← hst_inv, ← hnr_inv]
      calc uF A cA hcA * (uF B cB hcB)⁻¹
          = (uF A cA hcA * uM) * (uF B cB hcB * uM)⁻¹ := by
            rw [mul_inv_rev, mul_assoc (uF A cA hcA) uM, ← mul_assoc uM,
              mul_inv_cancel, one_mul]
        _ = (uε εA * (uSt kEA * uNr kDA)⁻¹) * (uε εB * (uSt kEB * uNr kDB)⁻¹)⁻¹ := by rw [h1, h2]
        _ = (uε εA * (uε εB)⁻¹) * ((uSt kEB * uNr kDB) * (uSt kEA * uNr kDA)⁻¹) := hmid
        _ = uε (εA * εB⁻¹) * (uSt kEB * (uSt kEA)⁻¹) * (uNr kDB * (uNr kDA)⁻¹) := by
            rw [huε_inv, mul_inv_rev, mul_comm (uNr kDA)⁻¹, mul_mul_mul_comm (uSt kEB), ← mul_assoc]
    have hLHS : New.finAdeleIncl F E (algebraMap F (New.𝔸f F)
        ((A.val / algebraMap ℚ F cA) / (B.val / algebraMap ℚ F cB))) =
        (uF A cA hcA * (uF B cB hcB)⁻¹).val := by
      have hmul : New.finAdeleIncl F E (algebraMap F (New.𝔸f F)
          ((A.val / algebraMap ℚ F cA) / (B.val / algebraMap ℚ F cB))) * (uF B cB hcB).val =
          (uF A cA hcA).val := by
        rw [New.adeleMap_algebraMap]
        change algebraMap E (New.𝔸f E) (algebraMap F E _) *
          algebraMap E (New.𝔸f E) (algebraMap F E _) =
          algebraMap E (New.𝔸f E) (algebraMap F E _)
        rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (hdiv_ne B cB hcB)]
      have h1 := congrArg (· * (uF B cB hcB)⁻¹.val) hmul
      simpa [mul_assoc, ← Units.val_mul] using h1
    rw [hLHS, hratio]
    have h_ε : (uε (εA * εB⁻¹)).val ∈ New.Ô E :=
      (New.adeleMap_mem_Ô (f := algebraMap ℚ E)).mpr
        (New.mem_Ô.mpr fun w ↦ by simpa using New.mem_Ô.mp (εA * εB⁻¹).val.2 w)
    have h_E1 : (uSt kEB).val ∈ New.Ô E := (New.Ô E).mul_mem hkEB.1 (hst_mem _ hkEB.1)
    have h_E2 : (uSt kEA⁻¹).val ∈ New.Ô E := (New.Ô E).mul_mem hkEA.2 (hst_mem _ hkEA.2)
    have h_D1 : (uNr kDB).val ∈ New.Ô E := (New.adeleMap_mem_Ô (f := algebraMap F E)).mpr hkDB.1
    have h_D2 : (uNr kDA⁻¹).val ∈ New.Ô E := (New.adeleMap_mem_Ô (f := algebraMap F E)).mpr hkDA.2
    simpa [Units.val_mul] using (New.Ô E).mul_mem ((New.Ô E).mul_mem h_ε ((New.Ô E).mul_mem h_E1 h_E2))
      ((New.Ô E).mul_mem h_D1 h_D2)
  have h12_ne : (t₁.val / algebraMap ℚ F c₁) / (t₂.val / algebraMap ℚ F c₂) ≠ 0 :=
    div_ne_zero (div_ne_zero t₁.ne_zero (by simp [hc₁.ne'])) (div_ne_zero t₂.ne_zero (by simp [hc₂.ne']))
  have h12 : IsIntegral ℤ ((t₁.val / algebraMap ℚ F c₁) / (t₂.val / algebraMap ℚ F c₂)) :=
    h_id t₁ t₂ c₁ c₂ hc₁ hc₂ ε₁ ε₂ kE₁ kE₂ hkE₁ hkE₂ kD₁ kD₂ hkD₁ hkD₂ h₁ h₂
  have h21 : IsIntegral ℤ ((t₁.val / algebraMap ℚ F c₁) / (t₂.val / algebraMap ℚ F c₂))⁻¹ := by
    rw [inv_div]
    exact h_id t₂ t₁ c₂ c₁ hc₂ hc₁ ε₂ ε₁ kE₂ kE₁ hkE₂ hkE₁ kD₂ kD₁ hkD₂ hkD₁ h₂ h₁
  let u12 : 𝓞 F := ⟨_, h12⟩
  let u21 : 𝓞 F := ⟨_, h21⟩
  refine ⟨⟨u12, u21,
    Subtype.ext (mul_inv_cancel₀ h12_ne),
    Subtype.ext (inv_mul_cancel₀ h12_ne)⟩, rfl⟩

lemma carayolSimil_gamma_rat_pos {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (αg αs : (cmCompositum F d)ˣ) (βg βs : D.plusGroup τ₀) (ng ns : Fˣ)
    (hng : algebraMap F (cmCompositum F d) ng = αg.val * star αg.val)
    (hns : algebraMap F (cmCompositum F d) ns = αs.val * star αs.val)
    (cg cs : ℚ) (hcg : 0 < cg) (hcs : 0 < cs) (w : (𝓞 F)ˣ)
    (hw : (w.val : F) ^ 2 = (ng.val * quatNrd βg.1.val / algebraMap ℚ F cg) /
      (ns.val * quatNrd βs.1.val / algebraMap ℚ F cs)) :
    let E := cmCompositum F d
    let γ₀ (α : Eˣ) (β : D.plusGroup τ₀) : (carayolAlg D E)ˣ :=
      Units.map (algebraMap E (carayolAlg D E)).toMonoidHom α *
        Units.map (quatMap (algebraMap F E)).toMonoidHom β.1
    Units.map (algebraMap (𝓞 F) (carayolAlg D E)).toMonoidHom w⁻¹ *
      γ₀ αg βg * (γ₀ αs βs)⁻¹ ∈ carayolSimilRatPos D d := by
  intro E γ₀
  have hF : ∀ x : F, star (algebraMap F E x) = algebraMap F E x := cmCompositum_star_algebraMap F d
  refine ⟨cg / cs, div_pos hcg hcs, ?_⟩
  have hmul_st (a b : carayolAlg D E) :
      carayolStar (a * b) = carayolStar b * carayolStar a := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStar, hF] <;> ring
  have hcent (a : F) (z : carayolAlg D E) :
      algebraMap F (carayolAlg D E) a * z = z * algebraMap F (carayolAlg D E) a := by
    rcases z with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [IsScalarTower.algebraMap_eq F E (carayolAlg D E), Algebra.algebraMap_eq_smul_one]
  have hstar0 (α : Eˣ) (β : D.plusGroup τ₀) (n : Fˣ) (hn : algebraMap F E n = α.val * star α.val) :
      (γ₀ α β).val * carayolStar (γ₀ α β).val =
        algebraMap F (carayolAlg D E) (n.val * quatNrd β.1.val) := by
    have hst_D (b : D.Carrier) :
        carayolStar (quatMap (algebraMap F E) b) = quatMap (algebraMap F E) (star b) := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStar, quatMap, hF]
    have hst_E (a : E) :
        carayolStar (algebraMap E (carayolAlg D E) a) = algebraMap E (carayolAlg D E) (star a) := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStar]
    have hq_nrd : quatMap (algebraMap F E) (β.1.val * star β.1.val) =
        algebraMap F (carayolAlg D E) (quatNrd β.1.val) := by
      rcases β.1.val with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatMap, quatNrd, IsScalarTower.algebraMap_eq F E (carayolAlg D E)] <;> ring
    change (algebraMap E (carayolAlg D E) α.val * quatMap (algebraMap F E) β.1.val) *
      carayolStar (algebraMap E (carayolAlg D E) α.val * quatMap (algebraMap F E) β.1.val) = _
    rw [hmul_st, hst_E, hst_D, mul_assoc, ← mul_assoc (quatMap (algebraMap F E) β.1.val),
      ← map_mul (quatMap (algebraMap F E)), hq_nrd, hcent, ← mul_assoc, ← map_mul, ← hn]
    change algebraMap E (carayolAlg D E) (algebraMap F E n.val) *
      algebraMap F (carayolAlg D E) (quatNrd β.1.val) = _
    rw [← IsScalarTower.algebraMap_apply F E (carayolAlg D E), ← map_mul]
  have hst_inv (u : (carayolAlg D E)ˣ) {r : F} (hr : u.val * carayolStar u.val = algebraMap F (carayolAlg D E) r)
      (hr_ne : r ≠ 0) :
      u⁻¹.val * carayolStar u⁻¹.val = algebraMap F (carayolAlg D E) r⁻¹ := by
    have h1 : carayolStar u.val * carayolStar u⁻¹.val = 1 := by
      rw [← hmul_st, Units.inv_mul]
      exact QuaternionAlgebra.ext (by simp [carayolStar]) (by simp [carayolStar])
        (by simp [carayolStar]) (by simp [carayolStar])
    have hmul1 : (u⁻¹.val * carayolStar u⁻¹.val) * algebraMap F (carayolAlg D E) r = 1 := by
      rw [mul_assoc, ← hcent, ← hr, mul_assoc u.val, ← mul_assoc u⁻¹.val, Units.inv_mul, one_mul, h1]
    calc u⁻¹.val * carayolStar u⁻¹.val
        = (u⁻¹.val * carayolStar u⁻¹.val) * (algebraMap F (carayolAlg D E) r * algebraMap F (carayolAlg D E) r⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hr_ne, map_one, mul_one]
      _ = ((u⁻¹.val * carayolStar u⁻¹.val) * algebraMap F (carayolAlg D E) r) * algebraMap F (carayolAlg D E) r⁻¹ := by
          simp only [mul_assoc]
      _ = algebraMap F (carayolAlg D E) r⁻¹ := by rw [hmul1, one_mul]
  have hr_s_ne : ns.val * quatNrd βs.1.val ≠ 0 := by
    intro h0; rcases mul_eq_zero.mp h0 with h | h
    · exact ns.ne_zero h
    · have hp : 0 < HilbertModularForms.realEmb τ₀ (D.nrd βs.1.val) := βs.2
      rw [show D.nrd βs.1.val = 0 from h, map_zero] at hp; exact lt_irrefl 0 hp
  have h_inner : (γ₀ αg βg * (γ₀ αs βs)⁻¹).val * carayolStar (γ₀ αg βg * (γ₀ αs βs)⁻¹).val =
      algebraMap F (carayolAlg D E) (ng.val * quatNrd βg.1.val * (ns.val * quatNrd βs.1.val)⁻¹) := by
    simp only [Units.val_mul, hmul_st]
    rw [mul_assoc, ← mul_assoc (γ₀ αs βs)⁻¹.val, hst_inv (γ₀ αs βs) (hstar0 αs βs ns hns) hr_s_ne,
      ← mul_assoc (γ₀ αg βg).val, mul_assoc (γ₀ αg βg).val, hcent, ← mul_assoc (γ₀ αg βg).val,
      hstar0 αg βg ng hng, ← map_mul]
  let wE := Units.map (algebraMap (𝓞 F) (carayolAlg D E)).toMonoidHom w⁻¹
  have hst_wE : wE.val = algebraMap F (carayolAlg D E) (w.val : F)⁻¹ := by
    change algebraMap (𝓞 F) (carayolAlg D E) w⁻¹.val = _
    simp [IsScalarTower.algebraMap_eq (𝓞 F) F (carayolAlg D E)]
  have hst_w : carayolStar wE.val = wE.val := by
    rw [hst_wE]
    change carayolStar ⟨algebraMap F E (w.val : F)⁻¹, 0, 0, 0⟩ = ⟨algebraMap F E (w.val : F)⁻¹, 0, 0, 0⟩
    refine QuaternionAlgebra.ext ?_ (by simp [carayolStar]) (by simp [carayolStar]) (by simp [carayolStar])
    change star (algebraMap F E _) = _; exact hF _
  rw [mul_assoc wE]
  change (wE * (γ₀ αg βg * (γ₀ αs βs)⁻¹)).val * carayolStar (wE * (γ₀ αg βg * (γ₀ αs βs)⁻¹)).val = _
  rw [Units.val_mul wE, hmul_st, hst_w, mul_assoc wE.val, ← mul_assoc (γ₀ αg βg * (γ₀ αs βs)⁻¹).val,
    h_inner, hcent _ wE.val, ← mul_assoc wE.val, hst_wE, ← map_mul, ← map_mul]
  have hscal : ((w.val : F)⁻¹ * (w.val : F)⁻¹) *
      (ng.val * quatNrd βg.1.val * (ns.val * quatNrd βs.1.val)⁻¹) = algebraMap ℚ F (cg / cs) := by
    rw [← sq, inv_pow, hw, inv_div]
    simp only [map_div₀]
    have hbg : quatNrd βg.1.val ≠ 0 := fun h ↦ by
      have hp : 0 < HilbertModularForms.realEmb τ₀ (D.nrd βg.1.val) := βg.2
      rw [show D.nrd βg.1.val = 0 from h, map_zero] at hp; exact lt_irrefl 0 hp
    have hbs : quatNrd βs.1.val ≠ 0 := fun h ↦ hr_s_ne (by simp [h])
    have hc1 : algebraMap ℚ F cg ≠ 0 := by simp [hcg.ne']
    have hc2 : algebraMap ℚ F cs ≠ 0 := by simp [hcs.ne']
    field_simp [hc1, hc2, hr_s_ne, hbg, hbs]
  rw [hscal, ← IsScalarTower.algebraMap_apply ℚ F (carayolAlg D E)]; rfl

omit [IsTotallyReal F] in
lemma carayolSimil_nrd_prod {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (hF : ∀ r : F, star (algebraMap F (cmCompositum F d) r) = algebraMap F (cmCompositum F d) r)
    (x : (New.𝔸f (cmCompositum F d))ˣ) (y : D.QuatAdelic) :
    (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom x *
        carayolQuatInclAdelic D (cmCompositum F d) y).val *
      carayolStarAdelic (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom x *
        carayolQuatInclAdelic D (cmCompositum F d) y).val =
      carayolCMInclAdelic D (cmCompositum F d)
        (x.val * star x.val * New.finAdeleIncl F (cmCompositum F d) (quatNrd y.val)) := by
  let E := cmCompositum F d
  have hs_cm (r : New.𝔸f E) :
      carayolStarAdelic (carayolCMInclAdelic D E r) = carayolCMInclAdelic D E (star r) := by
    refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;> simp [carayolStarAdelic, carayolCMInclAdelic]
  have hq_nrd (z : D.AdelicRing) :
      carayolQuatInclRing D E z * carayolStarAdelic (carayolQuatInclRing D E z) =
        carayolCMInclAdelic D E (New.finAdeleIncl F E (quatNrd z)) := by
    have hz : z * star z = ⟨quatNrd z, 0, 0, 0⟩ := by
      rcases z with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
    rw [carayolStarAdelic_quatIncl hF, ← map_mul, hz]
    exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  change (carayolCMInclAdelic D E x.val * carayolQuatInclRing D E y.val) *
    carayolStarAdelic (carayolCMInclAdelic D E x.val * carayolQuatInclRing D E y.val) = _
  rw [carayolStarAdelic_mul hF, hs_cm, mul_assoc, ← mul_assoc (carayolQuatInclRing D E y.val),
    hq_nrd, ← map_mul, ← map_mul, mul_comm (New.finAdeleIncl F E _), ← mul_assoc]

end Lib.HilbertGalois.Carayol
