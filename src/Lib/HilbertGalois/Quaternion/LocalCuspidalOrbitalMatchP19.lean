module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP18
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Mathlib.RingTheory.LittleWedderburn
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivTestFn

omit [NumberField.IsTotallyReal F] in
lemma omega_factor_res (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    (hω_depth0 : ∀ u : (New.LocInt v₀)ˣ, Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1) :
    ∃ ω_res : (New.ResField v₀)ˣ →* ℂˣ,
      ∀ u : (New.LocInt v₀)ˣ,
        ω u = ω_res (Units.map (IsLocalRing.residue (New.LocInt v₀)).toMonoidHom u) := by
  let R := New.LocInt v₀
  let res : R →+* New.ResField v₀ := IsLocalRing.residue R
  let resU : Rˣ →* (New.ResField v₀)ˣ := Units.map res.toMonoidHom
  have hresU_surj : Function.Surjective resU := by
    intro y
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective y.1
    have hau : IsUnit a := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have : y.1 = 0 := by rw [← ha]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      exact y.ne_zero this
    exact ⟨hau.unit, Units.ext (by simpa [resU, res] using ha)⟩
  have hker : ∀ u₁ u₂ : Rˣ, resU u₁ = resU u₂ → ω u₁ = ω u₂ := by
    intro u₁ u₂ hu
    have hdiff : res (u₁⁻¹ * u₂ : Rˣ).1 = 1 := by
      have h1 : resU (u₁⁻¹ * u₂) = 1 := by rw [map_mul, map_inv, hu, inv_mul_cancel]
      exact congrArg Units.val h1
    have hsub0 : res ((u₁⁻¹ * u₂ : Rˣ).1 - 1) = 0 := by rw [map_sub, map_one, hdiff, sub_self]
    have hlt : Valued.v (((u₁⁻¹ * u₂ : Rˣ) : New.LocField v₀) - 1) < 1 := by
      have := (locInt_residue_eq_zero_iff v₀ _).mp hsub0
      simpa using this
    have hω1 := hω_depth0 (u₁⁻¹ * u₂) hlt
    rw [map_mul, map_inv] at hω1
    exact eq_of_inv_mul_eq_one hω1
  let f : (New.ResField v₀)ˣ → ℂˣ := fun y =>
    ω (Classical.choose (hresU_surj y))
  have hf_eq (u : Rˣ) : f (resU u) = ω u :=
    hker _ u (Classical.choose_spec (hresU_surj (resU u)))
  refine ⟨{
    toFun := f
    map_one' := by rw [← resU.map_one, hf_eq 1, map_one]
    map_mul' := fun x y => by
      obtain ⟨ux, rfl⟩ := hresU_surj x
      obtain ⟨uy, rfl⟩ := hresU_surj y
      rw [← map_mul, hf_eq, hf_eq, hf_eq, map_mul] }, fun u => (hf_eq u).symm⟩

omit [NumberField.IsTotallyReal F] in
def localDivDepth0TestFn (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (e_res : let _ := (instDivResField_nontrivial_domain D v₀ hram).1
      let _ := (instDivResField_nontrivial_domain D v₀ hram).2
      have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
      let _ := Fintype.ofFinite (DivResField D v₀ hram)
      let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
      let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
      let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
        RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
      DivResField D v₀ hram ≃ₐ[New.ResField v₀] K₂)
    (θ : K₂ˣ →* ℂˣ) (x : (D.atFinPlace v₀)ˣ) : ℂ :=
  let _ := (instDivResField_nontrivial_domain D v₀ hram).1
  let _ := (instDivResField_nontrivial_domain D v₀ hram).2
  have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
  let _ := Fintype.ofFinite (DivResField D v₀ hram)
  let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
  let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
  let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
    RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
  if hx : x ∈ divOrderUnits D 𝒪 v₀ then
    have hxS : x.1 ∈ divMaxOrderSubring D v₀ hram := by
      rw [← localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram]; exact hx.1
    have hxinvS : x.inv ∈ divMaxOrderSubring D v₀ hram := by
      rw [← localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram]; exact hx.2
    let xS : divMaxOrderSubring D v₀ hram := ⟨x.1, hxS⟩
    let xinvS : divMaxOrderSubring D v₀ hram := ⟨x.inv, hxinvS⟩
    have hmul : divResQuotRingHom D v₀ hram xS * divResQuotRingHom D v₀ hram xinvS = 1 := by
      rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.val_inv)
    let xu : (DivResField D v₀ hram)ˣ := ⟨divResQuotRingHom D v₀ hram xS,
      divResQuotRingHom D v₀ hram xinvS, hmul, by
      rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.inv_val)⟩
    ((θ (Units.map e_res.toMonoidHom xu))⁻¹ : ℂ)
  else 0

omit [NumberField.IsTotallyReal F] in
lemma localDivDepth0TestFn_props (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (θ : K₂ˣ →* ℂˣ) (hreg : IsRegularDepth0Char v₀ K₂ θ)
    (hθ_ext : ∀ u : (New.LocInt v₀)ˣ,
      θ (Units.map ((algebraMap (New.ResField v₀) K₂).comp
        (IsLocalRing.residue (New.LocInt v₀))).toMonoidHom u) = ω u) :
    let _ := (instDivResField_nontrivial_domain D v₀ hram).1
    let _ := (instDivResField_nontrivial_domain D v₀ hram).2
    have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
    let _ := Fintype.ofFinite (DivResField D v₀ hram)
    let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
    let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
    let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
      RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
    ∃ e_res : DivResField D v₀ hram ≃ₐ[New.ResField v₀] K₂,
      let f_Div := localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ
      (∀ x, f_Div x ≠ 0 → x ∈ divOrderUnits D 𝒪 v₀) ∧
      (∀ u ∈ divCongruence D 𝒪 v₀ 0, ∀ x, f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x) ∧
      (∀ k ∈ divOrderUnits D 𝒪 v₀, ∀ x, f_Div (k⁻¹ * x * k) = f_Div x) ∧
      (∀ (u : (New.LocInt v₀)ˣ) (x : (D.atFinPlace v₀)ˣ),
        f_Div (Units.map ((algebraMap (New.LocField v₀) (D.atFinPlace v₀)).comp
          (algebraMap (New.LocInt v₀) (New.LocField v₀))).toMonoidHom u * x) =
          ((ω u)⁻¹ : ℂ) * f_Div x) := by
  let _ := (instDivResField_nontrivial_domain D v₀ hram).1
  let _ := (instDivResField_nontrivial_domain D v₀ hram).2
  obtain ⟨varpiD, hPi_val, hfin_kD, hcard_kD⟩ := exists_div_uniformizer_and_res_field D v₀ hram
  let _ := hfin_kD
  let _ := Fintype.ofFinite (DivResField D v₀ hram)
  let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
  let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
  let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
    RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
  let _ : Finite (New.ResField v₀) := New.instFiniteResField v₀
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
  let _ : Finite K₂ := by
    have : Module.Finite (New.ResField v₀) K₂ := Module.finite_of_finrank_pos (by rw [hreg.1]; norm_num)
    exact Module.finite_of_finite (New.ResField v₀)
  let _ : Fintype K₂ := Fintype.ofFinite K₂
  have hcard_K2 : Fintype.card K₂ = v₀.q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := New.ResField v₀) (V := K₂), hreg.1,
      ← Nat.card_eq_fintype_card, New.card_ResField v₀]
  have h_char : Fact (ringChar (New.ResField v₀)).Prime := ⟨CharP.prime_ringChar _⟩
  have hfin_kD_eq : Module.finrank (New.ResField v₀) (DivResField D v₀ hram) = 2 := by
    have hc := Module.card_eq_pow_finrank (K := New.ResField v₀) (V := DivResField D v₀ hram)
    have h1_card : Fintype.card (New.ResField v₀) = v₀.q := by
      rw [Fintype.card_eq_nat_card, New.card_ResField v₀]
    have h2_card : Fintype.card (DivResField D v₀ hram) = v₀.q ^ 2 := by
      rw [Fintype.card_eq_nat_card, hcard_kD]
    rw [h2_card, h1_card] at hc
    exact Nat.pow_right_injective v₀.one_lt_q hc.symm
  let e₁ : DivResField D v₀ hram ≃ₐ[New.ResField v₀]
      FiniteField.Extension (New.ResField v₀) (ringChar (New.ResField v₀)) 2 :=
    FiniteField.algEquivExtension (New.ResField v₀) (ringChar (New.ResField v₀)) 2
      (DivResField D v₀ hram) hfin_kD_eq
  let e₂ : K₂ ≃ₐ[New.ResField v₀]
      FiniteField.Extension (New.ResField v₀) (ringChar (New.ResField v₀)) 2 :=
    FiniteField.algEquivExtension (New.ResField v₀) (ringChar (New.ResField v₀)) 2 K₂ hreg.1
  let e_res : DivResField D v₀ hram ≃ₐ[New.ResField v₀] K₂ := e₁.trans e₂.symm
  refine ⟨e_res, ?_⟩
  let f_Div := localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ
  have hS_eq : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
    localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
  have h_eval {x : (D.atFinPlace v₀)ˣ} (hx : x ∈ divOrderUnits D 𝒪 v₀)
      (hxS : x.1 ∈ divMaxOrderSubring D v₀ hram) (hxinvS : x.inv ∈ divMaxOrderSubring D v₀ hram) :
      f_Div x = ((θ (Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram ⟨x.1, hxS⟩,
        divResQuotRingHom D v₀ hram ⟨x.inv, hxinvS⟩,
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.val_inv),
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.inv_val)⟩))⁻¹ : ℂ) := by
    simp only [f_Div, localDivDepth0TestFn, hx, ↓reduceDIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    simp [localDivDepth0TestFn, hnot] at hx
  · intro u hu x
    have hu_ord : u ∈ divOrderUnits D 𝒪 v₀ := hu.1
    have hu_red1 : divResQuotRingHom D v₀ hram ⟨u.1, hS_eq ▸ hu_ord.1⟩ = 1 := by
      obtain ⟨y, hy, huy⟩ := hu.2
      rw [← sub_eq_zero, ← map_one (divResQuotRingHom D v₀ hram), ← map_sub]
      change QuotientAddGroup.mk ((⟨u.1, hS_eq ▸ hu_ord.1⟩ : divMaxOrderSubring D v₀ hram) - 1) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change Valued.v (quatNrd (u.1 - 1)) < 1
      have huy' : u.1 - 1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (New.uniformizer v₀ : New.LocField v₀) * y := by
        simpa using huy
      have hyS : y ∈ divMaxOrderSubring D v₀ hram := hS_eq ▸ hy
      rw [huy', map_mul, show quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          (New.uniformizer v₀ : New.LocField v₀)) = (New.uniformizer v₀ : New.LocField v₀) ^ 2 by
        rw [show algebraMap (New.LocField v₀) (D.atFinPlace v₀) (New.uniformizer v₀ : New.LocField v₀) =
          ⟨(New.uniformizer v₀ : New.LocField v₀), 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_mul, map_pow, New.v_uniformizer v₀]
      have hlt : WithZero.exp (-1) ^ 2 < 1 := by
        rw [sq, ← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hyS) hlt
    have hu_inv_red1 : divResQuotRingHom D v₀ hram ⟨u.inv, hS_eq ▸ hu_ord.2⟩ = 1 := by
      have hmul : divResQuotRingHom D v₀ hram ⟨u.1, hS_eq ▸ hu_ord.1⟩ *
          divResQuotRingHom D v₀ hram ⟨u.inv, hS_eq ▸ hu_ord.2⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext u.val_inv)
      rw [hu_red1, one_mul] at hmul; exact hmul
    by_cases hx : x ∈ divOrderUnits D 𝒪 v₀
    · have hux : u * x ∈ divOrderUnits D 𝒪 v₀ := (divOrderUnits D 𝒪 v₀).mul_mem hu_ord hx
      have hxu : x * u ∈ divOrderUnits D 𝒪 v₀ := (divOrderUnits D 𝒪 v₀).mul_mem hx hu_ord
      change f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x
      rw [h_eval hux (hS_eq ▸ hux.1) (hS_eq ▸ hux.2),
        h_eval hx (hS_eq ▸ hx.1) (hS_eq ▸ hx.2),
        h_eval hxu (hS_eq ▸ hxu.1) (hS_eq ▸ hxu.2)]
      have h1 : divResQuotRingHom D v₀ hram ⟨(u * x).1, hS_eq ▸ hux.1⟩ =
          divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ := by
        have hm : divResQuotRingHom D v₀ hram ⟨(u * x).1, hS_eq ▸ hux.1⟩ =
            divResQuotRingHom D v₀ hram ⟨u.1, hS_eq ▸ hu_ord.1⟩ *
              divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ := by
          rw [← map_mul]; congr 1
        rw [hm, hu_red1, one_mul]
      have h2 : divResQuotRingHom D v₀ hram ⟨(x * u).1, hS_eq ▸ hxu.1⟩ =
          divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ := by
        have hm : divResQuotRingHom D v₀ hram ⟨(x * u).1, hS_eq ▸ hxu.1⟩ =
            divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ *
              divResQuotRingHom D v₀ hram ⟨u.1, hS_eq ▸ hu_ord.1⟩ := by
          rw [← map_mul]; congr 1
        rw [hm, hu_red1, mul_one]
      constructor
      · congr 3; exact Units.ext (congrArg e_res h1)
      · congr 3; exact Units.ext (congrArg e_res h2)
    · have hn1 : u * x ∉ divOrderUnits D 𝒪 v₀ := fun h =>
        hx (by simpa using (divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).inv_mem hu_ord) h)
      have hn2 : x * u ∉ divOrderUnits D 𝒪 v₀ := fun h =>
        hx (by simpa using (divOrderUnits D 𝒪 v₀).mul_mem h ((divOrderUnits D 𝒪 v₀).inv_mem hu_ord))
      simp [localDivDepth0TestFn, hx, hn1, hn2]
  · intro k hk x
    by_cases hx : x ∈ divOrderUnits D 𝒪 v₀
    · have hkx : k⁻¹ * x * k ∈ divOrderUnits D 𝒪 v₀ :=
        (divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).inv_mem hk) hx) hk
      change f_Div (k⁻¹ * x * k) = f_Div x
      rw [h_eval hkx (hS_eq ▸ hkx.1) (hS_eq ▸ hkx.2), h_eval hx (hS_eq ▸ hx.1) (hS_eq ▸ hx.2)]
      have hk_mul : divResQuotRingHom D v₀ hram ⟨k.inv, hS_eq ▸ hk.2⟩ *
          divResQuotRingHom D v₀ hram ⟨k.1, hS_eq ▸ hk.1⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext k.inv_val)
      have heq : e_res (divResQuotRingHom D v₀ hram ⟨(k⁻¹ * x * k).1, hS_eq ▸ hkx.1⟩) =
          e_res (divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩) := by
        have h1 : divResQuotRingHom D v₀ hram ⟨(k⁻¹ * x * k).1, hS_eq ▸ hkx.1⟩ =
            divResQuotRingHom D v₀ hram ⟨k.inv, hS_eq ▸ hk.2⟩ *
              divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ *
              divResQuotRingHom D v₀ hram ⟨k.1, hS_eq ▸ hk.1⟩ := by
          rw [← map_mul, ← map_mul]; congr 1
        rw [h1, map_mul, map_mul]
        calc e_res (divResQuotRingHom D v₀ hram ⟨k.inv, hS_eq ▸ hk.2⟩) *
              e_res (divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩) *
              e_res (divResQuotRingHom D v₀ hram ⟨k.1, hS_eq ▸ hk.1⟩)
            = (e_res (divResQuotRingHom D v₀ hram ⟨k.inv, hS_eq ▸ hk.2⟩) *
                e_res (divResQuotRingHom D v₀ hram ⟨k.1, hS_eq ▸ hk.1⟩)) *
                e_res (divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩) := by ring
          _ = e_res (divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩) := by
              rw [← map_mul, hk_mul, map_one, one_mul]
      congr 3; exact Units.ext heq
    · have hnkx : k⁻¹ * x * k ∉ divOrderUnits D 𝒪 v₀ := fun h => by
        have h1 : k * (k⁻¹ * x * k) * k⁻¹ ∈ divOrderUnits D 𝒪 v₀ :=
          (divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).mul_mem hk h)
            ((divOrderUnits D 𝒪 v₀).inv_mem hk)
        exact hx (by simpa [mul_assoc] using h1)
      simp only [localDivDepth0TestFn, hx, hnkx, ↓reduceDIte]
  · intro u x
    let ιu : (D.atFinPlace v₀)ˣ :=
      Units.map ((algebraMap (New.LocField v₀) (D.atFinPlace v₀)).comp
        (algebraMap (New.LocInt v₀) (New.LocField v₀))).toMonoidHom u
    have hu_mem : ιu ∈ divOrderUnits D 𝒪 v₀ := by
      rw [divOrderUnits, Subgroup.mem_mk]
      constructor <;> rw [QuatAlg.localOrder]
      · exact Subring.subset_closure (Or.inl ⟨u.1, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨u.inv, rfl⟩)
    by_cases hx : x ∈ divOrderUnits D 𝒪 v₀
    · have hux : ιu * x ∈ divOrderUnits D 𝒪 v₀ := (divOrderUnits D 𝒪 v₀).mul_mem hu_mem hx
      change f_Div (ιu * x) = ((ω u)⁻¹ : ℂ) * f_Div x
      rw [h_eval hux (hS_eq ▸ hux.1) (hS_eq ▸ hux.2), h_eval hx (hS_eq ▸ hx.1) (hS_eq ▸ hx.2)]
      have hu_red : e_res (divResQuotRingHom D v₀ hram ⟨ιu.1, hS_eq ▸ hu_mem.1⟩) =
          algebraMap (New.ResField v₀) K₂ (IsLocalRing.residue (New.LocInt v₀) u.1) := by
        have h_alg : divResQuotRingHom D v₀ hram ⟨ιu.1, hS_eq ▸ hu_mem.1⟩ =
            algebraMap (New.ResField v₀) (DivResField D v₀ hram)
              (IsLocalRing.residue (New.LocInt v₀) u.1) :=
          (resToDivResRingHom_residue D v₀ hram u.1 (hS_eq ▸ hu_mem.1)).symm
        rw [h_alg, e_res.commutes]
      have hux_vi : divResQuotRingHom D v₀ hram ⟨(ιu * x).1, hS_eq ▸ hux.1⟩ *
          divResQuotRingHom D v₀ hram ⟨(ιu * x).inv, hS_eq ▸ hux.2⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (ιu * x).val_inv)
      have hux_iv : divResQuotRingHom D v₀ hram ⟨(ιu * x).inv, hS_eq ▸ hux.2⟩ *
          divResQuotRingHom D v₀ hram ⟨(ιu * x).1, hS_eq ▸ hux.1⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (ιu * x).inv_val)
      have hx_vi : divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ *
          divResQuotRingHom D v₀ hram ⟨x.inv, hS_eq ▸ hx.2⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.val_inv)
      have hx_iv : divResQuotRingHom D v₀ hram ⟨x.inv, hS_eq ▸ hx.2⟩ *
          divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext x.inv_val)
      have hmap_mul : Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram ⟨(ιu * x).1, hS_eq ▸ hux.1⟩,
          divResQuotRingHom D v₀ hram ⟨(ιu * x).inv, hS_eq ▸ hux.2⟩, hux_vi, hux_iv⟩ =
          Units.map ((algebraMap (New.ResField v₀) K₂).comp
            (IsLocalRing.residue (New.LocInt v₀))).toMonoidHom u *
          Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩,
            divResQuotRingHom D v₀ hram ⟨x.inv, hS_eq ▸ hx.2⟩, hx_vi, hx_iv⟩ := by
        ext1
        change e_res (divResQuotRingHom D v₀ hram ⟨(ιu * x).1, hS_eq ▸ hux.1⟩) =
          algebraMap (New.ResField v₀) K₂ (IsLocalRing.residue (New.LocInt v₀) u.1) *
            e_res (divResQuotRingHom D v₀ hram ⟨x.1, hS_eq ▸ hx.1⟩)
        rw [← hu_red, ← map_mul]
        congr 2
      rw [hmap_mul, map_mul, hθ_ext u, _root_.Units.val_mul, _root_.mul_inv_rev, mul_comm]
    · have hn : ιu * x ∉ divOrderUnits D 𝒪 v₀ := fun h =>
        hx (by simpa using (divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).inv_mem hu_mem) h)
      have h0 (y : (D.atFinPlace v₀)ˣ) (hy : y ∉ divOrderUnits D 𝒪 v₀) :
          localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ y = 0 := by
        dsimp only [localDivDepth0TestFn]
        split_ifs
        · rfl
      change localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ (ιu * x) =
        ((ω u)⁻¹ : ℂ) * localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ x
      rw [h0 _ hn, h0 _ hx, mul_zero]

end DivTestFn

section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma withZero_exp_zpow (a b : ℤ) :
    (WithZero.exp a) ^ b = WithZero.exp (b * a) := by
  change ((Multiplicative.ofAdd a : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ^ b = _
  rw [← WithZero.coe_zpow]
  change WithZero.exp (Multiplicative.toAdd ((Multiplicative.ofAdd a) ^ b)) = _
  rw [toAdd_zpow, zsmul_eq_mul]; rfl

omit [NumberField.IsTotallyReal F] in
lemma mem_center_gl2_iff {K : Type*} [Field K] (z : GL (Fin 2) K) :
    z ∈ Subgroup.center (GL (Fin 2) K) ↔ ∃ c : Kˣ, z = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  constructor
  · intro hz
    let u₁ : GL (Fin 2) K :=
      ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let u₂ : GL (Fin 2) K :=
      ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have h₁ : (z * u₁).1 = (u₁ * z).1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz u₁).symm
    have h₂ : (z * u₂).1 = (u₂ * z).1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz u₂).symm
    have h10 : z.1 1 0 = 0 := by
      have h := congrFun (congrFun h₁ 1) 1
      simpa [u₁, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h00_11 : z.1 0 0 = z.1 1 1 := by
      have h := congrFun (congrFun h₁ 0) 1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, u₁, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination h
    have h01 : z.1 0 1 = 0 := by
      have h := congrFun (congrFun h₂ 0) 0
      simpa [u₂, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hne : z.1 0 0 ≠ 0 := by
      intro h0
      have hdet : (z.det : K) = 0 := by
        change z.1.det = 0
        rw [Matrix.det_fin_two, h0, h01, h10]
        ring
      exact z.det.ne_zero hdet
    refine ⟨Units.mk0 (z.1 0 0) hne, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, h00_11, h01, h10]
  · rintro ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.mul_apply,
        Fin.sum_univ_two, mul_comm]

def K_tree (v₀ : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀

end SplitVanish

end Lib.HilbertGalois.LCO
