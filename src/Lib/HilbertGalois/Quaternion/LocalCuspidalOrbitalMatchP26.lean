module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP25
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP22
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP23
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_split_vanish (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) (γ : GL (Fin 2) (New.LocField v₀))
    (hsplit : ∃ r₁ r₂ : New.LocField v₀,
      (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
      (γ.det : New.LocField v₀) = r₁ * r₂)
    (hns : ¬ ∃ c : (New.LocField v₀)ˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c) :
    localGL2SplitOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) γ = 0 := by
  obtain ⟨r₁, r₂, htr, hdet⟩ := hsplit
  rcases split_conj_std γ htr hdet hns with
    ⟨hne, u₁, u₂, P, _, _, rfl⟩ | ⟨_, u, P, _, rfl⟩
  · have hune : u₁ ≠ u₂ := fun h => hne (by rw [← ‹u₁.1 = r₁›, ← ‹u₂.1 = r₂›, h])
    have h_abel : ∀ a b : GL (Fin 2) (New.LocField v₀),
        a ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) u₁ u₂ 0} : Set _) →
        b ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) u₁ u₂ 0} : Set _) →
        a * b = b * a := by
      intro a b ha hb
      rw [Subgroup.mem_centralizer_iff] at ha hb
      have ha' := (ha _ rfl).symm
      have hb' := (hb _ rfl).symm
      have h01 (x : GL (Fin 2) (New.LocField v₀))
          (hx : x * upperMat (New.LocField v₀) u₁ u₂ 0 = upperMat (New.LocField v₀) u₁ u₂ 0 * x) :
          x.1 0 1 = 0 ∧ x.1 1 0 = 0 := by
        have e01 := congrArg (fun X : GL (Fin 2) (New.LocField v₀) =>
          (X : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) 0 1) hx
        have e10 := congrArg (fun X : GL (Fin 2) (New.LocField v₀) =>
          (X : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) 1 0) hx
        change (x.1 * (upperMat (New.LocField v₀) u₁ u₂ 0).1) 0 1 =
          ((upperMat (New.LocField v₀) u₁ u₂ 0).1 * x.1) 0 1 at e01
        change (x.1 * (upperMat (New.LocField v₀) u₁ u₂ 0).1) 1 0 =
          ((upperMat (New.LocField v₀) u₁ u₂ 0).1 * x.1) 1 0 at e10
        simp only [upperMat, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at e01 e10
        have hu : u₁.1 - u₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hune (Units.ext h))
        exact ⟨(mul_eq_zero.mp (by linear_combination -e01 : x.1 0 1 * (u₁.1 - u₂.1) = 0)).resolve_right hu,
          (mul_eq_zero.mp (by linear_combination e10 : x.1 1 0 * (u₁.1 - u₂.1) = 0)).resolve_right hu⟩
      obtain ⟨ha01, ha10⟩ := h01 a ha'
      obtain ⟨hb01, hb10⟩ := h01 b hb'
      apply Units.ext; refine Matrix.ext fun i j => ?_
      change (a.1 * b.1) i j = (b.1 * a.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha01, ha10, hb01, hb10, mul_comm]
    obtain ⟨c_P, hc_P⟩ := localGL2SplitOrbitalFn_conj v₀ (localGL2Depth0TestFn v₀ K₂ θ)
      (fun k hk g => localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk g)
      (upperMat (New.LocField v₀) u₁ u₂ 0) P h_abel
    rw [hc_P, localGL2SplitOrbitalFn_diag_eq_zero v₀ hdeg θ hune, mul_zero]
  · have h_abel : ∀ a b : GL (Fin 2) (New.LocField v₀),
        a ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) u u 1} : Set _) →
        b ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) u u 1} : Set _) →
        a * b = b * a := by
      intro a b ha hb
      rw [Subgroup.mem_centralizer_iff] at ha hb
      have hform (x : GL (Fin 2) (New.LocField v₀))
          (hx : x * upperMat (New.LocField v₀) u u 1 = upperMat (New.LocField v₀) u u 1 * x) :
          x.1 1 0 = 0 ∧ x.1 0 0 = x.1 1 1 := by
        have e00 := congrArg (fun X : GL (Fin 2) (New.LocField v₀) =>
          (X : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) 0 0) hx
        have e01 := congrArg (fun X : GL (Fin 2) (New.LocField v₀) =>
          (X : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) 0 1) hx
        change (x.1 * (upperMat (New.LocField v₀) u u 1).1) 0 0 =
          ((upperMat (New.LocField v₀) u u 1).1 * x.1) 0 0 at e00
        change (x.1 * (upperMat (New.LocField v₀) u u 1).1) 0 1 =
          ((upperMat (New.LocField v₀) u u 1).1 * x.1) 0 1 at e01
        simp only [upperMat, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
          mul_one, one_mul] at e00 e01
        exact ⟨by linear_combination -e00, by linear_combination e01⟩
      obtain ⟨ha10, ha00⟩ := hform a (ha _ rfl).symm
      obtain ⟨hb10, hb00⟩ := hform b (hb _ rfl).symm
      apply Units.ext; refine Matrix.ext fun i j => ?_
      change (a.1 * b.1) i j = (b.1 * a.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha10, ha00, hb10, hb00] <;> ring
    obtain ⟨c_P, hc_P⟩ := localGL2SplitOrbitalFn_conj v₀ (localGL2Depth0TestFn v₀ K₂ θ)
      (fun k hk g => localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk g)
      (upperMat (New.LocField v₀) u u 1) P h_abel
    rw [hc_P, localGL2SplitOrbitalFn_parab_eq_zero v₀ hdeg θ u, mul_zero]

end SplitVanish

section EllMatch

omit [NumberField.IsTotallyReal F] in
lemma mem_K_div_iff (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (k : (D.atFinPlace v₀)ˣ) :
    k ∈ Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀ ↔
      ∃ z ∈ Subgroup.center (D.atFinPlace v₀)ˣ, ∃ k₀ ∈ divOrderUnits D 𝒪 v₀, k = z * k₀ := by
  let Z := Subgroup.center (D.atFinPlace v₀)ˣ
  let O := divOrderUnits D 𝒪 v₀
  let H_prod : Subgroup (D.atFinPlace v₀)ˣ :=
    { carrier := {g | ∃ z ∈ Z, ∃ k₀ ∈ O, g = z * k₀}
      one_mem' := ⟨1, Z.one_mem, 1, O.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨z₁, hz₁, k₁, hk₁, rfl⟩ ⟨z₂, hz₂, k₂, hk₂, rfl⟩
        refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ * k₂, O.mul_mem hk₁ hk₂, ?_⟩
        calc z₁ * k₁ * (z₂ * k₂) = z₁ * (k₁ * z₂) * k₂ := by group
          _ = z₁ * (z₂ * k₁) * k₂ := by rw [← Subgroup.mem_center_iff.mp hz₂ k₁]
          _ = z₁ * z₂ * (k₁ * k₂) := by group
      inv_mem' := by
        rintro _ ⟨z, hz, k₀, hk₀, rfl⟩
        refine ⟨z⁻¹, Z.inv_mem hz, k₀⁻¹, O.inv_mem hk₀, ?_⟩
        calc (z * k₀)⁻¹ = k₀⁻¹ * z⁻¹ := mul_inv_rev z k₀
          _ = z⁻¹ * k₀⁻¹ := Subgroup.mem_center_iff.mp (Z.inv_mem hz) k₀⁻¹ }
  have hsup : Z ⊔ O ≤ H_prod := sup_le
    (fun z hz => ⟨z, hz, 1, O.one_mem, (mul_one z).symm⟩)
    (fun k₀ hk₀ => ⟨1, Z.one_mem, k₀, hk₀, (one_mul k₀).symm⟩)
  constructor
  · exact fun hk => hsup hk
  · rintro ⟨z, hz, k₀, hk₀, rfl⟩
    exact (Z ⊔ O).mul_mem ((le_sup_left : Z ≤ Z ⊔ O) hz) ((le_sup_right : O ≤ Z ⊔ O) hk₀)

omit [NumberField.IsTotallyReal F] in
lemma localDivDepth0TestFn_conj_K_div (D : QuatAlg F) (𝒪 : D.QuatOrder)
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
    (θ : K₂ˣ →* ℂˣ) {k : (D.atFinPlace v₀)ˣ}
    (hk : k ∈ Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀)
    (x : (D.atFinPlace v₀)ˣ) :
    localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ (k⁻¹ * x * k) =
      localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ x := by
  let _ := (instDivResField_nontrivial_domain D v₀ hram).1
  let _ := (instDivResField_nontrivial_domain D v₀ hram).2
  have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
  let _ := Fintype.ofFinite (DivResField D v₀ hram)
  let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
  let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
  let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
    RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
  let f_Div := localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ
  have hS_eq : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
    localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
  have h_ord (k₀ : (D.atFinPlace v₀)ˣ) (hk₀ : k₀ ∈ divOrderUnits D 𝒪 v₀)
      (y : (D.atFinPlace v₀)ˣ) : f_Div (k₀⁻¹ * y * k₀) = f_Div y := by
    by_cases hy : y ∈ divOrderUnits D 𝒪 v₀
    · have hky : k₀⁻¹ * y * k₀ ∈ divOrderUnits D 𝒪 v₀ :=
        (divOrderUnits D 𝒪 v₀).mul_mem
          ((divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).inv_mem hk₀) hy) hk₀
      simp only [f_Div, localDivDepth0TestFn, hky, hy, ↓reduceDIte]
      have hk_mul : divResQuotRingHom D v₀ hram ⟨k₀.inv, hS_eq ▸ hk₀.2⟩ *
          divResQuotRingHom D v₀ hram ⟨k₀.1, hS_eq ▸ hk₀.1⟩ = 1 := by
        rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext k₀.inv_val)
      have heq : e_res (divResQuotRingHom D v₀ hram ⟨(k₀⁻¹ * y * k₀).1, hS_eq ▸ hky.1⟩) =
          e_res (divResQuotRingHom D v₀ hram ⟨y.1, hS_eq ▸ hy.1⟩) := by
        have h1 : divResQuotRingHom D v₀ hram ⟨(k₀⁻¹ * y * k₀).1, hS_eq ▸ hky.1⟩ =
            divResQuotRingHom D v₀ hram ⟨k₀.inv, hS_eq ▸ hk₀.2⟩ *
              divResQuotRingHom D v₀ hram ⟨y.1, hS_eq ▸ hy.1⟩ *
              divResQuotRingHom D v₀ hram ⟨k₀.1, hS_eq ▸ hk₀.1⟩ := by
          rw [← map_mul, ← map_mul]; congr 1
        rw [h1, map_mul, map_mul]
        calc e_res (divResQuotRingHom D v₀ hram ⟨k₀.inv, hS_eq ▸ hk₀.2⟩) *
              e_res (divResQuotRingHom D v₀ hram ⟨y.1, hS_eq ▸ hy.1⟩) *
              e_res (divResQuotRingHom D v₀ hram ⟨k₀.1, hS_eq ▸ hk₀.1⟩)
            = (e_res (divResQuotRingHom D v₀ hram ⟨k₀.inv, hS_eq ▸ hk₀.2⟩) *
                e_res (divResQuotRingHom D v₀ hram ⟨k₀.1, hS_eq ▸ hk₀.1⟩)) *
                e_res (divResQuotRingHom D v₀ hram ⟨y.1, hS_eq ▸ hy.1⟩) := by ring
          _ = e_res (divResQuotRingHom D v₀ hram ⟨y.1, hS_eq ▸ hy.1⟩) := by
              rw [← map_mul, hk_mul, map_one, one_mul]
      congr 3; exact Units.ext heq
    · have hnky : k₀⁻¹ * y * k₀ ∉ divOrderUnits D 𝒪 v₀ := fun h => by
        have h1 : k₀ * (k₀⁻¹ * y * k₀) * k₀⁻¹ ∈ divOrderUnits D 𝒪 v₀ :=
          (divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).mul_mem hk₀ h)
            ((divOrderUnits D 𝒪 v₀).inv_mem hk₀)
        exact hy (by simpa [mul_assoc] using h1)
      simp only [f_Div, localDivDepth0TestFn, hy, hnky, ↓reduceDIte]
  obtain ⟨z, hz, k₀, hk₀, rfl⟩ := (mem_K_div_iff D 𝒪 v₀ k).mp hk
  have heq : (z * k₀)⁻¹ * x * (z * k₀) = k₀⁻¹ * x * k₀ := by
    calc (z * k₀)⁻¹ * x * (z * k₀) = k₀⁻¹ * (z⁻¹ * (x * z)) * k₀ := by group
      _ = k₀⁻¹ * (z⁻¹ * (z * x)) * k₀ := by rw [← Subgroup.mem_center_iff.mp hz x]
      _ = k₀⁻¹ * x * k₀ := by group
  rw [heq]
  exact h_ord k₀ hk₀ x

end EllMatch

end Lib.HilbertGalois.LCO
