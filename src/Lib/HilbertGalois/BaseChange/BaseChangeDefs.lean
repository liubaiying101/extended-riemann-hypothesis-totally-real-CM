module

public import Lib.ClassField.Places.Ideles
public import Lib.HilbertGalois.Interface.QuaternionJL
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shared definitions for quaternionic cyclic base change and wild `ℓ`-ordinarity

Re-exports `BaseChangeQuatDefs` and provides:
* `DefiniteQuatFormsChar`: definite algebraic quaternionic modular forms with fixed central
  character `ω : (New.𝔸f F)ˣ →* ℂˣ`;
* Explicit local level subgroups `locGamma0`, `locK1`, `locPrincipalCong`, `IsLocalLevelAt`;
* Purely algebraic discrete orbital sums `localOrbitalSum` and `localTwistedOrbitalSum`;
* `QuatOrdinaryData` and `localUnitChar`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section FormsAndLevels

variable {F : Type*} [Field F] [NumberField F]

/-- Definite quaternionic forms of parallel weight `k`, level `K`, and central character `ω`. -/
def DefiniteQuatFormsChar [NumberField.IsTotallyReal F] (D : QuatAlg F) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (ω : (New.𝔸f F)ˣ →* ℂˣ) :
    Submodule ℂ (DefiniteQuatFn D (QuatWeight.parallel k)) where
  carrier := {f | f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K ∧
    ∀ (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic),
      f (g * D.scalarAdelic z) = (ω z : ℂ) • f g}
  add_mem' h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun z g ↦ by
    simp [h₁.2 z g, h₂.2 z g, smul_add]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ by simp⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun z g ↦ by
    simp [hf.2 z g, smul_comm c]⟩

private lemma locInt_val_le_one {v : New.FinPlace F} (x : New.LocInt v) :
    Valued.v (algebraMap (New.LocInt v) (New.LocField v) x) ≤ 1 :=
  New.mem_LocInt.mp x.prop

/-- Local subgroup `Γ₀(v^r) ≤ GL₂(F_v)`: integral matrices with `(1, 0) ∈ v^r`. -/
def locGamma0 (v : New.FinPlace F) (r : ℕ) : Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {g | ∃ M : GL (Fin 2) (New.LocInt v),
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M = g ∧
    Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField v)) 1 0) ≤ WithZero.exp (-(r : ℤ))}
  one_mem' := ⟨1, map_one _, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨Ma, rfl, ha⟩ ⟨Mb, rfl, hb⟩
    refine ⟨Ma * Mb, map_mul _ _ _, ?_⟩
    have h11a : Valued.v (((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
        GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) 1 1) ≤ 1 :=
      locInt_val_le_one (Ma.val 1 1)
    have h00b : Valued.v (((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb :
        GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) 0 0) ≤ 1 :=
      locInt_val_le_one (Mb.val 0 0)
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' h00b).trans ha
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' h11a).trans hb
  inv_mem' {a} := by
    rintro ⟨Ma, rfl, ha⟩
    refine ⟨Ma⁻¹, map_inv _ _, ?_⟩
    have hdet : Valued.v ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
        GL (Fin 2) (New.LocField v)).val.det) = 1 := by
      have h1 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) Ma.val.det) ≤ 1 :=
        locInt_val_le_one Ma.val.det
      have h2 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (Ma⁻¹).val.det) ≤ 1 :=
        locInt_val_le_one (Ma⁻¹).val.det
      have hmul : algebraMap (New.LocInt v) (New.LocField v) Ma.val.det *
          algebraMap (New.LocInt v) (New.LocField v) (Ma⁻¹).val.det = 1 := by
        rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.det_one, map_one]
      have hdet_eq : (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
          GL (Fin 2) (New.LocField v)).val.det = algebraMap (New.LocInt v) (New.LocField v) Ma.val.det := by
        simp [Matrix.det_fin_two]
      rw [hdet_eq]
      refine le_antisymm h1 ?_
      by_contra hlt; push Not at hlt
      have : Valued.v (1 : New.LocField v) < 1 := by
        rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2
      simp at this
    have hinv10 : ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma)⁻¹ :
        GL (Fin 2) (New.LocField v)).val 1 0 =
        -((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
          GL (Fin 2) (New.LocField v)).val.det)⁻¹ *
          ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
            GL (Fin 2) (New.LocField v)).val 1 0) := by
      rw [Matrix.coe_units_inv, Matrix.inv_def]
      simp [Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv10, Valuation.map_mul, Valuation.map_neg, map_inv₀, hdet, inv_one, one_mul]
    exact ha

/-- Local subgroup `K₁(v^r) ≤ GL₂(F_v)`: matrices in `Γ₀(v^r)` with `(1, 1) - 1 ∈ v^r`. -/
def locK1 (v : New.FinPlace F) (r : ℕ) : Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {g | g ∈ locGamma0 v r ∧
    Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField v)) 1 1 - 1) ≤ WithZero.exp (-(r : ℤ))}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    rcases ha.1 with ⟨Ma, rfl, ha10⟩
    rcases hb.1 with ⟨Mb, rfl, hb10⟩
    have hb01 : Valued.v (((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb :
        GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) 0 1) ≤ 1 :=
      locInt_val_le_one (Mb.val 0 1)
    have ha11 : Valued.v (((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
        GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) 1 1) ≤ 1 :=
      locInt_val_le_one (Ma.val 1 1)
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    set A := (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
      GL (Fin 2) (New.LocField v)).val
    set B := (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb :
      GL (Fin 2) (New.LocField v)).val
    have hsplit : A 1 0 * B 0 1 + A 1 1 * B 1 1 - 1 =
        A 1 0 * B 0 1 + (A 1 1 * (B 1 1 - 1) + (A 1 1 - 1)) := by ring
    rw [hsplit]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (le_trans (Valuation.map_add _ _ _) (max_le ?_ ha.2)))
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' hb01).trans ha10
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' ha11).trans hb.2
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, ?_⟩
    rcases ha.1 with ⟨Ma, rfl, ha10⟩
    set g := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma
    have hinv_mem : g⁻¹ ∈ locGamma0 v r := inv_mem ⟨Ma, rfl, ha10⟩
    rcases hinv_mem with ⟨Mi, hMi, hi10⟩
    have hg01 : Valued.v (g.val 0 1) ≤ 1 := locInt_val_le_one (Ma.val 0 1)
    have hi11 : Valued.v ((g⁻¹).val 1 1) ≤ 1 := by
      rw [← hMi]; exact locInt_val_le_one (Mi.val 1 1)
    have hprod : ((g⁻¹ * g : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) 1 1 = 1 := by
      rw [inv_mul_cancel]; rfl
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at hprod
    have hsub : (g⁻¹).val 1 1 - 1 = -((g⁻¹).val 1 0 * g.val 0 1) - (g⁻¹).val 1 1 * (g.val 1 1 - 1) := by
      linear_combination hprod
    rw [hsub]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul]; exact (mul_le_of_le_one_right' hg01).trans hi10
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' hi11).trans ha.2

/-- Local principal congruence subgroup `1 + v^r M₂(𝓞_v) ≤ GL₂(F_v)`. -/
def locPrincipalCong (v : New.FinPlace F) (r : ℕ) : Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {g | ∃ M : GL (Fin 2) (New.LocInt v),
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M = g ∧
    ∀ i j : Fin 2, Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j -
      (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) ≤ WithZero.exp (-(r : ℤ))}
  one_mem' := ⟨1, map_one _, fun i j ↦ by simp⟩
  mul_mem' {a b} := by
    rintro ⟨Ma, rfl, ha⟩ ⟨Mb, rfl, hb⟩
    refine ⟨Ma * Mb, map_mul _ _ _, fun i j ↦ ?_⟩
    set A := (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma :
      GL (Fin 2) (New.LocField v)).val
    set B := (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Mb :
      GL (Fin 2) (New.LocField v)).val
    have hA_le : ∀ r c, Valued.v (A r c) ≤ 1 := fun r c ↦ locInt_val_le_one (Ma.val r c)
    have h_eq : (A * B) i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j =
        (∑ k : Fin 2, A i k * (B k j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) k j)) +
          (A i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Units.val_mul, h_eq]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (ha i j))
    rw [Fin.sum_univ_two]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;>
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hA_le _ _)).trans (hb _ _)
  inv_mem' {a} := by
    rintro ⟨Ma, rfl, ha⟩
    refine ⟨Ma⁻¹, map_inv _ _, fun i j ↦ ?_⟩
    set g := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma
    have hMi_le : ∀ r c, Valued.v ((g⁻¹).val r c) ≤ 1 := fun r c ↦ by
      have h1 : g⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) Ma⁻¹ :=
        (map_inv _ Ma).symm
      rw [h1]; exact locInt_val_le_one ((Ma⁻¹).val r c)
    have hmul : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h_eq : (g⁻¹).val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j =
        -(∑ k : Fin 2, (g⁻¹).val i k * (g.val k j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) k j)) := by
      have hij := congrFun (congrFun hmul i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hij ⊢
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linear_combination hij
    rw [h_eq, Valuation.map_neg, Fin.sum_univ_two]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;>
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hMi_le _ _)).trans (ha _ _)

/-- Predicate saying `K ≤ Dˣ(𝔸_F^f)` has exact `v`-component `L_v ≤ GL₂(F_v)` under `φ_v`. -/
def IsLocalLevelAt (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (L_v : Subgroup (GL (Fin 2) (New.LocField v))) : Prop :=
  (∀ g ∈ L_v, D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom g) ∈ K) ∧
  (∀ k ∈ K, Units.map φ_v.toMonoidHom (D.evalAt v k) ∈ L_v)

/-- Central scalar subgroup `Z_v ≤ GL₂(F_v)`. -/
def locCenter (v : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v)) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).range

/-- Centralizer of `γ ∈ GL₂(F_v)`. -/
def locCentralizer {v : New.FinPlace F} (γ : GL (Fin 2) (New.LocField v)) :
    Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {h | h⁻¹ * γ * h = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * γ * (a * b) = γ
    calc (a * b)⁻¹ * γ * (a * b) = b⁻¹ * (a⁻¹ * γ * a) * b := by group
      _ = b⁻¹ * γ * b := by rw [ha]
      _ = γ := hb
  inv_mem' {a} ha := by
    change a⁻¹⁻¹ * γ * a⁻¹ = γ
    rw [inv_inv]
    calc a * γ * a⁻¹ = a * (a⁻¹ * γ * a) * a⁻¹ := by rw [ha]
      _ = γ := by group

/-- `σ`-twisted centralizer `{h ∈ GL₂(L_w) | h⁻¹ δ σ(h) = δ}`. -/
def locTwistedCentralizer {L : Type*} [Field L] [NumberField L] {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (δ : GL (Fin 2) (New.LocField w)) :
    Subgroup (GL (Fin 2) (New.LocField w)) where
  carrier := {h | h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = δ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (a * b) = δ
    rw [map_mul]
    calc (a * b)⁻¹ * δ * (Matrix.GeneralLinearGroup.map σ_loc a *
          Matrix.GeneralLinearGroup.map σ_loc b)
        = b⁻¹ * (a⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc a) *
            Matrix.GeneralLinearGroup.map σ_loc b := by group
      _ = b⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc b := by rw [ha]
      _ = δ := hb
  inv_mem' {a} ha := by
    change a⁻¹⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc a⁻¹ = δ
    rw [inv_inv, map_inv]
    calc a * δ * (Matrix.GeneralLinearGroup.map σ_loc a)⁻¹
        = a * (a⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc a) *
            (Matrix.GeneralLinearGroup.map σ_loc a)⁻¹ := by rw [ha]
      _ = δ := by group

/-- Purely algebraic discrete orbital sum over `H \ GL₂(F_v) / (Z_v ⊔ K_v)` with reference
compact subgroup `T₀ ≤ H`. -/
def localOrbitalSum {v : New.FinPlace F} (H T₀ K : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ : GL (Fin 2) (New.LocField v) → ℂ) (γ : GL (Fin 2) (New.LocField v)) : ℂ :=
  ∑ᶠ x : DoubleCoset.Quotient H ((locCenter v ⊔ K : Subgroup _) : Set _),
    let S_x := H ⊓ (ConjAct.toConjAct x.out • (locCenter v ⊔ K))
    ((T₀.relIndex S_x : ℂ)⁻¹ * (S_x.relIndex T₀ : ℂ)) * φ (x.out⁻¹ * γ * x.out)

/-- Purely algebraic discrete twisted orbital sum over `H_δ \ GL₂(L_w) / (Z_w ⊔ K_w)`. -/
def localTwistedOrbitalSum {L : Type*} [Field L] [NumberField L] {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w)
    (H T₀ K : Subgroup (GL (Fin 2) (New.LocField w)))
    (Φ : GL (Fin 2) (New.LocField w) → ℂ) (δ : GL (Fin 2) (New.LocField w)) : ℂ :=
  ∑ᶠ x : DoubleCoset.Quotient H ((locCenter w ⊔ K : Subgroup _) : Set _),
    let S_x := H ⊓ (ConjAct.toConjAct x.out • (locCenter w ⊔ K))
    ((T₀.relIndex S_x : ℂ)⁻¹ * (S_x.relIndex T₀ : ℂ)) *
      Φ (x.out⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc x.out)

/-- Bundled definite quaternionic `ℓ`-ordinary eigenform datum over an even-degree totally real
field `F` at a place `v ∣ ℓ`, preserved by cyclic prime-degree base change. -/
structure QuatOrdinaryData (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℕ) (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] (ι : O' →+* ℂ)
    (v : New.FinPlace F) where
  D : QuatAlg F
  D_def : D.IsDefiniteQuat
  𝒪 : D.QuatOrder
  φ : ∀ u : New.FinPlace F,
    D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)
  localOrder_at_v : ∀ x : D.atFinPlace v,
    x ∈ D.localOrder 𝒪 v ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
        M.map (algebraMap (New.LocInt v) (New.LocField v)) = φ v x
  K : Subgroup D.QuatAdelic
  K_open : IsOpen (K : Set D.QuatAdelic)
  K_le : K ≤ D.adelicOrderUnits 𝒪
  S : Finset (New.FinPlace F)
  v_mem_S : v ∈ S
  maxCompact_off : ∀ u : New.FinPlace F, u ∉ S → IsMaximalCompactAt D K u (φ u)
  r_v : ℕ
  r_v_pos : 0 < r_v
  level_at_v : IsLocalLevelAt D K v (φ v) (locK1 v r_v)
  ω : (New.𝔸f F)ˣ →* ℂˣ
  ω_open : IsOpen (ω.ker : Set (New.𝔸f F)ˣ)
  ω_principal : ∀ z : Fˣ,
    (ω (New.principalIdele z) : ℂ) = (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2)
  ω_unit_vals_O' : ∀ u : (New.LocInt v)ˣ,
    ∃ c : O'ˣ, ι (c : O') = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u))
  ω_unif_val_O' : ∃ c : O'ˣ,
    (ω (New.locIdele v (New.uniformizer v)) : ℂ) = ι (c : O') * (v.q : ℂ) ^ (k - 2)
  f_D : DefiniteQuatFn D (QuatWeight.parallel k)
  f_D_mem : f_D ∈ DefiniteQuatFormsChar D k K ω
  f_D_ne : f_D ≠ 0
  a_T : New.FinPlace F → ℂ
  a_S : New.FinPlace F → ℂ
  heckeT_off : ∀ u : New.FinPlace F, u ∉ S →
    quatHeckeT D u (φ u) K f_D = a_T u • f_D
  heckeS_off : ∀ u : New.FinPlace F, u ∉ S →
    quatRightTranslate (D.diagAtPlace u (φ u) (New.uniformizer u) (New.uniformizer u)) f_D =
      a_S u • f_D
  a_S_eq_ω : ∀ u : New.FinPlace F, u ∉ S →
    a_S u = (ω (New.locIdele u (New.uniformizer u)) : ℂ)
  α_v : O'
  α_v_unit : IsUnit α_v
  heckeU_v : quatHeckeU D v (φ v) K f_D = ι α_v • f_D

/-- Local restriction of the central character `ω` to `𝓞_vˣ`. -/
def localUnitChar {F : Type*} [Field F] [NumberField F] (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (v : New.FinPlace F) : (New.LocInt v)ˣ →* ℂˣ :=
  ω.comp ((New.locIdele v).comp (Units.map (New.LocInt v).subtype.toMonoidHom))

end FormsAndLevels

end Lib.HilbertGalois.BaseChange
