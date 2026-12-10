module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Flat Base-Change `hfrac` Descent & `FormalRingQ0Lat` Tensor Injectivity (`FlatBaseChange`)

1. `hfrac_of_localization_surj`, `hfrac_of_flat_baseChange`: descent of `hfrac` along flat base
   change (including localizations and field extensions `O' ↪ K`).
2. `flat_of_isDomain_to_field`: any injective `ι : O' →+* K` (`O'` domain, `K` field) is flat.
3. `formalRingQ0Lat_tensor_injective`: `K ⊗[O'] FormalRingQ0Lat ... O' →+* FormalRingQ0Lat ... K`
   is injective for any domain `O'`, field `K`, and injective `O' →+* K` (`K = FractionRing O'` or `ℂ`).
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField TensorProduct
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section FlatBaseChangeDescent

/-- Descent of `hfrac` from a localization `Localization S →+* Localization (S.map ψ)`. -/
theorem hfrac_of_localization_surj {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (ψ : A →+* B) (S : Submonoid A) (hS : S ≤ A⁰) (b : B)
    (hloc : ∃ (a d : Localization S), d ≠ 0 ∧
      IsLocalization.map (Localization (S.map ψ)) ψ S.le_comap_map d *
          algebraMap B (Localization (S.map ψ)) b =
        IsLocalization.map (Localization (S.map ψ)) ψ S.le_comap_map a) :
    ∃ a₀ b₀ : A, b₀ ≠ 0 ∧ ψ b₀ * b = ψ a₀ := by
  let L_A := Localization S
  let L_B := Localization (S.map ψ)
  let ψ_loc : L_A →+* L_B := IsLocalization.map L_B ψ S.le_comap_map
  obtain ⟨a, d, hd0, hba⟩ := hloc
  obtain ⟨⟨a₁, s₁⟩, ha_eq⟩ := IsLocalization.surj S a
  obtain ⟨⟨d₁, s₂⟩, hd_eq⟩ := IsLocalization.surj S d
  have hs₂_ne : s₂.1 ≠ 0 := nonZeroDivisors.ne_zero (hS s₂.2)
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    apply hd0
    have hmul : d * algebraMap A L_A s₂.1 = 0 := by rw [hd_eq, h0, map_zero]
    have hmul' := mul_eq_zero.mp hmul
    rcases hmul' with hd | hs
    · exact hd
    · exact absurd ((IsLocalization.injective L_A hS) (hs.trans (map_zero _).symm)) hs₂_ne
  have heq_loc : algebraMap B L_B (ψ (d₁ * s₁.1) * b) =
      algebraMap B L_B (ψ (a₁ * s₂.1)) := by
    have h_s12 : ψ_loc (algebraMap A L_A s₁.1) = algebraMap B L_B (ψ s₁.1) :=
      IsLocalization.map_eq _ _
    have h_s22 : ψ_loc (algebraMap A L_A s₂.1) = algebraMap B L_B (ψ s₂.1) :=
      IsLocalization.map_eq _ _
    have h_a : ψ_loc a * algebraMap B L_B (ψ s₁.1) = algebraMap B L_B (ψ a₁) := by
      rw [← h_s12, ← map_mul, ha_eq, IsLocalization.map_eq]
    have h_d : ψ_loc d * algebraMap B L_B (ψ s₂.1) = algebraMap B L_B (ψ d₁) := by
      rw [← h_s22, ← map_mul, hd_eq, IsLocalization.map_eq]
    calc algebraMap B L_B (ψ (d₁ * s₁.1) * b)
        = (algebraMap B L_B (ψ d₁) * algebraMap B L_B (ψ s₁.1)) * algebraMap B L_B b := by simp only [map_mul]
      _ = ((ψ_loc d * algebraMap B L_B (ψ s₂.1)) * algebraMap B L_B (ψ s₁.1)) * algebraMap B L_B b := by rw [← h_d]
      _ = (ψ_loc d * algebraMap B L_B b) * (algebraMap B L_B (ψ s₁.1) * algebraMap B L_B (ψ s₂.1)) := by ring
      _ = ψ_loc a * (algebraMap B L_B (ψ s₁.1) * algebraMap B L_B (ψ s₂.1)) := by rw [hba]
      _ = (ψ_loc a * algebraMap B L_B (ψ s₁.1)) * algebraMap B L_B (ψ s₂.1) := by ring
      _ = algebraMap B L_B (ψ a₁) * algebraMap B L_B (ψ s₂.1) := by rw [h_a]
      _ = algebraMap B L_B (ψ (a₁ * s₂.1)) := by simp only [map_mul]
  obtain ⟨⟨_, ⟨t, ht, rfl⟩⟩, hmul0⟩ :=
    IsLocalization.eq_iff_exists (S.map ψ) L_B |>.mp heq_loc
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero (hS ht)
  refine ⟨t * (a₁ * s₂.1), t * (d₁ * s₁.1),
    mul_ne_zero ht0 (mul_ne_zero hd₁_ne (nonZeroDivisors.ne_zero (hS s₁.2))), ?_⟩
  rw [map_mul, map_mul, mul_assoc, ← sub_eq_zero]
  simpa [mul_sub, sub_eq_zero, mul_comm, mul_left_comm, mul_assoc] using hmul0

/-- **Flat base-change descent of `hfrac`:** if `ψ : A →+* B` is injective, `fA : A →+* A'`
is flat, `fB.comp ψ = ψ'.comp fA`, and `A' ⊗[A] B →+* B'` is injective, then any element `b : B`
whose image `fB b` lies in `Frac(ψ'(A'))` inside `B'` already lies in `Frac(ψ(A))` inside `B`. -/
theorem hfrac_of_flat_baseChange {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B']
    (ψ : A →+* B) (fA : A →+* A') (fB : B →+* B') (ψ' : A' →+* B')
    (hinj : Function.Injective ψ)
    (hcomm : fB.comp ψ = ψ'.comp fA) (hflat : fA.Flat)
    (htens :
      letI : Algebra A A' := fA.toAlgebra
      letI : Algebra A B := ψ.toAlgebra
      letI : Algebra A B' := (fB.comp ψ).toAlgebra
      Function.Injective (Algebra.TensorProduct.lift
        ({ toRingHom := ψ', commutes' a := (RingHom.congr_fun hcomm a).symm } : A' →ₐ[A] B')
        ({ toRingHom := fB, commutes' _ := rfl } : B →ₐ[A] B')
        fun _ _ ↦ mul_comm _ _))
    (b : B) (hb' : ∃ a' d' : A', d' ≠ 0 ∧ ψ' d' * fB b = ψ' a') :
    ∃ a d : A, d ≠ 0 ∧ ψ d * b = ψ a := by
  by_contra hno
  push Not at hno
  let _ : Algebra A A' := fA.toAlgebra
  let _ : Algebra A B := ψ.toAlgebra
  let _ : Algebra A B' := (fB.comp ψ).toAlgebra
  have : Module.Flat A A' := RingHom.flat_algebraMap_iff.mp hflat
  let g : A × A →ₗ[A] B :=
    { toFun p := ψ p.2 * b - ψ p.1
      map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' r p := by
        change ψ (r * p.2) * b - ψ (r * p.1) = algebraMap A B r * (ψ p.2 * b - ψ p.1)
        rw [map_mul, map_mul]; change ψ r * ψ p.2 * b - ψ r * ψ p.1 = ψ r * (ψ p.2 * b - ψ p.1)
        ring }
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ hp
    have h0 : g (p₁.1 - p₂.1, p₁.2 - p₂.2) = 0 := by
      dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk] at hp ⊢
      rw [map_sub, map_sub]
      linear_combination hp
    have hd_eq : p₁.2 = p₂.2 := by
      by_contra hne
      exact hno (p₁.1 - p₂.1) (p₁.2 - p₂.2) (sub_ne_zero.mpr hne)
        (sub_eq_zero.mp h0)
    have ha_eq : p₁.1 = p₂.1 := hinj <| sub_eq_zero.mp <| by
      have h0' := h0
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hd_eq, sub_self, map_zero, zero_mul,
        zero_sub, neg_eq_zero] at h0'
      rwa [map_sub] at h0'
    exact Prod.ext ha_eq hd_eq
  have hl_inj : Function.Injective (g.lTensor A') :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg_inj
  let m : A' ⊗[A] B →ₐ[A] B' :=
    Algebra.TensorProduct.lift
      ({ toRingHom := ψ', commutes' a := (RingHom.congr_fun hcomm a).symm } : A' →ₐ[A] B')
      ({ toRingHom := fB, commutes' _ := rfl } : B →ₐ[A] B')
      fun _ _ ↦ mul_comm _ _
  have hm_inj : Function.Injective m := htens
  obtain ⟨a', d', hd'0, hba'⟩ := hb'
  let x : A' ⊗[A] (A × A) := a' ⊗ₜ[A] (1, 0) + d' ⊗ₜ[A] (0, 1)
  have hmx : m (g.lTensor A' x) = 0 := by
    have hg10 : g (1, 0) = -1 := by simp [g]
    have hg01 : g (0, 1) = b := by simp [g]
    simp only [x, map_add, LinearMap.lTensor_tmul, hg10, hg01, m]
    change ψ' a' * fB (-1) + ψ' d' * fB b = 0
    rw [map_neg, map_one, mul_neg, mul_one, hba', neg_add_cancel]
  have hx0 : x = 0 := hl_inj (hm_inj (hmx.trans (map_zero _).symm))
  let proj₂ : A' ⊗[A] (A × A) →ₗ[A] A' :=
    TensorProduct.lift
      { toFun a' :=
          { toFun p := a' * fA p.2
            map_add' p q := by simp only [Prod.snd_add, map_add, mul_add]
            map_smul' r p := by
              change a' * fA (r * p.2) = r • (a' * fA p.2)
              rw [map_mul, Algebra.smul_def, show algebraMap A A' r = fA r from rfl]; ring }
        map_add' _ _ := by apply LinearMap.ext; intro p; simp [add_mul]
        map_smul' r a' := by
          apply LinearMap.ext; intro p
          change (algebraMap A A' r * a') * fA p.2 = algebraMap A A' r * (a' * fA p.2)
          ring }
  have hproj : proj₂ x = d' := by simp [x, proj₂, map_zero]
  have hd_zero : d' = 0 := by rw [← hproj, hx0, map_zero]
  exact hd'0 hd_zero

/-- Any injective ring homomorphism `ι : O' →+* K` from a domain `O'` into a field `K` is flat. -/
theorem flat_of_isDomain_to_field {O' K : Type*} [CommRing O'] [IsDomain O'] [Field K]
    (ι : O' →+* K) (hι : Function.Injective ι) : ι.Flat := by
  let K' := FractionRing O'
  let g : K' →+* K := IsFractionRing.lift hι
  have hcomp : ι = g.comp (algebraMap O' K') :=
    RingHom.ext fun o ↦ (IsFractionRing.lift_algebraMap hι o).symm
  rw [hcomp]
  let _ : Algebra K' K := g.toAlgebra
  have hg_flat : g.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hloc_flat : (algebraMap O' K').Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat K' O'⁰)
  exact hloc_flat.comp hg_flat

end FlatBaseChangeDescent

section FormalRingQ0LatBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma constHom_mul_coeff_lat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (c : R)
    (y : FormalRingQ0Lat L M_hi hL U hU hUL R) (ν : PosSupport M_hi) :
    (FormalRingQ0Lat.constHom R c * y).1.1.coeff ν = c * y.1.1.coeff ν := by
  classical
  change ∑ p ∈ posPairs M_hi ν,
    (FormalQSeries.constHom c : FormalQSeries F M_hi R).coeff p.1 * y.1.1.coeff p.2 =
      c * y.1.1.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M_hi, ν)]
  · change (if PosSupport.zero M_hi = PosSupport.zero M_hi then c else 0) * y.1.1.coeff ν =
      c * y.1.1.coeff ν
    simp
  · intro p hp hne
    have hsum : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
    have hp1 : p.1 ≠ PosSupport.zero M_hi := fun hp1 ↦ hne <| Prod.ext hp1 (Subtype.ext <| by
      change p.2.1 = ν.1; rw [← hsum, hp1]; simp [PosSupport.zero])
    change (if p.1 = PosSupport.zero M_hi then c else 0) * y.1.1.coeff p.2 = 0
    rw [ite_eq_right hp1, zero_mul]
  · intro hmt
    exact absurd (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)) hmt

private def coeffAddHom_lat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (ν : PosSupport M_hi) :
    FormalRingQ0Lat L M_hi hL U hU hUL R →+ R where
  toFun x := x.1.1.coeff ν
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical tensor base-change algebra map `K ⊗[O'] FormalRingQ0Lat ... O' →ₐ[O'] FormalRingQ0Lat ... K`. -/
def formalRingQ0LatTensorMap
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O' K : Type} [CommRing O'] [Field K] (ι : O' →+* K) :
    let T := FormalRingQ0Lat L M_hi hL U hU hUL O'
    let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K
    letI : Algebra O' K := ι.toAlgebra
    letI : Algebra O' T := (FormalRingQ0Lat.constHom O').toAlgebra
    letI : Algebra O' T_K := ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
    K ⊗[O'] T →ₐ[O'] T_K :=
  letI : Algebra O' K := ι.toAlgebra
  letI : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL O') := (FormalRingQ0Lat.constHom O').toAlgebra
  letI : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL K) :=
    ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
  Algebra.TensorProduct.lift
    ({ toRingHom := FormalRingQ0Lat.constHom K, commutes' _ := rfl } :
      K →ₐ[O'] FormalRingQ0Lat L M_hi hL U hU hUL K)
    ({ toRingHom := formalRingQ0LatMap L M_hi hL U hU hUL ι, commutes' o := by
        classical
        refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
        change ι (if ν = PosSupport.zero M_hi then o else 0) =
          if ν = PosSupport.zero M_hi then ι o else 0
        split_ifs <;> simp } :
      FormalRingQ0Lat L M_hi hL U hU hUL O' →ₐ[O'] FormalRingQ0Lat L M_hi hL U hU hUL K)
    fun _ _ ↦ mul_comm _ _

theorem formalRingQ0LatTensorMap_tmul
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O' K : Type} [CommRing O'] [Field K] (ι : O' →+* K)
    (k : K) (t : FormalRingQ0Lat L M_hi hL U hU hUL O') :
    letI : Algebra O' K := ι.toAlgebra
    letI : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL O') :=
      (FormalRingQ0Lat.constHom O').toAlgebra
    letI : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL K) :=
      ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
    formalRingQ0LatTensorMap (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL)
        ι (k ⊗ₜ[O'] t) =
      FormalRingQ0Lat.constHom K k * formalRingQ0LatMap L M_hi hL U hU hUL ι t := by
  let _ : Algebra O' K := ι.toAlgebra
  let _ : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL O') :=
    (FormalRingQ0Lat.constHom O').toAlgebra
  let _ : Algebra O' (FormalRingQ0Lat L M_hi hL U hU hUL K) :=
    ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
  dsimp only [formalRingQ0LatTensorMap]
  erw [Algebra.TensorProduct.lift_tmul]
  rfl

/-- Base-change injectivity `K ⊗[O'] FormalRingQ0Lat ... O' →+* FormalRingQ0Lat ... K` for any
domain `O'`, field `K`, and injective ring hom `ι : O' →+* K` (`K = FractionRing O'` or `ℂ`). -/
theorem formalRingQ0Lat_tensor_injective
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O' K : Type} [CommRing O'] [IsDomain O'] [Field K]
    (ι : O' →+* K) (hι : Function.Injective ι) :
    let T := FormalRingQ0Lat L M_hi hL U hU hUL O'
    let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K
    letI : Algebra O' K := ι.toAlgebra
    letI : Algebra O' T := (FormalRingQ0Lat.constHom O').toAlgebra
    letI : Algebra O' T_K := ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
    Function.Injective (formalRingQ0LatTensorMap (L := L) (M_hi := M_hi) (hL := hL)
      (U := U) (hU := hU) (hUL := hUL) ι) := by
  classical
  intro T T_K
  let _ : Algebra O' K := ι.toAlgebra
  let _ : Algebra O' T := (FormalRingQ0Lat.constHom O').toAlgebra
  let _ : Algebra O' T_K := ((FormalRingQ0Lat.constHom K).comp ι).toAlgebra
  let m : K ⊗[O'] T →+* T_K := (formalRingQ0LatTensorMap (L := L) (M_hi := M_hi) (hL := hL)
    (U := U) (hU := hU) (hUL := hUL) ι).toRingHom
  let K' := FractionRing O'
  let g : K' →+* K := IsFractionRing.lift hι
  let _ : Algebra K' K := g.toAlgebra
  let b := Module.Basis.ofVectorSpace K' K
  intro a₁ a₂ ha
  have ha' : m a₁ = m a₂ := ha
  suffices hzero : ∀ z : K ⊗[O'] T, m z = 0 → z = 0 from
    sub_eq_zero.mp (hzero (a₁ - a₂) (by rw [map_sub, ha', sub_self]))
  intro z hz
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  let B₀ : Finset (Module.Basis.ofVectorSpaceIndex K' K) :=
    s.biUnion fun p ↦ (b.repr p.1).support
  choose num den hden_mem hdiv using fun (q : (↥s) × (↥B₀)) ↦
    IsFractionRing.div_surjective (A := O') (b.repr q.1.1.1 q.2.1)
  let D : O' := ∏ q : (↥s) × (↥B₀), den q
  have hD_ne : D ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.prod_mem O'⁰ fun q _ ↦ hden_mem q)
  have hιD_ne : ι D ≠ 0 := (map_ne_zero_iff ι hι).mpr hD_ne
  let cO (p : s) (i : B₀) : O' := num (p, i) * ∏ q ∈ Finset.univ.erase (p, i), den q
  have hcO_eq (p : s) (i : B₀) :
      algebraMap O' K' (cO p i) = algebraMap O' K' D * b.repr p.1.1 i.1 := by
    dsimp only [cO, D]
    rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ (den q : O')) (Finset.mem_univ (p, i)),
      ← hdiv (p, i), map_mul, map_mul]
    have hden0 : algebraMap O' K' (den (p, i)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem (p, i))
    field_simp [hden0]
  let t' (i : B₀) : T := ∑ p ∈ s.attach, FormalRingQ0Lat.constHom O' (cO p i) * p.1.2
  have hz_eq : ∑ p ∈ s, p.1 ⊗ₜ[O'] p.2 =
      ∑ i : B₀, ((ι D)⁻¹ * b i.1) ⊗ₜ[O'] t' i := by
    have hpt (p : s) : p.1.1 = ∑ i : B₀, ((ι D)⁻¹ * b i.1) * ι (cO p i) := by
      have hrep : p.1.1 = ∑ i ∈ (b.repr p.1.1).support, (b.repr p.1.1 i) • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr p.1.1).symm
      have hsub : (b.repr p.1.1).support ⊆ B₀ :=
        Finset.subset_biUnion_of_mem (fun q : K × T ↦ (b.repr q.1).support) p.2
      rw [hrep, Finset.sum_subset hsub (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]),
        ← Finset.sum_coe_sort B₀ (fun i ↦ (b.repr p.1.1 i) • b i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, show algebraMap K' K (b.repr p.1.1 i.1) = g (b.repr p.1.1 i.1) from rfl]
      apply mul_left_cancel₀ hιD_ne
      calc ι D * (g (b.repr p.1.1 i.1) * b i.1)
          = (g (algebraMap O' K' D) * g (b.repr p.1.1 i.1)) * b i.1 := by
              rw [show g (algebraMap O' K' D) = ι D from IsFractionRing.lift_algebraMap hι D]; ring
        _ = g (algebraMap O' K' (cO p i)) * b i.1 := by rw [← map_mul, ← hcO_eq p i]
        _ = ι (cO p i) * b i.1 := by rw [IsFractionRing.lift_algebraMap hι]
        _ = ι D * (((ι D)⁻¹ * b i.1) * ι (cO p i)) := by
              rw [mul_assoc, ← mul_assoc (ι D) (ι D)⁻¹, mul_inv_cancel₀ hιD_ne, one_mul]; ring
    calc ∑ p ∈ s, p.1 ⊗ₜ[O'] p.2
        = ∑ p ∈ s.attach, (∑ i : B₀, ((ι D)⁻¹ * b i.1) * ι (cO p i)) ⊗ₜ[O'] p.1.2 := by
            rw [← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hpt p]
      _ = ∑ p ∈ s.attach, ∑ i : B₀, (((ι D)⁻¹ * b i.1) * ι (cO p i)) ⊗ₜ[O'] p.1.2 :=
            Finset.sum_congr rfl fun p _ ↦ TensorProduct.sum_tmul _ _ _
      _ = ∑ i : B₀, ∑ p ∈ s.attach, ((ι D)⁻¹ * b i.1) ⊗ₜ[O'] (FormalRingQ0Lat.constHom O' (cO p i) * p.1.2) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
            rw [show ((ι D)⁻¹ * b i.1) * ι (cO p i) = cO p i • ((ι D)⁻¹ * b i.1) from by
              rw [Algebra.smul_def, show algebraMap O' K (cO p i) = ι (cO p i) from rfl, mul_comm],
              TensorProduct.smul_tmul]; rfl
      _ = ∑ i : B₀, ((ι D)⁻¹ * b i.1) ⊗ₜ[O'] t' i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← TensorProduct.tmul_sum]
  rw [hz_eq]
  have ht'_zero : ∀ i : B₀, t' i = 0 := fun i ↦ by
    refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
    have hm_eq : m (∑ j : B₀, ((ι D)⁻¹ * b j.1) ⊗ₜ[O'] t' j) = 0 := hz_eq ▸ hz
    have hcoeff : coeffAddHom_lat K ν (m (∑ j : B₀, ((ι D)⁻¹ * b j.1) ⊗ₜ[O'] t' j)) = 0 := by
      rw [hm_eq]; rfl
    rw [map_sum, map_sum] at hcoeff
    have h_tmul (j : B₀) :
        coeffAddHom_lat K ν (m (((ι D)⁻¹ * b j.1) ⊗ₜ[O'] t' j)) =
          ((ι D)⁻¹ * b j.1) * ι ((t' j).1.1.coeff ν) := by
      change (formalRingQ0LatTensorMap (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU)
          (hUL := hUL) ι (((ι D)⁻¹ * b j.1) ⊗ₜ[O'] t' j)).1.1.coeff ν =
        ((ι D)⁻¹ * b j.1) * ι ((t' j).1.1.coeff ν)
      rw [formalRingQ0LatTensorMap_tmul]
      exact constHom_mul_coeff_lat K ((ι D)⁻¹ * b j.1)
        (formalRingQ0LatMap L M_hi hL U hU hUL ι (t' j)) ν
    have hcoeff' : ∑ j : B₀, ((ι D)⁻¹ * b j.1) * ι ((t' j).1.1.coeff ν) = 0 := by
      simpa only [h_tmul] using hcoeff
    have hsum_coeff : ∑ j ∈ B₀,
        (if hj : j ∈ B₀ then algebraMap O' K' ((t' ⟨j, hj⟩).1.1.coeff ν) else 0) • b j = 0 := by
      rw [← Finset.sum_coe_sort B₀]
      have hmul0 := congrArg (ι D * ·) hcoeff'
      rw [mul_zero, Finset.mul_sum] at hmul0
      convert hmul0 using 2 with j _
      rw [dite_eq_left j.2, Algebra.smul_def,
        show algebraMap K' K (algebraMap O' K' ((t' j).1.1.coeff ν)) =
          ι ((t' j).1.1.coeff ν) from IsFractionRing.lift_algebraMap hι _]
      calc ι ((t' j).1.1.coeff ν) * b j.1
          = (ι D * (ι D)⁻¹) * b j.1 * ι ((t' j).1.1.coeff ν) := by
              rw [mul_inv_cancel₀ hιD_ne, one_mul, mul_comm]
        _ = ι D * (((ι D)⁻¹ * b j.1) * ι ((t' j).1.1.coeff ν)) := by ring
    have hlin := (linearIndependent_iff'.mp b.linearIndependent) B₀
      (fun j ↦ if hj : j ∈ B₀ then algebraMap O' K' ((t' ⟨j, hj⟩).1.1.coeff ν) else 0)
      hsum_coeff i.1 i.2
    rw [dite_eq_left i.2] at hlin
    change (t' i).1.1.coeff ν = 0
    exact IsFractionRing.injective O' K' (by simpa using hlin)
  simp only [ht'_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]

end FormalRingQ0LatBaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
