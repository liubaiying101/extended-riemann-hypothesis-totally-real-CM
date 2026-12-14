module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.UniformizerStepLine
public import Lib.HilbertGalois.Glue.GaloisFixingSubgroup
public import Lib.HilbertGalois.Interface.WildOrdinarity
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeStep
import Lib.HilbertGalois.BaseChange.TotallyRealCyclicStep
import Lib.HilbertGalois.BaseChange.TotallyRealStepHelpers
import Lib.HilbertGalois.BaseChange.UniformizerStepHelpers
import Lib.HilbertGalois.BaseChange.UniformizerTower
import Lib.HilbertGalois.Glue.GlueDvrHelpers
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Base case and induction step of the uniformizer descent

1. `isUniformizerOrdinaryLine_iff_of_unramified`: when `localUnitChar ω v = 1`, the predicate
   `IsUniformizerOrdinaryLine` at a uniformizer is equivalent to the unramified-line predicate of
   `UnramifiedOrdinarity.exists_unique_unramified_line_of_unramified_quat`.
2. `exists_cyclic_step_quatOrdinaryData`: the induction step, packaging `TotallyRealStepHelpers`
   (`exists_local_index_prime_subgroup`), `TotallyRealCyclicStep`, `CyclicBaseChangeStep` and the
   transport of `hmatch`, continuity and semisimplicity to `ρ|_{L₁}` (same construction as the
   step of `UniformizerTower.exists_uniformizer_killing_tower`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Glue
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerStepInduction

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Unramified base case**: if `localUnitChar ω v = 1` and `x` is a uniformizer, a line is
ordinary at `x` iff it is `D_F(A)`-stable, fixed pointwise by inertia, and every `s` with `s⁻¹` an
arithmetic Frobenius acts on it by `α_v`. -/
theorem isUniformizerOrdinaryLine_iff_of_unramified {O' : Type} [CommRing O'] [IsDomain O']
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') {ω : (New.𝔸f F)ˣ →* ℂˣ} (α_v : O')
    {v : New.FinPlace F} (hω : localUnitChar ω v = 1) {A : New.ClosurePlace}
    (hA : New.IsPlaceOver A v) {x : (New.LocField v)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1))
    (W : Submodule (FractionRing O') (Fin 2 → FractionRing O')) :
    IsUniformizerOrdinaryLine ρ ω α_v (v := v) A x W ↔
      (Module.finrank (FractionRing O') W = 1 ∧
      (∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ y ∈ W,
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y ∈ W) ∧
      (∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A →
        ∀ y ∈ W, (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y = y) ∧
      (∀ s : New.decompGroup Gal(New.Ω/F) A, New.IsFrob A v.q s.val⁻¹ →
        ∀ y ∈ W, (dualDecompRepK ρ A s : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y =
          (algebraMap O' (FractionRing O') α_v) • y)) := by
  let K' := FractionRing O'
  let D := New.decompGroup Gal(New.Ω/F) A
  have exists_ne_zero (hfin : Module.finrank K' W = 1) : ∃ y ∈ W, y ≠ 0 := by
    by_contra! hall
    have hbot : W = ⊥ := eq_bot_iff.mpr fun w hw ↦ hall w hw
    rw [hbot, finrank_bot] at hfin
    exact one_ne_zero hfin.symm
  constructor
  · rintro ⟨hfin, η, hact, hsym, hu_act⟩
    have hinert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → ∀ y ∈ W,
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K') *ᵥ y = y := by
      intro g hg y hy
      obtain ⟨u_f, hu_val, hu_art⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
      let u := unitOfValOne u_f hu_val
      have hu_eq : Units.map (New.LocInt v).subtype.toMonoidHom u = u_f := Units.ext rfl
      have hηg : η g = 1 := hu_act u g (by simp [hω]) (by rw [hu_eq]; exact hu_art)
      rw [hact g y hy, hηg, Units.val_one, one_smul]
    refine ⟨hfin, fun g y hy ↦ (hact g y hy).symm ▸ W.smul_mem _ hy, hinert, ?_⟩
    intro s hs y hy
    obtain ⟨φ, hφ, hφ_art⟩ := hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(New.Ω/F)) hx
    have h_inert : (s * φ).val ∈ New.inertiaGroup Gal(New.Ω/F) A := by
      have hinv := inv_mem (hφ.inv_mul_mem_inertiaGroup hs)
      simpa [mul_inv_rev] using hinv
    have hη_sφ : (η (s * φ) : K') = 1 := by
      obtain ⟨w, hw, hw0⟩ := exists_ne_zero hfin
      have hw1 := hinert (s * φ) h_inert w hw
      rw [hact (s * φ) w hw] at hw1
      exact smul_left_injective K' hw0 (hw1.trans (one_smul K' w).symm)
    have hη_s : (η s : K') = algebraMap O' K' α_v := by
      have hφ_val : (η φ⁻¹ : K') = algebraMap O' K' α_v := hsym φ⁻¹ hφ_art
      calc (η s : K') = (η s : K') * (η φ : K') * (η φ⁻¹ : K') := by
            rw [mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
        _ = (η (s * φ) : K') * (η φ⁻¹ : K') := by rw [← Units.val_mul, ← map_mul]
        _ = algebraMap O' K' α_v := by rw [hη_sφ, one_mul, hφ_val]
    rw [hact s y hy, hη_s]
  · rintro ⟨hfin, hstab, hinert, hfrob⟩
    obtain ⟨η, hact⟩ := exists_char_of_stable_line (dualDecompRepK ρ A) W hfin hstab
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := exists_ne_zero hfin
    have hη_inert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1 := fun g hg ↦ by
      have h1 := hinert g hg y₀ hy₀
      rw [hact g y₀ hy₀] at h1
      exact Units.ext (smul_left_injective K' hy₀_ne (h1.trans (one_smul K' y₀).symm))
    refine ⟨hfin, η, hact, ?_, ?_⟩
    · intro s hs_art
      obtain ⟨φ, hφ, hφ_art⟩ := hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(New.Ω/F)) hx
      have hq : (φ⁻¹ : TopologicalAbelianization D) = (s : TopologicalAbelianization D) :=
        hφ_art.symm.trans hs_art
      have hcomm : φ * s ∈ (commutator D).topologicalClosure := by
        simpa [inv_inv] using QuotientGroup.eq.mp hq
      have hφs_inert : (φ * s).val ∈ New.inertiaGroup Gal(New.Ω/F) A :=
        mem_inertiaGroup_of_mem_closure_commutator hA hcomm
      have hη_φs : η (φ * s) = 1 := hη_inert (φ * s) hφs_inert
      have hη_φ : (η φ⁻¹ : K') = algebraMap O' K' α_v := by
        have h1 := hfrob φ⁻¹ (by simpa using hφ) y₀ hy₀
        rw [hact φ⁻¹ y₀ hy₀] at h1
        exact smul_left_injective K' hy₀_ne h1
      have hs_eq : s = φ⁻¹ * (φ * s) := by group
      rw [hs_eq, map_mul, hη_φs, mul_one, hη_φ]
    · intro u g _ hu_art
      obtain ⟨t, ht_inert, ht_art⟩ :=
        hA.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/F)) (locInt_unit_val_eq_one u)
      have hq : (t : TopologicalAbelianization D) = (g : TopologicalAbelianization D) :=
        ht_art.symm.trans hu_art
      have hcomm : t⁻¹ * g ∈ (commutator D).topologicalClosure := QuotientGroup.eq.mp hq
      have htg_inert : (t⁻¹ * g).val ∈ New.inertiaGroup Gal(New.Ω/F) A :=
        mem_inertiaGroup_of_mem_closure_commutator hA hcomm
      have hg_inert : g.val ∈ New.inertiaGroup Gal(New.Ω/F) A := by
        have hmul := (New.inertiaGroup Gal(New.Ω/F) A).mul_mem ht_inert htg_inert
        simpa [← Subgroup.coe_mul, mul_inv_cancel_left] using hmul
      exact hη_inert g hg_inert

variable [NumberField.IsTotallyReal F]

/-- **Induction step**: if `localUnitChar Q.ω v` is ramified, there is a totally real Galois
(cyclic prime-degree) `L₁ / F`, totally ramified at `v` with unique place `w₁`, a norm preimage
`x₁` of `x`, and a base change `Q₁` of `Q` with strictly smaller `#(localUnitChar Q₁.ω w₁).range`,
such that all hypotheses of the descent transport to `ρ|_{L₁}` (with `S_bad := Q₁.S`). -/
theorem exists_cyclic_step_quatOrdinaryData
    {ℓ : ℕ} [Fact ℓ.Prime] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hρ_ss : IsSemisimpleGalRep ρ)
    (hmatch : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hcard : 1 < Nat.card (localUnitChar Q.ω v).range) :
    ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : NumberField.IsTotallyReal L₁)
      (_ : Algebra F L₁) (_ : Algebra L₁ New.Ω) (_ : IsScalarTower F L₁ New.Ω)
      (_ : IsGalois F L₁) (w₁ w₀ : New.FinPlace L₁) (hw₁ : w₁.below F = v)
      (Q₁ : QuatOrdinaryData ℓ L₁ k O' ι w₁) (x₁ : (New.LocField w₁)ˣ),
      2 ≤ Module.finrank ℚ L₁ ∧ Even (Module.finrank ℚ L₁) ∧ w₁.q = v.q ∧
      (∀ w : New.FinPlace L₁, w.below F = v → w = w₁) ∧
      (ℓ : 𝓞 L₁) ∈ w₁.asIdeal ∧ (ℓ : 𝓞 L₁) ∈ w₀.asIdeal ∧ w₁ ≠ w₀ ∧
      localNormAt hw₁ x₁ = x ∧ Valued.v x₁.val = WithZero.exp (-1) ∧
      Q₁.α_v = Q.α_v ∧ Q₁.ω = Q.ω.comp (Units.map (New.adeleNorm F L₁)) ∧
      (∀ u : (New.LocInt v)ˣ, localUnitChar Q.ω v u = 1 →
        Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw₁).range) ∧
      Nat.card (localUnitChar Q₁.ω w₁).range < Nat.card (localUnitChar Q.ω v).range ∧
      IsAdicContinuousRep
        (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom)) ∧
      IsSemisimpleGalRep
        (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom)) ∧
      ∀ u : New.FinPlace L₁, u ∉ Q₁.S → u.q.Prime → (ℓ : 𝓞 L₁) ∉ u.asIdeal →
        ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
          ∀ τ : Gal(New.Ω/L₁), New.IsFrob B u.q τ →
            ι (Matrix.trace ((ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp
              (galoisFixingEquiv F L₁).toMonoidHom)) τ : Matrix (Fin 2) (Fin 2) O')) = Q₁.a_T u ∧
            ι (((ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp
              (galoisFixingEquiv F L₁).toMonoidHom)) τ : Matrix (Fin 2) (Fin 2) O').det) =
              (u.q : ℂ) * Q₁.a_S u := by
  classical
  have : CharZero O' :=
    ⟨fun {m n} h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ι h)⟩
  obtain ⟨hχ_open, hχ_fin⟩ := finite_range_localUnitChar Q.ω_open v
  let n : ℕ := Nat.card (localUnitChar Q.ω v).range
  have hχ_ne : localUnitChar Q.ω v ≠ 1 := fun h1 ↦ by
    have hr : (localUnitChar Q.ω v).range = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨u, rfl⟩; simp [h1])
    have : n = 1 := by simp [n, hr]
    omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨H, hH_open, hH_idx, hxH, hH_ram, hH_pow⟩ :=
    exists_local_index_prime_subgroup v (localUnitChar Q.ω v) hχ_open hχ_ne x hx p hp hp_dvd
  have : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let S' : Finset (New.FinPlace F) :=
    S_bad ∪ (New.finite_natCast_mem 2).toFinset ∪ (New.finite_natCast_mem p).toFinset ∪
      (New.finite_natCast_mem ℓ).toFinset ∪ {v₀}
  have hS_S' : Q.S ⊆ S' := hS_le.trans fun u hu ↦ by simp [S', hu]
  have hvS' : v ∈ S' := hS_S' Q.v_mem_S
  obtain ⟨L₁, _, _, _, _, _, _, _, σ, w₁, hw₁, hdeg₁, hσ_ord, hw₁_q, hw₁_uniq, hnorm_eq, hS_split⟩ :=
    exists_totallyReal_cyclic_step v x hx p hp H hH_open hH_idx hxH hH_ram S' hvS'
  let Q' : QuatOrdinaryData ℓ F k O' ι v :=
    ⟨Q.D, Q.D_def, Q.𝒪, Q.φ, Q.localOrder_at_v, Q.K, Q.K_open, Q.K_le, S', hvS',
      fun u hu ↦ Q.maxCompact_off u (fun h ↦ hu (hS_S' h)), Q.r_v, Q.r_v_pos, Q.level_at_v,
      Q.ω, Q.ω_open, Q.ω_principal, Q.ω_unit_vals_O', Q.ω_unif_val_O', Q.f_D, Q.f_D_mem, Q.f_D_ne,
      Q.a_T, Q.a_S, fun u hu ↦ Q.heckeT_off u (fun h ↦ hu (hS_S' h)),
      fun u hu ↦ Q.heckeS_off u (fun h ↦ hu (hS_S' h)),
      fun u hu ↦ Q.a_S_eq_ω u (fun h ↦ hu (hS_S' h)), Q.α_v, Q.α_v_unit, Q.heckeU_v⟩
  have hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal → u ∈ Q'.S := by
    rintro u (h2 | hp_mem)
    · simp [Q', S', h2]
    · simp [Q', S', hp_mem]
  obtain ⟨Q₁, hQ₁_α, hQ₁_ω, hQ₁_off⟩ :=
    exists_cyclic_baseChange_quatOrdinaryData hk3 hι Q' (fun _ h ↦ h) hρ_cont
      (fun u hu hu_pr hu_ell A hAu τ hτ ↦
        (hmatch u (fun h ↦ hu (by simp [Q', S', h])) hu_pr hu_ell A hAu τ hτ).1)
      hp hdeg₁ σ hσ_ord w₁ hw₁ hw₁_q hw₁_uniq x hx (hnorm_eq.symm ▸ hxH)
      (fun u hu huv ↦ hS_split u hu huv) hS_tame
  obtain ⟨x₁, hx₁_eq⟩ : x ∈ (localNormAt hw₁).range := hnorm_eq.symm ▸ hxH
  obtain ⟨w₀₁, -, -, hw₀₁_b, -⟩ := (hS_split v₀ (by simp [S']) hvv₀.symm).2
  let incl₁ : Gal(New.Ω/L₁) →* Gal(New.Ω/F) :=
    (galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom
  let ρ₁ : Gal(New.Ω/L₁) →* GL (Fin 2) O' := ρ.comp incl₁
  refine ⟨L₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, w₁, w₀₁, hw₁, Q₁, x₁, ?_, ?_, hw₁_q, hw₁_uniq, ?_, ?_, ?_,
    hx₁_eq, (v_localNormAt hw₁ hw₁_q x₁).symm.trans (hx₁_eq ▸ hx), hQ₁_α, hQ₁_ω, ?_,
    card_range_localUnitChar_lt hw₁ hw₁_q hQ₁_ω hp hp_dvd fun u hu ↦ hH_pow u (hnorm_eq ▸ hu),
    fun m ↦ (hρ_cont m).preimage (New.isOpenEmbedding_galois_restrict incl₁ fun _ _ ↦ rfl).continuous,
    isSemisimpleGalRep_restrict hρ_ss, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F L₁, hdeg₁]
    exact le_mul_of_le_of_one_le hdeg hp.one_le
  · rw [← Module.finrank_mul_finrank ℚ F L₁, hdeg₁]
    exact heven.mul_right p
  · simpa [New.FinPlace.below] using (hw₁ ▸ hv : (ℓ : 𝓞 F) ∈ (w₁.below F).asIdeal)
  · simpa [New.FinPlace.below] using (hw₀₁_b ▸ hv₀ : (ℓ : 𝓞 F) ∈ (w₀₁.below F).asIdeal)
  · exact fun (h : w₁ = w₀₁) ↦ hvv₀ (hw₁.symm.trans (h ▸ hw₀₁_b))
  · intro u hu
    exact hnorm_eq.symm ▸ ker_localUnitChar_le_of_pow_mem (localUnitChar Q.ω v) hp hp_dvd
      hH_idx hH_ram (fun z hz ↦ hH_pow z (hnorm_eq ▸ hz)) u hu
  · intro u hu hu_pr hu_ell B hBu τ hτ
    obtain ⟨hub_not, hQ₁_ab⟩ := hQ₁_off u hu
    have hu_q_eq : u.q = (u.below F).q :=
      (hu_pr.pow_eq_iff.mp ((u.below F).asIdeal.absNorm_pow_inertiaDeg u.asIdeal)).1.symm
    obtain ⟨ha_eq, hs_eq⟩ := hQ₁_ab hu_q_eq
    have hB_below : New.IsPlaceOver B (u.below F) := fun y ↦ by
      simpa [New.FinPlace.below, ← IsScalarTower.algebraMap_apply F L₁ New.Ω] using
        hBu (RingOfIntegers.mapRingHom (algebraMap F L₁) y)
    have hτ_F := New.IsFrob.map (j := RingHom.id New.Ω) (φ := incl₁) (fun _ _ ↦ rfl) hτ
    rw [show ValuationSubring.comap B (RingHom.id New.Ω) = B from by ext; rfl, hu_q_eq] at hτ_F
    obtain ⟨htr, hdet⟩ := hmatch (u.below F) (fun h ↦ hub_not (by simp [Q', S', h]))
      (hu_q_eq ▸ hu_pr) (fun h ↦ hu_ell (by simpa [New.FinPlace.below] using h))
      B hB_below (incl₁ τ) hτ_F
    exact ⟨htr.trans ha_eq.symm, hdet.trans (by rw [hu_q_eq, hs_eq])⟩

end UniformizerStepInduction

end Lib.HilbertGalois.BaseChange
