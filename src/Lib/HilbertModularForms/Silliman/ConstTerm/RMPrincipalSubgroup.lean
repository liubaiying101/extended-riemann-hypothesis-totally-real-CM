module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Principal Square-Unit-Determinant Congruence Subgroup `rmPrincipalUnitCong`

Constructs `rmPrincipalUnitCong P he hn hr i 𝔫 ≤ Gamma P 𝔫 c` at modulus
`M_θ = 2 · (r^i r² n) · polDegree (P.t c) e · absNorm 𝔫`, proves it has finite index in
`Gamma P 𝔫 c`, and proves the matrix congruence lemma `rmPrincipalUnitCong_vecMul_sub_mem`
used by `RMPrincipalInvariance.lean`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section PrincipalSubgroup

variable {F : Type} [Field F] [NumberField F]

/-- Principal modulus `M_θ = 2 · (r^i r² n) · polDegree (P.t c) e · absNorm 𝔫`. -/
def rmPrincipalMod (P : PolarizationData F) (e : F) (n r i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : ℕ :=
  2 * (r ^ i * (r * r * n)) * polDegree (P.t c) e * Ideal.absNorm 𝔫.1

lemma rmPrincipalMod_ne_zero [NumberField.IsTotallyReal F] (P : PolarizationData F) {p0 : ℕ}
    {e : F} {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    rmPrincipalMod P e n r i 𝔫 c ≠ 0 := by
  have h𝔫 : Ideal.absNorm 𝔫.1 ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero (pow_ne_zero i hr.pos.ne')
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')))
    (odd_polDegree_of_isOddPolChoice he).pos.ne') h𝔫

/-- Principal square-unit-determinant congruence subgroup `Γ_θ(c, 𝔫) ≤ Gamma P 𝔫 c`:
matrices in `GammaPrincipal P (natIdeal M_θ) c` with `det γ = v²` for `v ∈ (𝓞 F)ˣ`,
`v ≡ 1 mod M_θ`. -/
def rmPrincipalUnitCong [NumberField.IsTotallyReal F] (P : PolarizationData F) {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Subgroup (GL (Fin 2) F) where
  carrier :=
    let 𝔪 := natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)
    {γ | γ ∈ GammaPrincipal P 𝔪 c ∧
      ∃ v : (𝓞 F)ˣ, (γ.det : F) = (v : F) ^ 2 ∧ (v : 𝓞 F) - 1 ∈ 𝔪.1}
  one_mem' := ⟨one_mem _, 1, by simp, by simp⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    let 𝔪 := natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)
    rcases h₁ with ⟨hg₁, v₁, hd₁, hv₁⟩; rcases h₂ with ⟨hg₂, v₂, hd₂, hv₂⟩
    refine ⟨mul_mem hg₁ hg₂, v₁ * v₂, by simp [map_mul, hd₁, hd₂, mul_pow], ?_⟩
    have hsub : ((v₁ * v₂ : (𝓞 F)ˣ) : 𝓞 F) - 1 =
        (v₁ : 𝓞 F) * ((v₂ : 𝓞 F) - 1) + ((v₁ : 𝓞 F) - 1) := by push_cast; ring
    rw [hsub]
    exact 𝔪.1.add_mem (𝔪.1.mul_mem_left _ hv₂) hv₁
  inv_mem' {γ} hγ := by
    let 𝔪 := natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)
    rcases hγ with ⟨hg, v, hd, hv⟩
    refine ⟨inv_mem hg, v⁻¹, ?_, ?_⟩
    · simp only [map_inv, Units.val_inv_eq_inv_val, hd]
      rw [← inv_pow]
      congr 1
      have hvv : ((v⁻¹ : (𝓞 F)ˣ) : F) * ((v : (𝓞 F)ˣ) : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      exact inv_eq_of_mul_eq_one_left hvv
    · have hsub : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - 1) := by
        rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
      rw [hsub]
      exact 𝔪.1.mul_mem_left _ hv

lemma rmPrincipalUnitCong_le_Gamma [NumberField.IsTotallyReal F] (P : PolarizationData F) {p0 : ℕ}
    {e : F} {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    rmPrincipalUnitCong P he hn hr i 𝔫 ≤ Gamma P 𝔫 c := by
  intro γ hγ
  have hle : (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1 ≤ 𝔫.1 := by
    rw [natIdeal, Ideal.span_singleton_le_iff_mem]
    have hdvd : (Ideal.absNorm 𝔫.1 : 𝓞 F) ∣ (rmPrincipalMod P e n r i 𝔫 c : 𝓞 F) :=
      ⟨(2 * (r ^ i * (r * r * n)) * polDegree (P.t c) e : 𝓞 F), by
        dsimp only [rmPrincipalMod]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]
    exact 𝔫.1.mul_mem_right k (Ideal.absNorm_mem 𝔫.1)
  exact GammaPrincipal_le_Gamma P hle c hγ.1

/-- `GammaPrincipal P 𝔪 c` has finite index in `Gamma P 𝔫 c` whenever `𝔪 ≤ 𝔫`. -/
theorem finiteIndex_GammaPrincipal_in_Gamma (P : PolarizationData F) {𝔪 𝔫 : (Ideal (𝓞 F))⁰}
    (_h : 𝔪.1 ≤ 𝔫.1) (c : NarrowClassGroup F) :
    ((GammaPrincipal P 𝔪 c).subgroupOf (Gamma P 𝔫 c)).FiniteIndex := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have hcard : Submodule.cardQuot (completedIdeal F 𝔪.1) = Submodule.cardQuot 𝔪.1 :=
    cardQuot_completedIdeal F h𝔪0
  have hfin_comp : Finite (integralAdeles (𝓞 F) F ⧸ completedIdeal F 𝔪.1) := by
    refine Nat.finite_of_card_ne_zero ?_
    change Submodule.cardQuot (completedIdeal F 𝔪.1) ≠ 0
    rw [hcard, ← Ideal.absNorm_apply]
    exact mt Ideal.absNorm_eq_zero_iff.mp h𝔪0
  have : Finite (GL (Fin 2) (integralAdeles (𝓞 F) F ⧸ completedIdeal F 𝔪.1)) := inferInstance
  have hex (γ : Gamma P 𝔫 c) :
      ∃ g : GL (Fin 2) (integralAdeles (𝓞 F) F),
        (MulAut.conj (componentRep P c)) (integralGL F (Fin 2) g) = diagEmb γ.1 := by
    obtain ⟨k, hk, hkeq⟩ := γ.2.2
    rw [K1, level1_def] at hk
    obtain ⟨g, _, rfl⟩ := hk
    exact ⟨g, hkeq⟩
  let conjInv : Gamma P 𝔫 c →* GL (Fin 2) (integralAdeles (𝓞 F) F) :=
    { toFun := fun γ ↦ (hex γ).choose
      map_one' := integralGL_injective F (Fin 2) <| (MulAut.conj (componentRep P c)).injective <| by
        rw [(hex 1).choose_spec, Subgroup.coe_one, map_one, map_one, map_one]
      map_mul' := fun γ₁ γ₂ ↦ integralGL_injective F (Fin 2) <|
        (MulAut.conj (componentRep P c)).injective <| by
          rw [map_mul, map_mul, (hex (γ₁ * γ₂)).choose_spec, (hex γ₁).choose_spec,
            (hex γ₂).choose_spec, Subgroup.coe_mul, map_mul] }
  let red : Gamma P 𝔫 c →* GL (Fin 2) (integralAdeles (𝓞 F) F ⧸ completedIdeal F 𝔪.1) :=
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (completedIdeal F 𝔪.1))).comp conjInv
  have hker_le : red.ker ≤ (GammaPrincipal P 𝔪 c).subgroupOf (Gamma P 𝔫 c) := by
    intro γ hγ
    refine ⟨γ.2.1, integralGL F (Fin 2) (conjInv γ), ?_, (hex γ).choose_spec⟩
    rw [KPrincipal, principalLevel_eq_map_ker]
    exact ⟨conjInv γ, hγ, rfl⟩
  have : Finite (Gamma P 𝔫 c ⧸ red.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective red)
  have : red.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le hker_le

/-- `rmPrincipalUnitCong` has finite index in `Gamma P 𝔫 c`. -/
theorem finiteIndex_rmPrincipalUnitCong_in_Gamma [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ((rmPrincipalUnitCong P he hn hr i 𝔫).subgroupOf (Gamma P 𝔫 c)).FiniteIndex := by
  let 𝔪 := natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)
  have hle : 𝔪.1 ≤ 𝔫.1 := by
    dsimp only [𝔪]
    rw [natIdeal, Ideal.span_singleton_le_iff_mem]
    have hdvd : (Ideal.absNorm 𝔫.1 : 𝓞 F) ∣ (rmPrincipalMod P e n r i 𝔫 c : 𝓞 F) :=
      ⟨(2 * (r ^ i * (r * r * n)) * polDegree (P.t c) e : 𝓞 F), by
        dsimp only [rmPrincipalMod]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]; exact 𝔫.1.mul_mem_right k (Ideal.absNorm_mem 𝔫.1)
  have h1 : ((GammaPrincipal P 𝔪 c).subgroupOf (Gamma P 𝔫 c)).FiniteIndex :=
    finiteIndex_GammaPrincipal_in_Gamma P hle c
  have : Finite (𝓞 F ⧸ 𝔪.1) :=
    Ideal.finiteQuotientOfFreeOfNeBot 𝔪.1
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2)
  let redU : (𝓞 F)ˣ →* (𝓞 F ⧸ 𝔪.1)ˣ := Units.map (Ideal.Quotient.mk 𝔪.1).toMonoidHom
  let U₁ := redU.ker
  have : Finite ((𝓞 F)ˣ ⧸ U₁) := Finite.of_injective _ (QuotientGroup.kerLift_injective redU)
  let sqHom : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2
  let U₁sq := U₁.map sqHom
  have : Finite ((𝓞 F)ˣ ⧸ sqHom.range) := finite_units_quot_sq F
  have : Finite (sqHom.range ⧸ U₁sq.subgroupOf sqHom.range) :=
    Finite.of_surjective (QuotientGroup.lift U₁ ((QuotientGroup.mk' (U₁sq.subgroupOf sqHom.range)).comp
      sqHom.rangeRestrict) fun u hu ↦ (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩)
      fun q ↦ by obtain ⟨⟨_, u, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk u, rfl⟩
  have hU₁sq_fi : U₁sq.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (show U₁sq ≤ sqHom.range from fun _ ⟨u, _, h⟩ ↦ ⟨u, h⟩)]
    exact mul_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := U₁sq.subgroupOf sqHom.range)).index_ne_zero
      (Subgroup.finiteIndex_of_finite_quotient (H := sqHom.range)).index_ne_zero⟩
  let detUnit : Gamma P 𝔫 c →* (𝓞 F)ˣ :=
    { toFun := fun γ ↦ ((mem_Gamma_iff P 𝔫 c).mp γ.2).2.2.2.2.2.2.choose
      map_one' := Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        simpa using congrArg Units.val ((mem_Gamma_iff P 𝔫 c).mp (1 : Gamma P 𝔫 c).2).2.2.2.2.2.2.choose_spec
      map_mul' := fun γ₁ γ₂ ↦ Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        have h1' := congrArg Units.val ((mem_Gamma_iff P 𝔫 c).mp γ₁.2).2.2.2.2.2.2.choose_spec
        have h2' := congrArg Units.val ((mem_Gamma_iff P 𝔫 c).mp γ₂.2).2.2.2.2.2.2.choose_spec
        have h12' := congrArg Units.val ((mem_Gamma_iff P 𝔫 c).mp (γ₁ * γ₂).2).2.2.2.2.2.2.choose_spec
        simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          Subgroup.coe_mul, map_mul, Units.val_mul] at h1' h2' h12' ⊢
        rw [h12', ← h1', ← h2'] }
  have h2 : (U₁sq.comap detUnit).FiniteIndex := inferInstance
  refine Subgroup.finiteIndex_of_le (H := (GammaPrincipal P 𝔪 c).subgroupOf (Gamma P 𝔫 c) ⊓
    U₁sq.comap detUnit) fun γ ⟨hgp, v, hv₁, hv_eq⟩ ↦ ?_
  have hdet_v : (γ.1.det : F) = (v : F) ^ 2 := by
    have hs := congrArg Units.val ((mem_Gamma_iff P 𝔫 c).mp γ.2).2.2.2.2.2.2.choose_spec
    change ((detUnit γ : (𝓞 F)ˣ) : F) = (γ.1.det : F) at hs
    rw [← hs, ← hv_eq]; simp [sqHom]
  have hv_sub : (v : 𝓞 F) - 1 ∈ 𝔪.1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hv₁
  exact ⟨hgp, v, hdet_v, hv_sub⟩

/-- Matrix congruence identity: for `γ ∈ rmPrincipalUnitCong` with `det γ = v²`, `v ≡ 1 mod M_θ`,
and any `d`-torsion vector `u` (`d ∣ M_θ`), `v • (u ᵥ* γ⁻¹) - u = (M_θ / d) • w` for some
`w ∈ polarizationLattice (P.t c)`. -/
theorem rmPrincipalUnitCong_vecMul_sub_mem [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) {γ : GL (Fin 2) F} (hγ : γ ∈ rmPrincipalUnitCong P he hn hr i 𝔫)
    {v : (𝓞 F)ˣ} (hv_sub : (v : 𝓞 F) - 1 ∈ (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1)
    (u : Fin 2 → F) {d : ℕ} (hd : d ∣ rmPrincipalMod P e n r i 𝔫 c)
    (hu : (d : F) • u ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)) :
    let q := rmPrincipalMod P e n r i 𝔫 c / d
    ∃ w ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F),
      ((v : (𝓞 F)ˣ) : F) • (u ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) - u = (q : F) • w := by
  let M := rmPrincipalMod P e n r i 𝔫 c
  let 𝔪 := natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)
  let q := M / d
  have hM_eq : (M : F) = (q : F) * (d : F) := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  obtain ⟨_, h00, h00s, h01, h10, h11, h11s, _⟩ := (mem_GammaPrincipal_iff P 𝔪 c).mp (inv_mem hγ.1)
  have h𝔪F : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) := by
    dsimp only [𝔪]; rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hv_F : ((v : (𝓞 F)ˣ) : F) - 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) := by
    rw [← h𝔪F, FractionalIdeal.mem_coeIdeal]; exact ⟨(v : 𝓞 F) - 1, hv_sub, by simp⟩
  have hdiag (x : F) (hxs : x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ a : 𝓞 F, ((v : (𝓞 F)ˣ) : F) * x - 1 = (M : F) * (a : F) := by
    have hdiff : ((v : (𝓞 F)ˣ) : F) * x - 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) := by
      rw [show ((v : (𝓞 F)ˣ) : F) * x - 1 =
        ((v : (𝓞 F)ˣ) : F) * (x - 1) + (((v : (𝓞 F)ˣ) : F) - 1) by ring]
      rw [h𝔪F] at hxs
      refine ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) : Submodule (𝓞 F) F)).add_mem ?_ hv_F
      exact Algebra.smul_def (v : 𝓞 F) (x - 1) ▸
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) : Submodule (𝓞 F) F)).smul_mem _ hxs
    rw [FractionalIdeal.mem_spanSingleton] at hdiff
    obtain ⟨a, ha⟩ := hdiff
    exact ⟨a, by rw [← ha, Algebra.smul_def]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hdiag _ h00s
  obtain ⟨d₀, hd₀⟩ := hdiag _ h11s
  have hsmul (I : FractionalIdeal (𝓞 F)⁰ F) {x : F} (hx : x ∈ I) :
      ((v : (𝓞 F)ˣ) : F) * x ∈ I :=
    Algebra.smul_def (v : 𝓞 F) x ▸ (I : Submodule (𝓞 F) F).smul_mem _ hx
  have h01' : ((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [h𝔪F, mul_comm] at h01
    simpa [Matrix.coe_units_inv] using hsmul _ h01
  have h10' : ((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * ((periodIdeal P c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [h𝔪F, mul_comm] at h10
    simpa [Matrix.coe_units_inv] using hsmul _ h10
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := FractionalIdeal.mem_singleton_mul.mp h01'
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := FractionalIdeal.mem_singleton_mul.mp h10'
  have hu0 : (d : F) * u 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (mem_polarizationLattice.mp hu).1
  have hu1 : (d : F) * u 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [periodIdeal] using (mem_polarizationLattice.mp hu).2
  let w : Fin 2 → F := ![((d : F) * u 0) * (a₀ : F) + ((d : F) * u 1) * c₀,
    ((d : F) * u 0) * b₀ + ((d : F) * u 1) * (d₀ : F)]
  refine ⟨w, mem_polarizationLattice.mpr ⟨?_, ?_⟩, ?_⟩
  · change ((d : F) * u 0) * (a₀ : F) + ((d : F) * u 1) * c₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
    refine ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
      (by rw [mul_comm]; exact Algebra.smul_def (R := 𝓞 F) (A := F) a₀ _ ▸
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem a₀ hu0)
      ?_
    have hmul := FractionalIdeal.mul_mem_mul hu1 hc₀
    rwa [mul_inv_cancel₀ (periodIdeal P c).ne_zero] at hmul
  · rw [← coe_polarizationCoordinateIdeal]
    change ((d : F) * u 0) * b₀ + ((d : F) * u 1) * (d₀ : F) ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
    refine ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_
      (by rw [mul_comm]; exact Algebra.smul_def (R := 𝓞 F) (A := F) d₀ _ ▸
        ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem d₀ hu1)
    have hmul := FractionalIdeal.mul_mem_mul hu0 hb₀
    rwa [one_mul] at hmul
  · ext k; fin_cases k
    · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, smul_eq_mul, w, Matrix.cons_val_zero]
      have h1 : ((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 =
          1 + (M : F) * (a₀ : F) := by
        rw [← Matrix.coe_units_inv]; linear_combination ha₀
      calc _ = u 0 * (((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0) +
              u 1 * (((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0) - u 0 := by ring
        _ = u 0 * (1 + (M : F) * (a₀ : F)) + u 1 * ((M : F) * c₀) - u 0 := by rw [h1, hc₀_eq]
        _ = (q : F) * (((d : F) * u 0) * (a₀ : F) + ((d : F) * u 1) * c₀) := by rw [hM_eq]; ring
    · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, smul_eq_mul, w, Matrix.cons_val_one]
      have h1 : ((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 =
          1 + (M : F) * (d₀ : F) := by
        rw [← Matrix.coe_units_inv]; linear_combination hd₀
      calc _ = u 0 * (((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1) +
              u 1 * (((v : (𝓞 F)ˣ) : F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) - u 1 := by ring
        _ = u 0 * ((M : F) * b₀) + u 1 * (1 + (M : F) * (d₀ : F)) - u 1 := by rw [h1, hb₀_eq]
        _ = (q : F) * (((d : F) * u 0) * b₀ + ((d : F) * u 1) * (d₀ : F)) := by rw [hM_eq]; ring

end PrincipalSubgroup

end Lib.HilbertModularForms.Silliman.ConstTerm
