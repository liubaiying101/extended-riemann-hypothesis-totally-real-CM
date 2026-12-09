module

public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
public import Lib.HilbertModularForms.Hecke.Ordinary
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.GroupRingHecke
import Mathlib.Tactic.TypeStar

/-!
# `q`-Expansion Specialization Principle and Hecke Stability of Ordinary Cusp Forms

Proves the specialization hypothesis `hspec` of `heckeQ_mem_cuspFormsOverChar` from
`IntegralLatticeFullProp` and `FiniteDim.exists_finset_saturated_retraction` for any commutative
ring `A` whose `ℂ`-points separate elements, and deduces:
* `heckeQ_mem_cuspFormsOverChar_of_complex_sep`: `cuspFormsOverChar` is stable under `heckeQ` at
  every prime `𝔮` (`2 ≤ k`).
* `heckeQ_mem_ordCuspFormsOverChar`: `ordCuspFormsOverChar` is stable under `heckeQ` at every prime.
* `heckeQProd_bijOn_ordCuspFormsOverChar`: `heckeQProd` restricts to a bijection on
  `ordCuspFormsOverChar` (giving the bijectivity hypothesis of `OrdinaryHeckeReduced`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark

section QExpPrinciple

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `integralCuspQExp P k K` is saturated in `QExpansion F ℤ`: `n • c ∈ integralCuspQExp` with
`n ≠ 0` implies `c ∈ integralCuspQExp`.

Proof sketch: identical to `integralQExp_saturated` — map along `Int.castRingHom ℂ` and scale by
`(n : ℂ)⁻¹` inside the `ℂ`-subspace `qExpImage P k (CuspForms k K)`. -/
theorem integralCuspQExp_saturated (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {n : ℤ} (hn : n ≠ 0) {c : QExpansion F ℤ}
    (hnc : n • c ∈ integralCuspQExp P k K) :
    c ∈ integralCuspQExp P k K := by
  change QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (CuspForms k K)
  have hnc' : (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (CuspForms k K) :=
    (show (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c =
        n • QExpansion.map (Int.castRingHom ℂ) c by
      ext <;> simp [zsmul_eq_mul]) ▸ (by rw [← map_zsmul]; exact hnc)
  simpa [smul_smul, Int.cast_ne_zero.mpr hn] using
    (qExpImage P k (CuspForms k K)).smul_mem (n : ℂ)⁻¹ hnc'

private def cuspQExpProj {F : Type*} [Field F] [NumberField F] {B : Type*} [CommRing B]
    (J : Finset (QExpIndex F)) (vQ : J → QExpansion F ℤ) :
    QExpansion F B →ₗ[B] QExpansion F B where
  toFun c := ∑ j : J, qExpToFun c j.1 • QExpansion.map (Int.castRingHom B) (vQ j)
  map_add' _ _ := by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum]

/-- **Specialization principle for `cuspFormsOver`**: assuming Shimura rationality (`hFull :
qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ`) and that `ℂ`-points separate
elements of `A`, any `d : QExpansion F A` whose `ℂ`-specializations lie in
`qExpImage P k (CuspFormsChar k 𝔫 (φ ∘ ψ))` belongs to `cuspFormsOver P k (K1 𝔫) A`.

Proof sketch: apply `exists_finset_saturated_retraction` to `L := (integralCuspQExp P k (K1 𝔫))`
(via `qExpToFun`, using `instModuleFinite_integralCuspQExp` and `integralCuspQExp_saturated`) to get
a finite coordinate set `J` and elements `vQ : J → integralCuspQExp P k (K1 𝔫)` with
`x = ∑ j : J, qExpToFun x j.1 • vQ j` for all `x ∈ integralCuspQExp`. Define
`d' := ∑ j : J, qExpToFun d j.1 • QExpansion.map (Int.castRingHom A) (vQ j) ∈ cuspFormsOver`.
For every `φ : A →+* ℂ`, `QExpansion.map φ d ∈ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver ℂ`,
on which the `ℂ`-projector is the identity (by `Submodule.span_induction`), so
`QExpansion.map φ d' = QExpansion.map φ d`. By `hsep`, `d' = d`, hence `d ∈ cuspFormsOver`. -/
theorem cuspFormsOver_of_complex_specializations (P : PolarizationData F) {k : ℤ}
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hFull : qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ)
    {A : Type*} [CommRing A]
    (hsep : ∀ a : A, (∀ φ : A →+* ℂ, φ a = 0) → a = 0)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (d : QExpansion F A)
    (hspec : ∀ φ : A →+* ℂ, QExpansion.map φ d ∈
      qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))) :
    d ∈ cuspFormsOver P k (K1 𝔫) A := by
  classical
  let eQ := qExpToFun (F := F) (A := ℤ)
  let L : Submodule ℤ (QExpIndex F → ℤ) :=
    (integralCuspQExp P k (K1 𝔫)).toIntSubmodule.map eQ.toLinearMap
  have : Module.Finite ℤ (integralCuspQExp P k (K1 𝔫)).toIntSubmodule :=
    instModuleFinite_integralCuspQExp P k 𝔫
  have : Module.Finite ℤ L := Module.Finite.map _ _
  have hL_sat : ∀ (n : ℤ) (x : QExpIndex F → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L := by
    intro n x hn hnx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hnx
    have heq : n • eQ.symm x = y :=
      eQ.injective (by rw [map_zsmul, eQ.apply_symm_apply, ← hyx]; rfl)
    exact Submodule.mem_map.mpr ⟨eQ.symm x,
      integralCuspQExp_saturated P k (K1 𝔫) hn (by rw [heq]; exact hy), eQ.apply_symm_apply x⟩
  obtain ⟨J, p, hp⟩ := exists_finset_saturated_retraction L hL_sat
  let vQ : J → QExpansion F ℤ := fun j ↦ eQ.symm (p (Pi.single j (1 : ℤ))).1
  have hvQ_mem : ∀ j : J, vQ j ∈ integralCuspQExp P k (K1 𝔫) := fun j ↦ by
    obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp (p (Pi.single j (1 : ℤ))).2
    simpa [vQ, ← hyeq] using (show y ∈ integralCuspQExp P k (K1 𝔫) from hy)
  have hx_repr : ∀ x ∈ integralCuspQExp P k (K1 𝔫),
      x = ∑ j : J, qExpToFun x j.1 • vQ j := fun x hx ↦ by
    have hdecomp : (fun j : J ↦ (eQ x) j.1) = ∑ j : J, eQ x j.1 • Pi.single j (1 : ℤ) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hpx : p (fun j : J ↦ (eQ x) j.1) = ⟨eQ x, Submodule.mem_map_of_mem hx⟩ :=
      hp ⟨eQ x, Submodule.mem_map_of_mem hx⟩
    have hval := congrArg (fun z : L ↦ eQ.symm z.1) hpx
    rw [hdecomp, map_sum, Submodule.coe_sum, map_sum] at hval
    simp only [map_smul, Submodule.coe_smul_of_tower] at hval
    simpa [eQ] using hval.symm
  have hproj_id : ∀ y ∈ cuspFormsOver P k (K1 𝔫) ℂ, cuspQExpProj J vQ y = y := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, rfl⟩
      dsimp only [cuspQExpProj, LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [hx_repr x hx, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq : qExpToFun (QExpansion.map (Int.castRingHom ℂ) x) j.1 =
          (qExpToFun (F := F) (A := ℤ) x j.1 : ℂ) := by
        cases j.1 <;> rfl
      rw [hq, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, hx, hy]
    | smul a _ _ hx => rw [map_smul, hx]
  have hproj_map : ∀ φ : A →+* ℂ,
      QExpansion.map φ (cuspQExpProj J vQ d) = cuspQExpProj J vQ (QExpansion.map φ d) := by
    intro φ
    dsimp only [cuspQExpProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq : qExpToFun (QExpansion.map φ d) j.1 = φ (qExpToFun d j.1) := by
      cases j.1 <;> rfl
    rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
      QExpansion.mapSemilinear_apply, ← QExpansion.map_comp,
      show φ.comp (Int.castRingHom A) = Int.castRingHom ℂ from RingHom.ext_int _ _, hq]
  have hd_eq : cuspQExpProj J vQ d = d := by
    have hφ : ∀ φ : A →+* ℂ, QExpansion.map φ (cuspQExpProj J vQ d) = QExpansion.map φ d :=
      fun φ ↦ by
        rw [hproj_map φ]
        refine hproj_id _ (hFull ?_)
        exact Submodule.map_mono (Submodule.comap_mono
          (inf_le_inf_right zeroAtCuspsSubmodule (ModularFormsChar_le k 𝔫 _))) (hspec φ)
    ext 𝔪
    · exact sub_eq_zero.mp (hsep _ fun φ ↦ by
        rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.fst (hφ φ)) 𝔪)
    · exact sub_eq_zero.mp (hsep _ fun φ ↦ by
        rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.snd (hφ φ)) 𝔪)
  rw [← hd_eq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨vQ j, hvQ_mem j, rfl⟩)

/-- Stability of `cuspFormsOverChar` under `heckeQ` at every prime `𝔮` (`2 ≤ k`) for any ring `A`
separated by `ℂ`-points, given Contract `#7(a1)` (`IntegralLatticeFullProp`).

Proof sketch: directly apply `heckeQ_mem_cuspFormsOverChar` with `hspec` discharged by
`cuspFormsOver_of_complex_specializations` and `(hFull F P k hk 𝔫).2`. -/
theorem heckeQ_mem_cuspFormsOverChar_of_complex_sep (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hFull : qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ)
    {A : Type*} [CommRing A]
    (hsep : ∀ a : A, (∀ φ : A →+* ℂ, φ a = 0) → a = 0)
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A}
    (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ cuspFormsOverChar P k 𝔫 A ψ :=
  heckeQ_mem_cuspFormsOverChar P (by omega) h𝔮
    (cuspFormsOver_of_complex_specializations P 𝔫 hFull hsep ψ) hc

/-- Stability of `ordCuspFormsOverChar` under `heckeQ` at every prime `v` (`2 ≤ k`).

Proof sketch: `c ∈ ordCuspFormsOverChar` means `c = (ordProjCuspForms ... x).1` for some
`x ∈ cuspFormsOverChar`. By `heckeQ_mem_cuspFormsOverChar_of_complex_sep`, `heckeQ k 𝔫 ψ (primeIdeal0 v)`
restricts to an endomorphism `T` of `cuspFormsOverChar` commuting with `heckeQProd` (via
`heckeQ_comm_end`), hence commuting with `ordProjCuspForms` by `hidaProjector_comm`. Thus
`heckeQ ... c = (ordProjCuspForms ... (T x)).1 ∈ ordCuspFormsOverChar`. -/
theorem heckeQ_mem_ordCuspFormsOverChar (P : PolarizationData F) {A : Type*} [CommRing A]
    [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)]
    {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (Sord : Finset (HeightOneSpectrum (𝓞 F))) (hSord : ∀ 𝔭 ∈ Sord, 𝔭.asIdeal ∣ 𝔫.1)
    (hFull : qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ)
    (hsep : ∀ a : A, (∀ φ : A →+* ℂ, φ a = 0) → a = 0)
    (v : HeightOneSpectrum (𝓞 F)) {c : QExpansion F A}
    (hc : c ∈ ordCuspFormsOverChar P I (k := k) (by omega) 𝔫 ψ Sord hSord) :
    heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ ordCuspFormsOverChar P I (k := k) (by omega) 𝔫 ψ Sord hSord := by
  classical
  have hM : ∀ z ∈ cuspFormsOverChar P k 𝔫 A ψ,
      heckeQ k 𝔫 ψ (primeIdeal0 v) z ∈ cuspFormsOverChar P k 𝔫 A ψ := fun z hz ↦
    heckeQ_mem_cuspFormsOverChar_of_complex_sep P hk (primeIdeal0_isPrime v) hFull hsep hz
  let T : Module.End A (cuspFormsOverChar P k 𝔫 A ψ) :=
    LinearMap.restrict (heckeQ k 𝔫 ψ (primeIdeal0 v)) hM
  let U : Module.End A (cuspFormsOverChar P k 𝔫 A ψ) :=
    LinearMap.restrict (heckeQProd k 𝔫 ψ Sord)
      (fun _ hz ↦ heckeQProd_mem_cuspFormsOverChar P (by omega) hSord hz)
  have hcommQ : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      Commute (heckeQ k 𝔫 ψ (primeIdeal0 v)) (heckeQProd k 𝔫 ψ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [heckeQProd_empty]; exact Commute.one_right _
    | insert 𝔭 S h𝔭 ih =>
      rw [heckeQProd_insert k 𝔫 ψ h𝔭]
      exact (heckeQ_comm_end k 𝔫 ψ (primeIdeal0_isPrime v) 𝔭.isPrime).mul_right ih
  have hTU : Commute T U := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun f : Module.End A (QExpansion F A) ↦ f z.1) (hcommQ Sord).eq
  have hTproj : Commute T (ordProjCuspForms P I (k := k) (by omega) 𝔫 ψ Sord hSord) := by
    let : IsAdicComplete I (cuspFormsOverChar P k 𝔫 A ψ) := isAdicComplete_of_finite I
    exact hidaProjector_comm I (finite_quot_pow_smul_top I) hTU
  rcases Submodule.mem_map.mp hc with ⟨y, ⟨x, hx⟩, rfl⟩
  refine Submodule.mem_map.mpr ⟨T y, ⟨T x, ?_⟩, rfl⟩
  rw [← hx]
  exact (LinearMap.congr_fun hTproj.eq x).symm

/-- `heckeQProd k 𝔫 ψ Sord` restricts to a bijection on `ordCuspFormsOverChar` (discharging the
bijectivity hypothesis of `OrdinaryHeckeReduced`).

Proof sketch: unwrap `ordCuspFormsOverChar` as `(LinearMap.range (ordProjCuspForms ...)).map
(cuspFormsOverChar ...).subtype` and transport `hidaProjector_U_bijective` across the subtype
inclusion. -/
theorem heckeQProd_bijOn_ordCuspFormsOverChar (P : PolarizationData F) {A : Type*} [CommRing A]
    [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)]
    {k : ℤ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (Sord : Finset (HeightOneSpectrum (𝓞 F))) (hSord : ∀ 𝔭 ∈ Sord, 𝔭.asIdeal ∣ 𝔫.1) :
    Set.BijOn (heckeQProd k 𝔫 ψ Sord)
      (ordCuspFormsOverChar P I hk 𝔫 ψ Sord hSord : Set (QExpansion F A))
      (ordCuspFormsOverChar P I hk 𝔫 ψ Sord hSord : Set (QExpansion F A)) := by
  let M := cuspFormsOverChar P k 𝔫 A ψ
  let hM : ∀ c ∈ M, heckeQProd k 𝔫 ψ Sord c ∈ M :=
    fun _ hc ↦ heckeQProd_mem_cuspFormsOverChar P hk hSord hc
  let U : Module.End A M := LinearMap.restrict (heckeQProd k 𝔫 ψ Sord) hM
  let : IsAdicComplete I M := isAdicComplete_of_finite I
  let hfin := finite_quot_pow_smul_top (R := A) (M := M) I
  have hbij := hidaProjector_U_bijective I hfin U
  let R₀ := LinearMap.range (hidaProjector I hfin U)
  have hR₀ : ∀ x ∈ R₀, U x ∈ R₀ := fun _ ⟨x, hx⟩ ↦
    ⟨U x, hx ▸ (LinearMap.congr_fun (hidaProjector_comm I hfin (Commute.refl U)) x).symm⟩
  refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ h ↦ ?_, fun c hc ↦ ?_⟩
  · rcases Submodule.mem_map.mp hc with ⟨y, hy, rfl⟩
    exact Submodule.mem_map.mpr ⟨U y, hR₀ y hy, rfl⟩
  · rcases Submodule.mem_map.mp hc₁ with ⟨y₁, hy₁, rfl⟩
    rcases Submodule.mem_map.mp hc₂ with ⟨y₂, hy₂, rfl⟩
    have heq : LinearMap.restrict U (p := R₀) (q := R₀) hR₀ ⟨y₁, hy₁⟩ =
        LinearMap.restrict U (p := R₀) (q := R₀) hR₀ ⟨y₂, hy₂⟩ :=
      Subtype.ext (Subtype.ext h)
    exact congrArg (fun z : R₀ ↦ z.1.1) (hbij.1 heq)
  · rcases Submodule.mem_map.mp hc with ⟨y, hy, rfl⟩
    obtain ⟨⟨z, hz⟩, hzy⟩ := hbij.2 ⟨y, hy⟩
    exact ⟨z.1, Submodule.mem_map.mpr ⟨z, hz, rfl⟩, congrArg (fun w : R₀ ↦ w.1.1) hzy⟩

end QExpPrinciple

end Lib.BrumerStark
