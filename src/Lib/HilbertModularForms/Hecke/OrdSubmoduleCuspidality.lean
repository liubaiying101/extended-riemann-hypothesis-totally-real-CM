module

public import Lib.HilbertModularForms.Hecke.Operators
public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.CuspDescent
import Lib.HilbertModularForms.Hecke.CuspHeckeAction
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic.TypeStar

/-!
# Ordinary submodule cuspidality bridge (`DK21 Theorem 5.1`, Proof 2)

Provides the bridge theorem `cuspidal_of_ordSubmodule`: if `M ≤ formsOver P k (K₁(𝔫)) R` is a
finitely generated `R`-submodule (`p ∈ Ring.jacobson R`) that is stable under each `U_𝔭`
(`𝔭 ∈ pPrimesOfLevel p 𝔫`) and on which `U_𝔓 = ∏ U_𝔭` acts bijectively, then for any
specialization `φ : R →+* ℂ`, every modular form `f ∈ M_k(K₁(𝔫))` whose `q`-expansion lies in
`QExpansion.map φ '' M` and whose normalized constant terms vanish on `CuspPUnram p 𝔫` is a
cusp form in `S_k(K₁(𝔫))`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

section Helpers

variable {F : Type*} [Field F] [NumberField F]

theorem prime_dvd_absNorm_of_mem_pPrimesOfLevel {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ pPrimesOfLevel p 𝔫) :
    p ∣ Ideal.absNorm 𝔭.asIdeal := by
  classical
  have hp_mem : (p : 𝓞 F) ∈ 𝔭.asIdeal := (Finset.mem_filter.mp h𝔭).2
  have hle : Ideal.span {(p : 𝓞 F)} ≤ 𝔭.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  have hdvd : Ideal.absNorm 𝔭.asIdeal ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hdvd
  have hgt1 : 1 < Ideal.absNorm 𝔭.asIdeal := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭
    exact_mod_cast h
  have hmf_prime : (Ideal.absNorm 𝔭.asIdeal).minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd_p : (Ideal.absNorm 𝔭.asIdeal).minFac ∣ p :=
    hmf_prime.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdvd)
  have hmf_eq : (Ideal.absNorm 𝔭.asIdeal).minFac = p :=
    ((Nat.dvd_prime (Fact.out : p.Prime)).mp hmf_dvd_p).resolve_left hmf_prime.ne_one
  exact hmf_eq ▸ Nat.minFac_dvd _

theorem absNorm_pow_mem_jacobson {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : ((p : ℕ) : R) ∈ Ring.jacobson R) {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∈ pPrimesOfLevel p 𝔫) {k : ℤ} (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    (((Ideal.absNorm 𝔭.asIdeal : R) ^ (k - 1).toNat) ^ r) ∈ Ring.jacobson R := by
  obtain ⟨m, hm⟩ := prime_dvd_absNorm_of_mem_pPrimesOfLevel h𝔭
  have hN_mem : (Ideal.absNorm 𝔭.asIdeal : R) ∈ Ring.jacobson R := by
    rw [hm, Nat.cast_mul]; exact Ideal.mul_mem_right (m : R) _ hp
  rw [← pow_mul]
  exact Ideal.pow_mem_of_mem _ hN_mem ((k - 1).toNat * r) (Nat.mul_pos (by omega) (by omega))

theorem heckeQ_eq_of_dvd {A : Type*} [CommRing A] (k : ℤ) {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    heckeQ k 𝔫 ψ 𝔮 = heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Aˣ) 𝔮 := by
  have h1 : charOnIdeal ψ 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime ψ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  have h2 : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* Aˣ) 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  ext c 𝔪 <;> simp [heckeQ, h1, h2]

theorem heckeQProd_eq_of_dvd {A : Type*} [CommRing A] (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) :
    heckeQProd k 𝔫 ψ S = heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Aˣ) S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [heckeQProd_empty]
  | @insert 𝔭 S h𝔭 ih =>
    rw [heckeQProd_insert k 𝔫 ψ h𝔭, heckeQProd_insert k 𝔫 1 h𝔭,
      heckeQ_eq_of_dvd k 𝔭.isPrime (hS 𝔭 (Finset.mem_insert_self 𝔭 S)) ψ,
      ih fun 𝔮 h𝔮 ↦ hS 𝔮 (Finset.mem_insert_of_mem h𝔮)]

theorem heckeQ_comm_prod {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔭 : HeightOneSpectrum (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Commute (heckeQ k 𝔫 ψ (primeIdeal0 𝔭)) (heckeQProd k 𝔫 ψ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [heckeQProd_empty]; exact Commute.one_right _
  | @insert 𝔮 S h𝔮 ih =>
    rw [heckeQProd_insert k 𝔫 ψ h𝔮]
    exact (heckeQ_comm_end k 𝔫 ψ 𝔭.isPrime 𝔮.isPrime).mul_right ih

theorem heckeQ_bijective_of_prod_bijective {R : Type*} [CommRing R] (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {M : Submodule R (QExpansion F R)}
    (hM_stab : ∀ 𝔭 ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 𝔭) c ∈ M)
    (hM_bij : Set.BijOn (heckeQProd k 𝔫 ψ S) (M : Set (QExpansion F R)) (M : Set (QExpansion F R)))
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ S) :
    Function.Bijective (LinearMap.restrict (heckeQ k 𝔫 ψ (primeIdeal0 𝔭)) (hM_stab 𝔭 h𝔭)) := by
  classical
  let S' := S.erase 𝔭
  have hS_eq : insert 𝔭 S' = S := Finset.insert_erase h𝔭
  have hprod_eq : heckeQProd k 𝔫 ψ S = heckeQ k 𝔫 ψ (primeIdeal0 𝔭) * heckeQProd k 𝔫 ψ S' := by
    rw [← hS_eq, heckeQProd_insert k 𝔫 ψ (Finset.notMem_erase 𝔭 S)]; rfl
  have hcomm := heckeQ_comm_prod k 𝔫 ψ 𝔭 S'
  have hS'_stab : ∀ c ∈ M, heckeQProd k 𝔫 ψ S' c ∈ M := fun c hc ↦
    heckeQProd_mem_of_stable k 𝔫 ψ S' (fun 𝔮 h𝔮 ↦ hM_stab 𝔮 (Finset.mem_of_mem_erase h𝔮)) hc
  let U := LinearMap.restrict (heckeQ k 𝔫 ψ (primeIdeal0 𝔭)) (hM_stab 𝔭 h𝔭)
  let V := LinearMap.restrict (heckeQProd k 𝔫 ψ S') hS'_stab
  have hP_bij : Function.Bijective (LinearMap.restrict (heckeQProd k 𝔫 ψ S)
      (fun c hc ↦ heckeQProd_mem_of_stable k 𝔫 ψ S hM_stab hc)) :=
    ⟨fun x y hxy ↦ Subtype.ext (hM_bij.injOn x.2 y.2 (congrArg Subtype.val hxy)),
     fun y ↦ by
       obtain ⟨x, hxM, hxy⟩ := hM_bij.surjOn y.2
       exact ⟨⟨x, hxM⟩, Subtype.ext hxy⟩⟩
  have hUV : ⇑(LinearMap.restrict (heckeQProd k 𝔫 ψ S)
      (fun c hc ↦ heckeQProd_mem_of_stable k 𝔫 ψ S hM_stab hc)) = ⇑U ∘ ⇑V :=
    funext fun x ↦ Subtype.ext (by
      change heckeQProd k 𝔫 ψ S x.1 = heckeQ k 𝔫 ψ (primeIdeal0 𝔭) (heckeQProd k 𝔫 ψ S' x.1)
      rw [hprod_eq, mul_apply_eq_comp])
  have hVU : ⇑(LinearMap.restrict (heckeQProd k 𝔫 ψ S)
      (fun c hc ↦ heckeQProd_mem_of_stable k 𝔫 ψ S hM_stab hc)) = ⇑V ∘ ⇑U :=
    funext fun x ↦ Subtype.ext (by
      change heckeQProd k 𝔫 ψ S x.1 = heckeQProd k 𝔫 ψ S' (heckeQ k 𝔫 ψ (primeIdeal0 𝔭) x.1)
      rw [hprod_eq, hcomm.eq, mul_apply_eq_comp])
  exact ⟨Function.Injective.of_comp (hVU ▸ hP_bij.1), Function.Surjective.of_comp (hUV ▸ hP_bij.2)⟩

end Helpers

/-! ### Bridge from a `U_𝔓`-ordinary submodule over `R` to `CuspForms k (K₁(𝔫))` -/

section TotallyReal

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem qExp_heckeU_eq_heckeQ (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    qExp P k (heckeU k 𝔫 𝔮 f) =
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) 𝔮 (qExp P k f) := by
  rw [qExp_heckeU_of_dvd P h𝔮 hdvd hf]
  have hchar : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  ext <;> simp [heckeQ, hchar]

theorem formsOver_complex_le_qExpImage (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    formsOver P k K ℂ ≤ qExpImage P k (ModularForms k K) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem cuspidal_of_ordSubmodule (P : PolarizationData F) {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {R : Type*} [CommRing R]
    (hp : ((p : ℕ) : R) ∈ Ring.jacobson R) {M : Submodule R (QExpansion F R)}
    [Module.Finite R M] (hM_le : M ≤ formsOver P k (K1 𝔫) R)
    (hM_stab : ∀ 𝔭 ∈ pPrimesOfLevel p 𝔫, ∀ c ∈ M,
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭) c ∈ M)
    (hM_bij : Set.BijOn (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (pPrimesOfLevel p 𝔫))
      (M : Set (QExpansion F R)) (M : Set (QExpansion F R)))
    (φ : R →+* ℂ) {c : QExpansion F R} (hcM : c ∈ M) {f : AdelicFn F}
    (hfM : f ∈ ModularForms k (K1 𝔫)) (hfq : qExp P k f = QExpansion.map φ c)
    (hvan : ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) :
    f ∈ CuspForms k (K1 𝔫) := by
  classical
  let S := pPrimesOfLevel p 𝔫
  let Qφ : Submodule ℂ (QExpansion F ℂ) :=
    Submodule.span ℂ (QExpansion.map φ '' (M : Set (QExpansion F R)))
  have hQφ_fin : FiniteDimensional ℂ Qφ := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
    refine Module.Finite.iff_fg.mpr
      ⟨Finset.univ.image (fun i ↦ QExpansion.map φ (g i).1), le_antisymm
        (Submodule.span_le.mpr fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact Submodule.subset_span ⟨(g i).1, (g i).2, rfl⟩)
        (Submodule.span_le.mpr fun y hy ↦ by
          rcases hy with ⟨x, hxM, rfl⟩
          obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
            (hg.symm ▸ Submodule.mem_top : (⟨x, hxM⟩ : M) ∈ Submodule.span R (Set.range g))
          have hx_eq : x = ∑ i, a i • (g i).1 := by
            simpa [Finsupp.sum_fintype] using (congrArg Subtype.val ha).symm
          rw [hx_eq, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
            QExpansion.mapSemilinear_apply]
          exact Submodule.smul_mem _ (φ (a i))
            (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
  have hQφ_le : Qφ ≤ qExpImage P k (ModularForms k (K1 𝔫)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hxM, rfl⟩
    exact formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ (hM_le hxM))
  let V : Submodule ℂ (AdelicFn F) :=
    ModularForms k (K1 𝔫) ⊓ (Qφ.comap (qExpLinear P k)).map holomorphicSubmodule.subtype
  have hVM : V ≤ ModularForms k (K1 𝔫) := inf_le_left
  have hmemV : ∀ {g : AdelicFn F}, g ∈ V ↔ g ∈ ModularForms k (K1 𝔫) ∧ qExp P k g ∈ Qφ := fun {g} ↦ by
    refine ⟨fun ⟨hgM, ⟨h, hh, hhg⟩⟩ ↦ ⟨hgM, hhg ▸ hh⟩,
      fun ⟨hgM, hgq⟩ ↦ ⟨hgM, ⟨⟨g, ModularForms_le_holomorphic k (K1 𝔫) hgM⟩, hgq, rfl⟩⟩⟩
  let eV_to : V →ₗ[ℂ] Qφ :=
    { toFun := fun g ↦ ⟨qExp P k g.1, (hmemV.mp g.2).2⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| (qExpLinear P k).map_add
        ⟨g₁.1, ModularForms_le_holomorphic k (K1 𝔫) (hVM g₁.2)⟩
        ⟨g₂.1, ModularForms_le_holomorphic k (K1 𝔫) (hVM g₂.2)⟩
      map_smul' := fun a g ↦ Subtype.ext <| (qExpLinear P k).map_smul a
        ⟨g.1, ModularForms_le_holomorphic k (K1 𝔫) (hVM g.2)⟩ }
  have heV_bij : Function.Bijective eV_to :=
    ⟨fun g₁ g₂ h ↦ Subtype.ext (qExp_injOn P k 𝔫 (hVM g₁.2) (hVM g₂.2) (congrArg Subtype.val h)),
     fun ⟨q, hq⟩ ↦ by
       obtain ⟨g, hgM, hgq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
         (hQφ_le hq)
       exact ⟨⟨g, hmemV.mpr ⟨hgM, hgq.symm ▸ hq⟩⟩, Subtype.ext hgq⟩⟩
  let eV : V ≃ₗ[ℂ] Qφ := LinearEquiv.ofBijective eV_to heV_bij
  have : FiniteDimensional ℂ V := LinearEquiv.finiteDimensional eV.symm
  have hmap_U : ∀ 𝔭 ∈ S, ∀ x : QExpansion F R,
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭) (QExpansion.map φ x) =
        QExpansion.map φ (heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭) x) := by
    intro 𝔭 h𝔭 x
    rw [heckeQ_map, heckeQ_eq_of_dvd k 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭)
      ((Units.map φ.toMonoidHom).comp 1)]
  have hQφ_stab : ∀ 𝔭 ∈ S, ∀ q ∈ Qφ,
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭) q ∈ Qφ := by
    intro 𝔭 h𝔭 q hq
    induction hq using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨x, hxM, rfl⟩
      rw [hmap_U 𝔭 h𝔭 x]
      exact Submodule.subset_span ⟨_, hM_stab 𝔭 h𝔭 x hxM, rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h
  have hUstab : ∀ 𝔭 ∈ S, ∀ g ∈ V, heckeU k 𝔫 (primeIdeal0 𝔭) g ∈ V := fun 𝔭 h𝔭 g hgV ↦ by
    rw [hmemV] at hgV ⊢
    refine ⟨heckeU_mem_ModularForms hgV.1, ?_⟩
    rw [qExp_heckeU_eq_heckeQ P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) hgV.1]
    exact hQφ_stab 𝔭 h𝔭 _ hgV.2
  have hU_conj : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : 𝔭 ∈ S) (g : V),
      eV ⟨heckeU k 𝔫 (primeIdeal0 𝔭) g.1, hUstab 𝔭 h𝔭 g.1 g.2⟩ =
        LinearMap.restrict (heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭))
          (hQφ_stab 𝔭 h𝔭) (eV g) := fun 𝔭 h𝔭 g ↦ Subtype.ext <|
    qExp_heckeU_eq_heckeQ P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) (hVM g.2)
  have hU_pow_conj : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : 𝔭 ∈ S) (r : ℕ) (g : V),
      qExp P k (((heckeU k 𝔫 (primeIdeal0 𝔭)) ^ r) g.1) =
        ((heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭)) ^ r) (qExp P k g.1) := by
    intro 𝔭 h𝔭 r
    induction r with
    | zero => intro g; rfl
    | succ r ih =>
      intro g
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hpow_mem : ∀ n : ℕ, ((heckeU k 𝔫 (primeIdeal0 𝔭)) ^ n) g.1 ∈ V := fun n ↦ by
        induction n with
        | zero => exact g.2
        | succ n ihn => rw [pow_succ', mul_apply_eq_comp]; exact hUstab 𝔭 h𝔭 _ ihn
      rw [qExp_heckeU_eq_heckeQ P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) (hVM (hpow_mem r)), ih g]
  have hmap_U_pow : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : 𝔭 ∈ S) (r : ℕ) (x : QExpansion F R),
      ((heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭)) ^ r) (QExpansion.map φ x) =
        QExpansion.map φ (((heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭)) ^ r) x) := by
    intro 𝔭 h𝔭 r
    induction r with
    | zero => intro x; rfl
    | succ r ih =>
      intro x; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih x, hmap_U 𝔭 h𝔭]
  have hUinj : ∀ 𝔭 ∈ S, ∀ g ∈ V, heckeU k 𝔫 (primeIdeal0 𝔭) g = 0 → g = 0 := fun 𝔭 h𝔭 ↦ by
    let UQ : Module.End ℂ Qφ :=
      LinearMap.restrict (heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭))
        (hQφ_stab 𝔭 h𝔭)
    have hUM_bij := heckeQ_bijective_of_prod_bijective k 𝔫 1 S hM_stab hM_bij h𝔭
    have hUQ_surj : Function.Surjective UQ := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      intro ⟨q, hq⟩ htop; clear htop
      have hmem_range : q ∈ (LinearMap.range UQ).map Qφ.subtype := by
        induction hq using Submodule.span_induction with
        | mem _ hy =>
          rcases hy with ⟨x, hxM, rfl⟩
          obtain ⟨⟨y, hyM⟩, hyx⟩ := hUM_bij.2 ⟨x, hxM⟩
          have hyx' : heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭) y = x :=
            congrArg Subtype.val hyx
          refine Submodule.mem_map.mpr ⟨⟨QExpansion.map φ x, Submodule.subset_span ⟨x, hxM, rfl⟩⟩,
            ⟨⟨QExpansion.map φ y, Submodule.subset_span ⟨y, hyM, rfl⟩⟩,
              Subtype.ext (by
                change heckeQ k 𝔫 1 (primeIdeal0 𝔭) (QExpansion.map φ y) = QExpansion.map φ x
                rw [hmap_U 𝔭 h𝔭 y, hyx'])⟩, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        | smul a _ _ h => exact Submodule.smul_mem _ a h
      obtain ⟨z, hz, hzq⟩ := Submodule.mem_map.mp hmem_range
      exact (Subtype.ext hzq : z = ⟨q, hq⟩) ▸ hz
    have hUQ_inj : Function.Injective UQ := LinearMap.injective_iff_surjective.mpr hUQ_surj
    intro g hgV h0
    have h1 : UQ (eV ⟨g, hgV⟩) = 0 := by
      rw [← hU_conj 𝔭 h𝔭 ⟨g, hgV⟩]
      exact Subtype.ext (by change qExp P k (heckeU k 𝔫 (primeIdeal0 𝔭) g) = 0; rw [h0]; exact (qExpLinear P k).map_zero)
    exact congrArg Subtype.val (eV.injective ((hUQ_inj (h1.trans (map_zero UQ).symm)).trans (map_zero eV).symm))
  have hUpoly : ∀ 𝔭 ∈ S, ∀ (r : ℕ), 1 ≤ r → ∀ g ∈ V,
      ((heckeU k 𝔫 (primeIdeal0 𝔭)) ^ r) g =
        (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r) • g → g = 0 := by
    intro 𝔭 h𝔭 r hr
    let aR : R := ((Ideal.absNorm 𝔭.asIdeal : R) ^ (k - 1).toNat) ^ r
    have haR_jac : aR ∈ Ring.jacobson R := absNorm_pow_mem_jacobson hp h𝔭 hk hr
    have hUM_bij := heckeQ_bijective_of_prod_bijective k 𝔫 1 S hM_stab hM_bij h𝔭
    have hsurjM := sub_smul_surjective_of_mem_jacobson hUM_bij haR_jac r
    let UQ : Module.End ℂ Qφ :=
      LinearMap.restrict (heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭))
        (hQφ_stab 𝔭 h𝔭)
    let TQ : Module.End ℂ Qφ := UQ ^ r - (φ aR) • (1 : Module.End ℂ Qφ)
    have hpowQ : ∀ n : ℕ, ∀ z : Qφ, ((UQ ^ n) z).1 =
        ((heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℂˣ) (primeIdeal0 𝔭)) ^ n) z.1 := fun n ↦ by
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro z; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change heckeQ k 𝔫 1 (primeIdeal0 𝔭) ((UQ ^ n) z).1 = _; rw [ih z]
    have hTQ_surj : Function.Surjective TQ := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      intro ⟨q, hq⟩ htop; clear htop
      have hmem_range : q ∈ (LinearMap.range TQ).map Qφ.subtype := by
        induction hq using Submodule.span_induction with
        | mem _ hy =>
          rcases hy with ⟨x, hxM, rfl⟩
          obtain ⟨⟨y, hyM⟩, hyx⟩ := hsurjM ⟨x, hxM⟩
          have hpowM : ∀ n : ℕ, ∀ z : M,
              (((LinearMap.restrict (heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭))
                (hM_stab 𝔭 h𝔭)) ^ n) z).1 =
              ((heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭)) ^ n) z.1 := fun n ↦ by
            induction n with
            | zero => intro _; rfl
            | succ n ih =>
              intro z; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
              change heckeQ k 𝔫 1 (primeIdeal0 𝔭) (((LinearMap.restrict _ _ ^ n) z).1) = _; rw [ih z]
          refine Submodule.mem_map.mpr ⟨⟨QExpansion.map φ x, Submodule.subset_span ⟨x, hxM, rfl⟩⟩,
            ⟨⟨QExpansion.map φ y, Submodule.subset_span ⟨y, hyM, rfl⟩⟩, Subtype.ext ?_⟩, rfl⟩
          change ((UQ ^ r) ⟨QExpansion.map φ y, _⟩).1 - φ aR • QExpansion.map φ y = QExpansion.map φ x
          rw [hpowQ r, hmap_U_pow 𝔭 h𝔭 r y,
            show φ aR • QExpansion.map φ y = QExpansion.map φ (aR • y) from
              ((QExpansion.mapSemilinear φ).map_smulₛₗ aR y).symm,
            ← map_sub]
          congr 1
          have h1 := congrArg Subtype.val hyx
          simpa [hpowM r ⟨y, hyM⟩] using h1
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        | smul a _ _ h => exact Submodule.smul_mem _ a h
      obtain ⟨z, hz, hzq⟩ := Submodule.mem_map.mp hmem_range
      exact (Subtype.ext hzq : z = ⟨q, hq⟩) ▸ hz
    have hTQ_inj : Function.Injective TQ := LinearMap.injective_iff_surjective.mpr hTQ_surj
    intro g hgV heq
    have hφaR : φ aR = ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r := by simp [aR]
    have h0 : TQ (eV ⟨g, hgV⟩) = 0 := Subtype.ext <| by
      change ((UQ ^ r) (eV ⟨g, hgV⟩)).1 - φ aR • qExp P k g = 0
      rw [hpowQ r, hφaR, show (eV ⟨g, hgV⟩).1 = qExp P k g from rfl, ← hU_pow_conj 𝔭 h𝔭 r ⟨g, hgV⟩, heq]
      have hsm : qExp P k ((((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r) • g) =
          (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r) • qExp P k g :=
        (qExpLinear P k).map_smul (((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) ^ r)
          ⟨g, ModularForms_le_holomorphic k (K1 𝔫) (hVM hgV)⟩
      rw [hsm, sub_self]
    exact congrArg Subtype.val (eV.injective ((hTQ_inj (h0.trans (map_zero TQ).symm)).trans (map_zero eV).symm))
  have hfV : f ∈ V := hmemV.mpr ⟨hfM, hfq ▸ Submodule.subset_span ⟨c, hcM, rfl⟩⟩
  exact cuspidal_of_heckeU_ordinary P hk hVM hUstab hUinj hUpoly hfV hvan

end TotallyReal

end Lib.HilbertModularForms
