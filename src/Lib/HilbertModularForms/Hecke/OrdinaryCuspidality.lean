module

public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Hecke.CuspDescent
import Lib.HilbertModularForms.Hecke.CuspHeckeLocal
import Lib.HilbertModularForms.Hecke.GroupRingHecke
import Lib.HilbertModularForms.Hecke.OrdSubmoduleCuspidality
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Ordinary cuspidality criterion (DK21 Theorem 5.1, Proof 2) — discharging frozen seam `S-#3`

Proves `theorem ordinaryCuspidality : Lib.HilbertModularForms.OrdinaryCuspidalityProp` for all
primes `p` (including `p = 2`), all totally real number fields `F`, and all parallel weights
`k ≥ 2`, assembling the three bundled formulations from `cuspidal_of_ordSubmodule`
(`OrdSubmoduleCuspidality.lean`) and `cuspFormsOver_of_specializations` (`CuspDescent.lean`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

private theorem cuspidal_of_ordProjFormsOver_proof
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    [Finite (R ⧸ I)] (hpI : ((p : ℕ) : R) ∈ I)
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    [Module.Finite R (formsOver P k (K1 𝔫) R)]
    (hstab : ∀ c ∈ formsOver P k (K1 𝔫) R,
      heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (pPrimesOfLevel p 𝔫) c ∈
        formsOver P k (K1 𝔫) R)
    (c : formsOver P k (K1 𝔫) R)
    (hvan : ∀ φ : R →+* ℂ, ∃ f ∈ ModularForms k (K1 𝔫),
      qExp P k f = QExpansion.map φ c.1 ∧
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) :
    (ordProjQ I k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (pPrimesOfLevel p 𝔫)
      (formsOver P k (K1 𝔫) R) hstab c).1 ∈ cuspFormsOver P k (K1 𝔫) R := by
  classical
  let S := pPrimesOfLevel p 𝔫
  let M := formsOver P k (K1 𝔫) R
  let : IsAdicComplete I M := isAdicComplete_of_finite I
  let U_M : Module.End R M := LinearMap.restrict (heckeQProd k 𝔫 1 S) hstab
  let e : Module.End R M := ordProjQ I k 𝔫 1 S M hstab
  let M_ord : Submodule R (QExpansion F R) := (LinearMap.range e).map M.subtype
  have hM_ord_le : M_ord ≤ M := fun _ ⟨x, _, hxz⟩ ↦ hxz ▸ x.2
  have : Module.Finite R M_ord := Module.Finite.of_injective
    (Submodule.inclusion hM_ord_le) (Submodule.inclusion_injective hM_ord_le)
  have hM_ord_stab : ∀ 𝔭 ∈ S, ∀ x ∈ M_ord,
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (primeIdeal0 𝔭) x ∈ M_ord := by
    intro 𝔭 h𝔭 x hx
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_map.mp hx
    let T_M : Module.End R M := LinearMap.restrict (heckeQ k 𝔫 1 (primeIdeal0 𝔭))
      (fun _ hz ↦ heckeQ_mem_formsOver_of_dvd P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) 1 hz)
    have hcomm : Commute T_M U_M := LinearMap.ext fun z ↦ Subtype.ext <|
      LinearMap.congr_fun (heckeQ_comm_prod k 𝔫 1 𝔭 S).eq z.1
    have hce := LinearMap.congr_fun (hidaProjector_comm I (finite_quot_pow_smul_top I) hcomm) y
    exact Submodule.mem_map.mpr ⟨T_M (e y), ⟨T_M y, hce.symm⟩, rfl⟩
  have hM_ord_bij : Set.BijOn (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) S)
      (M_ord : Set (QExpansion F R)) (M_ord : Set (QExpansion F R)) := by
    have hbij := hidaProjector_U_bijective I (finite_quot_pow_smul_top I) U_M
    refine ⟨fun x hx ↦ heckeQProd_mem_of_stable k 𝔫 1 S hM_ord_stab hx, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
      fun y hy ↦ ?_⟩
    · obtain ⟨y₁, hy₁, rfl⟩ := Submodule.mem_map.mp hx₁
      obtain ⟨y₂, hy₂, rfl⟩ := Submodule.mem_map.mp hx₂
      have hEq : (⟨y₁, hy₁⟩ : LinearMap.range e) = ⟨y₂, hy₂⟩ :=
        hbij.1 (Subtype.ext (Subtype.ext heq))
      exact congrArg (fun z : LinearMap.range e ↦ z.1.1) hEq
    · obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨w, hw⟩ := hbij.2 ⟨z, hz⟩
      exact ⟨w.1.1, Submodule.mem_map.mpr ⟨w.1, w.2, rfl⟩, congrArg (fun t : LinearMap.range e ↦ t.1.1) hw⟩
  let W₀ : Submodule R M :=
    { carrier := {x | ∀ φ : R →+* ℂ, ∀ f ∈ ModularForms k (K1 𝔫),
        qExp P k f = QExpansion.map φ x.1 →
        ∀ g, mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 → rawConstTerm 𝔫 f g = 0}
      zero_mem' := fun φ f hfM hfq g _ ↦ by
        have hf0 : f = 0 := qExp_injOn P k 𝔫 hfM (ModularForms k (K1 𝔫)).zero_mem
          (by rw [hfq, Submodule.coe_zero, map_zero]; exact (qExpLinear P k).map_zero.symm)
        rw [hf0]; exact fourierCoeff_zero _ 0
      add_mem' := fun {x₁ x₂} hx₁ hx₂ φ f hfM hfq g hg ↦ by
        obtain ⟨f₁, hf₁M, hf₁q⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
          (formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ x₁.2))
        obtain ⟨f₂, hf₂M, hf₂q⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
          (formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ x₂.2))
        have hfeq : f = f₁ + f₂ := qExp_injOn P k 𝔫 hfM (Submodule.add_mem _ hf₁M hf₂M) <| by
          rw [hfq, Submodule.coe_add, map_add, ← hf₁q, ← hf₂q]
          exact ((qExpLinear P k).map_add
            ⟨f₁, ModularForms_le_holomorphic k (K1 𝔫) hf₁M⟩
            ⟨f₂, ModularForms_le_holomorphic k (K1 𝔫) hf₂M⟩).symm
        rw [hfeq, rawConstTerm_add hf₁M hf₂M, hx₁ φ f₁ hf₁M hf₁q g hg, hx₂ φ f₂ hf₂M hf₂q g hg, add_zero]
      smul_mem' := fun r {x} hx φ f hfM hfq g hg ↦ by
        obtain ⟨f₁, hf₁M, hf₁q⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
          (formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ x.2))
        have hfeq : f = φ r • f₁ := qExp_injOn P k 𝔫 hfM (Submodule.smul_mem _ _ hf₁M) <| by
          rw [hfq, Submodule.coe_smul_of_tower, ← QExpansion.mapSemilinear_apply φ,
            (QExpansion.mapSemilinear φ).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← hf₁q]
          exact ((qExpLinear P k).map_smul (φ r)
            ⟨f₁, ModularForms_le_holomorphic k (K1 𝔫) hf₁M⟩).symm
        rw [hfeq, rawConstTerm_smul (φ r) hf₁M, hx φ f₁ hf₁M hf₁q g hg, mul_zero] }
  have hcW₀ : c ∈ W₀ := fun φ f hfM hfq g hg ↦ by
    obtain ⟨f', hf'M, hf'q, hf'van⟩ := hvan φ
    have hfeq : f = f' := qExp_injOn P k 𝔫 hfM hf'M (hfq.trans hf'q.symm)
    rw [hfeq]; exact rawConstTerm_eq_zero_of_normConstTerm P hf'M hf'van hg
  have hW₀_U : ∀ x ∈ W₀, U_M x ∈ W₀ := by
    have hstep : ∀ (T : Finset (HeightOneSpectrum (𝓞 F))), T ⊆ S →
        ∀ (x : M), x ∈ W₀ →
          ∀ φ : R →+* ℂ, ∀ f ∈ ModularForms k (K1 𝔫),
            qExp P k f = QExpansion.map φ (heckeQProd k 𝔫 1 T x.1) →
            ∀ g, mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 → rawConstTerm 𝔫 f g = 0 := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _ x hx φ f hfM hfq g hg; rw [heckeQProd_empty] at hfq; exact hx φ f hfM hfq g hg
      | @insert 𝔭 T h𝔭T ih =>
        intro hTS x hx φ f hfM hfq g hg
        have h𝔭S : 𝔭 ∈ S := hTS (Finset.mem_insert_self 𝔭 T)
        have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert 𝔭 T) hTS
        have hmemT : heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) T x.1 ∈ M :=
          heckeQProd_mem_of_stable k 𝔫 1 T
            (fun 𝔮 h𝔮 _ hz ↦ heckeQ_mem_formsOver_of_dvd P 𝔮.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔮 (hTsub h𝔮)) 1 hz) x.2
        obtain ⟨f₁, hf₁M, hf₁q⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
          (formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ hmemT))
        have hfeq : f = heckeU k 𝔫 (primeIdeal0 𝔭) f₁ := qExp_injOn P k 𝔫 hfM (heckeU_mem_ModularForms hf₁M) <| by
          rw [hfq, heckeQProd_insert k 𝔫 1 h𝔭T, mul_apply_eq_comp,
            qExp_heckeU_eq_heckeQ P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭S) hf₁M, hf₁q,
            heckeQ_map, heckeQ_eq_of_dvd k 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭S)
              ((Units.map φ.toMonoidHom).comp 1)]
          rfl
        have : Finite (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭.asIdeal 𝔭.ne_bot
        let : Fintype (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Fintype.ofFinite _
        rw [hfeq, rawConstTerm_heckeU 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭S) hf₁M]
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦
          ih hTsub x hx φ f₁ hf₁M hf₁q _ (cuspInftyPred_heckeCosetRep_self 𝔭.isPrime r hg))
    exact fun x hx ↦ hstep S Finset.Subset.rfl x hx
  have hW₀_pow : ∀ n : ℕ, (U_M ^ n) c ∈ W₀ := fun n ↦ by
    induction n with
    | zero => exact hcW₀
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hW₀_U _ ih
  have hec_W₀ : e c ∈ W₀ := by
    have : Module.Finite R (M ⧸ W₀) := Module.Finite.of_surjective W₀.mkQ (Submodule.mkQ_surjective W₀)
    have hhaus : IsHausdorff I (M ⧸ W₀) :=
      IsHausdorff.of_le_jacobson I (M ⧸ W₀) (IsAdicComplete.le_jacobson I)
    rw [← Submodule.Quotient.mk_eq_zero]
    refine hhaus.haus (W₀.mkQ (e c)) fun r ↦ ?_
    rw [SModEq.sub_mem, sub_zero]
    have := finite_quot_pow_smul_top I (M := M) r
    set N := Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    have hmod : (I ^ r • ⊤ : Submodule R M).mkQ (e c) =
        (I ^ r • ⊤ : Submodule R M).mkQ ((U_M ^ N.factorial) c) := by
      have h1 := LinearMap.congr_fun (hidaProjector_mkQ I (finite_quot_pow_smul_top I) U_M r) c
      rw [← finIdempotent_eq_pow_factorial (modPowEnd I U_M r) le_rfl] at h1
      exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U_M r N.factorial) c)
    have hsub : e c - (U_M ^ N.factorial) c ∈ (I ^ r • ⊤ : Submodule R M) := by
      rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have hq_eq : W₀.mkQ (e c) = W₀.mkQ (e c - (U_M ^ N.factorial) c) := by
      simp only [map_sub, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₀).mpr (hW₀_pow N.factorial), sub_zero]
    rw [hq_eq]
    have hmap : Submodule.map W₀.mkQ (I ^ r • ⊤ : Submodule R M) =
        (I ^ r • ⊤ : Submodule R (M ⧸ W₀)) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W₀)]
    exact hmap ▸ Submodule.mem_map_of_mem hsub
  have hp_jac : ((p : ℕ) : R) ∈ Ring.jacobson R := IsAdicComplete.le_jacobson I hpI
  refine cuspFormsOver_of_specializations P k 𝔫 hsep (e c).2 fun φ ↦ ?_
  obtain ⟨f, hfM, hfq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp
    (formsOver_complex_le_qExpImage P k (K1 𝔫) (map_mem_formsOver P k (K1 𝔫) φ (e c).2))
  have hf_van : ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0 :=
    fun 𝒜 h𝒜 ↦ (normConstTerm_eq_zero_iff_rawConstTerm P 𝒜).mpr (hec_W₀ φ f hfM hfq _ h𝒜)
  have hf_cusp : f ∈ CuspForms k (K1 𝔫) :=
    cuspidal_of_ordSubmodule P hk hp_jac hM_ord_le hM_ord_stab hM_ord_bij φ
      (Submodule.mem_map.mpr ⟨e c, ⟨c, rfl⟩, rfl⟩) hfM hfq hf_van
  exact (mem_qExpImage_iff P k
    ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mpr
    ⟨f, hf_cusp, hfq⟩

private theorem cuspidal_of_ordProjFormsOverChar_proof
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    [Finite (R ⧸ I)] (hpI : ((p : ℕ) : R) ∈ I)
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) [Module.Finite R (formsOverChar P k 𝔫 R ψ)]
    (c : formsOverChar P k 𝔫 R ψ)
    (hvan : ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
      qExp P k f = QExpansion.map φ c.1 →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) :
    (ordProjForms P I (by omega : 1 ≤ k) 𝔫 ψ (pPrimesOfLevel p 𝔫)
      (pPrimesOfLevel_dvd p 𝔫) c).1 ∈ cuspFormsOverChar P k 𝔫 R ψ := by
  let S := pPrimesOfLevel p 𝔫
  let M := formsOver P k (K1 𝔫) R
  let Mψ := formsOverChar P k 𝔫 R ψ
  have : Module.Finite R M := instModuleFinite_formsOver P k 𝔫 R
  have hstabM : ∀ x ∈ M, heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) S x ∈ M := fun _ hx ↦
    heckeQProd_mem_of_stable k 𝔫 1 S
      (fun 𝔭 h𝔭 _ hz ↦ heckeQ_mem_formsOver_of_dvd P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) 1 hz) hx
  let inc : Mψ →ₗ[R] M := Submodule.inclusion (formsOverChar_le_formsOver P k 𝔫 R ψ)
  let : IsAdicComplete I Mψ := isAdicComplete_of_finite I
  let : IsAdicComplete I M := isAdicComplete_of_finite I
  have hcomm : inc ∘ₗ LinearMap.restrict (heckeQProd k 𝔫 ψ S)
        (fun _ hx ↦ heckeQProd_mem_formsOverChar P (by omega : 1 ≤ k) (pPrimesOfLevel_dvd p 𝔫) hx) =
      LinearMap.restrict (heckeQProd k 𝔫 1 S) hstabM ∘ₗ inc :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change heckeQProd k 𝔫 ψ S x.1 = heckeQProd k 𝔫 1 S x.1
      rw [heckeQProd_eq_of_dvd k ψ (pPrimesOfLevel_dvd p 𝔫)]
  have hcoe_eq : (ordProjForms P I (by omega : 1 ≤ k) 𝔫 ψ S (pPrimesOfLevel_dvd p 𝔫) c).1 =
      (ordProjQ I k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) S M hstabM (inc c)).1 :=
    congrArg Subtype.val <| LinearMap.congr_fun
      (hidaProjector_map I (finite_quot_pow_smul_top I) (finite_quot_pow_smul_top I) inc hcomm) c
  have hcusp : (ordProjForms P I (by omega : 1 ≤ k) 𝔫 ψ S (pPrimesOfLevel_dvd p 𝔫) c).1 ∈
      cuspFormsOver P k (K1 𝔫) R := by
    rw [hcoe_eq]
    refine cuspidal_of_ordProjFormsOver_proof p F P k hk 𝔫 R I hpI hsep hstabM (inc c) fun φ ↦ ?_
    obtain ⟨f, hfχ, hfq⟩ := (mem_qExpImage_iff P k
      ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp
      (((mem_formsOverChar_iff P k 𝔫).mp c.2).2 φ)
    exact ⟨f, hfχ.1, hfq, hvan φ f hfχ hfq⟩
  refine ⟨hcusp, (Submodule.mem_iInf _).2 fun φ ↦ ?_⟩
  let d := ordProjForms P I (by omega : 1 ≤ k) 𝔫 ψ S (pPrimesOfLevel_dvd p 𝔫) c
  obtain ⟨f₁, hf₁χ, hf₁q⟩ := (mem_qExpImage_iff P k
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp
    (((mem_formsOverChar_iff P k 𝔫).mp d.2).2 φ)
  have hd_cuspC : QExpansion.map φ d.1 ∈ qExpImage P k (CuspForms k (K1 𝔫)) := by
    have hmap_cusp : ∀ q ∈ cuspFormsOver P k (K1 𝔫) R,
        QExpansion.map φ q ∈ qExpImage P k (CuspForms k (K1 𝔫)) := fun q hq ↦ by
      induction hq using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨x, hx, rfl⟩
        rw [← QExpansion.map_comp, show φ.comp (Int.castRingHom R) = Int.castRingHom ℂ from RingHom.ext_int _ _]
        exact hx
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul a _ _ h =>
        rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
          QExpansion.mapSemilinear_apply]
        exact Submodule.smul_mem _ (φ a) h
    exact hmap_cusp d.1 hcusp
  obtain ⟨f₂, hf₂C, hf₂q⟩ := (mem_qExpImage_iff P k
    ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp hd_cuspC
  have hfeq : f₁ = f₂ := qExp_injOn P k 𝔫 hf₁χ.1 hf₂C.1 (hf₁q.trans hf₂q.symm)
  exact (mem_qExpImage_iff P k ((CuspFormsChar_le_ModularFormsChar k 𝔫 _).trans
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫))))).mpr
    ⟨f₁, ⟨hf₁χ, hfeq ▸ hf₂C.2⟩, hf₁q⟩

private theorem cuspidal_of_ordinary_complex_proof
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ι : O →+* ℂ)
    (M : Submodule O (QExpansion F O)) (hM_le : M ≤ formsOver P k (K1 𝔫) O)
    (hM_bij : Set.BijOn (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) (pPrimesOfLevel p 𝔫))
      (M : Set (QExpansion F O)) (M : Set (QExpansion F O)))
    (c : QExpansion F O) (hcM : c ∈ M) (f : AdelicFn F) (hfM : f ∈ ModularForms k (K1 𝔫))
    (hfq : qExp P k f = QExpansion.map ι c)
    (hvan : ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) :
    f ∈ CuspForms k (K1 𝔫) := by
  let S := pPrimesOfLevel p 𝔫
  let M' : Submodule O (QExpansion F O) :=
    ⨅ (N : Submodule O (QExpansion F O)) (_ : M ≤ N)
      (_ : ∀ 𝔭 ∈ S, ∀ x ∈ N, heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) (primeIdeal0 𝔭) x ∈ N), N
  have hM_le_M' : M ≤ M' := le_iInf fun _ ↦ le_iInf fun hMN ↦ le_iInf fun _ ↦ hMN
  have hM'_le : M' ≤ formsOver P k (K1 𝔫) O :=
    iInf_le_of_le (formsOver P k (K1 𝔫) O) <| iInf_le_of_le hM_le <| iInf_le _ fun 𝔭 h𝔭 _ hx ↦
      heckeQ_mem_formsOver_of_dvd P 𝔭.isPrime (pPrimesOfLevel_dvd p 𝔫 𝔭 h𝔭) 1 hx
  have hM'_stab : ∀ 𝔭 ∈ S, ∀ x ∈ M',
      heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) (primeIdeal0 𝔭) x ∈ M' := fun 𝔭 h𝔭 x hx ↦
    (Submodule.mem_iInf _).2 fun N ↦ (Submodule.mem_iInf _).2 fun hMN ↦ (Submodule.mem_iInf _).2 fun hN ↦
      hN 𝔭 h𝔭 x ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx N) hMN) hN)
  have : Module.Finite O (formsOver P k (K1 𝔫) O) := instModuleFinite_formsOver P k 𝔫 O
  have : Module.Finite O M' := Module.Finite.of_injective
    (Submodule.inclusion hM'_le) (Submodule.inclusion_injective hM'_le)
  have hU_M' : ∀ x ∈ M', heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) S x ∈ M' :=
    fun _ hx ↦ heckeQProd_mem_of_stable k 𝔫 1 S hM'_stab hx
  let U_M' : Module.End O M' := LinearMap.restrict (heckeQProd k 𝔫 1 S) hU_M'
  have hU_surj : Function.Surjective U_M' := by
    let N₀ : Submodule O (QExpansion F O) := M'.map (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) S)
    have hM_le_N₀ : M ≤ N₀ := fun x hxM ↦ by
      obtain ⟨y, hyM, hyx⟩ := hM_bij.surjOn hxM
      exact Submodule.mem_map.mpr ⟨y, hM_le_M' hyM, hyx⟩
    have hN₀_stab : ∀ 𝔭 ∈ S, ∀ x ∈ N₀,
        heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) (primeIdeal0 𝔭) x ∈ N₀ := by
      intro 𝔭 h𝔭 x hx
      obtain ⟨y, hyM', rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_map.mpr ⟨heckeQ k 𝔫 1 (primeIdeal0 𝔭) y, hM'_stab 𝔭 h𝔭 y hyM', ?_⟩
      exact (LinearMap.congr_fun (heckeQ_comm_prod k 𝔫 1 𝔭 S).eq y).symm
    have hM'_le_N₀ : M' ≤ N₀ :=
      iInf_le_of_le N₀ <| iInf_le_of_le hM_le_N₀ <| iInf_le _ hN₀_stab
    intro ⟨y, hyM'⟩
    obtain ⟨x, hxM', hxy⟩ := Submodule.mem_map.mp (hM'_le_N₀ hyM')
    exact ⟨⟨x, hxM'⟩, Subtype.ext hxy⟩
  have hU_inj : Function.Injective U_M' :=
    IsNoetherian.injective_of_surjective_endomorphism U_M' hU_surj
  have hM'_bij : Set.BijOn (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) S)
      (M' : Set (QExpansion F O)) (M' : Set (QExpansion F O)) :=
    ⟨hU_M', fun x₁ hx₁ x₂ hx₂ heq ↦
      congrArg Subtype.val (show (⟨x₁, hx₁⟩ : M') = ⟨x₂, hx₂⟩ from hU_inj (Subtype.ext heq)),
     fun y hy ↦ by obtain ⟨x, hx⟩ := hU_surj ⟨y, hy⟩; exact ⟨x.1, x.2, congrArg Subtype.val hx⟩⟩
  exact cuspidal_of_ordSubmodule P hk (prime_mem_jacobson_of_finite_padic_dvr O)
    hM'_le hM'_stab hM'_bij ι (hM_le_M' hcM) hfM hfq hvan

/-- **DK21 Theorem 5.1 (Proof 2)** discharging frozen seam `S-#3` (`OrdinaryCuspidalityProp`). -/
theorem ordinaryCuspidality : OrdinaryCuspidalityProp where
  cuspidal_of_ordProjFormsOver := fun p _ F _ _ _ P k hk 𝔫 R _ _ I _ _ hpI hsep _ hstab c hvan ↦
    cuspidal_of_ordProjFormsOver_proof p F P k hk 𝔫 R I hpI hsep hstab c hvan
  cuspidal_of_ordProjFormsOverChar := fun p _ F _ _ _ P k hk 𝔫 R _ _ I _ _ hpI hsep ψ _ c hvan ↦
    cuspidal_of_ordProjFormsOverChar_proof p F P k hk 𝔫 R I hpI hsep ψ c hvan
  cuspidal_of_ordinary_complex := fun p _ F _ _ _ P k hk 𝔫 O _ _ _ _ _ ι M hM_le hM_bij c hcM f hfM hfq hvan ↦
    cuspidal_of_ordinary_complex_proof p F P k hk 𝔫 O ι M hM_le hM_bij c hcM f hfM hfq hvan

end Lib.HilbertModularForms
