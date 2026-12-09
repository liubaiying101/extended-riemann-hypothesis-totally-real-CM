module

public import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetup
public import Lib.BrumerStark.Interface.IndistinguishableRibet
import Mathlib.Tactic.Lemma

/-!
# Helper part 1 for `Cor72CocycleDescent`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72CocycleDescentHelper

section ModIReduction

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
  (E : DyadicCongruenceDatum F H D Θ_sharp)
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}

/-- The mod-`I` quotient module `N̄ := N / I N` (`BS2` L531). -/
abbrev NBar (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) : Type :=
  Drib.N ⧸ (dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Drib.N))

/-- Underlying `NBar`-valued cocycle `κ̄ : Gal(Ω/F) → N̄`. -/
def kappaBarVal (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) (g : Gal(New.Ω/F)) :
    NBar E Drib :=
  Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam g)

lemma dyadicCycChar_sub_one_mem (g : Gal(New.Ω/F)) :
    ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1 ∈ dyadicEisensteinIdeal E := by
  let _ := ‹Algebra H New.Ω›; let _ := ‹IsScalarTower F H New.Ω›
  let u : ℤ_[2]ˣ := New.cyclotomicChar New.Ω 2 g
  have h1 : ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1 =
      algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (algebraMap ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) ((u : ℤ_[2]) ^ (E.k - 1) - 1)) := by
    simp only [dyadicCycChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
      Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, padicIntToHecke,
      RingHom.comp_apply, map_sub, map_one, map_pow]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℤ_[2] E.O₀ (dyadicHiRingOver F H E.O₀ D.τ),
      ← IsScalarTower.algebraMap_apply E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke]
  rw [h1, dyadicEisensteinIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (E.k_cong u)

lemma mk_smul_eq_of_sub_mem {Drib : IndistinguishableRibetDatum E.Hecke
    (dyadicEisensteinIdeal E) G.ρ (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀}
    {a b : E.Hecke} (hab : a - b ∈ dyadicEisensteinIdeal E) (n : Drib.N) :
    (Submodule.Quotient.mk (a • n) : NBar E Drib) = Submodule.Quotient.mk (b • n) :=
  (Submodule.Quotient.eq _).mpr (by
    rw [← sub_smul]
    exact Submodule.smul_mem_smul hab Submodule.mem_top)

lemma kappaBarVal_cocycle {Drib : IndistinguishableRibetDatum E.Hecke
    (dyadicEisensteinIdeal E) G.ρ (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀}
    (g h : Gal(New.Ω/F)) :
    kappaBarVal E Drib (g * h) = kappaBarVal E Drib g +
      (((dyadicTautChar E g)⁻¹ : E.Heckeˣ) : E.Hecke) • kappaBarVal E Drib h := by
  change Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam (g * h)) =
    Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam g) +
      (((dyadicTautChar E g)⁻¹ : E.Heckeˣ) : E.Hecke) •
        (Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam h) : NBar E Drib)
  rw [Drib.cocycle, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  congr 1
  rw [Units.val_mul, mul_smul]
  simpa only [one_smul, Submodule.Quotient.mk_smul] using mk_smul_eq_of_sub_mem E (dyadicCycChar_sub_one_mem E g)
    ((((dyadicTautChar E g)⁻¹ : E.Heckeˣ) : E.Hecke) •
      ribetCocycle G.ρ (dyadicTautChar E) Drib.lam h)

lemma dyadicTautChar_eq_one_of_restrict {g : Gal(New.Ω/F)}
    (hg : AlgEquiv.restrictNormalHom H g = 1) : dyadicTautChar E g = 1 := by
  ext
  change groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ)) = 1
  rw [hg, ← MonoidAlgebra.one_def, map_one]

lemma kappaBarVal_mul_of_mem {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀} {g h : Gal(New.Ω/F)}
    (hg : AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBarVal E Drib g = 0)
    (hh : AlgEquiv.restrictNormalHom H h = 1 ∧ kappaBarVal E Drib h = 0) :
    kappaBarVal E Drib (g * h) = 0 := by
  rw [kappaBarVal_cocycle, hg.2, hh.2, smul_zero, add_zero]

lemma kappaBarVal_one (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    kappaBarVal E Drib 1 = 0 := by
  have h1 := kappaBarVal_cocycle E (Drib := Drib) 1 1
  rw [mul_one, map_one, inv_one, Units.val_one, one_smul] at h1
  exact (add_left_cancel (a := kappaBarVal E Drib 1) (by simpa using h1.symm)).symm

lemma kappaBarVal_inv_of_mem {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀} {g : Gal(New.Ω/F)}
    (hg : AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBarVal E Drib g = 0) :
    kappaBarVal E Drib g⁻¹ = 0 := by
  have h1 := kappaBarVal_cocycle E (Drib := Drib) g g⁻¹
  rw [mul_inv_cancel, kappaBarVal_one, dyadicTautChar_eq_one_of_restrict E hg.1, inv_one,
    Units.val_one, one_smul, hg.2, zero_add] at h1
  exact h1.symm

/-- The kernel `U := ker(res_H) ∩ ker(κ̄) ≤ Gal(Ω/F)`. -/
def kerKappaBarAux (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) : Subgroup Gal(New.Ω/F) where
  carrier := { g : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBarVal E Drib g = 0 }
  mul_mem' {g h} hg hh := ⟨by rw [map_mul, hg.1, hh.1, mul_one], kappaBarVal_mul_of_mem E hg hh⟩
  one_mem' := ⟨map_one _, kappaBarVal_one E Drib⟩
  inv_mem' {g} hg := ⟨by rw [map_inv, hg.1, inv_one], kappaBarVal_inv_of_mem E hg⟩

end ModIReduction

section DescentTheorems

open scoped Pointwise

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- Some `2`-power lies in `I = ker E.φ` (since `E.x` is a non-zerodivisor in `R_hi(E.O₀)`). -/
theorem exists_two_pow_mem_dyadicEisensteinIdeal (E : DyadicCongruenceDatum F H D Θ_sharp) :
    ∃ m : ℕ, (2 : E.Hecke) ^ m ∈ dyadicEisensteinIdeal E := by
  have h3 : IsUnit (3 : ℤ_[2]) := PadicInt.isUnit_iff.mpr (by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by norm_num))
  let z : ℤ_[2] := (h3.unit : ℤ_[2]) ^ (E.k - 1) - 1
  have hz_ne : z ≠ 0 := by
    have hk : 1 < 3 ^ (E.k - 1) := one_lt_pow₀ (by norm_num) (by have := E.three_le_k; omega)
    rw [show z = ((3 ^ (E.k - 1) - 1 : ℕ) : ℤ_[2]) by simp [z, Nat.cast_sub hk.le]]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hk)
  refine ⟨z.valuation, ?_⟩
  have h2pow : (2 : ℤ_[2]) ^ z.valuation = ((PadicInt.unitCoeff hz_ne)⁻¹ : ℤ_[2]ˣ) * z := by
    have hmul := congrArg (fun t : ℤ_[2] ↦ ((PadicInt.unitCoeff hz_ne)⁻¹ : ℤ_[2]ˣ) * t)
      (PadicInt.unitCoeff_spec hz_ne)
    simpa [← mul_assoc] using hmul.symm
  have h2_mem : (2 : dyadicHiRingOver F H E.O₀ D.τ) ^ z.valuation ∈ Ideal.span {E.x} := by
    rw [show (2 : dyadicHiRingOver F H E.O₀ D.τ) ^ z.valuation =
        algebraMap ℤ_[2] _ ((2 : ℤ_[2]) ^ z.valuation) by rw [map_pow, map_ofNat], h2pow, map_mul]
    exact Ideal.mul_mem_left _ _ (E.k_cong h3.unit)
  rw [dyadicEisensteinIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    show (2 : E.Hecke) ^ z.valuation = algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
      ((2 : dyadicHiRingOver F H E.O₀ D.τ) ^ z.valuation) by rw [map_pow, map_ofNat], AlgHom.commutes]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr h2_mem

/-- `N̄` is a finite `2`-group (`BS2` L531). -/
theorem finite_NBar (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    Finite (NBar E Drib) := by
  classical
  let _ := ‹Algebra F New.Ω›; let _ := ‹Algebra H New.Ω›; let _ := ‹IsScalarTower F H New.Ω›
  obtain ⟨m, hm⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
  let _ : Algebra ℤ_[2] E.Hecke := (padicIntToHecke E).toAlgebra
  have _ : IsScalarTower ℤ_[2] E.O₀ E.Hecke := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change padicIntToHecke E a = _
      simp [padicIntToHecke, IsScalarTower.algebraMap_apply E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke,
        IsScalarTower.algebraMap_apply ℤ_[2] E.O₀ (dyadicHiRingOver F H E.O₀ D.τ)]
  have _ : Module.Finite E.O₀ (MonoidAlgebra E.O₀ (H ≃ₐ[F] H)) := Module.finite_def.mpr
    ⟨Finset.univ.image fun g : H ≃ₐ[F] H ↦ MonoidAlgebra.single g (1 : E.O₀), eq_top_iff.mpr fun x hx ↦ by
      clear hx
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact zero_mem _
      | add _ _ ha hb => exact add_mem ha hb
      | single g c =>
        rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : E.O₀) by simp]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ g))))⟩
  have _ : Module.Finite E.O₀ (minusGroupRing E.O₀ (H ≃ₐ[F] H) (cmConjAut F H)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ E.O₀ _).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Module.Finite E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ E.O₀ _).toLinearMap Ideal.Quotient.mk_surjective
  have _ := E.finiteO
  have _ : Module.Finite ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) := Module.Finite.trans E.O₀ _
  have _ := E.finite
  have _ : Module.Finite ℤ_[2] E.Hecke := Module.Finite.trans (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
  let _ : Module ℤ_[2] Drib.N := Module.compHom Drib.N (padicIntToHecke E)
  have _ : IsScalarTower ℤ_[2] E.Hecke Drib.N := ⟨fun a b n ↦ by
    change (padicIntToHecke E a * b) • n = (padicIntToHecke E a) • (b • n)
    rw [mul_smul]⟩
  have _ := Drib.finite
  have _ : Module.Finite ℤ_[2] Drib.N := Module.Finite.trans E.Hecke Drib.N
  let _ : Module ℤ_[2] (NBar E Drib) := Module.compHom (NBar E Drib) (padicIntToHecke E)
  have _ : IsScalarTower ℤ_[2] E.Hecke (NBar E Drib) := ⟨fun a b x ↦ by
    change (padicIntToHecke E a * b) • x = (padicIntToHecke E a) • (b • x)
    rw [mul_smul]⟩
  have hfin_bar : Module.Finite ℤ_[2] (NBar E Drib) :=
    Module.Finite.of_surjective ((dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Drib.N)).mkQ.restrictScalars ℤ_[2])
      (Submodule.Quotient.mk_surjective _)
  obtain ⟨S, hS⟩ := Module.finite_def.mp hfin_bar
  have hkill : ∀ y : NBar E Drib, ((2 : ℤ_[2]) ^ m) • y = 0 := fun y ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change (Submodule.Quotient.mk ((padicIntToHecke E ((2 : ℤ_[2]) ^ m)) • n) : NBar E Drib) = 0
    rw [map_pow, map_ofNat]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hm Submodule.mem_top)
  have _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  let qmap : (S → ZMod (2 ^ m)) → NBar E Drib := fun c ↦ ∑ s : S, (c s).val • (s : NBar E Drib)
  have hqsurj : Function.Surjective qmap := fun y ↦ by
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp (hS ▸ Submodule.mem_top : y ∈ Submodule.span ℤ_[2] (S : Set _))
    refine ⟨fun s ↦ PadicInt.toZModPow m (c s.1), ?_⟩
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdiff : c s.1 - ((PadicInt.toZModPow m (c s.1)).val : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ m} := by
      rw [show (2 : ℤ_[2]) ^ m = ((2 : ℕ) : ℤ_[2]) ^ m by norm_num, ← PadicInt.ker_toZModPow m,
        RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hdiff
    have hact : (c s.1 - ((PadicInt.toZModPow m (c s.1)).val : ℤ_[2])) • (s.1 : NBar E Drib) = 0 := by
      rw [hq, mul_comm, mul_smul, hkill, smul_zero]
    rw [sub_smul, sub_eq_zero] at hact
    exact_mod_cast hact.symm
  exact Finite.of_surjective qmap hqsurj

/-- `kerKappaBarAux` is an open normal subgroup of `Gal(Ω/F)` (via `G.continuous` + Artin–Rees). -/
theorem isOpen_and_normal_kerKappaBarAux (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    IsOpen (kerKappaBarAux E Drib : Set Gal(New.Ω/F)) ∧ (kerKappaBarAux E Drib).Normal := by
  refine ⟨?_, ⟨fun g hg x ↦ ⟨?_, ?_⟩⟩⟩
  · have hopen_H : IsOpen {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} := by
      obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := F) (M := H)
      have heq : {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} =
          ⋂ x ∈ S, {σ : Gal(New.Ω/F) | σ • algebraMap H New.Ω x = algebraMap H New.Ω x} := by
        ext σ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h x _ ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective ?_⟩
        · change σ (algebraMap H New.Ω x) = algebraMap H New.Ω x
          rw [← AlgEquiv.restrictNormal_commutes σ H x]
          change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H σ x) = algebraMap H New.Ω x; rw [h]; rfl
        · change algebraMap H New.Ω (σ.restrictNormal H x) = algebraMap H New.Ω x
          rw [AlgEquiv.restrictNormal_commutes σ H x]
          exact (hS ▸ Submodule.span_le.mpr fun y hy ↦ h y hy : (⊤ : Submodule F H) ≤
            { carrier := {y : H | σ (algebraMap H New.Ω y) = algebraMap H New.Ω y}
              zero_mem' := by simp
              add_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
              smul_mem' := fun c y hy ↦ by
                simp only [Set.mem_ofPred_eq] at hy ⊢
                rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply F H New.Ω c,
                  σ.commutes, hy, IsScalarTower.algebraMap_apply F H New.Ω c] }) Submodule.mem_top
      rw [heq]; exact S.finite_toSet.isOpen_biInter fun x _ ↦
        (New.isLocallyConstant_smul (Γ := Gal(New.Ω/F)) (algebraMap H New.Ω x)) {algebraMap H New.Ω x}
    have _ : IsNoetherianRing E.Hecke := dyadicHecke_isNoetherian E
    have _ : Module.Finite E.Hecke G.lattice := Module.Finite.iff_fg.mpr G.lattice_fg
    let Δ := ribetDelta G.ρ (dyadicTautChar E)
    have hΔ_le : Δ ≤ G.lattice := Submodule.span_le.mpr fun _ ⟨g, hg⟩ ↦ hg ▸
      G.lattice.sub_mem (G.ρ_mem_lattice g) (G.lattice.smul_mem _ (by simpa using G.ρ_mem_lattice 1))
    let N : Submodule E.Hecke G.lattice := Δ.comap G.lattice.subtype
    obtain ⟨m, hm⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
    let J : Ideal E.Hecke := Ideal.span {(2 : E.Hecke)}
    obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul J N
    have hJm : J ^ m ≤ dyadicEisensteinIdeal E := by
      rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]; exact hm
    let Urep : Set Gal(New.Ω/F) := {g : Gal(New.Ω/F) | ∃ y ∈ G.lattice,
      (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 = (2 : E.Hecke) ^ (k + m) • y}
    have hsub : {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} ∩ Urep ⊆
        (kerKappaBarAux E Drib : Set Gal(New.Ω/F)) := by
      intro g ⟨hgH, y, hyL, hy⟩
      refine ⟨hgH, ?_⟩
      have hψ1 := dyadicTautChar_eq_one_of_restrict E hgH
      have hgen_eq : ribetDeltaGen G.ρ (dyadicTautChar E) g =
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 := by
        simp [ribetDeltaGen, hψ1]
      have hgL : (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 ∈ G.lattice := by
        rw [hy]; exact G.lattice.smul_mem _ hyL
      have hgN : (⟨_, hgL⟩ : G.lattice) ∈ J ^ (k + m) • ⊤ ⊓ N := by
        refine ⟨?_, ?_⟩
        · rw [show (⟨_, hgL⟩ : G.lattice) = ((2 : E.Hecke) ^ (k + m)) • ⟨y, hyL⟩ from Subtype.ext hy]
          exact Submodule.smul_mem_smul
            (by rw [Ideal.span_singleton_pow]; exact Ideal.subset_span rfl) Submodule.mem_top
        · change (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 ∈ Δ
          rw [← hgen_eq]; exact Submodule.subset_span ⟨g, rfl⟩
      rw [hk (k + m) (Nat.le_add_right k m), Nat.add_sub_cancel_left] at hgN
      have hgIN : (⟨_, hgL⟩ : G.lattice) ∈ dyadicEisensteinIdeal E • N :=
        (Submodule.smul_mono hJm inf_le_right) hgN
      have hmemΔ : (⟨ribetDeltaGen G.ρ (dyadicTautChar E) g, Submodule.subset_span ⟨g, rfl⟩⟩ : Δ) ∈
          dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Δ) := by
        have hmem_ind : ∀ z ∈ dyadicEisensteinIdeal E • N,
            ∃ hz : z.1 ∈ Δ, (⟨z.1, hz⟩ : Δ) ∈ dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Δ) := by
          intro z hz
          refine Submodule.smul_induction_on hz
            (fun r hr n hn ↦ ⟨Δ.smul_mem r hn,
              Submodule.smul_mem_smul hr (Submodule.mem_top : (⟨n.1, hn⟩ : Δ) ∈ ⊤)⟩)
            (fun _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩ ↦ ⟨Δ.add_mem hx hy, add_mem hx' hy'⟩)
        obtain ⟨h1, h2⟩ := hmem_ind _ hgIN
        rwa [show (⟨ribetDeltaGen G.ρ (dyadicTautChar E) g, Submodule.subset_span ⟨g, rfl⟩⟩ : Δ) =
            ⟨_, h1⟩ from Subtype.ext hgen_eq]
      change (Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam g) : NBar E Drib) = 0
      rw [ribetCocycle, hψ1, inv_one, Units.val_one, one_smul, Submodule.Quotient.mk_eq_zero]
      have hmap : Submodule.map Drib.lam (dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Δ)) ≤
          dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Drib.N) := by
        rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
      exact hmap ⟨_, hmemΔ, rfl⟩
    exact Subgroup.isOpen_of_mem_nhds (kerKappaBarAux E Drib)
      (Filter.mem_of_superset ((hopen_H.inter (G.continuous (k + m))).mem_nhds
        ⟨map_one _, ⟨0, G.lattice.zero_mem, by simp⟩⟩) hsub)
  · rw [map_mul, map_mul, hg.1, mul_one, map_inv, mul_inv_cancel]
  · rw [kappaBarVal_cocycle, kappaBarVal_cocycle, hg.2, smul_zero, add_zero, map_mul,
      dyadicTautChar_eq_one_of_restrict E hg.1, mul_one, ← kappaBarVal_cocycle, mul_inv_cancel,
      kappaBarVal_one]

end DescentTheorems

end Cor72CocycleDescentHelper

end Lib.BrumerStark.DyadicRibet
