module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondAdeles2
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondWtTwoEis
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport bridge from totally real `[F : ℚ] = 1` to `ℚ` (`qExp` and `diamond`) -/
@[expose] public section
noncomputable section

open ModularForm NumberField UpperHalfPlane IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

lemma exists_finrank_one_bridge (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF1 : Module.finrank ℚ F = 1) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ (P₀ : PolarizationData F) (𝔫ℚ : (Ideal (𝓞 ℚ))⁰) (Φ : AdelicFn F ≃ₗ[ℂ] AdelicFn ℚ)
      (eIdeal : (Ideal (𝓞 F))⁰ ≃ (Ideal (𝓞 ℚ))⁰),
      Subsingleton (NarrowClassGroup F) ∧
      (∀ f, f ∈ ModularForms k (K1 𝔫) ↔ Φ f ∈ ModularForms k (K1 𝔫ℚ)) ∧
      (∀ f, f ∈ CuspForms k (K1 𝔫) ↔ Φ f ∈ CuspForms k (K1 𝔫ℚ)) ∧
      (∀ {f}, f ∈ ModularForms k (K1 𝔫) →
        (qExp ratDefaultPolData k (Φ f)).const 1 = (qExp P₀ k f).const 1 ∧
        ∀ 𝔪, (qExp ratDefaultPolData k (Φ f)).coeff (eIdeal 𝔪) = (qExp P₀ k f).coeff 𝔪) ∧
      (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
        ∃ 𝔞ℚ : idealsPrimeTo (narrowRayModulus 𝔫ℚ),
          ∀ f ∈ ModularForms k (K1 𝔫), Φ (diamond 𝔫 𝔞 f) = diamond 𝔫ℚ 𝔞ℚ (Φ f)) := by
  classical
  obtain ⟨D⟩ := nonempty_finrankOneCore F hF1
  have : Unique (InfinitePlace F) := ⟨⟨D.wF⟩, D.hwF⟩
  let P₀ := finrankOnePolData D
  let eIdeal := finrankOneIdealEquiv D
  let eAGL := finrankOneAGLEquiv D
  let Φ_H := finrankOneHalfSpaceEquiv D
  let Φ := finrankOneAdelicEquiv D
  have hMod := finrank_one_modForms_iff D k 𝔫
  have hCusp := finrank_one_cuspForms_iff D k 𝔫
  have : NeZero (Ideal.absNorm (eIdeal 𝔫).1) := ⟨(rat_ideal_eq_span_absNorm (eIdeal 𝔫)).2.ne'⟩
  refine ⟨P₀, eIdeal 𝔫, Φ, eIdeal, D.hsub_nc, hMod, hCusp, fun {f} hf ↦ ?_, fun 𝔞 ↦ ?_⟩
  · have hfℚ := (hMod f).mp hf
    let φ := component P₀ 1 f
    let Fcl := ratAdelicToClassicalMF hfℚ
    have hrep1 : componentRep P₀ 1 = 1 := Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [componentRep, P₀, finrankOnePolData, diagGL]
    have hK1_of (m : GL (Fin 2) (𝓞 F)) (h10 : m 1 0 = 0) (h11 : m 1 1 = 1) :
        diagEmb (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F) m) ∈ K1 𝔫 := by
      have hm : diagEmb (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F) m) =
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]) m :=
        Units.ext <| Matrix.ext fun i j ↦ by
          change (algebraMap F 𝔸ᶠ[𝓞 F, F]) ((algebraMap (𝓞 F) F) (m i j)) =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m i j)
          exact (IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] _).symm
      rw [hm, mem_level1_iff]
      refine ⟨fun i j ↦ (integralAdeles (𝓞 F) F).algebraMap_mem _,
        fun i j ↦ by rw [← map_inv]; exact (integralAdeles (𝓞 F) F).algebraMap_mem _, ?_, ?_⟩
      · exact (show (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m 1 0),
          (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) = 0 from
          Subtype.ext (by change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m 1 0) = 0; rw [h10, map_zero])) ▸
          zero_mem _
      · exact (show (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m 1 1),
          (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) - 1 = 0 from
          Subtype.ext (by
            change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m 1 1) - 1 = 0
            rw [h11, map_one, sub_self])) ▸ zero_mem _
    have hper1 : IsPeriodic (periodIdeal P₀ 1) φ := fun β hβ z ↦ by
      obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
        (by simpa [periodIdeal, P₀, finrankOnePolData,
          TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, D.hdual1] using hβ)
      have hU : diagEmb (Matrix.GeneralLinearGroup.upperRightHom β) ∈ K1 𝔫 :=
        (show Matrix.GeneralLinearGroup.upperRightHom β =
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F) (Matrix.GeneralLinearGroup.upperRightHom b)
          from Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [← hb]) ▸
          hK1_of (Matrix.GeneralLinearGroup.upperRightHom b) (by simp) (by simp)
      have ha1 := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1
        (Matrix.GeneralLinearGroup.upperRightHom β) (by simp [mem_GL2Plus_iff]) 1) z
      have hinv_u := mem_invariantSubmodule_iff.mp hf.1.1.2 _ hU
        (Matrix.GeneralLinearGroup.upperRightHom β • z) 1
      rw [one_mul] at hinv_u
      rw [mul_one, slash_upperRightHom, ← upperRightHom_smul, hinv_u] at ha1
      change f (addReal β z) (componentRep P₀ 1) = f z (componentRep P₀ 1)
      rw [hrep1, ← upperRightHom_smul]
      exact ha1
    have hunit1 : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ z,
        φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z := fun ε hε z ↦ by
      let mε : GL (Fin 2) (𝓞 F) :=
        ⟨Matrix.diagonal ![(ε : 𝓞 F), 1], Matrix.diagonal ![((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F), 1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      have hU : diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) ∈ K1 𝔫 :=
        (show diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 =
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F) mε from
          Units.ext <| Matrix.ext fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [diagGLF, TauCeti.diagGL_apply, mε]) ▸
          hK1_of mε (by simp [mε]) (by simp [mε])
      have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε
      have hε1 : Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 := by
        simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
      have hεdet : ((diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det : F) = (ε : F) := by
        simp [diagGLF]
      have ha1 := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)
        (by rw [mem_GL2Plus_iff, hεdet]; exact hεpos) 1) z
      have hden (w : InfinitePlace F) :
          UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by
        simp [toGLReal, diagGLF, TauCeti.diagGL_apply, UpperHalfPlane.denom]
      have hdet : detNormFactor k (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) = 1 := by
        rw [detNormFactor, hεdet, hε1]
        simp
      have hinv_u := mem_invariantSubmodule_iff.mp hf.1.1.2 _ hU
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) 1
      rw [one_mul] at hinv_u
      rw [mul_one] at ha1
      rw [slash, automorphyFactor, hdet, one_mul, Finset.prod_eq_one (fun w _ ↦ by rw [hden w, one_zpow]),
        one_mul, hinv_u] at ha1
      change f (diagGLF _ 1 • z) (componentRep P₀ 1) = f z (componentRep P₀ 1)
      rw [hrep1]
      exact ha1
    have hcoeff_eq (n : ℕ) :
        fourierCoeff (periodIdeal P₀ 1) φ (D.e.symm (n : ℚ)) = (qExpansion 1 Fcl).coeff n := by
      refine ModularFormClass.qExpansion_coeff_unique
        (c := fun m : ℕ ↦ fourierCoeff (periodIdeal P₀ 1) φ (D.e.symm (m : ℚ)))
        (f := Fcl) one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _) (fun τ ↦ ?_) n
      have hhas := hasSum_fourier (hf.1.2 _) hper1 (by simpa only [← hrep1] using hf.2 1)
        hunit1 (fun _ : InfinitePlace F ↦ τ)
      have hrepℚ : componentRep ratDefaultPolData 1 = 1 :=
        Units.ext <| Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [componentRep, ratDefaultPolData, diagGL]
      have hφ_eq : φ (fun _ : InfinitePlace F ↦ τ) = Fcl τ := by
        change f (fun _ ↦ τ) (componentRep P₀ 1) = Φ f (fun _ ↦ τ) (componentRep ratDefaultPolData 1)
        rw [hrep1, hrepℚ]
        dsimp [Φ, finrankOneAdelicEquiv]
        rw [map_one]
        rfl
      rw [show f (fun _ : InfinitePlace F ↦ τ) (componentRep P₀ 1) = Fcl τ from hφ_eq] at hhas
      have hdual_mem (m : ℕ) :
          D.e.symm (m : ℚ) ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P₀ 1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (periodIdeal P₀ 1 : FractionalIdeal (𝓞 F)⁰ F) = 1 from by
          simp [periodIdeal, P₀, finrankOnePolData,
            TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, D.hdual1],
          D.hdual1, FractionalIdeal.mem_one_iff]
        exact ⟨(m : 𝓞 F), by simp [D.he_symm]⟩
      have hinj : Function.Injective (fun m : ℕ ↦
          (⟨D.e.symm (m : ℚ), hdual_mem m⟩ :
            {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P₀ 1 : FractionalIdeal (𝓞 F)⁰ F)})) :=
        fun a b hab ↦ Nat.cast_injective (D.e.symm.injective (congrArg Subtype.val hab))
      refine ((Function.Injective.hasSum_iff (f := fun b :
          {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P₀ 1 : FractionalIdeal (𝓞 F)⁰ F)} ↦
          fourierCoeff (periodIdeal P₀ 1) φ b.1 * eF b.1 (fun _ ↦ τ)) hinj ?_).mpr hhas).congr_fun
        fun m ↦ ?_
      · rintro ⟨b, hb⟩ hb_not
        by_contra h0
        obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
          (by simpa [periodIdeal, P₀, finrankOnePolData,
            TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, D.hdual1] using hb)
        let z : ℤ := Rat.ringOfIntegersEquiv (D.eO a)
        have hz : (z : ℚ) = D.e b := by
          rw [Rat.ringOfIntegersEquiv_apply_coe (D.eO a)]
          exact (D.heO a).trans (congrArg D.e ha)
        have hnn : 0 ≤ D.e b :=
          (fourierCoeff_support_totallyPositive (hf.1.2 _) hper1
            (by simpa only [← hrep1] using hf.2 1) hunit1 (left_ne_zero_of_mul h0)).elim
            (fun h ↦ by rw [show b = 0 from h, map_zero])
            fun hp ↦ by
              exact_mod_cast (by
                have hp' := NumberField.isTotallyPositive_iff.mp hp D.wF
                  (NumberField.IsTotallyReal.isReal _)
                rw [show InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal D.wF) b =
                  realEmb D.wF b from rfl, D.hreal] at hp'
                simpa [realEmb, map_ratCast] using hp'.le : (0 : ℝ) ≤ (D.e b : ℝ))
        have hz_nat : (z.toNat : ℚ) = D.e b := by
          rw [← Int.cast_natCast z.toNat,
            Int.toNat_of_nonneg (show 0 ≤ z from by exact_mod_cast hz.symm ▸ hnn), hz]
        exact hb_not ⟨z.toNat, Subtype.ext <| D.e.injective (by simpa [D.he_symm] using hz_nat)⟩
      · simp only [Function.comp_apply]
        congr 1
        simp only [eF, Function.Periodic.qParam, Fintype.sum_unique, ← Complex.exp_natCast_mul]
        congr 1
        simp [realEmb]
        ring
    have hp := rat_qExp_of_classical Fcl
    have heq := qExp_eq_of_classical_eq hfℚ Fcl fun _ ↦ rfl
    have hnf0 : normFactor P₀ k 1 = 1 := by simp [normFactor, P₀, finrankOnePolData]
    refine ⟨by
      change (qExp ratDefaultPolData k (Φ f)).const 1 =
        fourierCoeff (periodIdeal P₀ 1) φ 0 * normFactor P₀ k 1
      rw [heq, hp.1, hnf0, mul_one, show (0 : F) = D.e.symm ((0 : ℕ) : ℚ) from by simp, hcoeff_eq 0],
      fun 𝔪 ↦ ?_⟩
    have hnfc : normFactor P₀ k (posGeneratorClass 𝔪) = 1 := by
      simp [normFactor, P₀, finrankOnePolData]
    let n := Ideal.absNorm (eIdeal 𝔪).1
    have hnm : (posGenerator P₀ 𝔪) = D.e.symm (n : ℚ) := by
      have hgen := posGenerator_spec P₀ 𝔪
      have hspan_n : ((eIdeal 𝔪).1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (n : ℚ) := by
        rw [(rat_ideal_eq_span_absNorm (eIdeal 𝔪)).1, FractionalIdeal.coeIdeal_span_singleton,
          map_natCast]
      have hspan_e : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (D.e (posGenerator P₀ 𝔪)) =
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (n : ℚ) := by
        rw [← hspan_n]
        ext q
        simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def, FractionalIdeal.mem_coeIdeal]
        refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha1, haq⟩ ↦ ?_⟩
        · have hmem : D.e.symm q ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P₀ 𝔪) := by
            rw [FractionalIdeal.mem_spanSingleton]
            refine ⟨D.eO.symm a, D.e.injective ?_⟩
            rw [Algebra.smul_def, map_mul, D.e.apply_symm_apply, ← ha]
            have ha' : D.e (algebraMap (𝓞 F) F (D.eO.symm a)) = (a : ℚ) := by
              rw [← D.heO, D.eO.apply_symm_apply]
            exact congrArg (· * D.e (posGenerator P₀ 𝔪)) ha'
          rw [hgen.2, show (P₀.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) = 1 from rfl,
            mul_one, FractionalIdeal.mem_coeIdeal] at hmem
          obtain ⟨b, hb1, hbq⟩ := hmem
          refine ⟨D.eO b, Ideal.mem_map_of_mem _ hb1, ?_⟩
          change (D.eO b : ℚ) = q
          rw [D.heO]
          change D.e (algebraMap (𝓞 F) F b) = q
          rw [hbq, D.e.apply_symm_apply]
        · dsimp only [eIdeal, finrankOneIdealEquiv] at ha1
          obtain ⟨b, hb1, hba⟩ := (Ideal.mem_map_iff_of_surjective _ D.eO.surjective).mp ha1
          have hmem2 : (b : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P₀ 𝔪) := by
            rw [hgen.2, show (P₀.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) = 1 from rfl,
              mul_one, FractionalIdeal.mem_coeIdeal]
            exact ⟨b, hb1, rfl⟩
          rw [FractionalIdeal.mem_spanSingleton] at hmem2
          obtain ⟨c, hc⟩ := hmem2
          refine ⟨D.eO c, ?_⟩
          rw [← haq, ← hba]
          change (D.eO c : ℚ) * D.e (posGenerator P₀ 𝔪) = (D.eO b : ℚ)
          rw [D.heO, D.heO, ← map_mul, ← Algebra.smul_def, hc]
      obtain ⟨w, hw⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan_e
      have hpos1 : 0 < D.e (posGenerator P₀ 𝔪) := by
        exact_mod_cast (by
          have h0 := NumberField.isTotallyPositive_iff.mp hgen.1 D.wF
            (NumberField.IsTotallyReal.isReal _)
          rw [show InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal D.wF) _ =
            realEmb D.wF _ from rfl, D.hreal] at h0
          simpa [realEmb, map_ratCast] using h0 : (0 : ℝ) < (D.e (posGenerator P₀ 𝔪) : ℝ))
      have hpos2 : (0 : ℚ) < n := Nat.cast_pos.mpr (rat_ideal_eq_span_absNorm (eIdeal 𝔪)).2
      exact (Int.isUnit_iff.mp (w.isUnit.map Rat.ringOfIntegersEquiv)).elim
        (fun h1 ↦ by
          have hw1 : w = 1 := Units.ext (Rat.ringOfIntegersEquiv.injective (by simpa using h1))
          rw [Units.smul_def, Algebra.smul_def, hw1, Units.val_one, map_one, one_mul] at hw
          exact D.e.injective (by simp [hw]))
        fun hm1 ↦ by
          have hwm1 : w = -1 := Units.ext (Rat.ringOfIntegersEquiv.injective (by simpa using hm1))
          rw [Units.smul_def, Algebra.smul_def, hwm1, Units.val_neg, Units.val_one, map_neg,
            map_one, neg_one_mul] at hw
          exfalso
          linarith
    change (qExp ratDefaultPolData k (Φ f)).coeff (eIdeal 𝔪) =
      fourierCoeff (periodIdeal P₀ (posGeneratorClass 𝔪))
        (component P₀ (posGeneratorClass 𝔪) f)
        (posGenerator P₀ 𝔪) * normFactor P₀ k (posGeneratorClass 𝔪)
    rw [heq, hp.2 (eIdeal 𝔪), hnfc, mul_one,
      @Subsingleton.elim _ D.hsub_nc (posGeneratorClass 𝔪) 1, hnm, hcoeff_eq n]
  · obtain ⟨𝔞ℚ, hu⟩ := D.hdia_tr 𝔫 𝔞
    refine ⟨𝔞ℚ, fun f hf ↦ ?_⟩
    have hfℚ := (hMod f).mp hf
    ext z g
    let u_err := Units.map D.eA.toMonoidHom (primeToIdele 𝔫 𝔞) * (primeToIdele (eIdeal 𝔫) 𝔞ℚ)⁻¹
    have heq : eAGL (scalarGL (primeToIdele 𝔫 𝔞)) =
        scalarGL (primeToIdele (eIdeal 𝔫) 𝔞ℚ) * scalarGL u_err :=
      Units.ext <| Matrix.ext fun i j ↦ by
        have hu_mul : D.eA (primeToIdele 𝔫 𝔞 : 𝔸ᶠ[𝓞 F, F]) =
            (primeToIdele (eIdeal 𝔫) 𝔞ℚ : 𝔸ᶠ[𝓞 ℚ, ℚ]) * (u_err : 𝔸ᶠ[𝓞 ℚ, ℚ]) :=
          congrArg Units.val (show Units.map D.eA.toMonoidHom (primeToIdele 𝔫 𝔞) =
            primeToIdele (eIdeal 𝔫) 𝔞ℚ * u_err by
            dsimp [u_err]; rw [mul_comm (primeToIdele (eIdeal 𝔫) 𝔞ℚ), inv_mul_cancel_right])
        fin_cases i <;> fin_cases j <;>
          simp [eAGL, finrankOneAGLEquiv, scalarGL, Matrix.GeneralLinearGroup.coe_scalar] <;>
          exact hu_mul
    have hmul : eAGL.symm g * scalarGL (primeToIdele 𝔫 𝔞) =
        eAGL.symm (g * scalarGL (primeToIdele (eIdeal 𝔫) 𝔞ℚ) * scalarGL u_err) := calc
      eAGL.symm g * scalarGL (primeToIdele 𝔫 𝔞)
          = eAGL.symm g * eAGL.symm (eAGL (scalarGL (primeToIdele 𝔫 𝔞))) := by
            rw [eAGL.symm_apply_apply]
      _ = eAGL.symm (g * scalarGL (primeToIdele (eIdeal 𝔫) 𝔞ℚ) * scalarGL u_err) := by
            rw [heq, map_mul, ← mul_assoc, ← map_mul, ← map_mul]
    have hinv_u := mem_invariantSubmodule_iff.mp hfℚ.1.1.2 (scalarGL u_err) hu z
      (g * scalarGL (primeToIdele (eIdeal 𝔫) 𝔞ℚ))
    rw [show (Φ (diamond 𝔫 𝔞 f)) z g = f (Φ_H.symm z) (eAGL.symm g * scalarGL (primeToIdele 𝔫 𝔞))
      from rfl, hmul]
    exact hinv_u

end Lib.HilbertModularForms.Geometry.Engine
