module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondAdeles
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Geometry.Engine.RationalCurveBridge
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Lemma

/-! # Structural bridge data and ModularForms/CuspForms equivalence for `[F : ℚ] = 1` -/
@[expose] public section
noncomputable section

open ModularForm NumberField UpperHalfPlane IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Core ring, adele, place, trace/norm, and dual-ideal equivalences for `[F : ℚ] = 1`. -/
structure FinrankOneCore (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] where
  e : F ≃+* ℚ
  eO : 𝓞 F ≃+* 𝓞 ℚ
  heO : ∀ a : 𝓞 F, (eO a : ℚ) = e (a : F)
  eA : 𝔸ᶠ[𝓞 F, F] ≃+* 𝔸ᶠ[𝓞 ℚ, ℚ]
  heA_alg : ∀ x : F, eA (algebraMap F _ x) = algebraMap ℚ _ (e x)
  heA_int : ∀ x : 𝔸ᶠ[𝓞 F, F], eA x ∈ integralAdeles (𝓞 ℚ) ℚ ↔ x ∈ integralAdeles (𝓞 F) F
  hsub_nc : Subsingleton (NarrowClassGroup F)
  hdia_tr : ∀ (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
    let 𝔫ℚ : (Ideal (𝓞 ℚ))⁰ := ⟨𝔫.1.map eO.toRingHom, idealMapNeZero eO 𝔫.2⟩
    ∃ 𝔞ℚ : idealsPrimeTo (narrowRayModulus 𝔫ℚ),
      (scalarGL (Units.map eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
        (primeToIdele 𝔫ℚ 𝔞ℚ)⁻¹) : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ K1 𝔫ℚ
  wF : InfinitePlace F
  hwF : ∀ y : InfinitePlace F, y = wF
  he_symm : ∀ q : ℚ, e.symm q = algebraMap ℚ F q
  hreal : ∀ x : F, realEmb wF x = realEmb Rat.infinitePlace (e x)
  htr : ∀ x : F, Algebra.trace ℚ F x = e x
  hnorm : ∀ x : F, Algebra.norm ℚ x = e x
  hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) = 1

def finrankOnePolData {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : PolarizationData F where
  t := fun _ ↦ 1
  mk_t := fun c ↦ @Subsingleton.elim _ D.hsub_nc _ c
  ϖ := fun _ ↦ 1
  toFractionalIdeal_ϖ := fun _ ↦ Units.ext <| by
    simp [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, D.hdual1]

def finrankOneIdealEquiv {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : (Ideal (𝓞 F))⁰ ≃ (Ideal (𝓞 ℚ))⁰ where
  toFun 𝔪 := ⟨𝔪.1.map D.eO.toRingHom, idealMapNeZero D.eO 𝔪.2⟩
  invFun 𝔪ℚ := ⟨𝔪ℚ.1.map D.eO.symm.toRingHom, idealMapNeZero D.eO.symm 𝔪ℚ.2⟩
  left_inv 𝔪 := Subtype.ext (by simp [Ideal.map_map])
  right_inv 𝔪ℚ := Subtype.ext (by simp [Ideal.map_map])

def finrankOneGLEquiv {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : GL (Fin 2) F ≃* GL (Fin 2) ℚ where
  toFun := Matrix.GeneralLinearGroup.map D.e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map D.e.symm.toRingHom
  left_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ D.e.symm_apply_apply _
  right_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ D.e.apply_symm_apply _
  map_mul' _ _ := map_mul _ _ _

def finrankOneAGLEquiv {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ≃* GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] where
  toFun := Matrix.GeneralLinearGroup.map D.eA.toRingHom
  invFun := Matrix.GeneralLinearGroup.map D.eA.symm.toRingHom
  left_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ D.eA.symm_apply_apply _
  right_inv _ := Units.ext <| Matrix.ext fun _ _ ↦ D.eA.apply_symm_apply _
  map_mul' _ _ := map_mul _ _ _

def finrankOneHalfSpaceEquiv {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : HilbertHalfSpace F ≃ HilbertHalfSpace ℚ where
  toFun z _ := z D.wF
  invFun z _ := z Rat.infinitePlace
  left_inv z := funext fun w ↦ congrArg z (D.hwF w).symm
  right_inv z := funext fun w ↦ congrArg z (rat_infinitePlace_uniq w).symm

def finrankOneAdelicEquiv {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) : AdelicFn F ≃ₗ[ℂ] AdelicFn ℚ where
  toFun f z g := f ((finrankOneHalfSpaceEquiv D).symm z) ((finrankOneAGLEquiv D).symm g)
  invFun f z g := f (finrankOneHalfSpaceEquiv D z) (finrankOneAGLEquiv D g)
  left_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma nonempty_finrankOneCore (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF1 : Module.finrank ℚ F = 1) : Nonempty (FinrankOneCore F) := by
  classical
  obtain ⟨e⟩ := nonempty_ringEquiv_rat_of_finrank_eq_one F hF1
  let e_int : F →ₐ[ℤ] ℚ := { e.toRingHom with commutes' := fun n ↦ by simp }
  let e'_int : ℚ →ₐ[ℤ] F := { e.symm.toRingHom with commutes' := fun n ↦ by simp }
  let eO : 𝓞 F ≃+* 𝓞 ℚ :=
    { toFun := fun a ↦ ⟨e a.1, a.2.map e_int⟩
      invFun := fun b ↦ ⟨e.symm b.1, b.2.map e'_int⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1)
      map_mul' := fun _ _ ↦ Subtype.ext (e.map_mul _ _)
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _) }
  obtain ⟨eA, heA_alg, heA_int, hsub_nc, hdia_tr⟩ := exists_finrank_one_adeles F e eO fun _ ↦ rfl
  have hcard : Fintype.card (InfinitePlace F) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank, hF1]
  obtain ⟨wF, hwF⟩ := Fintype.card_eq_one_iff.mp hcard
  have he_symm (q : ℚ) : e.symm q = algebraMap ℚ F q := e.injective (by simp [map_ratCast])
  have hx_alg (x : F) : x = algebraMap ℚ F (e x) := by rw [← he_symm, e.symm_apply_apply]
  have hreal (x : F) : realEmb wF x = realEmb Rat.infinitePlace (e x) := by
    conv_lhs => rw [hx_alg x]
    exact RingHom.congr_fun
      (Subsingleton.elim ((realEmb wF).comp (algebraMap ℚ F)) (realEmb Rat.infinitePlace)) (e x)
  have htr (x : F) : Algebra.trace ℚ F x = e x := by
    conv_lhs => rw [hx_alg x, Algebra.trace_algebraMap, hF1, one_smul]
  have hnorm (x : F) : Algebra.norm ℚ x = e x := by
    conv_lhs => rw [hx_alg x, Algebra.norm_algebraMap, hF1, pow_one]
  have hmem1 (y : F) :
      y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ e y ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    simp only [FractionalIdeal.mem_one_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eO a, by rw [← ha]; rfl⟩,
      fun ⟨b, hb⟩ ↦ ⟨eO.symm b, e.injective (by rw [← hb]; exact e.apply_symm_apply (b : ℚ))⟩⟩
  have hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    refine FractionalIdeal.ext fun x ↦ ?_
    have hiff : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔
        e x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      simp only [FractionalIdeal.dual, one_ne_zero, ↓reduceDIte]
      refine ⟨fun hx q hq ↦ ?_, fun hx y hy ↦ ?_⟩
      · have hq' : e.symm q ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          (hmem1 (e.symm q)).mpr (by rw [e.apply_symm_apply]; exact hq)
        have htr_eq : Algebra.trace ℚ ℚ (e x * q) = Algebra.trace ℚ F (x * e.symm q) := by
          rw [show e x * q = algebraMap ℚ ℚ (e x * q) from rfl, Algebra.trace_algebraMap,
            Module.finrank_self, one_smul, htr, map_mul, e.apply_symm_apply]
        change Algebra.trace ℚ ℚ (e x * q) ∈ (1 : Submodule ℤ ℚ)
        rw [htr_eq]
        exact hx (e.symm q) hq'
      · have htr_eq : Algebra.trace ℚ F (x * y) = Algebra.trace ℚ ℚ (e x * e y) := by
          rw [htr, map_mul, show e x * e y = algebraMap ℚ ℚ (e x * e y) from rfl,
            Algebra.trace_algebraMap, Module.finrank_self, one_smul]
          rfl
        change Algebra.trace ℚ F (x * y) ∈ (1 : Submodule ℤ ℚ)
        rw [htr_eq]
        exact hx (e y) ((hmem1 y).mp hy)
    rw [hiff, rat_dual_one_eq_one, ← hmem1 x]
  exact ⟨{
    e := e
    eO := eO
    heO := fun _ ↦ rfl
    eA := eA
    heA_alg := heA_alg
    heA_int := heA_int
    hsub_nc := hsub_nc
    hdia_tr := hdia_tr
    wF := wF
    hwF := hwF
    he_symm := he_symm
    hreal := hreal
    htr := htr
    hnorm := hnorm
    hdual1 := hdual1 }⟩

lemma finrank_one_modForms_iff {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F) :
    f ∈ ModularForms k (K1 𝔫) ↔
      finrankOneAdelicEquiv D f ∈ ModularForms k (K1 (finrankOneIdealEquiv D 𝔫)) := by
  let eIdeal := finrankOneIdealEquiv D
  let eGL := finrankOneGLEquiv D
  let eAGL := finrankOneAGLEquiv D
  let Φ_H := finrankOneHalfSpaceEquiv D
  let Φ := finrankOneAdelicEquiv D
  have heGL_pos (γ : GL (Fin 2) F) : eGL γ ∈ GL2Plus ℚ ↔ γ ∈ GL2Plus F := by
    have hdet_eq : D.e (γ.det : F) = ((eGL γ).det : ℚ) := by
      dsimp only [eGL, finrankOneGLEquiv]
      simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    rw [mem_GL2Plus_iff, mem_GL2Plus_iff, NumberField.isTotallyPositive_iff,
      NumberField.isTotallyPositive_iff]
    refine ⟨fun h w _ ↦ ?_, fun h w _ ↦ ?_⟩
    · obtain rfl := D.hwF w
      rw [show InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal D.wF) _ =
        realEmb D.wF _ from rfl, D.hreal, hdet_eq]
      exact h Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
    · obtain rfl := rat_infinitePlace_uniq w
      rw [show InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal Rat.infinitePlace) _ =
        realEmb Rat.infinitePlace _ from rfl, ← hdet_eq, ← D.hreal]
      exact h D.wF (NumberField.IsTotallyReal.isReal _)
  have hslash (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) :
      slash k (eGL γ) (fun w ↦ φ (Φ_H.symm w)) (Φ_H z) = slash k γ φ z := by
    have hto : toGLReal Rat.infinitePlace (eGL γ) = toGLReal D.wF γ :=
      Units.ext <| Matrix.ext fun i j ↦ by simp [toGLReal, eGL, finrankOneGLEquiv, D.hreal]
    have hsm : eGL γ • Φ_H z = Φ_H (γ • z) := funext fun w ↦ by
      rw [rat_infinitePlace_uniq w]
      change toGLReal Rat.infinitePlace (eGL γ) • z D.wF = toGLReal D.wF γ • z D.wF
      rw [hto]
    have hdet : detNormFactor k (eGL γ) = detNormFactor k γ := by
      simp [detNormFactor, D.hnorm, show ((eGL γ).det : ℚ) = D.e (γ.det : F) from by
        dsimp only [eGL, finrankOneGLEquiv]
        simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
    have hprod : ∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w (eGL γ)) (Φ_H z w)) ^ (-k) =
        ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k) := by
      rw [Finset.prod_eq_single Rat.infinitePlace (fun w _ hw ↦ absurd (rat_infinitePlace_uniq w) hw)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.prod_eq_single D.wF (fun w _ hw ↦ absurd (D.hwF w) hw)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hto, Φ_H, finrankOneHalfSpaceEquiv]
    simp only [slash, automorphyFactor, hdet, hprod, hsm]
    rw [Φ_H.symm_apply_apply]
  have hdiag (γ : GL (Fin 2) F) : eAGL (diagEmb γ) = diagEmb (eGL γ) :=
    Units.ext <| Matrix.ext fun i j ↦ by
      simp [eAGL, eGL, finrankOneAGLEquiv, finrankOneGLEquiv, diagEmb, D.heA_alg]
  have hdiag_symm (γ : GL (Fin 2) ℚ) : eAGL.symm (diagEmb γ) = diagEmb (eGL.symm γ) :=
    eAGL.injective (by rw [eAGL.apply_symm_apply, hdiag, eGL.apply_symm_apply])
  have hK1 (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : eAGL g ∈ K1 (eIdeal 𝔫) ↔ g ∈ K1 𝔫 := by
    let eAO : integralAdeles (𝓞 F) F ≃+* integralAdeles (𝓞 ℚ) ℚ :=
      { toFun := fun x ↦ ⟨D.eA x.1, (D.heA_int x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨D.eA.symm y.1, (D.heA_int _).mp (by simp)⟩
        left_inv := fun _ ↦ Subtype.ext (D.eA.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (D.eA.apply_symm_apply _)
        map_mul' := fun _ _ ↦ Subtype.ext (D.eA.map_mul _ _)
        map_add' := fun _ _ ↦ Subtype.ext (D.eA.map_add _ _) }
    have hcomp : completedIdeal ℚ (eIdeal 𝔫).1 = (completedIdeal F 𝔫.1).map eAO.toRingHom := by
      rw [completedIdeal_def, completedIdeal_def,
        show (eIdeal 𝔫).1 = 𝔫.1.map D.eO.toRingHom from rfl, Ideal.map_map, Ideal.map_map]
      congr 1
      refine RingHom.ext fun a ↦ Subtype.ext ?_
      change algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] (D.eO a) = D.eA (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] a)
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], D.heA_alg,
        IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ 𝔸ᶠ[𝓞 ℚ, ℚ]]
      exact congrArg (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ]) (D.heO a)
    have hmem_comp (x : integralAdeles (𝓞 F) F) :
        eAO x ∈ completedIdeal ℚ (eIdeal 𝔫).1 ↔ x ∈ completedIdeal F 𝔫.1 := by
      rw [hcomp]
      exact ⟨fun hx ↦ by
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ eAO.surjective).mp hx
        rwa [eAO.injective hyx] at hy, fun hx ↦ Ideal.mem_map_of_mem _ hx⟩
    have hmap_entry (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i j : Fin 2) :
        ((eAGL M : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j =
          D.eA ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) := rfl
    simp only [K1, mem_level1_iff, ← map_inv]
    refine ⟨fun ⟨hg, hg', h10, h11⟩ ↦ ⟨fun i j ↦ (D.heA_int _).mp (by rw [← hmap_entry]; exact hg i j),
      fun i j ↦ (D.heA_int _).mp (by rw [← hmap_entry]; exact hg' i j),
      (hmem_comp _).mp (by convert h10 using 1; exact Subtype.ext (hmap_entry g 1 0).symm),
      (hmem_comp _).mp (by
        convert h11 using 1
        exact Subtype.ext (by rw [map_sub, map_one]; exact congrArg (· - 1) (hmap_entry g 1 1).symm))⟩,
      fun ⟨hg, hg', h10, h11⟩ ↦ ⟨fun i j ↦ by rw [hmap_entry]; exact (D.heA_int _).mpr (hg i j),
      fun i j ↦ by rw [hmap_entry]; exact (D.heA_int _).mpr (hg' i j),
      by convert (hmem_comp _).mpr h10 using 1; exact Subtype.ext (hmap_entry g 1 0),
      by
        convert (hmem_comp _).mpr h11 using 1
        exact Subtype.ext (by rw [map_sub, map_one]; exact congrArg (· - 1) (hmap_entry g 1 1))⟩⟩
  have ht1 : Filter.Tendsto Φ_H Lib.HilbertModularForms.atImInfty Lib.HilbertModularForms.atImInfty :=
    Filter.tendsto_comap_iff.mpr <| Filter.tendsto_pi.mpr fun _ ↦
      (Filter.tendsto_pi.mp (Filter.tendsto_comap
        (f := fun (z : HilbertHalfSpace F) (w : InfinitePlace F) ↦ (z w).im))) D.wF
  have ht2 : Filter.Tendsto Φ_H.symm Lib.HilbertModularForms.atImInfty Lib.HilbertModularForms.atImInfty :=
    Filter.tendsto_comap_iff.mpr <| Filter.tendsto_pi.mpr fun _ ↦
      (Filter.tendsto_pi.mp (Filter.tendsto_comap
        (f := fun (z : HilbertHalfSpace ℚ) (w : InfinitePlace ℚ) ↦ (z w).im))) Rat.infinitePlace
  have haut : f ∈ automorphicSubmodule k ↔ Φ f ∈ automorphicSubmodule k := by
    simp only [mem_automorphicSubmodule_iff]
    refine ⟨fun h γ hγ g ↦ funext fun z ↦ ?_, fun h γ hγ g ↦ funext fun z ↦ ?_⟩
    · have h1 := hslash (eGL.symm γ) (fun w ↦ f w (diagEmb (eGL.symm γ) * eAGL.symm g)) (Φ_H.symm z)
      have h2 : (fun w ↦ f (Φ_H.symm w) (diagEmb (eGL.symm γ) * eAGL.symm g)) =
          fun w ↦ Φ f w (diagEmb γ * g) := funext fun w ↦ by
        dsimp [Φ, finrankOneAdelicEquiv]; rw [map_mul, hdiag_symm]
      rw [eGL.apply_symm_apply, Φ_H.apply_symm_apply, h2] at h1
      rw [h1]
      exact congrFun
        (h (eGL.symm γ) ((heGL_pos (eGL.symm γ)).mp (by rwa [eGL.apply_symm_apply])) (eAGL.symm g))
        (Φ_H.symm z)
    · have h1 := hslash γ (fun w ↦ f w (diagEmb γ * g)) z
      have h2 : (fun w ↦ f (Φ_H.symm w) (diagEmb γ * g)) =
          fun w ↦ Φ f w (diagEmb (eGL γ) * eAGL g) := funext fun w ↦ by
        dsimp [Φ, finrankOneAdelicEquiv]
        rw [map_mul, hdiag_symm, eAGL.symm_apply_apply, eGL.symm_apply_apply]
      rw [← h1, h2]
      have h3 := congrFun (h (eGL γ) ((heGL_pos γ).mpr hγ) (eAGL g)) (Φ_H z)
      dsimp [Φ, finrankOneAdelicEquiv] at h3
      rw [Φ_H.symm_apply_apply, eAGL.symm_apply_apply] at h3
      exact h3
  have hinv : f ∈ invariantSubmodule (K1 𝔫) ↔ Φ f ∈ invariantSubmodule (K1 (eIdeal 𝔫)) := by
    simp only [mem_invariantSubmodule_iff]
    exact ⟨fun h u hu z g ↦ by
      simpa [Φ, finrankOneAdelicEquiv, Φ_H, eAGL] using
        h (eAGL.symm u) ((hK1 _).mp (by rwa [eAGL.apply_symm_apply])) (Φ_H.symm z) (eAGL.symm g),
      fun h u hu z g ↦ by
        simpa [Φ, finrankOneAdelicEquiv, Φ_H, eAGL] using h (eAGL u) ((hK1 u).mpr hu) (Φ_H z) (eAGL g)⟩
  have hhol : f ∈ holomorphicSubmodule ↔ Φ f ∈ holomorphicSubmodule := by
    let L₁ : (InfinitePlace ℚ → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
      { toFun := fun x _ ↦ x Rat.infinitePlace
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun _ ↦ continuous_apply _ }
    let L₂ : (InfinitePlace F → ℂ) →L[ℂ] (InfinitePlace ℚ → ℂ) :=
      { toFun := fun x _ ↦ x D.wF
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun _ ↦ continuous_apply _ }
    exact ⟨fun h g ↦ (h (eAGL.symm g)).comp L₁.differentiable.differentiableOn
      (fun x hx ↦ by simp only [halfSpaceSet, Set.mem_ofPred_eq] at hx ⊢; exact fun _ ↦ hx Rat.infinitePlace),
      fun h g ↦ ((h (eAGL g)).comp L₂.differentiable.differentiableOn
        (fun x hx ↦ by simp only [halfSpaceSet, Set.mem_ofPred_eq] at hx ⊢; exact fun _ ↦ hx D.wF)).congr
        fun x _ ↦ congrArg₂ f
          (funext fun w ↦ congrArg (fun p ↦ (UpperHalfPlane.ofComplex (x p) : ℍ)) (D.hwF w))
          (eAGL.symm_apply_apply g).symm⟩
  have hbdd : f ∈ boundedAtCuspsSubmodule ↔ Φ f ∈ boundedAtCuspsSubmodule :=
    ⟨fun h g ↦ (h (eAGL.symm g)).comp_tendsto ht2,
     fun h g ↦ ((h (eAGL g)).comp_tendsto ht1).congr_left fun z ↦ by
       simp [Φ, finrankOneAdelicEquiv, Φ_H, eAGL]⟩
  simp only [ModularForms, Submodule.mem_inf]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨haut.mp h1, hinv.mp h2⟩, hhol.mp h3⟩, hbdd.mp h4⟩,
    fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨haut.mpr h1, hinv.mpr h2⟩, hhol.mpr h3⟩, hbdd.mpr h4⟩⟩

lemma finrank_one_cuspForms_iff {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : FinrankOneCore F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F) :
    f ∈ CuspForms k (K1 𝔫) ↔
      finrankOneAdelicEquiv D f ∈ CuspForms k (K1 (finrankOneIdealEquiv D 𝔫)) := by
  have ht1 : Filter.Tendsto (finrankOneHalfSpaceEquiv D)
      Lib.HilbertModularForms.atImInfty Lib.HilbertModularForms.atImInfty :=
    Filter.tendsto_comap_iff.mpr <| Filter.tendsto_pi.mpr fun _ ↦
      (Filter.tendsto_pi.mp (Filter.tendsto_comap
        (f := fun (z : HilbertHalfSpace F) (w : InfinitePlace F) ↦ (z w).im))) D.wF
  have ht2 : Filter.Tendsto (finrankOneHalfSpaceEquiv D).symm
      Lib.HilbertModularForms.atImInfty Lib.HilbertModularForms.atImInfty :=
    Filter.tendsto_comap_iff.mpr <| Filter.tendsto_pi.mpr fun _ ↦
      (Filter.tendsto_pi.mp (Filter.tendsto_comap
        (f := fun (z : HilbertHalfSpace ℚ) (w : InfinitePlace ℚ) ↦ (z w).im))) Rat.infinitePlace
  exact ⟨fun ⟨hf, hz⟩ ↦ ⟨(finrank_one_modForms_iff D k 𝔫 f).mp hf,
      fun g ↦ (hz ((finrankOneAGLEquiv D).symm g)).comp ht2⟩,
    fun ⟨hf, hz⟩ ↦ ⟨(finrank_one_modForms_iff D k 𝔫 f).mpr hf,
      fun g ↦ ((hz (finrankOneAGLEquiv D g)).comp ht1).congr
        fun z ↦ by simp [finrankOneAdelicEquiv]⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
