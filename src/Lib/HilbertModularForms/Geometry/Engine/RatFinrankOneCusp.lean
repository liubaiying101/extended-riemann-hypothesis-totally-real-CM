module

public import Lib.HilbertModularForms.Geometry.Engine.CuspOrbitAlgebra
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneRay
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneVal
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `[F : ℚ] = 1` Cusp Labels, `K₁(𝔫)`, `C_pkSpace`, and `constTermMap` Transport

Proves `finrankOneK1_iff`, `finrankOneCuspPUnram_iff`, `finrankOneAdelicConstWeight_eq`,
`finrankOneRawConstTerm_eq`, `finrankOneConstTermMap_eq`, and constructs
`finrankOneC_pkEquiv` commuting with `diamondCusp`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms Filter
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section CuspAndCpk

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem finrankOneToFractionalIdeal_eq (C : FinrankOneCore F) (z : 𝔸ᶠ[𝓞 F, F]ˣ) :
    finrankOneFracEquiv C (toFractionalIdeal z) =
      toFractionalIdeal (Units.map C.eA.toMonoidHom z) := by
  obtain ⟨c, hc⟩ := (NarrowClassGroup.toClassGroup_surjective (K := F))
    (ClassGroup.mk F (toFractionalIdeal z))
  have hmk : ClassGroup.mk F (toFractionalIdeal z) = 1 := by
    have : c = 1 := @Subsingleton.elim _ C.hsub_nc c 1
    rw [← hc, this, map_one]
  obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff.mp hmk
  have hα0 : α ≠ 0 := fun h ↦ Units.ne_zero (toFractionalIdeal z) (FractionalIdeal.ext fun w ↦ by
    change w ∈ ((toFractionalIdeal z).1 : Submodule (𝓞 F) F) ↔ w ∈ (0 : FractionalIdeal (𝓞 F)⁰ F)
    rw [hα, h]
    simp)
  let uα : Fˣ := Units.mk0 α hα0
  have hI : toFractionalIdeal z = toPrincipalIdeal (𝓞 F) F uα := Units.ext (by
    rw [coe_toPrincipalIdeal]
    refine FractionalIdeal.ext fun w ↦ ?_
    change w ∈ ((toFractionalIdeal z).1 : Submodule (𝓞 F) F) ↔
      w ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (uα : F)
    rw [hα, FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton]
    rfl)
  have hw : z * (unitEmbedding (𝓞 F) F uα)⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
      toFractionalIdeal_unitEmbedding, hI, mul_inv_cancel]
  have hwℚ : Units.map C.eA.toMonoidHom (z * (unitEmbedding (𝓞 F) F uα)⁻¹) ∈
      integralUnits (𝓞 ℚ) ℚ := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem] at hw ⊢
    refine ⟨(C.heA_int _).mpr hw.1, ?_⟩
    rw [← map_inv]
    exact (C.heA_int _).mpr hw.2
  have hw_ker : toFractionalIdeal (Units.map C.eA.toMonoidHom
      (z * (unitEmbedding (𝓞 F) F uα)⁻¹)) = 1 :=
    MonoidHom.mem_ker.mp ((ker_toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ)).symm ▸ hwℚ)
  have hue : Units.map C.eA.toMonoidHom (unitEmbedding (𝓞 F) F uα) =
      unitEmbedding (𝓞 ℚ) ℚ (Units.map C.e.toMonoidHom uα) := Units.ext (C.heA_alg uα)
  rw [map_mul, map_inv, hue] at hw_ker
  rw [map_mul, map_inv, mul_inv_eq_one] at hw_ker
  rw [hw_ker, toFractionalIdeal_unitEmbedding, ← finrankOneFracEquiv_toPrincipalIdeal, ← hI]

theorem finrankOneK1_iff (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰)
    (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    u ∈ K1 𝔫 ↔ finrankOneAGLEquiv C u ∈ K1 (finrankOneIdealEquiv C 𝔫) := by
  let eInt : ↥(integralAdeles (𝓞 F) F) ≃+* ↥(integralAdeles (𝓞 ℚ) ℚ) :=
    { toFun := fun x ↦ ⟨C.eA x.1, (C.heA_int x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨C.eA.symm y.1, (C.heA_int _).mp (by rw [C.eA.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (C.eA.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (C.eA.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul C.eA _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add C.eA _ _) }
  have heInt_alg (a : 𝓞 F) :
      eInt (algebraMap (𝓞 F) ↥(integralAdeles (𝓞 F) F) a) =
        algebraMap (𝓞 ℚ) ↥(integralAdeles (𝓞 ℚ) ℚ) (C.eO a) :=
    Subtype.ext (by
      change C.eA (algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F a)) =
        algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (algebraMap (𝓞 ℚ) ℚ (C.eO a))
      rw [C.heA_alg, ← C.heO a])
  have hcomp_map (I : Ideal (𝓞 F)) (x : ↥(integralAdeles (𝓞 F) F)) :
      x ∈ completedIdeal F I ↔
        eInt x ∈ completedIdeal ℚ (I.map C.eO.toRingHom) := by
    rw [completedIdeal_def, completedIdeal_def]
    have hmap_eq : (I.map C.eO.toRingHom).map
        (algebraMap (𝓞 ℚ) ↥(integralAdeles (𝓞 ℚ) ℚ)) =
        (I.map (algebraMap (𝓞 F) ↥(integralAdeles (𝓞 F) F))).map eInt.toRingHom := by
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact RingHom.ext fun a ↦ (heInt_alg a).symm
    rw [hmap_eq, Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ by rwa [← eInt.injective hxx']⟩
  change u ∈ level1 F 𝔫.1 ↔ finrankOneAGLEquiv C u ∈ level1 ℚ (𝔫.1.map C.eO.toRingHom)
  rw [mem_level1_iff, mem_level1_iff]
  constructor
  · rintro ⟨hu, huinv, h10, h11⟩
    refine ⟨fun i j ↦ (C.heA_int _).mpr (hu i j),
      fun i j ↦ by
        rw [← map_inv (finrankOneAGLEquiv C) u]
        exact (C.heA_int _).mpr (huinv i j),
      ?_, ?_⟩
    · exact (hcomp_map 𝔫.1 ⟨_, hu 1 0⟩).mp h10
    · have hsub : eInt (⟨_, hu 1 1⟩ - 1) =
          ⟨((finrankOneAGLEquiv C u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) : Matrix (Fin 2) (Fin 2) _) 1 1,
            (C.heA_int _).mpr (hu 1 1)⟩ - 1 :=
        Subtype.ext (by
          change C.eA ((u : Matrix (Fin 2) (Fin 2) _) 1 1 - 1) =
            C.eA ((u : Matrix (Fin 2) (Fin 2) _) 1 1) - 1
          simp)
      exact hsub ▸ (hcomp_map 𝔫.1 _).mp h11
  · rintro ⟨hu', huinv', h10, h11⟩
    have hu : ∀ i j, (↑u : Matrix (Fin 2) (Fin 2) _) i j ∈ integralAdeles (𝓞 F) F :=
      fun i j ↦ (C.heA_int _).mp (hu' i j)
    refine ⟨hu, fun i j ↦ (C.heA_int _).mp (by
        have h := huinv' i j
        rw [← map_inv (finrankOneAGLEquiv C) u] at h
        exact h),
      ?_, ?_⟩
    · exact (hcomp_map 𝔫.1 ⟨_, hu 1 0⟩).mpr h10
    · have hsub : eInt (⟨_, hu 1 1⟩ - 1) =
          ⟨((finrankOneAGLEquiv C u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) : Matrix (Fin 2) (Fin 2) _) 1 1,
            hu' 1 1⟩ - 1 :=
        Subtype.ext (by
          change C.eA ((u : Matrix (Fin 2) (Fin 2) _) 1 1 - 1) =
            C.eA ((u : Matrix (Fin 2) (Fin 2) _) 1 1) - 1
          simp)
      exact (hcomp_map 𝔫.1 _).mpr (hsub ▸ h11)

theorem finrankOneCuspInftyPred_iff (C : FinrankOneCore F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    cuspInftyPred (finrankOneIdealEquiv C 𝔞) (finrankOneIdealEquiv C 𝔫)
      (finrankOneAGLEquiv C g) ↔ cuspInftyPred 𝔞 𝔫 g := by
  unfold cuspInftyPred
  refine (finrankOnePlaceEquiv C).forall_congr fun v ↦ ?_
  have hinv_col (i : Fin 2) :
      Valued.v (invCol (finrankOneAGLEquiv C g) i v) =
        Valued.v (invCol g i (finrankOnePlaceEquiv C v)) := by
    change Valued.v ((C.eA ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) _) i 0)) v) = _
    exact finrankOneValued_eq C _ v
  rw [hinv_col 0, hinv_col 1, exponent_placeEquiv_eq, exponent_placeEquiv_eq]

theorem finrankOneCuspPUnram_iff (C : FinrankOneCore F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    mkAdelicCusp (finrankOneIdealEquiv C 𝔫) (finrankOneAGLEquiv C g) ∈
        CuspPUnram p (finrankOneIdealEquiv C 𝔫) ↔
      mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 := by
  change cuspInftyPred (pPartIdeal p (finrankOneIdealEquiv C 𝔫))
      (finrankOneIdealEquiv C 𝔫) (finrankOneAGLEquiv C g) ↔
    cuspInftyPred (pPartIdeal p 𝔫) 𝔫 g
  have hp : pPartIdeal p (finrankOneIdealEquiv C 𝔫) =
      finrankOneIdealEquiv C (pPartIdeal p 𝔫) := Subtype.ext (finrankOnePPartIdeal C p 𝔫)
  rw [hp, finrankOneCuspInftyPred_iff]

theorem finrankOneAdelicConstWeight_eq (C : FinrankOneCore F) (k : ℤ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicConstWeight k (finrankOneAGLEquiv C g) = adelicConstWeight k g := by
  have hcol_val : toFractionalIdeal (colIdele (finrankOneAGLEquiv C g)) =
      toFractionalIdeal (Units.map C.eA.toMonoidHom (colIdele g)) := by
    refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
    rw [valued_colIdele]
    have h0 : Valued.v (invCol (finrankOneAGLEquiv C g) 0 v) =
        Valued.v (invCol g 0 (finrankOnePlaceEquiv C v)) := finrankOneValued_eq C _ v
    have h1 : Valued.v (invCol (finrankOneAGLEquiv C g) 1 v) =
        Valued.v (invCol g 1 (finrankOnePlaceEquiv C v)) := finrankOneValued_eq C _ v
    rw [h0, h1, ← valued_colIdele]
    change _ = Valued.v ((C.eA ((colIdele g : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) v)
    exact (finrankOneValued_eq C _ v).symm
  have hcol_inv : (toFractionalIdeal (colIdele (finrankOneAGLEquiv C g))⁻¹ :
        FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      (finrankOneFracEquiv C (toFractionalIdeal (colIdele g)⁻¹) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    congrArg Units.val (by
      rw [map_inv, hcol_val, ← finrankOneToFractionalIdeal_eq, map_inv, map_inv])
  have hdet_eq : (toFractionalIdeal (finrankOneAGLEquiv C g).det : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      (finrankOneFracEquiv C (toFractionalIdeal g.det) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    have hd : (finrankOneAGLEquiv C g).det = Units.map C.eA.toMonoidHom g.det := by
      ext; simp [finrankOneAGLEquiv, Matrix.det_fin_two]
    rw [hd, ← finrankOneToFractionalIdeal_eq]
  have habs_inv : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      FractionalIdeal.absNorm (finrankOneFracEquiv C I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := fun I ↦ by
    obtain ⟨c, hc⟩ := (NarrowClassGroup.toClassGroup_surjective (K := F)) (ClassGroup.mk F I)
    have hmk : ClassGroup.mk F I = 1 := by
      have : c = 1 := @Subsingleton.elim _ C.hsub_nc c 1
      rw [← hc, this, map_one]
    obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff.mp hmk
    have hα0 : α ≠ 0 := fun h ↦ Units.ne_zero I (FractionalIdeal.ext fun w ↦ by
      change w ∈ (I.1 : Submodule (𝓞 F) F) ↔ w ∈ (0 : FractionalIdeal (𝓞 F)⁰ F)
      rw [hα, h]
      simp)
    let uα : Fˣ := Units.mk0 α hα0
    have hI : I = toPrincipalIdeal (𝓞 F) F uα := Units.ext (by
      rw [coe_toPrincipalIdeal]
      refine FractionalIdeal.ext fun w ↦ ?_
      change w ∈ (I.1 : Submodule (𝓞 F) F) ↔ w ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (uα : F)
      rw [hα, FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton]
      rfl)
    rw [hI, finrankOneFracEquiv_toPrincipalIdeal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton (𝓞 ℚ),
      FractionalIdeal.absNorm_span_singleton (𝓞 F), C.hnorm]
    simp
  unfold adelicConstWeight
  rw [hcol_inv, hdet_eq, habs_inv, habs_inv]

private lemma finrankOne_dual_one_rat :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  refine FractionalIdeal.ext fun x ↦ ?_
  rw [FractionalIdeal.mem_dual one_ne_zero]
  have h1 : ∀ y : ℚ, y ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ b : 𝓞 ℚ, (b : ℚ) = y := fun y ↦ by
    change y ∈ ((⊤ : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ _
    simp
  simp only [h1]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 1 ⟨1, rfl⟩
    refine ⟨(m : 𝓞 ℚ), ?_⟩
    simpa [Algebra.traceForm_apply] using hm
  · rintro ⟨a, rfl⟩ y ⟨b, rfl⟩
    exact ⟨Rat.ringOfIntegersEquiv (a * b),
      by simp [Algebra.traceForm_apply, Rat.ringOfIntegersEquiv_apply_coe]⟩

theorem finrankOneRawConstTerm_eq (C : FinrankOneCore F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm (finrankOneIdealEquiv C 𝔫) (finrankOneAdelicEquiv C f)
      (finrankOneAGLEquiv C g) = rawConstTerm 𝔫 f g := by
  have hfℚ : finrankOneAdelicEquiv C f ∈ ModularForms k (K1 (finrankOneIdealEquiv C 𝔫)) :=
    (finrank_one_modForms_iff C k 𝔫 f).mp hf
  have hpre : Filter.Tendsto (fun z : HilbertHalfSpace ℚ ↦ (finrankOneHalfSpaceEquiv C).symm z)
      atImInfty atImInfty := by
    unfold atImInfty
    rw [Filter.tendsto_comap_iff]
    refine Filter.tendsto_pi.mpr fun w ↦ ?_
    rw [C.hwF w]
    have hfn : (fun z : HilbertHalfSpace ℚ ↦ (((finrankOneHalfSpaceEquiv C).symm z) C.wF).im) =
        fun z ↦ (z Rat.infinitePlace).im :=
      funext fun z ↦ by simp [finrankOneHalfSpaceEquiv]
    change Filter.Tendsto (fun z ↦ (((finrankOneHalfSpaceEquiv C).symm z) C.wF).im) _ atTop
    rw [hfn]
    exact (Filter.tendsto_pi.mp (Filter.tendsto_comap
      (f := fun z : HilbertHalfSpace ℚ ↦ fun w ↦ (z w).im))) Rat.infinitePlace
  have htend : Filter.Tendsto (fun z ↦ finrankOneAdelicEquiv C f z (finrankOneAGLEquiv C g))
      atImInfty (𝓝 (rawConstTerm 𝔫 f g)) := by
    have heq : (fun z ↦ finrankOneAdelicEquiv C f z (finrankOneAGLEquiv C g)) =
        (fun z ↦ f z g) ∘ (fun z ↦ (finrankOneHalfSpaceEquiv C).symm z) :=
      funext fun z ↦ by
        change f ((finrankOneHalfSpaceEquiv C).symm z)
          ((finrankOneAGLEquiv C).symm (finrankOneAGLEquiv C g)) = _
        simp
    rw [heq]
    exact (tendsto_rawConstTerm hf g).comp hpre
  exact rawConstTerm_eq_of_tendsto hfℚ htend

theorem finrankOneConstTermMap_eq (C : FinrankOneCore F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
    constTermMap ratDefaultPolData p k (finrankOneIdealEquiv C 𝔫)
        (finrankOneAdelicEquiv C f) g =
      constTermMap (finrankOnePolData C) p k 𝔫 f ((finrankOneAGLEquiv C).symm g) := by
  classical
  have hfℚ : finrankOneAdelicEquiv C f ∈ ModularForms k (K1 (finrankOneIdealEquiv C 𝔫)) :=
    (finrank_one_modForms_iff C k 𝔫 f).mp hf
  let gF := (finrankOneAGLEquiv C).symm g
  have hg : g = finrankOneAGLEquiv C gF := ((finrankOneAGLEquiv C).apply_symm_apply g).symm
  rw [hg]
  simp only [constTermMap, (finrankOneAGLEquiv C).symm_apply_apply, finrankOneCuspPUnram_iff]
  split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm ratDefaultPolData hfℚ,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm (finrankOnePolData C) hf]
    have hdF : diffNormFactor F k = 1 := by
      simp [diffNormFactor, C.hdual1]
    have hdQ : diffNormFactor ℚ k = 1 := by
      simp [diffNormFactor, finrankOne_dual_one_rat]
    rw [hdF, hdQ, one_mul, one_mul]
    simp only [adelicNormConstTerm, finrankOneAdelicConstWeight_eq, finrankOneRawConstTerm_eq C hf]
  · rfl

/-- Linear isomorphism `C_pkSpace p k 𝔫 B ≃ₗ[B] C_pkSpace p k (eIdeal 𝔫) B` for `[F : ℚ] = 1`. -/
def finrankOneC_pkEquiv (C : FinrankOneCore F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (B : Type*) [CommRing B] :
    C_pkSpace p k 𝔫 B ≃ₗ[B] C_pkSpace p k (finrankOneIdealEquiv C 𝔫) B where
  toFun φ :=
    ⟨fun g ↦ φ.1 ((finrankOneAGLEquiv C).symm g), by
      refine ⟨fun g hg ↦ φ.2.1 _ ?_, fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
      · rwa [← finrankOneCuspPUnram_iff C p 𝔫 ((finrankOneAGLEquiv C).symm g),
          (finrankOneAGLEquiv C).apply_symm_apply]
      · change φ.1 ((finrankOneAGLEquiv C).symm (g * u)) = φ.1 ((finrankOneAGLEquiv C).symm g)
        rw [MulEquiv.map_mul]
        exact φ.2.2.1 _ _ ((finrankOneK1_iff C 𝔫 _).mpr (by simpa using hu))
      · let bF : GL (Fin 2) F := Matrix.GeneralLinearGroup.map C.e.symm.toRingHom b
        have hbF : bF ∈ BorelPlus F := by
          refine ⟨(mem_GL2Plus_iff).mpr ?_, by simpa [bF] using hb.2⟩
          rw [NumberField.isTotallyPositive_iff]
          intro w hw
          obtain rfl : w = C.wF := C.hwF w
          have hpos := (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hb.1))
            Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
          have hdet : (bF.det : F) = C.e.symm (b.det : ℚ) := by simp [bF, Matrix.det_fin_two]
          change 0 < realEmb C.wF (bF.det : F)
          rw [hdet, C.hreal, C.e.apply_symm_apply]
          exact hpos
        have hdiag : (finrankOneAGLEquiv C).symm (diagEmb b) = diagEmb bF := by
          apply (finrankOneAGLEquiv C).injective
          rw [(finrankOneAGLEquiv C).apply_symm_apply]
          ext i j; simp [finrankOneAGLEquiv, bF, diagEmb, C.heA_alg]
        have hsign : borelSign k B bF = borelSign k B b := by
          simp only [borelSign, bF, C.hnorm, Algebra.norm_self, MonoidHom.id_apply]
          rw [show (bF.1 1 1 : F) = C.e.symm (b.1 1 1) from rfl, C.e.apply_symm_apply]
        change φ.1 ((finrankOneAGLEquiv C).symm (diagEmb b * g)) =
          borelSign k B b * φ.1 ((finrankOneAGLEquiv C).symm g)
        rw [MulEquiv.map_mul, hdiag, φ.2.2.2 _ _ hbF, hsign]⟩
  invFun ψ :=
    ⟨fun g ↦ ψ.1 (finrankOneAGLEquiv C g), by
      refine ⟨fun g hg ↦ ψ.2.1 _ ?_, fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
      · rwa [finrankOneCuspPUnram_iff]
      · change ψ.1 (finrankOneAGLEquiv C (g * u)) = ψ.1 (finrankOneAGLEquiv C g)
        rw [MulEquiv.map_mul]; exact ψ.2.2.1 _ _ ((finrankOneK1_iff C 𝔫 u).mp hu)
      · let bℚ : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.map C.e.toRingHom b
        have hbℚ : bℚ ∈ BorelPlus ℚ := by
          refine ⟨(mem_GL2Plus_iff).mpr ?_, by simpa [bℚ] using hb.2⟩
          rw [NumberField.isTotallyPositive_iff]
          intro w hw
          obtain rfl : w = Rat.infinitePlace := rat_infinitePlace_uniq w
          have hpos := (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hb.1))
            C.wF (NumberField.IsTotallyReal.isReal _)
          have hdet : (bℚ.det : ℚ) = C.e (b.det : F) := by simp [bℚ, Matrix.det_fin_two]
          change 0 < realEmb Rat.infinitePlace (bℚ.det : ℚ)
          rw [hdet, ← C.hreal]
          exact hpos
        have hdiag : finrankOneAGLEquiv C (diagEmb b) = diagEmb bℚ := by
          ext i j; simp [finrankOneAGLEquiv, bℚ, diagEmb, C.heA_alg]
        have hsign : borelSign k B bℚ = borelSign k B b := by
          simp only [borelSign, bℚ, C.hnorm, Algebra.norm_self, MonoidHom.id_apply]
          rfl
        change ψ.1 (finrankOneAGLEquiv C (diagEmb b * g)) =
          borelSign k B b * ψ.1 (finrankOneAGLEquiv C g)
        rw [MulEquiv.map_mul, hdiag, ψ.2.2.2 _ _ hbℚ, hsign]⟩
  left_inv φ := Subtype.ext (funext fun g ↦ by simp)
  right_inv ψ := Subtype.ext (funext fun g ↦ by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrankOneC_pkEquiv_diamondCusp (C : FinrankOneCore F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (B : Type*) [CommRing B]
    (φ : C_pkSpace p k 𝔫 B) :
    finrankOneC_pkEquiv C p k 𝔫 B
        ⟨diamondCusp 𝔫 𝔞 B φ.1,
          diamondCusp_mem_C_pkSpace 𝔞 φ.2⟩ =
      ⟨diamondCusp (finrankOneIdealEquiv C 𝔫) (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞) B
          (finrankOneC_pkEquiv C p k 𝔫 B φ).1,
        diamondCusp_mem_C_pkSpace (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞)
          (finrankOneC_pkEquiv C p k 𝔫 B φ).2⟩ := by
  ext g
  let gF := (finrankOneAGLEquiv C).symm g
  change φ.1 (gF * scalarGL (primeToIdele 𝔫 𝔞)) =
    φ.1 ((finrankOneAGLEquiv C).symm
      (g * scalarGL (primeToIdele (finrankOneIdealEquiv C 𝔫)
        (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))))
  let uℚ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] :=
    scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
      (primeToIdele (finrankOneIdealEquiv C 𝔫) (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))⁻¹)
  have huℚ : uℚ ∈ K1 (finrankOneIdealEquiv C 𝔫) := finrankOnePrimeToIdele_mem_K1 C 𝔫 𝔞
  have huF : (finrankOneAGLEquiv C).symm uℚ ∈ K1 𝔫 :=
    (finrankOneK1_iff C 𝔫 _).mpr (by simpa using huℚ)
  have heq : (finrankOneAGLEquiv C).symm
        (g * scalarGL (primeToIdele (finrankOneIdealEquiv C 𝔫)
          (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))) *
      (finrankOneAGLEquiv C).symm uℚ = gF * scalarGL (primeToIdele 𝔫 𝔞) := by
    apply (finrankOneAGLEquiv C).injective
    simp only [map_mul, (finrankOneAGLEquiv C).apply_symm_apply, mul_assoc, gF]
    congr 1
    dsimp only [uℚ]
    rw [← map_mul scalarGL, mul_left_comm, mul_inv_cancel, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, finrankOneAGLEquiv]
  rw [← heq]
  exact φ.2.2.1 _ _ huF

end CuspAndCpk

end Lib.HilbertModularForms.Geometry.Engine
