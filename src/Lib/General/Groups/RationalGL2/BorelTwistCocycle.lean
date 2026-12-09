module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.BorelNormComparison
import Lib.General.Groups.RationalGL2.BorelWeightBound
import Mathlib.Tactic.Lemma

/-!
# Explicit cocycle map `gl2H0ToBorelTwist : H⁰(GL₂, V) →ₗ[R] Hʲ(B, V(j))`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section ExplicitTwistCocycleMap

private lemma normUCochainsRepeatY_tWeight (M : BMod R) {c : ℤ} {m : M}
    (hm : m ∈ tWeightSpace R (normUCochainsTComodule R M 0) c (-c))
    (n : ℕ) :
    normUCochainsRepeatY R M n m ∈
      tWeightSpace R (normUCochainsTComodule R M n) (c - n) (-c + n) := by
  induction n with
  | zero => simpa [normUCochainsRepeatY] using hm
  | succ n ihn =>
    have htm := tWeightSpace_tmul_normU R M n ihn (ouPos_single_mem_tWeightSpace R 0)
    rwa [show c - (n : ℤ) + -(0 + 1 : ℕ) = c - ((n + 1 : ℕ) : ℤ) by omega,
      show -c + (n : ℤ) + ((0 + 1 : ℕ) : ℤ) = -c + ((n + 1 : ℕ) : ℤ) by omega] at htm

private lemma resB_coact_eq_tmul_one {V : GL2Mod R} {v : V}
    (hv : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v = v ⊗ₜ[R] (1 : OGL2 R)) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) (v : (resB R).obj V) =
      (v : (resB R).obj V) ⊗ₜ[R] (1 : OB R) := by
  change TauCeti.Comodule.corestrictCoact (gl2ToB R).hom.toCoalgHom (M := V) v =
    (v : (resB R).obj V) ⊗ₜ[R] (1 : OB R)
  rw [TauCeti.Comodule.corestrictCoact_apply, hv, TensorProduct.map_tmul, LinearMap.id_apply]
  change v ⊗ₜ[R] (gl2ToB R).hom (1 : OGL2 R) = _
  rw [map_one]

private lemma twistBModule_coact_tmul (V : GL2Mod R) (c : ℤ)
    {v : (resB R).obj V} (s : charModule R c (-c))
    (hv : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v =
      v ⊗ₜ[R] (1 : OB R)) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := twistBModule R V c)
      ((v ⊗ₜ[R] s : (resB R).obj V ⊗[R] charModule R c (-c)) : twistBModule R V c) =
      ((v ⊗ₜ[R] s : (resB R).obj V ⊗[R] charModule R c (-c)) : twistBModule R V c) ⊗ₜ[R]
        (weightChar R c (-c) : OB R) := by
  let _ := TauCeti.Comodule.tensor R (OB R) ((resB R).obj V) (charModule R c (-c))
  have htc := LinearMap.congr_fun
    (TauCeti.Comodule.tensor_coact (R := R) (C := OB R) (M := (resB R).obj V)
      (N := charModule R c (-c))) (v ⊗ₜ[R] s)
  rw [TauCeti.Comodule.tensorCoact_tmul, hv] at htc
  refine htc.trans ?_
  change TauCeti.Comodule.tensorCombine
    ((v ⊗ₜ[R] (1 : OB R)) ⊗ₜ[R] (s ⊗ₜ[R] (weightChar R c (-c) : OB R))) = _
  rw [TauCeti.Comodule.tensorCombine_tmul_tmul, one_mul]

/-- For any `v ∈ V^{GL₂}` and `j : ℕ`, `(v ⊗ 1) ⊗ y^{⊗j}` is `T`-invariant in `C̄ʲ(U, V(j))`. -/
theorem normUCochainsRepeatY_mem_tFixed (V : GL2Mod R)
    (v : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V) (j : ℕ) :
    letI := normUCochainsTComodule R (twistBModule R V (j : ℤ)) j
    normUCochainsRepeatY R (twistBModule R V (j : ℤ)) j (v.1 ⊗ₜ[R] (1 : R)) ∈
      TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R (twistBModule R V (j : ℤ)) j) := by
  rw [mem_fixedSubcomodule_normU R (twistBModule R V (j : ℤ)) j]
  let vB : (resB R).obj V := v.1
  let oneC : charModule R (j : ℤ) (-(j : ℤ)) := (1 : R)
  have hvB : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) vB =
      vB ⊗ₜ[R] (1 : OB R) :=
    resB_coact_eq_tmul_one R (TauCeti.Comodule.mem_fixedSubcomodule.mp v.2)
  let m₀ : normUCochains R (twistBModule R V (j : ℤ)) 0 := (vB ⊗ₜ[R] oneC : _)
  have h0 : m₀ ∈ tWeightSpace R (normUCochainsTComodule R (twistBModule R V (j : ℤ)) 0) (j : ℤ) (-(j : ℤ)) := by
    rw [mem_tWeightSpace]
    change TauCeti.Comodule.corestrictCoact (bToT R).hom.toCoalgHom
      (M := twistBModule R V (j : ℤ)) m₀ = _
    rw [TauCeti.Comodule.corestrictCoact_apply, twistBModule_coact_tmul R V (j : ℤ) oneC hvB]
    change (TensorProduct.map LinearMap.id (bToT R).hom.toLinearMap)
      ((vB ⊗ₜ[R] oneC : twistBModule R V (j : ℤ)) ⊗ₜ[R] (weightChar R (j : ℤ) (-(j : ℤ)) : OB R)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (vB ⊗ₜ[R] oneC : twistBModule R V (j : ℤ)) ⊗ₜ[R]
      (bToT R).hom (weightChar R (j : ℤ) (-(j : ℤ)) : OB R) = _
    rw [bToT_weightChar]; rfl
  have hres := normUCochainsRepeatY_tWeight R (twistBModule R V (j : ℤ)) h0 j
  rwa [sub_self, neg_add_cancel] at hres

/-- For any `v ∈ V^{GL₂}` and `j : ℕ`, `(v ⊗ 1) ⊗ y^{⊗j}` is a `j`-cocycle in `C̄•(U, V(j))^T`. -/
theorem normUD_repeatY_eq_zero (V : GL2Mod R)
    (v : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V) (j : ℕ) :
    normUD R (twistBModule R V (j : ℤ)) j
      (normUCochainsRepeatY R (twistBModule R V (j : ℤ)) j (v.1 ⊗ₜ[R] (1 : R))) = 0 := by
  let M := twistBModule R V (j : ℤ)
  let vB : (resB R).obj V := v.1
  let oneC : charModule R (j : ℤ) (-(j : ℤ)) := (1 : R)
  let m₀ : (resU R).obj M := (vB ⊗ₜ[R] oneC : M)
  have hd0 : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 0 m₀ = 0 := by
    rw [TauCeti.Comodule.Cohomology.d_zero_apply (R := R) (H := OU R) (M := (resU R).obj M) m₀]
    let mB : M := m₀
    change TauCeti.Comodule.corestrictCoact (bToU R).hom.toCoalgHom (M := M) mB - _ = 0
    have hvB : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) vB =
        vB ⊗ₜ[R] (1 : OB R) :=
      resB_coact_eq_tmul_one R (TauCeti.Comodule.mem_fixedSubcomodule.mp v.2)
    rw [TauCeti.Comodule.corestrictCoact_apply, twistBModule_coact_tmul R V (j : ℤ) oneC hvB]
    change (TensorProduct.map LinearMap.id (bToU R).hom.toLinearMap)
      ((vB ⊗ₜ[R] oneC : M) ⊗ₜ[R] (weightChar R (j : ℤ) (-(j : ℤ)) : OB R)) - _ = 0
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (m₀ : (resU R).obj M) ⊗ₜ[R]
      (bToU R).hom (weightChar R (j : ℤ) (-(j : ℤ)) : OB R) - m₀ ⊗ₜ[R] (1 : OU R) = 0
    rw [bToU_weightChar, sub_self]
  have hdn (n : ℕ) : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n
      (normUCochainsIncl R M n (normUCochainsRepeatY R M n m₀)) = 0 := by
    induction n with
    | zero => exact hd0
    | succ n ihn =>
      have hincl : normUCochainsIncl R M (n + 1) (normUCochainsRepeatY R M (n + 1) m₀) =
          normUCochainsIncl R M n (normUCochainsRepeatY R M n m₀) ⊗ₜ[R] uGen R := by
        change normUCochainsIncl R M (n + 1)
          ((normUCochainsRepeatY R M n m₀) ⊗ₜ[R] Finsupp.single 0 (1 : R)) = _
        rw [normUCochainsIncl_tmul_single, pow_one]
      rw [hincl, uD_repeatY_step, ihn, TensorProduct.zero_tmul]
  rw [normUD, LinearMap.comp_apply, LinearMap.comp_apply, hdn j, map_zero]

/-- Explicit `R`-linear map `V^{GL₂} →ₗ[R] C̄ʲ(U, V(j))^T` sending `v ↦ (v ⊗ 1) ⊗ y^{⊗j}`. -/
noncomputable def fixedToNormUCochainsTInv (V : GL2Mod R) (j : ℕ) :
    TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V →ₗ[R]
      normUCochainsTInv R (twistBModule R V (j : ℤ)) j :=
  letI := normUCochainsTComodule R (twistBModule R V (j : ℤ)) j
  let toResB : V →ₗ[R] (resB R).obj V :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let embed : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V →ₗ[R]
      normUCochains R (twistBModule R V (j : ℤ)) j :=
    normUCochainsRepeatY R (twistBModule R V (j : ℤ)) j ∘ₗ
      (TensorProduct.mk R ((resB R).obj V) (charModule R (j : ℤ) (-(j : ℤ)))).flip (1 : R) ∘ₗ
      toResB ∘ₗ (TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V).toSubmodule.subtype
  LinearMap.codRestrict
    (TauCeti.Comodule.fixedSubcomodule R (OT R)
      (normUCochains R (twistBModule R V (j : ℤ)) j)).toSubmodule
    embed (fun v ↦ normUCochainsRepeatY_mem_tFixed R V v j)

/-- Canonical `R`-linear map `H⁰(GL₂, V) →ₗ[R] Hʲ(B, V(j))` sending `v ∈ V^{GL₂}` to the class
of `(v ⊗ 1) ⊗ y^{⊗j}` in `Hʲ(C̄•(U, V(j))^T) ≅ Hʲ(B, V(j))`. -/
noncomputable def gl2H0ToBorelTwist (V : GL2Mod R) (j : ℕ) :
    gl2Cohomology R V 0 →ₗ[R] borelCohomology R (twistBModule R V (j : ℤ)) j :=
  let C := normUCochainComplexTInv R (twistBModule R V (j : ℤ))
  let mkCyc : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V → C.cycles j := fun v ↦
    C.cyclesMk (fixedToNormUCochainsTInv R V j v) (j + 1) (by simp) (by
      change ((C.d j (j + 1)).hom (fixedToNormUCochainsTInv R V j v) : _) = 0
      simp only [C, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
      apply Subtype.ext
      exact normUD_repeatY_eq_zero R V v j)
  have hmk : ∀ v, (C.iCycles j).hom (mkCyc v) = fixedToNormUCochainsTInv R V j v := fun v ↦
    C.i_cyclesMk _ (j + 1) (by simp) _
  let toH : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V →ₗ[R] C.homology j :=
    { toFun := fun v ↦ (C.homologyπ j).hom (mkCyc v)
      map_add' := fun v₁ v₂ ↦ by
        rw [← map_add]
        congr 1
        apply (ModuleCat.mono_iff_injective (C.iCycles j)).mp inferInstance
        change (C.iCycles j).hom (mkCyc (v₁ + v₂)) = (C.iCycles j).hom (mkCyc v₁ + mkCyc v₂)
        rw [map_add, hmk, hmk, hmk, map_add]
        rfl
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]
        congr 1
        apply (ModuleCat.mono_iff_injective (C.iCycles j)).mp inferInstance
        change (C.iCycles j).hom (mkCyc (r • v)) = (C.iCycles j).hom (r • mkCyc v)
        rw [map_smul, hmk, hmk, map_smul]
        rfl }
  (borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ∘ₗ
    toH ∘ₗ (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).hom.hom

/-- Naturality of `gl2H0ToBorelTwist` for every morphism `f : V ⟶ W` in `GL2Mod R`. -/
theorem gl2H0ToBorelTwist_naturality {V W : GL2Mod R} (f : V ⟶ W) (j : ℕ) :
    gl2H0ToBorelTwist R W j ∘ₗ ((gl2CohomologyFunctor R 0).map f).hom =
      ((borelCohomologyFunctor R j).map (twistBModuleMap R f (j : ℤ))).hom ∘ₗ
        gl2H0ToBorelTwist R V j := by
  ext x
  let g := twistBModuleMap R f (j : ℤ)
  let φ := normUCochainComplexTInvMap R g
  have hnat0 := congrArg (fun k ↦ k.hom x)
    (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom f)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hnat0
  have hmap_rep (n : ℕ) (m : twistBModule R V (j : ℤ)) :
      normUCochainsMap R g n (normUCochainsRepeatY R (twistBModule R V (j : ℤ)) n m) =
        normUCochainsRepeatY R (twistBModule R W (j : ℤ)) n (g.toLinearMap m) := by
    induction n with
    | zero => rfl
    | succ n ihn =>
      change (normUCochainsMap R g n (normUCochainsRepeatY R (twistBModule R V (j : ℤ)) n m)) ⊗ₜ[R]
          Finsupp.single 0 (1 : R) = _
      rw [ihn]; rfl
  let CV := normUCochainComplexTInv R (twistBModule R V (j : ℤ))
  let CW := normUCochainComplexTInv R (twistBModule R W (j : ℤ))
  let v := (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).hom.hom x
  let zV := CV.cyclesMk (fixedToNormUCochainsTInv R V j v) (j + 1) (by simp) (by
    change ((CV.d j (j + 1)).hom (fixedToNormUCochainsTInv R V j v) : _) = 0
    simp only [CV, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact Subtype.ext (normUD_repeatY_eq_zero R V v j))
  let zW := CW.cyclesMk (fixedToNormUCochainsTInv R W j (f.fixedMap v)) (j + 1) (by simp) (by
    change ((CW.d j (j + 1)).hom (fixedToNormUCochainsTInv R W j _) : _) = 0
    simp only [CW, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact Subtype.ext (normUD_repeatY_eq_zero R W (f.fixedMap v) j))
  have hcyc : (HomologicalComplex.cyclesMap φ j).hom zV = zW := by
    apply (ModuleCat.mono_iff_injective (CW.iCycles j)).mp inferInstance
    have hci := congrArg (fun k ↦ k.hom zV) (HomologicalComplex.cyclesMap_i φ j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci
    have hziV : (CV.iCycles j).hom zV = fixedToNormUCochainsTInv R V j v :=
      CV.i_cyclesMk _ (j + 1) (by simp) _
    have hziW : (CW.iCycles j).hom zW = fixedToNormUCochainsTInv R W j (f.fixedMap v) :=
      CW.i_cyclesMk _ (j + 1) (by simp) _
    rw [hci, hziV, hziW]
    apply Subtype.ext
    let vB : (resB R).obj V := v.1
    let wB : (resB R).obj W := (f.fixedMap v).1
    let oneC : charModule R (j : ℤ) (-(j : ℤ)) := (1 : R)
    let mV : twistBModule R V (j : ℤ) := (vB ⊗ₜ[R] oneC : _)
    let mW : twistBModule R W (j : ℤ) := (wB ⊗ₜ[R] oneC : _)
    have hfw : mW = g.toLinearMap mV := by
      dsimp only [mW, mV, wB, vB, g, twistBModuleMap]
      change (f.fixedMap v).1 ⊗ₜ[R] oneC = (f.toLinearMap v.1 ⊗ₜ[R] oneC : _)
      rw [TauCeti.Comodule.Hom.fixedMap_apply]; rfl
    exact (hmap_rep j mV).trans (congrArg (normUCochainsRepeatY R (twistBModule R W (j : ℤ)) j) hfw.symm)
  have hhom : (HomologicalComplex.homologyMap φ j).hom ((CV.homologyπ j).hom zV) =
      (CW.homologyπ j).hom zW := by
    have hpi := congrArg (fun k ↦ k.hom zV) (HomologicalComplex.homologyπ_naturality φ j)
    change (CV.homologyπ j ≫ HomologicalComplex.homologyMap φ j).hom zV =
      (HomologicalComplex.cyclesMap φ j ≫ CW.homologyπ j).hom zV at hpi
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      hcyc] at hpi
    exact hpi
  have hnatB' : ((borelCohomologyFunctor R j).map g).hom
      ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV)) =
      (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).inv.hom
        ((HomologicalComplex.homologyMap φ j).hom ((CV.homologyπ j).hom zV)) := by
    have hnat := congrArg (fun k ↦ k.hom
      ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV)))
      (borelCohomologyIsoNormU_naturality R g j)
    have hL : (((borelCohomologyFunctor R j).map g ≫
        (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).hom).hom
        ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))) =
      (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).hom.hom
        (((borelCohomologyFunctor R j).map g).hom
          ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))) := rfl
    have hR : (((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).hom ≫
        HomologicalComplex.homologyMap φ j).hom
        ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))) =
      (HomologicalComplex.homologyMap φ j).hom
        ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).hom.hom
          ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))) := rfl
    have hinvV : (borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).hom.hom
        ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV)) =
        (CV.homologyπ j).hom zV := by
      have h := congrArg (fun k ↦ k.hom ((CV.homologyπ j).hom zV))
        (borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv_hom_id
      exact h
    have hnat1 : (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).hom.hom
        (((borelCohomologyFunctor R j).map g).hom
          ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))) =
        (HomologicalComplex.homologyMap φ j).hom ((CV.homologyπ j).hom zV) :=
      hL.symm.trans (hnat.trans (hR.trans (congrArg (HomologicalComplex.homologyMap φ j).hom hinvV)))
    have h2 := congrArg (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).inv.hom hnat1
    have hinvW : (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).inv.hom
        ((borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).hom.hom
          (((borelCohomologyFunctor R j).map g).hom
            ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV)))) =
        ((borelCohomologyFunctor R j).map g).hom
          ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV)) := by
      have h := congrArg (fun k ↦ k.hom (((borelCohomologyFunctor R j).map g).hom
        ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))))
        (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).hom_inv_id
      exact h
    exact hinvW.symm.trans h2
  dsimp only [LinearMap.comp_apply, gl2H0ToBorelTwist]
  have hcycW : ∀ h, CW.cyclesMk (fixedToNormUCochainsTInv R W j
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) W).hom.hom
        (((gl2CohomologyFunctor R 0).map f).hom x))) (j + 1) (by simp) h = zW :=
    fun h ↦ by
      apply (ModuleCat.mono_iff_injective (CW.iCycles j)).mp inferInstance
      have h1 : (CW.iCycles j).hom (CW.cyclesMk (fixedToNormUCochainsTInv R W j
          ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) W).hom.hom
            (((gl2CohomologyFunctor R 0).map f).hom x))) (j + 1) (by simp) h) =
          fixedToNormUCochainsTInv R W j
            ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) W).hom.hom
              (((gl2CohomologyFunctor R 0).map f).hom x)) :=
        CW.i_cyclesMk _ (j + 1) (by simp) h
      have h2 : (CW.iCycles j).hom zW = fixedToNormUCochainsTInv R W j (f.fixedMap v) :=
        CW.i_cyclesMk _ (j + 1) (by simp) _
      rw [h1, h2]
      exact congrArg (fixedToNormUCochainsTInv R W j) hnat0
  change (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).inv.hom
      ((CW.homologyπ j).hom _) =
    ((borelCohomologyFunctor R j).map g).hom
      ((borelCohomologyIsoNormU R (twistBModule R V (j : ℤ)) j).inv.hom ((CV.homologyπ j).hom zV))
  rw [hcycW _]
  exact (congrArg (borelCohomologyIsoNormU R (twistBModule R W (j : ℤ)) j).inv.hom hhom).symm.trans
    hnatB'.symm

/-- On `V = trivialGL2 R`, `gl2H0ToBorelTwist R (trivialGL2 R) j` is surjective over every
commutative ring `R` and every `j : ℕ`. -/
theorem gl2H0ToBorelTwist_trivial_surjective (j : ℕ) :
    Function.Surjective (gl2H0ToBorelTwist R (trivialGL2 R) j) := by
  let M := twistBModule R (trivialGL2 R) (j : ℤ)
  have hM : ∀ m : M, m ∈ tWeightSpace R (bResT R M) (j : ℤ) (-(j : ℤ)) := by
    intro m
    induction m using TensorProduct.inductionOn with
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul v s =>
      let vB : (resB R).obj (trivialGL2 R) := v
      let sC : charModule R (j : ℤ) (-(j : ℤ)) := s
      let m₀ : M := (vB ⊗ₜ[R] sC : _)
      change m₀ ∈ tWeightSpace R (bResT R M) (j : ℤ) (-(j : ℤ))
      rw [mem_tWeightSpace]
      change TauCeti.Comodule.corestrictCoact (bToT R).hom.toCoalgHom (M := M) m₀ = _
      have hvB : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (trivialGL2 R)) vB =
          vB ⊗ₜ[R] (1 : OB R) :=
        resB_coact_eq_tmul_one R (TauCeti.Comodule.trivial_coact_apply (v : trivialGL2 R))
      rw [TauCeti.Comodule.corestrictCoact_apply, twistBModule_coact_tmul R (trivialGL2 R) (j : ℤ) sC hvB]
      change (TensorProduct.map LinearMap.id (bToT R).hom.toLinearMap)
        ((vB ⊗ₜ[R] sC : M) ⊗ₜ[R] (weightChar R (j : ℤ) (-(j : ℤ)) : OB R)) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change (vB ⊗ₜ[R] sC) ⊗ₜ[R] (bToT R).hom (weightChar R (j : ℤ) (-(j : ℤ)) : OB R) = _
      rw [bToT_weightChar]; rfl
  intro y
  obtain ⟨cyc, hcyc⟩ := ((ModuleCat.epi_iff_surjective ((normUCochainComplexTInv R M).homologyπ j)).mp
    inferInstance) ((borelCohomologyIsoNormU R M j).hom.hom y)
  let z := ((normUCochainComplexTInv R M).iCycles j).hom cyc
  have hzw : z.1 ∈ tWeightSpace R (normUCochainsTComodule R M j) 0 0 :=
    (mem_fixedSubcomodule_normU R M j z.1).mp z.2
  obtain ⟨m, hm⟩ := normUCochains_tWeightSpace_eq_repeatY R M (r := j)
    (fun a ha ↦ borelWeightSpace_subsingleton_of_mem_tWeightSpace R M hM
      (Or.inl (by intro h; rw [← h] at ha; exact lt_irrefl _ ha)))
    j 0 (add_zero j) z.1 hzw
  let c : R := TensorProduct.rid R R m
  let cV : trivialGL2 R := c
  let cB : (resB R).obj (trivialGL2 R) := c
  let oneC : charModule R (j : ℤ) (-(j : ℤ)) := (1 : R)
  have hm_eq : m = (cB ⊗ₜ[R] oneC : M) := ((TensorProduct.rid R R).symm_apply_apply m).symm
  have hc_mem : cV ∈ TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (trivialGL2 R) := by
    rw [TauCeti.Comodule.mem_fixedSubcomodule]
    exact TauCeti.Comodule.trivial_coact_apply cV
  refine ⟨(TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) (trivialGL2 R)).inv.hom ⟨cV, hc_mem⟩, ?_⟩
  dsimp only [gl2H0ToBorelTwist, LinearMap.comp_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let v0 := (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) (trivialGL2 R)).hom.hom
    ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) (trivialGL2 R)).inv.hom ⟨cV, hc_mem⟩)
  have hzo : v0 = ⟨cV, hc_mem⟩ :=
    congrArg (fun k ↦ k.hom ⟨cV, hc_mem⟩)
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) (trivialGL2 R)).inv_hom_id
  have hcyc_eq : ∀ h, (normUCochainComplexTInv R M).cyclesMk
      (fixedToNormUCochainsTInv R (trivialGL2 R) j v0) (j + 1) (by simp) h = cyc := fun h ↦ by
    apply (ModuleCat.mono_iff_injective ((normUCochainComplexTInv R M).iCycles j)).mp inferInstance
    have hi : ((normUCochainComplexTInv R M).iCycles j).hom
        ((normUCochainComplexTInv R M).cyclesMk
          (fixedToNormUCochainsTInv R (trivialGL2 R) j v0) (j + 1) (by simp) h) =
        fixedToNormUCochainsTInv R (trivialGL2 R) j v0 :=
      (normUCochainComplexTInv R M).i_cyclesMk _ (j + 1) (by simp) h
    change ((normUCochainComplexTInv R M).iCycles j).hom _ =
      ((normUCochainComplexTInv R M).iCycles j).hom cyc
    rw [hi, hzo]
    apply Subtype.ext
    change normUCochainsRepeatY R M j (cB ⊗ₜ[R] oneC : M) = z.1
    rw [← hm_eq, hm]
  dsimp only [M] at *
  change (borelCohomologyIsoNormU R (twistBModule R (trivialGL2 R) (j : ℤ)) j).inv.hom
      (((normUCochainComplexTInv R (twistBModule R (trivialGL2 R) (j : ℤ))).homologyπ j).hom _) = y
  rw [hcyc_eq _, hcyc]
  exact congrArg (fun k ↦ k.hom y) (borelCohomologyIsoNormU R M j).hom_inv_id


end ExplicitTwistCocycleMap

end RationalGL2
