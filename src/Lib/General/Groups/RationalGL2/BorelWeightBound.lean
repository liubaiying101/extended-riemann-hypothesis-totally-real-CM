module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Lib.General.Groups.RationalGL2.BorelNormComparison
import Mathlib.Tactic.Lemma

/-!
# Weight-bound vanishing and `IsUnit 2` vanishing for `Hⁱ(B, M)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section WeightDecompositionAndFiniteness

private lemma subsingleton_homology_of_subsingleton_cochains (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (i : ℕ) (h : Subsingleton (C.X i)) : Subsingleton (C.homology i) := by
  let _ : Subsingleton (C.X i) := h
  have hcy : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  let _ : Subsingleton (C.cycles i) := hcy.subsingleton
  have hpi : Function.Surjective (C.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance
  exact hpi.subsingleton

/-- Weight-bound vanishing: if every `T`-weight space `M_{a, -a}` with `i ≤ a` vanishes, then
`C̄ⁱ(U, M)^T = 0` and hence `Hⁱ(B, M) = 0`. -/
theorem borelCohomology_subsingleton_of_weight_bound (M : BMod R) (i : ℕ)
    (hwt : ∀ a : ℤ, (i : ℤ) ≤ a → Subsingleton (borelWeightSpace R M a (-a))) :
    Subsingleton (borelCohomology R M i) := by
  have h0 := normUCochains_tWeightSpace_subsingleton R M i 0 (fun a ha ↦ hwt a (by simpa using ha))
  have hsub : Subsingleton (normUCochainsTInv R M i) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx' : x.1 ∈ tWeightSpace R (normUCochainsTComodule R M i) 0 0 :=
      (mem_fixedSubcomodule_normU R M i x.1).mp x.2
    have hy' : y.1 ∈ tWeightSpace R (normUCochainsTComodule R M i) 0 0 :=
      (mem_fixedSubcomodule_normU R M i y.1).mp y.2
    have heq : (⟨x.1, hx'⟩ : tWeightSpace R (normUCochainsTComodule R M i) 0 0) = ⟨y.1, hy'⟩ :=
      @Subsingleton.elim _ h0 _ _
    exact congrArg (fun (z : tWeightSpace R (normUCochainsTComodule R M i) 0 0) ↦ (z : normUCochains R M i)) heq
  have hhom := subsingleton_homology_of_subsingleton_cochains R (normUCochainComplexTInv R M) i hsub
  exact @Equiv.subsingleton _ _ (borelCohomologyIsoNormU R M i).toLinearEquiv.toEquiv hhom

lemma normUCochains_tWeightSpace_eq_repeatY (M : BMod R) {r : ℕ}
    (hwt : ∀ a : ℤ, (r : ℤ) < a → Subsingleton (borelWeightSpace R M a (-a)))
    (i c : ℕ) (hic : i + c = r) :
    ∀ z ∈ tWeightSpace R (normUCochainsTComodule R M i) (c : ℤ) (-(c : ℤ)),
      ∃ m : M, z = normUCochainsRepeatY R M i m := by
  induction i generalizing c with
  | zero => exact fun z _ ↦ ⟨z, rfl⟩
  | succ i ih =>
    intro z hz
    have hz0 (n : ℕ) (hn : n ≠ 0) : LinearMap.tensorComponent (Finsupp.lapply n) z = 0 := by
      have hm := ouPos_tensorComponent_mem_tWeightSpace R (normUCochainsTComodule R M i) n hz
      rw [show (c : ℤ) + ((n + 1 : ℕ) : ℤ) = ((c + n + 1 : ℕ) : ℤ) by omega,
        show -(c : ℤ) - ((n + 1 : ℕ) : ℤ) = -((c + n + 1 : ℕ) : ℤ) by omega] at hm
      have h0 := normUCochains_tWeightSpace_subsingleton R M i (c + n + 1)
        (fun a ha ↦ hwt a (by omega))
      exact congrArg Subtype.val (@Subsingleton.elim _ h0 ⟨_, hm⟩ 0)
    have h0 := ouPos_tensorComponent_mem_tWeightSpace R (normUCochainsTComodule R M i) 0 hz
    rw [show (c : ℤ) + ((0 + 1 : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) by omega,
      show -(c : ℤ) - ((0 + 1 : ℕ) : ℤ) = -((c + 1 : ℕ) : ℤ) by omega] at h0
    obtain ⟨m, hm⟩ := ih (c + 1) (by omega) _ h0
    refine ⟨m, ?_⟩
    rw [tensorComponent_ouPos_eq_single_zero R z hz0, hm]
    rfl

lemma borelWeightSpace_subsingleton_of_mem_tWeightSpace (M : BMod R) {a₀ b₀ c d : ℤ}
    (hM : ∀ m : M, m ∈ tWeightSpace R (bResT R M) a₀ b₀)
    (hne : a₀ ≠ c ∨ b₀ ≠ d) :
    Subsingleton (borelWeightSpace R M c d) := by
  let _ := bResT R M
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (sub_eq_zero.mp ?_)⟩
  have h1 : x - y ∈ borelWeightSpace R M c d := Submodule.sub_mem _ hx hy
  have h2 : x - y ∈ borelWeightSpace R M a₀ b₀ := (mem_borelWeightSpace R M).mpr (hM (x - y))
  have hne' : torusWeight.{u} a₀ b₀ ≠ torusWeight.{u} c d := fun h ↦ by
    rcases torusWeight_injective h with ⟨rfl, rfl⟩
    simp at hne
  let _ : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) M := bResT R M
  have h0 := TauCeti.Comodule.weightProj_of_mem_of_ne hne' h1
  rwa [TauCeti.Comodule.weightProj_of_mem h2] at h0

lemma uD_repeatY_step (M : BMod R) (n : ℕ)
    (x : TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) :
    TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) (x ⊗ₜ[R] uGen R) =
      TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n x ⊗ₜ[R] uGen R := by
  rw [TauCeti.Comodule.Cohomology.d_succ_tmul, comul_uGen, TensorProduct.tmul_add, map_add,
    TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  simp only [add_sub_cancel_right, sub_self, smul_zero, add_zero]

lemma normUCochainsIncl_tmul_single (M : BMod R) (n k : ℕ) (x : normUCochains R M n) :
    normUCochainsIncl R M (n + 1) (x ⊗ₜ[R] Finsupp.single k (1 : R)) =
      normUCochainsIncl R M n x ⊗ₜ[R] (uGen R ^ (k + 1)) := by
  rw [normUCochainsIncl, TensorProduct.map_tmul, ouPosIncl, Finsupp.lsum_single]
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  congr 1; exact ouBasis_apply R (k + 1)

private lemma charModule_coact_T (a b : ℤ) (m : charModule R a b) :
    m ∈ tWeightSpace R (bResT R (charModule R a b)) a b := by
  rw [mem_tWeightSpace]
  change TauCeti.Comodule.corestrictCoact (bToT R).hom.toCoalgHom (M := charModule R a b) m = _
  rw [TauCeti.Comodule.corestrictCoact_apply]
  change (bToT R).hom.toLinearMap.lTensor (charModule R a b) (m ⊗ₜ[R] (weightChar R a b : OB R)) = _
  rw [LinearMap.lTensor_tmul]
  change m ⊗ₜ[R] (bToT R).hom (weightChar R a b : OB R) = _
  rw [bToT_weightChar]

private lemma uCochains_d_zero_char (a b : ℤ) (m : charModule R a b) :
    TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj (charModule R a b)) 0 m = 0 := by
  let mU : (resU R).obj (charModule R a b) := m
  rw [TauCeti.Comodule.Cohomology.d_zero_apply (R := R) (H := OU R) (M := (resU R).obj (charModule R a b)) mU]
  change TauCeti.Comodule.corestrictCoact (bToU R).hom.toCoalgHom (M := charModule R a b) m -
    m ⊗ₜ[R] (1 : OU R) = 0
  rw [TauCeti.Comodule.corestrictCoact_apply]
  change (bToU R).hom.toLinearMap.lTensor (charModule R a b) (m ⊗ₜ[R] (weightChar R a b : OB R)) -
    m ⊗ₜ[R] (1 : OU R) = 0
  rw [LinearMap.lTensor_tmul]
  change m ⊗ₜ[R] (bToU R).hom (weightChar R a b : OB R) - m ⊗ₜ[R] (1 : OU R) = 0
  rw [bToU_weightChar, sub_self]

private noncomputable def normUCochainsRepW (M : BMod R) :
    (n : ℕ) → normUCochains R M 1 → normUCochains R M (n + 1)
  | 0, x => x
  | n + 1, x => normUCochainsRepW M n x ⊗ₜ[R] Finsupp.single 0 (1 : R)

/-- For every `r ≥ 2` and every ring `R` in which `2` is a unit, `Hʳ(B, χ(r, -r)) = 0`. -/
theorem borelCohomology_char_subsingleton_of_ge_two_of_isUnit_two {r : ℕ} (hr : 2 ≤ r)
    (h2 : IsUnit (2 : R)) :
    Subsingleton (borelCohomology R (charModule R (r : ℤ) (-(r : ℤ))) r) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
  let M := charModule R ((k + 2 : ℕ) : ℤ) (-((k + 2 : ℕ) : ℤ))
  let oneM : M := (1 : R)
  let w₀ : normUCochains R M 1 := oneM ⊗ₜ[R] Finsupp.single 1 (1 : R)
  let w : normUCochains R M (k + 1) := normUCochainsRepW R M k w₀
  have hw_fixed : letI := normUCochainsTComodule R M (k + 1)
      w ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M (k + 1)) := by
    rw [mem_fixedSubcomodule_normU R M (k + 1)]
    have hrep (n : ℕ) :
        normUCochainsRepW R M n w₀ ∈ tWeightSpace R (normUCochainsTComodule R M (n + 1))
          ((k : ℤ) - (n : ℤ)) (-(k : ℤ) + (n : ℤ)) := by
      induction n with
      | zero =>
        have htm := tWeightSpace_tmul_normU R M 0
          (charModule_coact_T R (k + 2 : ℕ) (-(k + 2 : ℕ)) oneM)
          (ouPos_single_mem_tWeightSpace R 1)
        rwa [show ((k + 2 : ℕ) : ℤ) + -(1 + 1 : ℕ) = (k : ℤ) - (0 : ℕ) by omega,
          show -((k + 2 : ℕ) : ℤ) + (1 + 1 : ℕ) = -(k : ℤ) + (0 : ℕ) by omega] at htm
      | succ n ihn =>
        have htm := tWeightSpace_tmul_normU R M (n + 1) ihn (ouPos_single_mem_tWeightSpace R 0)
        rwa [show (k : ℤ) - (n : ℤ) + -(0 + 1 : ℕ) = (k : ℤ) - ((n + 1 : ℕ) : ℤ) by omega,
          show -(k : ℤ) + (n : ℤ) + ((0 + 1 : ℕ) : ℤ) = -(k : ℤ) + ((n + 1 : ℕ) : ℤ) by omega] at htm
    have hk := hrep k
    rwa [sub_self, neg_add_cancel] at hk
  have hd_w : normUD R M (k + 1) w = (-2 : R) • normUCochainsRepeatY R M (k + 2) oneM := by
    let oneU : (resU R).obj M := oneM
    have hincl_w0 : normUCochainsIncl R M 1 w₀ = oneU ⊗ₜ[R] (uGen R ^ 2) :=
      normUCochainsIncl_tmul_single R M 0 1 oneM
    have hd1 : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 1
        (normUCochainsIncl R M 1 w₀) =
        (-2 : R) • normUCochainsIncl R M 2 (normUCochainsRepeatY R M 2 oneM) := by
      have hds := TauCeti.Comodule.Cohomology.d_succ_tmul R (OU R) ((resU R).obj M) 0 oneU (uGen R ^ 2)
      have hd0 : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 0 oneU = 0 :=
        uCochains_d_zero_char R ((k + 2 : ℕ) : ℤ) (-((k + 2 : ℕ) : ℤ)) oneM
      change TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (0 + 1) (normUCochainsIncl R M 1 w₀) = _
      rw [hincl_w0, hds, hd0, TensorProduct.zero_tmul,
        zero_add (M := TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) 2)]
      have hcomul2 : Coalgebra.comul (R := R) (uGen R ^ 2) =
          (uGen R ^ 2) ⊗ₜ[R] (1 : OU R) + (2 : R) • (uGen R ⊗ₜ[R] uGen R) +
            (1 : OU R) ⊗ₜ[R] (uGen R ^ 2) := by
        change (Bialgebra.comulAlgHom R (OU R)) (uGen R ^ 2) = _
        rw [map_pow]
        change Coalgebra.comul (R := R) (uGen R) ^ 2 = _
        rw [comul_uGen, sq, add_mul, mul_add, mul_add]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, two_smul]
        simp only [← sq]
        abel
      rw [hcomul2, TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        map_add, map_add, map_smul, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
        TensorProduct.assoc_symm_tmul]
      have hincl2 : normUCochainsIncl R M 2 (normUCochainsRepeatY R M 2 oneM) =
          (oneU ⊗ₜ[R] uGen R) ⊗ₜ[R] uGen R := by
        change normUCochainsIncl R M 2 ((normUCochainsRepeatY R M 1 oneM) ⊗ₜ[R] Finsupp.single 0 (1 : R)) = _
        rw [normUCochainsIncl_tmul_single, pow_one]
        change normUCochainsIncl R M 1 (oneM ⊗ₜ[R] Finsupp.single 0 (1 : R)) ⊗ₜ[R] uGen R = _
        rw [normUCochainsIncl_tmul_single, pow_one]; rfl
      rw [hincl2]
      have hcan (a b c : TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) 2) :
          (-1 : R) ^ (0 + 1) • ((a + (2 : R) • b + c) - c - a) = (-2 : R) • b := by
        rw [add_sub_cancel_right, add_comm a, add_sub_cancel_right, pow_one,
          ← smul_assoc, smul_eq_mul, neg_mul, one_mul]
      exact hcan _ _ _
    have hrep_d (n : ℕ) :
        TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1)
          (normUCochainsIncl R M (n + 1) (normUCochainsRepW R M n w₀)) =
        (-2 : R) • normUCochainsIncl R M (n + 2) (normUCochainsRepeatY R M (n + 2) oneM) := by
      induction n with
      | zero => exact hd1
      | succ n ihn =>
        have hL : normUCochainsIncl R M (n + 2) (normUCochainsRepW R M (n + 1) w₀) =
            normUCochainsIncl R M (n + 1) (normUCochainsRepW R M n w₀) ⊗ₜ[R] uGen R := by
          change normUCochainsIncl R M (n + 2)
            ((normUCochainsRepW R M n w₀) ⊗ₜ[R] Finsupp.single 0 (1 : R)) = _
          rw [normUCochainsIncl_tmul_single, pow_one]
        have hR : normUCochainsIncl R M (n + 3) (normUCochainsRepeatY R M (n + 3) oneM) =
            normUCochainsIncl R M (n + 2) (normUCochainsRepeatY R M (n + 2) oneM) ⊗ₜ[R] uGen R := by
          change normUCochainsIncl R M (n + 3)
            ((normUCochainsRepeatY R M (n + 2) oneM) ⊗ₜ[R] Finsupp.single 0 (1 : R)) = _
          rw [normUCochainsIncl_tmul_single, pow_one]
        rw [hL, uD_repeatY_step, ihn, hR, TensorProduct.smul_tmul']
    rw [normUD, LinearMap.comp_apply, LinearMap.comp_apply, hrep_d k, map_smul]
    congr 1
    exact LinearMap.congr_fun (normUCochainsProj_comp_incl R M (k + 2))
      (normUCochainsRepeatY R M (k + 2) oneM)
  let C := normUCochainComplexTInv R M
  have hsurj : Function.Surjective (C.d (k + 1) (k + 2)).hom := by
    intro z
    have hzw : z.1 ∈ tWeightSpace R (normUCochainsTComodule R M (k + 2)) 0 0 :=
      (mem_fixedSubcomodule_normU R M (k + 2) z.1).mp z.2
    obtain ⟨c, hc⟩ := normUCochains_tWeightSpace_eq_repeatY R M (r := k + 2)
      (fun a ha ↦ borelWeightSpace_subsingleton_of_mem_tWeightSpace R M
        (charModule_coact_T R ((k + 2 : ℕ) : ℤ) (-((k + 2 : ℕ) : ℤ)))
        (Or.inl (by intro h; rw [← h] at ha; exact lt_irrefl _ ha)))
      (k + 2) 0 (add_zero _) z.1 hzw
    obtain ⟨u, hu⟩ := h2.neg
    let cR : R := c
    let wT : C.X (k + 1) := (⟨w, hw_fixed⟩ : normUCochainsTInv R M (k + 1))
    refine ⟨(cR * u⁻¹.1) • wT, Subtype.ext ?_⟩
    rw [map_smul]
    have hsm : ((cR * u⁻¹.1) • (C.d (k + 1) (k + 2)).hom wT).1 =
        (cR * u⁻¹.1) • ((C.d (k + 1) (k + 2)).hom wT).1 := rfl
    have hdw : ((C.d (k + 1) (k + 2)).hom wT).1 = normUD R M (k + 1) w := by
      change (((normUCochainComplexTInv R M).d (k + 1) ((k + 1) + 1)).hom wT).1 = _
      simp only [normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
    rw [hsm, hdw, hd_w, smul_smul, mul_assoc, ← hu, u.inv_mul, mul_one, hc, ← map_smul]
    congr 1
    change cR • (1 : R) = cR
    rw [smul_eq_mul, mul_one]
  have hsub : Subsingleton (C.homology (k + 2)) := by
    refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
    obtain ⟨cyc, hcyc⟩ := ((ModuleCat.epi_iff_surjective (C.homologyπ (k + 2))).mp inferInstance) (x - y)
    obtain ⟨w', hw'⟩ := hsurj ((C.iCycles (k + 2)).hom cyc)
    have hcy_eq : cyc = (C.toCycles (k + 1) (k + 2)).hom w' := by
      apply (ModuleCat.mono_iff_injective (C.iCycles (k + 2))).mp inferInstance
      have hto := congrArg (fun f ↦ f.hom w') (C.toCycles_i (k + 1) (k + 2))
      exact hw'.symm.trans hto.symm
    rw [← hcyc, hcy_eq]
    exact congrArg (fun f ↦ f.hom w') (C.toCycles_comp_homologyπ (k + 1) (k + 2))
  exact @Equiv.subsingleton _ _ (borelCohomologyIsoNormU R M (k + 2)).toLinearEquiv.toEquiv hsub

end WeightDecompositionAndFiniteness

end RationalGL2
