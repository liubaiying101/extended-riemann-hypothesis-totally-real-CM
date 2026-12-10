module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltration
public import Lib.General.Groups.RationalGL2.RPolyDef
public import Lib.General.Groups.RationalGL2.TiltingBase
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Lib.General.Groups.RationalGL2.TensorCofree
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# BS2 Corollary 7.9(2): One-variable exactness and `B`-acyclicity of `V ⊗ R_poly`

Proves exactness of `0 → R_S(1) --(· b_τ)--> R_S → R_{insert τ S} → 0` (`τ ∉ S`), `ℤ`-flatness
of `R_poly`, and **BS2 Corollary 7.9(2)**: for any good `ℤ`-module `V`, `V ⊗ R_poly` is
`B`-acyclic (`Hⁱ(B, V ⊗ R_poly) = 0` for all `i ≥ 1`).
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section Acyclicity

private lemma mem_bIdeal_of_mul_matB (R₀ : Type u) [CommRing R₀] {r : ℕ}
    (B₀ : Finset (Fin r)) {τ : Fin r} (hτ : τ ∉ B₀) {p : matrixCoordRing R₀ r}
    (hp : matB R₀ τ * p ∈ bIdeal R₀ B₀) : p ∈ bIdeal R₀ B₀ := by
  let S : Finset (Fin r × Fin 2 × Fin 2) := B₀.image fun σ ↦ (σ, (0 : Fin 2), (1 : Fin 2))
  let ev : matrixCoordRing R₀ r →ₐ[R₀] matrixCoordRing R₀ r :=
    MvPolynomial.aeval fun v ↦ if v ∈ S then 0 else MvPolynomial.X v
  have hev_ker : bIdeal R₀ B₀ ≤ RingHom.ker ev.toRingHom := by
    rw [bIdeal, Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    have hmem : (σ, (0 : Fin 2), (1 : Fin 2)) ∈ S := Finset.mem_image_of_mem _ hσ
    change ev (MvPolynomial.X (σ, (0 : Fin 2), (1 : Fin 2))) = 0
    simp [ev, hmem]
  have hsub_mem : ∀ q : matrixCoordRing R₀ r, q - ev q ∈ bIdeal R₀ B₀ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [ev]
    | add a b ha hb =>
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb
    | mul_X q v hq =>
      rw [map_mul, show q * MvPolynomial.X v - ev q * ev (MvPolynomial.X v) =
          (q - ev q) * MvPolynomial.X v + ev q * (MvPolynomial.X v - ev (MvPolynomial.X v)) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_left _ _ ?_)
      simp only [ev, MvPolynomial.aeval_X]
      split_ifs with hv
      · rcases Finset.mem_image.mp hv with ⟨σ, hσ, rfl⟩
        rw [sub_zero]
        exact Ideal.subset_span ⟨σ, hσ, rfl⟩
      · rw [sub_self]
        exact Ideal.zero_mem _
  have h0 : ev (matB R₀ τ * p) = 0 := hev_ker hp
  have hτS : (τ, (0 : Fin 2), (1 : Fin 2)) ∉ S := by
    simp [S, hτ]
  rw [map_mul] at h0
  change MvPolynomial.aeval (fun v ↦ if v ∈ S then 0 else MvPolynomial.X v)
      (MvPolynomial.X (τ, (0 : Fin 2), (1 : Fin 2))) * ev p = 0 at h0
  simp only [MvPolynomial.aeval_X, hτS, ↓reduceIte] at h0
  have hep : ev p = 0 :=
    (MvPolynomial.isRegular_X (n := (τ, (0 : Fin 2), (1 : Fin 2)))).left (by simpa using h0)
  have hpm := hsub_mem p
  rw [hep, sub_zero] at hpm
  exact hpm

/-- For any `τ ∉ B₀`, `0 → R_S(1) --(· b_τ)--> R_S → R_{insert τ S} → 0` is short exact in `BMod R`. -/
theorem shortExact_rPolyInsertShortComplex (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {τ : Fin r} (hτ : τ ∉ B₀) :
    (rPolyInsertShortComplex R R₀ B₀ τ).ShortExact := by
  refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦
      hx ▸ congrArg (fun k : bTwist R (rPolyBMod R R₀ r B₀) 1 ⟶ rPolyBMod R R₀ r (insert τ B₀) ↦
        k.toLinearMap x) (rPolyMulB_comp_projInsert R R₀ B₀ τ)⟩
    induction y using Submodule.Quotient.induction_on with | _ p =>
      have hp : p ∈ bIdeal R₀ (insert τ B₀) := (Ideal.Quotient.eq_zero_iff_mem).mp hy
      have hsp : bIdeal R₀ (insert τ B₀) = Ideal.span {matB R₀ τ} ⊔ bIdeal R₀ B₀ := by
        rw [bIdeal, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Ideal.span_union]
        rfl
      rw [hsp, Submodule.mem_sup] at hp
      rcases hp with ⟨a, ha, b, hb, hab⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨rPolyMk R₀ B₀ q ⊗ₜ[R] (1 : R), ?_⟩
      change rPolyMk R₀ B₀ (matB R₀ τ) * ((1 : R) • rPolyMk R₀ B₀ q) = rPolyMk R₀ B₀ p
      have hb0 : rPolyMk R₀ B₀ b = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hb
      rw [one_smul, ← map_mul, ← hab, map_add, hb0, add_zero]
  · intro x₁ x₂ hx
    rw [← sub_eq_zero]
    have hsub : (rPolyInsertShortComplex R R₀ B₀ τ).f (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    let y : rPolyRing R₀ r B₀ ⊗[R] R := x₁ - x₂
    change y = 0
    apply (TensorProduct.rid R (rPolyRing R₀ r B₀)).injective
    rw [map_zero]
    have hmul : rPolyMk R₀ B₀ (matB R₀ τ) * TensorProduct.rid R (rPolyRing R₀ r B₀) y = 0 := hsub
    generalize TensorProduct.rid R (rPolyRing R₀ r B₀) y = u at hmul ⊢
    induction u using Submodule.Quotient.induction_on with | _ p =>
      change Ideal.Quotient.mk (bIdeal R₀ B₀) (matB R₀ τ * p) = 0 at hmul
      rw [Ideal.Quotient.eq_zero_iff_mem] at hmul
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_bIdeal_of_mul_matB R₀ B₀ hτ hmul)
  · intro z
    induction z using Submodule.Quotient.induction_on with | _ p =>
      exact ⟨rPolyMk R₀ B₀ p, rfl⟩

/-- For any `ℤ`-free `R₀`, `R_poly` is flat over `ℤ`. -/
theorem rPolyRing_flat_int (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) :
    Module.Flat ℤ (rPolyRing R₀ r B₀) := by
  let S : Finset (Fin r × Fin 2 × Fin 2) := B₀.image fun σ ↦ (σ, (0 : Fin 2), (1 : Fin 2))
  let α := {v : Fin r × Fin 2 × Fin 2 // v ∉ S}
  let fwd0 : matrixCoordRing R₀ r →ₐ[R₀] MvPolynomial α R₀ :=
    MvPolynomial.aeval fun v ↦ if hv : v ∈ S then 0 else MvPolynomial.X ⟨v, hv⟩
  have hker : bIdeal R₀ B₀ ≤ RingHom.ker fwd0.toRingHom := by
    rw [bIdeal, Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    have hmem : (σ, (0 : Fin 2), (1 : Fin 2)) ∈ S := Finset.mem_image_of_mem _ hσ
    change fwd0 (MvPolynomial.X (σ, (0 : Fin 2), (1 : Fin 2))) = 0
    simp [fwd0, hmem]
  let fwd : rPolyRing R₀ r B₀ →ₐ[R₀] MvPolynomial α R₀ :=
    Ideal.Quotient.liftₐ (bIdeal R₀ B₀) fwd0 hker
  let bwd : MvPolynomial α R₀ →ₐ[R₀] rPolyRing R₀ r B₀ :=
    MvPolynomial.aeval fun v ↦ rPolyMk R₀ B₀ (MvPolynomial.X v.1)
  let e : rPolyRing R₀ r B₀ ≃ₐ[R₀] MvPolynomial α R₀ := by
    refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
    · refine MvPolynomial.algHom_ext fun ⟨v, hv⟩ ↦ ?_
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply, bwd]
      rw [MvPolynomial.aeval_X]
      change fwd0 (MvPolynomial.X v) = MvPolynomial.X ⟨v, hv⟩
      simp [fwd0, hv]
    · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v ↦ ?_)
      change bwd (fwd (rPolyMk R₀ B₀ (MvPolynomial.X v))) = rPolyMk R₀ B₀ (MvPolynomial.X v)
      change bwd (fwd0 (MvPolynomial.X v)) = rPolyMk R₀ B₀ (MvPolynomial.X v)
      by_cases hv : v ∈ S
      · have hmem : MvPolynomial.X v ∈ bIdeal R₀ B₀ := by
          rcases Finset.mem_image.mp hv with ⟨σ, hσ, rfl⟩
          exact Ideal.subset_span ⟨σ, hσ, rfl⟩
        simp only [fwd0, MvPolynomial.aeval_X, hv, ↓reduceDIte, map_zero]
        exact ((Ideal.Quotient.eq_zero_iff_mem).mpr hmem).symm
      · simp [fwd0, bwd, hv]
  have : Module.Free R₀ (MvPolynomial α R₀) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials α R₀)
  have : Module.Free ℤ (MvPolynomial α R₀) := Module.Free.trans (R := ℤ) (S := R₀)
  have : Module.Free ℤ (rPolyRing R₀ r B₀) :=
    Module.Free.of_equiv (e.toLinearEquiv.restrictScalars ℤ).symm
  exact Module.Flat.of_free

private noncomputable def bIsoOfBijective (R : Type u) [CommRing R] {M N : BMod R} (φ : M ⟶ N)
    (hbij : Function.Bijective φ) : M ≅ N :=
  haveI : IsIso ((forget (BMod R)).map φ) := (isIso_iff_bijective _).mpr hbij
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget (BMod R))
  asIso φ

private noncomputable def rPolyEmptyIso (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) :
    (resB R).obj (matrixCoordExtObj R R₀ r) ≅ rPolyBMod R R₀ r ∅ := by
  let φ : (resB R).obj (matrixCoordExtObj R R₀ r) ⟶ rPolyBMod R R₀ r ∅ :=
    { toLinearMap := ((rPolyMk R₀ ∅).restrictScalars R).toLinearMap
      map_coact := LinearMap.ext fun p ↦ by
        let p' : matrixCoordRing R₀ r := p
        change TensorProduct.map ((rPolyMk R₀ ∅).restrictScalars R).toLinearMap LinearMap.id
            (TauCeti.Comodule.coact (R := R) (C := OB R)
              (M := (resB R).obj (matrixCoordExtObj R R₀ r)) p') =
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r ∅)
            (rPolyMk R₀ ∅ p')
        rw [rPolyBMod_coact_mk]; rfl }
  refine bIsoOfBijective R φ ⟨?_, ?_⟩
  · intro p₁ p₂ h
    rw [← sub_eq_zero]
    let d : matrixCoordRing R₀ r := p₁ - p₂
    change d = 0
    have hsub : rPolyMk R₀ ∅ d = 0 := by
      change φ (p₁ - p₂) = 0
      rw [map_sub, h, sub_self]
    have hmem : d ∈ bIdeal R₀ (∅ : Finset (Fin r)) :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hsub
    have hbot : bIdeal R₀ (∅ : Finset (Fin r)) = ⊥ := by simp [bIdeal]
    rwa [hbot, Ideal.mem_bot] at hmem
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ p =>
      exact ⟨p, rfl⟩

private noncomputable def bTensorAssoc (R : Type u) [CommRing R] (M N P : BMod R) :
    tensorB R (tensorB R M N) P ≅ tensorB R M (tensorB R N P) := by
  dsimp only [tensorB]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.assoc R M N P)
    (TensorProduct.ext' fun x p ↦ by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul m n =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        exact TauCeti.Comodule.tensorCombine_assoc _ _ _)

private noncomputable def bTensorRidTrivial (R : Type u) [CommRing R] (M : BMod R) :
    tensorB R M (charModule R 0 (-0)) ≅ M := by
  dsimp only [tensorB, charModule]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.rid R M)
    (TensorProduct.ext' fun m (c : R) ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.groupLike_coact_apply]
      rw [show (-0 : ℤ) = 0 from neg_zero, weightChar_zero, GroupLike.val_one, map_smul]
      exact TauCeti.Comodule.tensorCombine_rid _ c)

private noncomputable def bTensorMap (R : Type u) [CommRing R] {M₁ M₂ N₁ N₂ : BMod R}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    tensorB R M₁ N₁ ⟶ tensorB R M₂ N₂ :=
  letI := (tensorB R M₁ N₁).instComodule
  letI := (tensorB R M₂ N₂).instComodule
  TauCeti.Comodule.Hom.tensorMap f g

private noncomputable def bTensorIso (R : Type u) [CommRing R] {M₁ M₂ N₁ N₂ : BMod R}
    (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) :
    tensorB R M₁ N₁ ≅ tensorB R M₂ N₂ where
  hom := bTensorMap R e₁.hom e₂.hom
  inv := bTensorMap R e₁.inv e₂.inv
  hom_inv_id := TauCeti.Comodule.Hom.toLinearMap_injective
    (TensorProduct.ext' fun m n ↦ by
      change e₁.inv (e₁.hom m) ⊗ₜ[R] e₂.inv (e₂.hom n) = m ⊗ₜ[R] n
      have h1 : e₁.inv (e₁.hom m) = m :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₁.hom_inv_id) m
      have h2 : e₂.inv (e₂.hom n) = n :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₂.hom_inv_id) n
      rw [h1, h2])
  inv_hom_id := TauCeti.Comodule.Hom.toLinearMap_injective
    (TensorProduct.ext' fun m n ↦ by
      change e₁.hom (e₁.inv m) ⊗ₜ[R] e₂.hom (e₂.inv n) = m ⊗ₜ[R] n
      have h1 : e₁.hom (e₁.inv m) = m :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₁.inv_hom_id) m
      have h2 : e₂.hom (e₂.inv n) = n :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) e₂.inv_hom_id) n
      rw [h1, h2])

private noncomputable def bTwistStepIso (R : Type u) [CommRing R] (W M : BMod R) (j : ℕ) :
    bTwist R (tensorB R W (bTwist R M 1)) (j : ℤ) ≅
      bTwist R (tensorB R W M) ((j + 1 : ℕ) : ℤ) := by
  have hchar : tensorB R (charModule R 1 (-1)) (charModule R (j : ℤ) (-(j : ℤ))) ≅
      charModule R ((j + 1 : ℕ) : ℤ) (-((j + 1 : ℕ) : ℤ)) := by
    dsimp only [tensorB, charModule]
    refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) (TensorProduct.rid R R)
      (TensorProduct.ext' fun (a b : R) ↦ ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TauCeti.Comodule.tensor_coact,
      TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply,
      TauCeti.Comodule.tensorCombine_tmul_tmul, smul_eq_mul]
    rw [← GroupLike.val_mul, ← weightChar_add,
      show (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega,
      show (-1 : ℤ) + -(j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega]
  exact (bTensorAssoc R _ _ _).trans
    ((bTensorIso R (Iso.refl W) (bTensorAssoc R M _ _)).trans
      ((bTensorAssoc R W M _).symm.trans
        (bTensorIso R (Iso.refl _) hchar)))

private lemma bTwist_tensorB_comp_zero (R : Type u) [CommRing R] (W : BMod R)
    {S : ShortComplex (BMod R)} (j : ℤ) :
    bTwistMap R (bTensorMap R (𝟙 W) S.f) j ≫
      bTwistMap R (bTensorMap R (𝟙 W) S.g) j = 0 := by
  refine TauCeti.Comodule.Hom.toLinearMap_injective ?_
  change (LinearMap.rTensor (charModule R j (-j)) (bTensorMap R (𝟙 W) S.g).toLinearMap).comp
      (LinearMap.rTensor (charModule R j (-j)) (bTensorMap R (𝟙 W) S.f).toLinearMap) = 0
  rw [← LinearMap.rTensor_comp]
  have h0 : (bTensorMap R (𝟙 W) S.g).toLinearMap.comp
      (bTensorMap R (𝟙 W) S.f).toLinearMap = 0 := by
    refine TensorProduct.ext' fun w u ↦ ?_
    have hsu : S.g (S.f u) = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ ↦ k.toLinearMap u) S.zero
    change w ⊗ₜ[R] S.g (S.f u) = 0
    rw [hsu, TensorProduct.tmul_zero]
  rw [h0, LinearMap.rTensor_zero]

private lemma bTwist_tensorB_shortExact (R : Type u) [CommRing R] (W : BMod R) [Module.Flat R W]
    {S : ShortComplex (BMod R)} (hS : S.ShortExact) (j : ℤ) :
    (ShortComplex.mk
      (bTwistMap R (bTensorMap R (𝟙 W) S.f) j)
      (bTwistMap R (bTensorMap R (𝟙 W) S.g) j)
      (bTwist_tensorB_comp_zero R W j)).ShortExact := by
  have : Module.Flat R (charModule R j (-j)) := inferInstanceAs (Module.Flat R R)
  refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · have hex := (S.comoduleCat_exact_iff_function_exact).mp hS.exact
    exact Module.Flat.rTensor_exact (charModule R j (-j))
      (Module.Flat.lTensor_exact W hex)
  · exact Module.Flat.rTensor_preserves_injective_linearMap _
      (Module.Flat.lTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f)
  · exact LinearMap.rTensor_surjective _
      (LinearMap.lTensor_surjective _ hS.comoduleCat_surjective_g)

private lemma borelCohomology_subsingleton_of_iso {M N : BMod ℤ} (e : M ≅ N) (i : ℕ)
    (h : Subsingleton (borelCohomology ℤ N i)) : Subsingleton (borelCohomology ℤ M i) :=
  @Function.Injective.subsingleton _ _ _
    ((borelCohomologyFunctor ℤ i).mapIso e).toLinearEquiv.injective h

/-- Inductive vanishing: for any good `ℤ`-module `V`, any `B₀ : Finset (Fin r)`, and `i > j`,
`Hⁱ(B, (V ⊗ R_poly)(j)) = 0`. -/
theorem borelCohomology_tensor_rPoly_twist_subsingleton_of_gt
    (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]
    {V : GL2Mod ℤ} (hV : IsGoodIntModule V) (r : ℕ) (B₀ : Finset (Fin r))
    (j : ℕ) {i : ℕ} (hi : j < i) :
    Subsingleton (borelCohomology ℤ
      (bTwist ℤ (tensorB ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r B₀)) (j : ℤ)) i) := by
  induction B₀ using Finset.induction_on generalizing j i with
  | empty =>
    have e : bTwist ℤ (tensorB ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r ∅)) (j : ℤ) ≅
        twistBModule ℤ (tensorGL2 ℤ V (matrixCoordExtObj ℤ R₀ r)) (j : ℤ) :=
      bTensorIso ℤ
        ((bTensorIso ℤ (Iso.refl _) (rPolyEmptyIso ℤ R₀ r).symm).trans
          (resBTensorIso ℤ V (matrixCoordExtObj ℤ R₀ r)).symm)
        (Iso.refl _)
    exact borelCohomology_subsingleton_of_iso e i
      (lemma78_vanishing_gt
        (isGoodIntModule_tensorGL2 hV (isGoodIntModule_matrixCoordExtObj R₀ r)) j hi)
  | @insert τ B₀ hτ ih =>
    let S := rPolyInsertShortComplex ℤ R₀ B₀ τ
    have hS : S.ShortExact := shortExact_rPolyInsertShortComplex ℤ R₀ B₀ hτ
    have : Module.Flat ℤ ((resB ℤ).obj V) := hV.1
    let S' := ShortComplex.mk
      (bTwistMap ℤ (bTensorMap ℤ (𝟙 ((resB ℤ).obj V)) S.f) (j : ℤ))
      (bTwistMap ℤ (bTensorMap ℤ (𝟙 ((resB ℤ).obj V)) S.g) (j : ℤ))
      (bTwist_tensorB_comp_zero ℤ ((resB ℤ).obj V) (j : ℤ))
    have hS' : S'.ShortExact := bTwist_tensorB_shortExact ℤ ((resB ℤ).obj V) hS (j : ℤ)
    let L := TauCeti.Comodule.Cohomology.mapShortComplex₃ (R := ℤ) (H := OB ℤ)
      hS' (i := i) (j := i + 1) rfl
    have hLex : L.Exact :=
      TauCeti.Comodule.Cohomology.mapShortComplex₃_exact hS' (i := i) (j := i + 1) rfl
    have h1 : Subsingleton L.X₁ := ih j hi
    have h3 : Subsingleton L.X₃ :=
      borelCohomology_subsingleton_of_iso (bTwistStepIso ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r B₀) j)
        (i + 1) (ih (j + 1) (Nat.succ_lt_succ hi))
    refine ⟨fun x y ↦ ?_⟩
    suffices ∀ z : L.X₂, z = 0 from (this x).trans (this y).symm
    intro z
    have hgz : L.g.hom z = 0 := @Subsingleton.elim _ h3 _ 0
    obtain ⟨w, hw⟩ :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact L).1 hLex z).1 hgz
    have hw0 : w = 0 := @Subsingleton.elim _ h1 w 0
    rw [← hw, hw0, map_zero]

/-- **BS2 Corollary 7.9(2)**: for any good `ℤ`-module `V` (`IsGoodIntModule V`) and any `ℤ`-free
`R₀`, `V ⊗ R_poly` is `B`-acyclic: `Hⁱ(B, V ⊗ R_poly) = 0` for all `i ≥ 1`. -/
theorem borelCohomology_tensor_rPoly_acyclic
    (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]
    {V : GL2Mod ℤ} (hV : IsGoodIntModule V) (r : ℕ) (B₀ : Finset (Fin r))
    {i : ℕ} (hi : 0 < i) :
    Subsingleton (borelCohomology ℤ
      (tensorB ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r B₀)) i) := by
  have e : tensorB ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r B₀) ≅
      bTwist ℤ (tensorB ℤ ((resB ℤ).obj V) (rPolyBMod ℤ R₀ r B₀)) (0 : ℤ) :=
    (bTensorRidTrivial ℤ _).symm
  exact borelCohomology_subsingleton_of_iso e i
    (borelCohomology_tensor_rPoly_twist_subsingleton_of_gt R₀ hV r B₀ 0 hi)

end Acyclicity

end RationalGL2
