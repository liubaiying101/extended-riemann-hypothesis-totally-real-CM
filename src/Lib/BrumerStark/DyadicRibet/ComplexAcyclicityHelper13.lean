module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper12
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper12b
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section RPolyCoactHelpers

lemma coactB_rPoly_oneR (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) :
    coactB (RationalGL2.rPolyBMod R R₀ r B₀) (1 : RationalGL2.rPolyRing R₀ r B₀) =
      bTmul (M := RationalGL2.rPolyBMod R R₀ r B₀) (1 : RationalGL2.rPolyRing R₀ r B₀)
        (1 : RationalGL2.OB R) := by
  rw [coactB, ← rPolyCoactAlgHom_apply, map_one]; rfl

lemma coactB_rPoly_one (sh : MatrixShape) :
    coactB (RPolyBMod sh) ((1 : RPoly sh) : ↥(RPolyBMod sh)) =
      bTmul (M := RPolyBMod sh) ((1 : RPoly sh) : ↥(RPolyBMod sh)) (1 : RationalGL2.OB ℤ) :=
  coactB_rPoly_oneR ℤ (R0Ring sh) sh.r sh.B0

lemma coactB_rPoly_isAdMatR (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) (a b : Fin 2) :
    coactB (RationalGL2.rPolyBMod R R₀ r B₀) (A a b) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        bTmul (M := RationalGL2.rPolyBMod R R₀ r B₀) (A p q)
          (RationalGL2.borelEntry R p a *
            (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) := by
  rw [coactB, ← rPolyCoactAlgHom_apply]
  exact hA a b

lemma coactB_rPoly_isAdMat_zero_oneR (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) :
    coactB (RationalGL2.rPolyBMod R R₀ r B₀) (A 0 1) =
      bTmul (M := RationalGL2.rPolyBMod R R₀ r B₀) (A 0 1)
        (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
  rw [coactB, ← rPolyCoactAlgHom_apply]
  exact rPolyCoact_isAdMat_zero_one R R₀ r B₀ hA

lemma coactB_rPoly_LForm (sh : MatrixShape) (u : Fin (sh.k + sh.s)) :
    coactB (RPolyBMod sh) ((LForm sh u : RPoly sh) : ↥(RPolyBMod sh)) =
      bTmul (M := RPolyBMod sh) ((LForm sh u : RPoly sh) : ↥(RPolyBMod sh))
        (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) :=
  coactB_rPoly_isAdMat_zero_oneR ℤ (R0Ring sh) sh.r sh.B0 (isAdMat_relMatForm sh u)

lemma coactB_tensorB_tmul_sum {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (m : M) (n : N) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → M) (c : ι → RationalGL2.OB R) (v : κ → N) (d : κ → RationalGL2.OB R)
    (hm : coactB M m = ∑ i ∈ s, bTmul (u i) (c i))
    (hn : coactB N n = ∑ j ∈ t, bTmul (v j) (d j)) :
    coactB (RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) =
      ∑ i ∈ s, ∑ j ∈ t, bTmul (M := RationalGL2.tensorB R M N) (u i ⊗ₜ[R] v j) (c i * d j) := by
  rw [coactB_tensorB_tmul, hm, hn]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ tensorCombineB_tmul _ _ _ _

lemma coactB_tensorB_tmul_single_sum {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (m u : M) (c : RationalGL2.OB R) (n : N) {κ : Type*} (t : Finset κ)
    (v : κ → N) (d : κ → RationalGL2.OB R)
    (hm : coactB M m = bTmul u c) (hn : coactB N n = ∑ j ∈ t, bTmul (v j) (d j)) :
    coactB (RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) =
      ∑ j ∈ t, bTmul (M := RationalGL2.tensorB R M N) (u ⊗ₜ[R] v j) (c * d j) := by
  rw [coactB_tensorB_tmul, hm, hn]
  simp only [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ tensorCombineB_tmul _ _ _ _

lemma coactB_tensorB_tmul_sum_single {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (m : M) {ι : Type*} (s : Finset ι) (u : ι → M) (c : ι → RationalGL2.OB R)
    (n v : N) (d : RationalGL2.OB R)
    (hm : coactB M m = ∑ i ∈ s, bTmul (u i) (c i)) (hn : coactB N n = bTmul v d) :
    coactB (RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) =
      ∑ i ∈ s, bTmul (M := RationalGL2.tensorB R M N) (u i ⊗ₜ[R] v) (c i * d) := by
  rw [coactB_tensorB_tmul, hm, hn]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ tensorCombineB_tmul _ _ _ _

lemma coactB_tensorB_tmul_single {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (m u : M) (c : RationalGL2.OB R) (n v : N) (d : RationalGL2.OB R)
    (hm : coactB M m = bTmul u c) (hn : coactB N n = bTmul v d) :
    coactB (RationalGL2.tensorB R M N) (m ⊗ₜ[R] n) =
      bTmul (M := RationalGL2.tensorB R M N) (u ⊗ₜ[R] v) (c * d) := by
  rw [coactB_tensorB_tmul, hm, hn, tensorCombineB_tmul]

lemma coactB_rPolyTensorTmul_one {sh : MatrixShape} {M : RationalGL2.BMod ℤ} (m : M)
    {ι : Type*} (s : Finset ι) (v : ι → M) (c : ι → RationalGL2.OB ℤ)
    (hm : coactB M m = ∑ i ∈ s, bTmul (v i) (c i)) :
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul (sh := sh) 1 m).val =
      ∑ i ∈ s, bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M)
        (rPolyTensorTmul (sh := sh) 1 (v i)).val (c i) := by
  have h := coactB_tensorB_tmul_single_sum (M := RPolyBMod sh) (N := M)
    ((1 : RPoly sh) : ↥(RPolyBMod sh)) ((1 : RPoly sh) : ↥(RPolyBMod sh))
    (1 : RationalGL2.OB ℤ) m s v c (coactB_rPoly_one sh) hm
  simpa only [one_mul, rPolyTensorTmul] using h

lemma coactB_rPolyTensorTmul_one_single {sh : MatrixShape} {M : RationalGL2.BMod ℤ} (m v : M)
    (c : RationalGL2.OB ℤ) (hm : coactB M m = bTmul v c) :
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul (sh := sh) 1 m).val =
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M)
        (rPolyTensorTmul (sh := sh) 1 v).val c := by
  have h := coactB_tensorB_tmul_single (M := RPolyBMod sh) (N := M)
    ((1 : RPoly sh) : ↥(RPolyBMod sh)) ((1 : RPoly sh) : ↥(RPolyBMod sh))
    (1 : RationalGL2.OB ℤ) m v c (coactB_rPoly_one sh) hm
  simpa only [one_mul, rPolyTensorTmul] using h

lemma coactB_rPolyTensorTmul_single {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p q : RPoly sh) (c : RationalGL2.OB ℤ) (m v : M) (d : RationalGL2.OB ℤ)
    (hp : coactB (RPolyBMod sh) (p : ↥(RPolyBMod sh)) =
      bTmul (M := RPolyBMod sh) (q : ↥(RPolyBMod sh)) c)
    (hm : coactB M m = bTmul v d) :
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul p m).val =
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M)
        (rPolyTensorTmul q v).val (c * d) :=
  coactB_tensorB_tmul_single (M := RPolyBMod sh) (N := M)
    (p : ↥(RPolyBMod sh)) (q : ↥(RPolyBMod sh)) c m v d hp hm

lemma coactB_rPolyTensorTmul_sum {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p : RPoly sh) (m : M) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (q : ι → RPoly sh) (c : ι → RationalGL2.OB ℤ)
    (v : κ → M) (d : κ → RationalGL2.OB ℤ)
    (hp : coactB (RPolyBMod sh) (p : ↥(RPolyBMod sh)) =
      ∑ i ∈ s, bTmul (M := RPolyBMod sh) (q i : ↥(RPolyBMod sh)) (c i))
    (hm : coactB M m = ∑ j ∈ t, bTmul (v j) (d j)) :
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul p m).val =
      ∑ i ∈ s, ∑ j ∈ t, bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M)
        (rPolyTensorTmul (q i) (v j)).val (c i * d j) :=
  coactB_tensorB_tmul_sum (M := RPolyBMod sh) (N := M)
    (p : ↥(RPolyBMod sh)) m s t (fun i ↦ (q i : ↥(RPolyBMod sh))) c v d hp hm

lemma coactB_rPolyTensorTmul_sum_single {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p : RPoly sh) {ι : Type*} (s : Finset ι)
    (q : ι → RPoly sh) (c : ι → RationalGL2.OB ℤ)
    (m v : M) (d : RationalGL2.OB ℤ)
    (hp : coactB (RPolyBMod sh) (p : ↥(RPolyBMod sh)) =
      ∑ i ∈ s, bTmul (M := RPolyBMod sh) (q i : ↥(RPolyBMod sh)) (c i))
    (hm : coactB M m = bTmul v d) :
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul p m).val =
      ∑ i ∈ s, bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) M)
        (rPolyTensorTmul (q i) v).val (c i * d) :=
  coactB_tensorB_tmul_sum_single (M := RPolyBMod sh) (N := M)
    (p : ↥(RPolyBMod sh)) s (fun i ↦ (q i : ↥(RPolyBMod sh))) c m v d hp hm

end RPolyCoactHelpers

section PiBModBasis

def piBModCharBasisR (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ℤ) :
    Module.Basis ι R (piBMod R (fun _ : ι ↦ RationalGL2.charModule R a b)) :=
  Pi.basisFun R ι

abbrev piBModCharBasis {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ℤ) :
    Module.Basis ι ℤ (piBMod ℤ (fun _ : ι ↦ RationalGL2.charModule ℤ a b)) :=
  piBModCharBasisR ℤ a b

lemma piBModCharBasisR_apply (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b : ℤ) (i : ι) :
    let x1 : ↥(RationalGL2.charModule R a b) := (1 : R)
    piBModCharBasisR R a b i =
      piBSingle R (fun _ : ι ↦ RationalGL2.charModule R a b) i x1 := by
  intro x1
  refine funext fun j ↦ ?_
  change Pi.basisFun R ι i j =
    (piBSingle R (fun _ : ι ↦ RationalGL2.charModule R a b) i x1) j
  rw [Pi.basisFun_apply, piBSingle_apply]
  by_cases h : j = i
  · subst h; simp only [Pi.single_eq_same]; rfl
  · simp only [Pi.single_eq_of_ne h]; rfl

lemma coactB_piBModCharBasisR (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b : ℤ) (i : ι) :
    coactB (piBMod R (fun _ : ι ↦ RationalGL2.charModule R a b)) (piBModCharBasisR R a b i) =
      bTmul (piBModCharBasisR R a b i) (RationalGL2.weightChar R a b : RationalGL2.OB R) := by
  let x1 : ↥(RationalGL2.charModule R a b) := (1 : R)
  have h1 : piBModCharBasisR R a b i =
      piBSingle R (fun _ : ι ↦ RationalGL2.charModule R a b) i x1 :=
    piBModCharBasisR_apply R a b i
  rw [h1, coactB_piBSingle, coactB_charModuleR]
  rfl

lemma coactB_piBModCharBasis {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ℤ) (i : ι) :
    coactB (piBMod ℤ (fun _ : ι ↦ RationalGL2.charModule ℤ a b)) (piBModCharBasis a b i) =
      bTmul (piBModCharBasis a b i) (RationalGL2.weightChar ℤ a b : RationalGL2.OB ℤ) :=
  coactB_piBModCharBasisR ℤ a b i

def piBModProdBasis {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : RationalGL2.BMod R) (bM : Module.Basis κ R M) :
    Module.Basis (ι × κ) R (piBMod R (fun _ : ι ↦ M)) :=
  (Pi.basis fun _ : ι ↦ bM).reindex (Equiv.sigmaEquivProd ι κ)

lemma piBModProdBasis_apply {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : RationalGL2.BMod R) (bM : Module.Basis κ R M) (p : ι × κ) :
    piBModProdBasis M bM p = piBSingle R (fun _ : ι ↦ M) p.1 (bM p.2) := by
  refine funext fun i ↦ ?_
  change ((Pi.basis fun _ : ι ↦ bM).reindex (Equiv.sigmaEquivProd ι κ)) p i =
    (piBSingle R (fun _ : ι ↦ M) p.1 (bM p.2)) i
  rw [Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, piBSingle_apply]

lemma coactB_piBModProdBasis {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : RationalGL2.BMod R) (bM : Module.Basis κ R M)
    (c : κ → κ → RationalGL2.OB R)
    (hc : ∀ a : κ, coactB M (bM a) = ∑ b : κ, bTmul (bM b) (c a b)) (p : ι × κ) :
    coactB (piBMod R (fun _ : ι ↦ M)) (piBModProdBasis M bM p) =
      ∑ b : κ, bTmul (piBModProdBasis M bM (p.1, b)) (c p.2 b) := by
  rw [piBModProdBasis_apply, coactB_piBSingle, hc p.2, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mapCoactB_bTmul, piBModProdBasis_apply]
  rfl

end PiBModBasis

section PowersetErase

def eraseCard {ι : Type} [LinearOrder ι] {q : ℕ}
    (U : Set.powersetCard ι (q + 1)) (i : Fin (q + 1)) : Set.powersetCard ι q :=
  ⟨U.1.erase (U.1.orderEmbOfFin U.2 i), by
    change (U.1.erase (U.1.orderEmbOfFin U.2 i)).card = q
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem U.1 U.2 i), U.2]; rfl⟩

lemma orderEmbOfFin_eraseCard {ι : Type} [LinearOrder ι] {q : ℕ}
    (U : Set.powersetCard ι (q + 1)) (i : Fin (q + 1)) (j : Fin q) :
    (eraseCard U i).1.orderEmbOfFin (eraseCard U i).2 j =
      U.1.orderEmbOfFin U.2 (i.succAbove j) := by
  let f : Fin q ↪o ι := (Fin.succAboveOrderEmb i).trans (U.1.orderEmbOfFin U.2)
  have hmem : ∀ j : Fin q, f j ∈ (eraseCard U i).1 := fun j ↦ by
    refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem U.1 U.2 _⟩
    intro heq
    exact Fin.succAbove_ne i j ((U.1.orderEmbOfFin U.2).injective heq)
  have huniq := Finset.orderEmbOfFin_unique' (eraseCard U i).2 hmem
  exact congrFun (congrArg DFunLike.coe huniq.symm) j

lemma weightChar_twist_mulR (R : Type) [CommRing R] (q : ℕ) :
    (RationalGL2.twistChar R 1 : RationalGL2.OB R) *
      (RationalGL2.weightChar R (q : ℤ) (-(q : ℤ)) : RationalGL2.OB R) =
    (RationalGL2.weightChar R ((q + 1 : ℕ) : ℤ) (-((q + 1 : ℕ) : ℤ)) : RationalGL2.OB R) := by
  change ((RationalGL2.weightChar R 1 (-1) * RationalGL2.weightChar R (q : ℤ) (-(q : ℤ)) :
    GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = _
  rw [← RationalGL2.weightChar_add]
  congr 2 <;> push_cast <;> ring

lemma weightChar_twist_mul (q : ℕ) :
    (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) *
      (RationalGL2.weightChar ℤ (q : ℤ) (-(q : ℤ)) : RationalGL2.OB ℤ) =
    (RationalGL2.weightChar ℤ ((q + 1 : ℕ) : ℤ) (-((q + 1 : ℕ) : ℤ)) : RationalGL2.OB ℤ) :=
  weightChar_twist_mulR ℤ q

def cAdR (R : Type) [CommRing R] (p q : Fin 2 × Fin 2) : RationalGL2.OB R :=
  RationalGL2.borelEntry R q.1 p.1 *
    (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R p.2 q.2))

abbrev cAd (p q : Fin 2 × Fin 2) : RationalGL2.OB ℤ := cAdR ℤ p q

lemma coactB_resB_ad_cAd (p : Fin 2 × Fin 2) :
    coactB ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) (adBasis p) =
      ∑ q : Fin 2 × Fin 2, bTmul (adBasis q) (cAd p q) := by
  rw [coactB_resB_ad, Fintype.sum_prod_type]; rfl

lemma cAd_zero_oneR (R : Type) [CommRing R] (q : Fin 2 × Fin 2) :
    cAdR R (0, 1) q =
      if q = (0, 1) then (RationalGL2.twistChar R 1 : RationalGL2.OB R) else 0 := by
  have h10 : RationalGL2.borelEntry R 1 0 = 0 := RationalGL2.borelEntry_one_zero R
  have hS10 : (RationalGL2.gl2ToB R).hom
      (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 0)) = 0 := by
    rw [antipode_matEntry_eq]
    have ha : (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate 1 0 = 0 := by
      simp [Matrix.adjugate_fin_two, h10]
    rw [ha, mul_zero]
  have h00_11 : cAdR R (0, 1) (0, 1) = (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
    have hS11 : (RationalGL2.gl2ToB R).hom
        (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
        RationalGL2.borelEntry R 1 1 = 1 := by
      have h := antipode_mul_matEntry R 1 1
      rw [Fin.sum_univ_two, hS10, zero_mul, zero_add] at h
      simpa using h
    have hinv : (RationalGL2.gl2ToB R).hom
        (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) =
        (((RationalGL2.borelDiagGroupLike R 1)⁻¹ : GroupLike R (RationalGL2.OB R)) :
          RationalGL2.OB R) := by
      calc (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1))
          = (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
            (RationalGL2.borelEntry R 1 1 *
              (((RationalGL2.borelDiagGroupLike R 1)⁻¹ : GroupLike R (RationalGL2.OB R)) :
                RationalGL2.OB R)) := by
            have hw1 : (RationalGL2.borelDiagGroupLike R 1 : RationalGL2.OB R) =
                RationalGL2.borelEntry R 1 1 := rfl
            rw [← hw1, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one, mul_one]
        _ = ((RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) *
              RationalGL2.borelEntry R 1 1) * _ := by rw [mul_assoc]
        _ = _ := by rw [hS11, one_mul]
    dsimp only [cAdR]
    rw [hinv]
    change (RationalGL2.borelDiagGroupLike R 0 : RationalGL2.OB R) * _ = _
    rw [← GroupLike.val_mul]
    congr 1; simp [RationalGL2.twistChar, RationalGL2.weightChar]
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simp [cAdR, hS10]
  · simpa using h00_11
  · simp [cAdR, h10]
  · simp [cAdR, h10]

lemma cAd_zero_one (q : Fin 2 × Fin 2) :
    cAd (0, 1) q = if q = (0, 1) then (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) else 0 :=
  cAd_zero_oneR ℤ q

end PowersetErase

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
