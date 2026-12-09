module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper1
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper3
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.GoodFiltrationAny
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 4 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

section

variable (R : Type u) [CommRing R]

/-- For every `d : ℕ`, multiplication by `det` and the Segre map form a `GL₂`-equivariant short
exact sequence `0 → R[M₂]_d → R[M₂]_{d+2} → Sym^{d+2}(std) ⊗ Sym^{d+2}(std∨) → 0`. -/
theorem exists_shortExact_matrixCoordDegObj_one_det (d : ℕ) :
    ∃ S : ShortComplex (GL2Mod R),
      S.ShortExact ∧
        Nonempty (S.X₁ ≅ matrixCoordDegObj R 1 d) ∧
        Nonempty (S.X₂ ≅ matrixCoordDegObj R 1 (d + 2)) ∧
        Nonempty (S.X₃ ≅ tensorGL2 R (symPowStd R (d + 2)) (symPowStdDual R (d + 2))) := by
  let val {k : ℕ} (z : matrixCoordDegObj R 1 k) : matrixCoordRing R 1 := z.1
  have hcomp : mulMatDetDegOneHom R d ≫ segreDegHom R (d + 2) = 0 := by
    ext p
    change segreDegHom R (d + 2) (mulMatDetDegOneHom R d p) = 0
    rw [segreDegHom_eq_zero_iff]
    change segreMv R (val p * matDet R 0) = 0
    rw [map_mul, ← segreEquiv_segreAlg, ← segreEquiv_segreAlg, segreAlg_matDet, map_zero, mul_zero]
  refine ⟨ShortComplex.mk (mulMatDetDegOneHom R d) (segreDegHom R (d + 2)) hcomp,
    TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ (mulMatDetDegOneHom_inj R d) (segreDegHom_surjective R (d + 2)),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  intro p
  constructor
  · intro hp
    change segreDegHom R (d + 2) p = 0 at hp
    have hsupp : ∀ (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) (hm : m ∈ p.1.support),
        ∃ (q : matrixCoordDegObj R 1 (d + 2)) (r : matrixCoordDegObj R 1 d),
          (∀ s ∈ q.1.support, isReducedMon s) ∧
            (⟨MvPolynomial.monomial m (p.1.coeff m), monomial_mem_deg R m (by
              rw [Finsupp.degree_eq_weight_one]
              exact (MvPolynomial.mem_homogeneousSubmodule (d + 2) p.1).mp p.2
                (MvPolynomial.mem_support_iff.mp hm)) (p.1.coeff m)⟩ : matrixCoordDegObj R 1 (d + 2)) =
              q + mulMatDetDegOneHom R d r := fun m hm ↦
      segre_reduce_monomial R d m (by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule (d + 2) p.1).mp p.2
          (MvPolynomial.mem_support_iff.mp hm)) (p.1.coeff m)
    choose qm rm hq_red hdecomp using fun m : p.1.support ↦ hsupp m.1 m.2
    let q : matrixCoordDegObj R 1 (d + 2) := ∑ m : p.1.support, qm m
    let r : matrixCoordDegObj R 1 d := ∑ m : p.1.support, rm m
    have hval_sum {k : ℕ} (f : p.1.support → matrixCoordDegObj R 1 k) :
        val (∑ m : p.1.support, f m) = ∑ m : p.1.support, val (f m) := by
      let iM : matrixCoordDegObj R 1 k →+ matrixCoordRing R 1 :=
        (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 k)).toAddMonoidHom
      exact map_sum iM f Finset.univ
    have hp_eq : p = q + mulMatDetDegOneHom R d r := by
      apply Subtype.ext
      have hsum : val p = ∑ m : p.1.support, MvPolynomial.monomial m.1 (p.1.coeff m.1) := by
        change (p.1 : matrixCoordRing R 1) = _
        conv_lhs => rw [(p.1 : matrixCoordRing R 1).as_sum]
        exact (Finset.sum_coe_sort p.1.support _).symm
      change val p = val q + val (mulMatDetDegOneHom R d r)
      have hmul_sum : val (mulMatDetDegOneHom R d r) =
          ∑ m : p.1.support, val (mulMatDetDegOneHom R d (rm m)) := by
        let g : matrixCoordDegObj R 1 d →+ matrixCoordRing R 1 :=
          { toFun := fun z ↦ val (mulMatDetDegOneHom R d z)
            map_zero' := by rw [map_zero]; rfl
            map_add' := fun a b ↦ by rw [map_add]; rfl }
        exact map_sum g rm Finset.univ
      rw [hsum, hval_sum qm, hmul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact congrArg val (hdecomp m)
    have hq0 : q = 0 := by
      have hseg : segreDegHom R (d + 2) q = 0 := by
        have hsub := congrArg (segreDegHom R (d + 2)) hp_eq
        rw [hp, map_add, show segreDegHom R (d + 2) (mulMatDetDegOneHom R d r) = 0 from by
          change (mulMatDetDegOneHom R d ≫ segreDegHom R (d + 2)) r = 0; rw [hcomp]; rfl,
          add_zero] at hsub
        exact hsub.symm
      rw [segreDegHom_eq_zero_iff] at hseg
      apply Subtype.ext; change val q = 0; ext s
      by_cases hs : s ∈ q.1.support
      · have hs_red : isReducedMon s := by
          have hnz : (val q).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
          rw [hval_sum qm, MvPolynomial.coeff_sum] at hnz
          obtain ⟨m, _, hm_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          exact hq_red m s (MvPolynomial.mem_support_iff.mpr hm_nz)
        have hsum : segreMv R q.1 = ∑ t ∈ q.1.support, MvPolynomial.monomial (segreExp t) (q.1.coeff t) := by
          conv_lhs => rw [(q.1 : matrixCoordRing R 1).as_sum, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ segreMv_monomial R t (q.1.coeff t)
        have hcoeff := congrArg (fun f : MvPolynomial (Fin 2 ⊕ Fin 2) R ↦ f.coeff (segreExp s)) hseg
        rw [hsum, MvPolynomial.coeff_sum, Finset.sum_eq_single s] at hcoeff
        · simpa using hcoeff
        · intro t ht hts
          have ht_red : isReducedMon t := by
            have hnz : (val q).coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
            rw [hval_sum qm, MvPolynomial.coeff_sum] at hnz
            obtain ⟨m, _, hm_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
            exact hq_red m t (MvPolynomial.mem_support_iff.mpr hm_nz)
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; exact hts (segreExp_inj_of_reduced ht_red hs_red heq)
        · intro h; exact absurd hs h
      · exact MvPolynomial.notMem_support_iff.mp hs
    rw [hq0, zero_add] at hp_eq
    exact ⟨r, hp_eq.symm⟩
  · rintro ⟨r, rfl⟩
    change (mulMatDetDegOneHom R d ≫ segreDegHom R (d + 2)) r = 0
    rw [hcomp]; rfl

end

noncomputable def detPowZeroIsoTrivial (k : Type u) [Field k] :
    detPowModule k 0 ≅ trivialGL2 k :=
  let e0 : detPowModule k 0 ≃ₗ[k] trivialGL2 k :=
    { toFun := fun (r : k) ↦ (r : k)
      invFun := fun (r : k) ↦ (r : k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) e0 (LinearMap.ext fun r ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (TensorProduct.map e0.toLinearMap LinearMap.id)
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := detPowModule k 0) r) =
      TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) (e0 r)
    erw [TauCeti.Comodule.groupLike_coact_apply, zpow_zero, GroupLike.val_one])

lemma hasGoodFiltration_segre (k : Type u) [Field k] (d : ℕ) :
    HasGoodFiltration k (tensorGL2 k (symPowStd k d) (symPowStdDual k d)) := by
  have hS : HasGoodFiltration k (symPowStd k d) := by
    have e₁ := Classical.choice (nablaWeight_iso_symPow_det k d 0)
    have e₂ : tensorGL2 k (symPowStd k d) (detPowModule k 0) ≅ symPowStd k d :=
      (tensorMapIso k (Iso.refl (symPowStd k d)) (detPowZeroIsoTrivial k)).trans (tensorRidIso k (symPowStd k d))
    have e₃ : symPowStd k d ≅ nablaWeight k 0 (d : ℤ) := by
      simpa only [zero_add] using (e₁.trans e₂).symm
    exact .nabla 0 (d : ℤ) (Int.natCast_nonneg d) e₃
  have hD : HasGoodFiltration k (symPowStdDual k d) := by
    have e₁ := Classical.choice (symPowStdDual_iso_symPowStd_detPow k d)
    have e₂ := Classical.choice (nablaWeight_iso_symPow_det k d (-(d : ℤ)))
    have e₃ : symPowStdDual k d ≅ nablaWeight k (-(d : ℤ)) 0 := by
      simpa only [neg_add_cancel] using e₁.trans e₂.symm
    exact .nabla (-(d : ℤ)) 0 (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg d)) e₃
  exact hasGoodFiltration_tensor_any k hS hD

/-- Every homogeneous piece `k[M₂]_d` has a good filtration over any field `k`. -/
theorem hasGoodFiltration_matrixCoordDegObj_one (k : Type u) [Field k] (d : ℕ) :
    HasGoodFiltration k (matrixCoordDegObj k 1 d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      exact hasGoodFiltration_of_iso (Classical.choice (matrixCoordDegObj_one_iso_segre_of_lt_two k (by omega)))
        (hasGoodFiltration_segre k 0)
    | 1 =>
      exact hasGoodFiltration_of_iso (Classical.choice (matrixCoordDegObj_one_iso_segre_of_lt_two k (by omega)))
        (hasGoodFiltration_segre k 1)
    | d' + 2 =>
      obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_matrixCoordDegObj_one_det k d'
      exact .ext hS (hasGoodFiltration_of_iso e₁ (ih d' (by omega)))
        (hasGoodFiltration_of_iso e₃ (hasGoodFiltration_segre k (d' + 2))) e₂.symm

noncomputable def piObj (R : Type u) [CommRing R] {n : ℕ} (V : Fin n → GL2Mod R) : GL2Mod R :=
  letI := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun i ↦ (V i : Type u)) (fun i ↦ (V i).instComodule)
  TauCeti.ComoduleCat.of R (OGL2 R) (∀ i : Fin n, V i)

noncomputable def piProjHom (R : Type u) [CommRing R] {n : ℕ} (V : Fin n → GL2Mod R) (i : Fin n) :
    piObj R V ⟶ V i :=
  letI := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  letI := (V i).instComodule
  TauCeti.ComoduleCat.ofHom R (OGL2 R)
    (TauCeti.Comodule.piProj (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule) i)

noncomputable def piSingleHom (R : Type u) [CommRing R] {n : ℕ} (V : Fin n → GL2Mod R) (i : Fin n) :
    V i ⟶ piObj R V :=
  letI := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  letI := (V i).instComodule
  TauCeti.ComoduleCat.ofHom R (OGL2 R)
    (TauCeti.Comodule.piSingle (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule) i)

noncomputable def piLiftHom (R : Type u) [CommRing R] {n : ℕ} (P : GL2Mod R) (V : Fin n → GL2Mod R)
    (f : ∀ i, P ⟶ V i) : P ⟶ piObj R V :=
  letI := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  TauCeti.ComoduleCat.ofHom R (OGL2 R)
    (TauCeti.Comodule.piLift (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
      (fun i ↦ letI := (V i).instComodule; { toLinearMap := (f i).toLinearMap, map_coact := (f i).map_coact }))

lemma piProjHom_apply (R : Type u) [CommRing R] {n : ℕ} (V : Fin n → GL2Mod R) (i : Fin n)
    (f : piObj R V) : piProjHom R V i f = f i := by
  let _ := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  let _ := (V i).instComodule
  exact congrArg (fun φ : (∀ j, V j) →ₗ[R] V i ↦ φ f)
    (TauCeti.Comodule.piProj_toLinearMap (R := R) (C := OGL2 R)
      (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule) i)

lemma piSingleHom_apply (R : Type u) [CommRing R] {n : ℕ} (V : Fin n → GL2Mod R) (i : Fin n)
    (x : V i) : piSingleHom R V i x = LinearMap.single R (fun j ↦ (V j : Type u)) i x := by
  let _ := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  let _ := (V i).instComodule
  exact congrArg (fun φ : V i →ₗ[R] (∀ j, V j) ↦ φ x)
    (TauCeti.Comodule.piSingle_toLinearMap (R := R) (C := OGL2 R)
      (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule) i)

lemma piLiftHom_apply (R : Type u) [CommRing R] {n : ℕ} (P : GL2Mod R) (V : Fin n → GL2Mod R)
    (f : ∀ i, P ⟶ V i) (p : P) (i : Fin n) :
    (piLiftHom R P V f p : ∀ j, V j) i = f i p := by
  let _ := TauCeti.Comodule.pi (R := R) (C := OGL2 R) (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
  have h := congrFun (congrArg (fun φ : P →ₗ[R] (∀ j, V j) ↦ φ p)
    (TauCeti.Comodule.piLift_toLinearMap (R := R) (C := OGL2 R)
      (fun j ↦ (V j : Type u)) (fun j ↦ (V j).instComodule)
      (fun j ↦ letI := (V j).instComodule; { toLinearMap := (f j).toLinearMap, map_coact := (f j).map_coact }))) i
  exact h.trans (LinearMap.pi_apply _ p i)

lemma hasGoodFiltration_piObj (k : Type u) [Field k] (n : ℕ) (V : Fin n → GL2Mod k)
    (hV : ∀ i, HasGoodFiltration k (V i)) : HasGoodFiltration k (piObj k V) := by
  induction n with
  | zero =>
    have : Subsingleton (piObj k V) := ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
    refine .zero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
    exact TauCeti.ComoduleCat.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  | succ n ih =>
    let f : V 0 ⟶ piObj k V := piSingleHom k V 0
    let g : piObj k V ⟶ piObj k (fun i ↦ V i.succ) :=
      piLiftHom k (piObj k V) (fun i ↦ V i.succ) (fun i ↦ piProjHom k V i.succ)
    have hf_apply (x : V 0) :
        f x = LinearMap.single k (fun i : Fin (n + 1) ↦ (V i : Type u)) 0 x :=
      piSingleHom_apply k V 0 x
    have hg_apply (v : piObj k V) (i : Fin n) : (g v : ∀ j, V j.succ) i = v i.succ :=
      (piLiftHom_apply k (piObj k V) (fun j ↦ V j.succ) (fun j ↦ piProjHom k V j.succ) v i).trans
        (piProjHom_apply k V i.succ v)
    have hcomp : f ≫ g = 0 := by
      apply TauCeti.ComoduleCat.hom_ext
      intro x
      apply funext; intro i
      change (g (f x) : ∀ j, V j.succ) i = 0
      rw [hg_apply, hf_apply, LinearMap.single_apply]
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) x
    let S := ShortComplex.mk f g hcomp
    have hS : S.ShortExact := TauCeti.ComoduleCat.shortComplex_shortExact S
      (fun v ↦ ⟨fun hv ↦ ⟨v 0, funext fun j ↦ Fin.cases (by
          change f (v 0) 0 = v 0
          rw [hf_apply, LinearMap.single_apply, Pi.single_eq_same]) (fun (i : Fin n) ↦ by
          have hi : (g v : ∀ j, V j.succ) i = 0 := congrFun hv i
          rw [hg_apply] at hi
          change f (v 0) i.succ = v i.succ
          rw [hf_apply, LinearMap.single_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), hi]) j⟩,
        fun ⟨x, hx⟩ ↦ by
          subst hx
          apply funext; intro i
          change (g (f x) : ∀ j, V j.succ) i = 0
          rw [hg_apply, hf_apply, LinearMap.single_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]⟩)
      (fun a b hab ↦ by
        have h0 : f a 0 = f b 0 := congrFun hab 0
        rw [hf_apply, hf_apply, LinearMap.single_apply, LinearMap.single_apply,
          Pi.single_eq_same, Pi.single_eq_same] at h0
        exact h0)
      (fun w ↦ by
        let w' : ∀ i : Fin n, V i.succ := w
        exact ⟨Fin.cases (motive := fun j ↦ (V j : Type u)) 0 w',
          funext fun i ↦ hg_apply (Fin.cases (motive := fun j ↦ (V j : Type u)) 0 w') i⟩)
    exact .ext hS (hV 0) (ih (fun i ↦ V i.succ) (fun i ↦ hV i.succ)) (Iso.refl _)

noncomputable def coordSuccAlgHom (R : Type u) [CommRing R] (r : ℕ) :
    matrixCoordRing R r →ₐ[R] matrixCoordRing R (r + 1) :=
  MvPolynomial.rename fun ⟨i, a, b⟩ ↦ (i.succ, a, b)

noncomputable def coordZeroAlgHom (R : Type u) [CommRing R] (r : ℕ) :
    matrixCoordRing R 1 →ₐ[R] matrixCoordRing R (r + 1) :=
  MvPolynomial.rename fun ⟨_, a, b⟩ ↦ (0, a, b)

noncomputable def splitCoordAlgEquiv (R : Type u) [CommRing R] (r : ℕ) :
    matrixCoordRing R r ⊗[R] matrixCoordRing R 1 ≃ₐ[R] matrixCoordRing R (r + 1) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (coordSuccAlgHom R r) (coordZeroAlgHom R r) (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval fun ⟨i, a, b⟩ ↦
      i.cases (1 ⊗ₜ[R] MvPolynomial.X (0, a, b)) (fun j ↦ MvPolynomial.X (j, a, b) ⊗ₜ[R] 1))
    (MvPolynomial.algHom_ext fun ⟨i, a, b⟩ ↦ Fin.cases (by simp [coordZeroAlgHom])
      (fun j ↦ by simp [coordSuccAlgHom]) i)
    (Algebra.TensorProduct.ext
      (MvPolynomial.algHom_ext fun ⟨j, a, b⟩ ↦ by simp [coordSuccAlgHom])
      (MvPolynomial.algHom_ext fun ⟨i, a, b⟩ ↦ by fin_cases i; simp [coordZeroAlgHom]))

lemma matrixCoordCoact_coordSucc (R : Type u) [CommRing R] (r : ℕ) (x : matrixCoordRing R r) :
    Algebra.TensorProduct.map (coordSuccAlgHom R r) (AlgHom.id R (OGL2 R)) (matrixCoordCoactAlgHom R R r x) =
      matrixCoordCoactAlgHom R R (r + 1) (coordSuccAlgHom R r x) := by
  induction x using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X q v hq =>
    rw [map_mul, map_mul, map_mul, hq]
    rcases v with ⟨j, a, b⟩
    simp [coordSuccAlgHom, matrixCoordCoactAlgHom_X]

lemma matrixCoordCoact_coordZero (R : Type u) [CommRing R] (r : ℕ) (y : matrixCoordRing R 1) :
    Algebra.TensorProduct.map (coordZeroAlgHom R r) (AlgHom.id R (OGL2 R)) (matrixCoordCoactAlgHom R R 1 y) =
      matrixCoordCoactAlgHom R R (r + 1) (coordZeroAlgHom R r y) := by
  induction y using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X q v hq =>
    rw [map_mul, map_mul, map_mul, hq]
    rcases v with ⟨i, a, b⟩; fin_cases i
    simp [coordZeroAlgHom, matrixCoordCoactAlgHom_X]

lemma splitCoord_tensorCombine (R : Type u) [CommRing R] (r : ℕ)
    (u : matrixCoordRing R r ⊗[R] OGL2 R) (v : matrixCoordRing R 1 ⊗[R] OGL2 R) :
    Algebra.TensorProduct.map (splitCoordAlgEquiv R r).toAlgHom (AlgHom.id R (OGL2 R))
        (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (u ⊗ₜ[R] v)) =
      Algebra.TensorProduct.map (coordSuccAlgHom R r) (AlgHom.id R (OGL2 R)) u *
        Algebra.TensorProduct.map (coordZeroAlgHom R r) (AlgHom.id R (OGL2 R)) v := by
  induction u using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
  | tmul x g₁ => induction v using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, mul_add, ha, hb]
    | tmul y g₂ =>
      simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

noncomputable def projDeg (R : Type u) [CommRing R] (n k : ℕ) :
    matrixCoordRing R n →ₗ[R] matrixCoordDegObj R n k where
  toFun p := ⟨MvPolynomial.homogeneousComponent k p,
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.homogeneousComponent_isHomogeneous k p)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma projDeg_mem (R : Type u) [CommRing R] (n k : ℕ) (p : matrixCoordDegObj R n k) :
    projDeg R n k p.1 = p := by
  apply Subtype.ext
  let vp : matrixCoordRing R n := p.1
  change MvPolynomial.homogeneousComponent k vp = vp
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hm
  · rfl
  · by_contra hne
    exact hm (by
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule k vp).mp p.2 fun h ↦ hne h.symm)

end MatrixGoodFiltrationHelper

end RationalGL2
