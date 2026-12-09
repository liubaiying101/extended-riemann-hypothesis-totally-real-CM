module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper5
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.GoodFiltrationAny
import Lib.General.Groups.RationalGL2.MatrixCoordProps
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 6 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

noncomputable def matrixCoordDegZeroZeroIsoTrivial (k : Type u) [Field k] :
    matrixCoordDegObj k 0 0 ≅ trivialGL2 k :=
  let tr : trivialGL2 k →ₗ[k] k :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let trInv : k →ₗ[k] trivialGL2 k :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e : trivialGL2 k ≃ₗ[k] matrixCoordDegObj k 0 0 :=
    { toFun := fun c ↦ ⟨MvPolynomial.C (tr c), (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_C _ (tr c))⟩
      invFun := fun p ↦ trInv ((p.1 : matrixCoordRing k 0).coeff 0)
      left_inv := fun c ↦ by dsimp [tr, trInv]; simp; rfl
      right_inv := fun p ↦ Subtype.ext (by
        let vp : matrixCoordRing k 0 := p.1
        change MvPolynomial.C (vp.coeff 0) = vp
        ext m; rw [Subsingleton.elim m 0]; simp)
      map_add' := fun a b ↦ Subtype.ext (by
        change MvPolynomial.C (tr (a + b)) = MvPolynomial.C (tr a) + MvPolynomial.C (tr b)
        simp only [map_add]
        rfl)
      map_smul' := fun r a ↦ Subtype.ext (by
        change MvPolynomial.C (tr (r • a)) = r • MvPolynomial.C (tr a)
        rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]) }
  (TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) e (LinearMap.ext fun c ↦ by
    let iM : matrixCoordDegObj k 0 0 →ₗ[k] matrixCoordRing k 0 :=
      { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let gLin : trivialGL2 k →ₗ[k] matrixCoordRing k 0 := iM.comp e.toLinearMap
    apply Module.Flat.rTensor_preserves_injective_linearMap iM Subtype.val_injective
    have hco : iM.rTensor (OGL2 k) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (e.toLinearMap c)) =
        matrixCoordCoactAlgHom k k 0 (MvPolynomial.C (tr c)) := by
      erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hco, matrixCoordCoactAlgHom_C]
    change (iM.rTensor (OGL2 k)) ((e.toLinearMap.rTensor (OGL2 k))
      (TauCeti.Comodule.coact (R := k) (C := OGL2 k) c)) = _
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    change (gLin.rTensor (OGL2 k)) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) c) = _
    rw [LinearMap.rTensor_def]
    change TensorProduct.map gLin LinearMap.id (c ⊗ₜ[k] (1 : OGL2 k)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]; rfl)).symm

/-- Every homogeneous piece `k[M₂ʳ]_d` has a good filtration over any field `k`
(`BS2` L642, Donkin 1992 §3 Complements.1). -/
theorem hasGoodFiltration_matrixCoordDegObj (k : Type u) [Field k] (r d : ℕ) :
    HasGoodFiltration k (matrixCoordDegObj k r d) := by
  induction r generalizing d with
  | zero =>
    cases d with
    | zero =>
      exact hasGoodFiltration_of_iso
        ((matrixCoordDegZeroZeroIsoTrivial k).trans (Classical.choice (nabla_zero_iso_trivial k)).symm)
        (.nabla 0 0 le_rfl (Iso.refl _))
    | succ d' =>
      have : Subsingleton (matrixCoordDegObj k 0 (d' + 1)) := ⟨fun a b ↦ Subtype.ext (by
        let va : matrixCoordRing k 0 := a.1
        let vb : matrixCoordRing k 0 := b.1
        change va = vb
        ext m; rw [Subsingleton.elim m 0]
        have ha : (0 : (Fin 0 × Fin 2 × Fin 2) →₀ ℕ) ∉ va.support := fun h ↦ by
          have := (MvPolynomial.mem_homogeneousSubmodule (d' + 1) va).mp a.2 (MvPolynomial.mem_support_iff.mp h)
          simp at this
        have hb : (0 : (Fin 0 × Fin 2 × Fin 2) →₀ ℕ) ∉ vb.support := fun h ↦ by
          have := (MvPolynomial.mem_homogeneousSubmodule (d' + 1) vb).mp b.2 (MvPolynomial.mem_support_iff.mp h)
          simp at this
        rw [MvPolynomial.notMem_support_iff.mp ha, MvPolynomial.notMem_support_iff.mp hb])⟩
      exact .zero ((Limits.IsZero.iff_id_eq_zero _).mpr
        (TauCeti.ComoduleCat.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _))
  | succ r ih =>
    have e := Classical.choice (matrixCoordDegObj_succ_iso_pi k r d)
    refine hasGoodFiltration_of_iso e (hasGoodFiltration_piObj k (d + 1) _ fun i ↦ ?_)
    exact hasGoodFiltration_tensor_any k (ih i.1) (hasGoodFiltration_matrixCoordDegObj_one k (d - i.1))

lemma finite_degMonomial (r d : ℕ) :
    Finite { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d } := by
  let ι := { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d }
  let encode : ι → (Fin r × Fin 2 × Fin 2 → Fin (d + 1)) := fun m v ↦
    ⟨m.1 v, Nat.lt_succ_of_le (by
      by_cases hv : v ∈ m.1.support
      · calc m.1 v ≤ ∑ x ∈ m.1.support, m.1 x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          _ = m.1.degree := (Finsupp.degree_apply m.1).symm
          _ = d := m.2
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le d)⟩
  refine Finite.of_injective encode fun m₁ m₂ h ↦ Subtype.ext (Finsupp.ext fun v ↦ ?_)
  exact Fin.mk.inj (congrFun h v)

noncomputable def matrixCoordDegEquivFun (r d : ℕ)
    [Fintype { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d }] :
    matrixCoordDegObj ℤ r d ≃ₗ[ℤ] ({ m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d } → ℤ) :=
  let ι := { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d }
  let valDeg : matrixCoordDegObj ℤ r d →ₗ[ℤ] matrixCoordRing ℤ r :=
    { toFun := fun p ↦ p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toFun := fun p m ↦ (valDeg p).coeff m.1
    map_add' := fun a b ↦ funext fun m ↦ by
      rw [map_add, AddMonoidAlgebra.coeff_add]; rfl
    map_smul' := fun c a ↦ funext fun m ↦ by
      rw [map_smul, AddMonoidAlgebra.coeff_smul]; rfl
    invFun := fun f ↦ ⟨∑ m : ι, MvPolynomial.monomial m.1 (f m),
      Submodule.sum_mem _ fun m _ ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr fun s hs ↦ by
        rw [MvPolynomial.coeff_monomial] at hs
        split_ifs at hs with hms
        · rw [← hms, Pi.one_def, ← Finsupp.degree_eq_weight_one]; exact m.2
        · contradiction⟩
    left_inv := fun p ↦ Subtype.ext (by
      let vp : matrixCoordRing ℤ r := valDeg p
      change ∑ m : ι, MvPolynomial.monomial m.1 (vp.coeff m.1) = vp
      ext s
      rw [← MvPolynomial.lcoeff_apply, map_sum (MvPolynomial.lcoeff ℤ s)]
      simp only [MvPolynomial.lcoeff_apply]
      by_cases hs : s.degree = d
      · let m₀ : ι := ⟨s, hs⟩
        rw [Finset.sum_eq_single m₀]
        · simp [m₀]
        · intro m _ hm0
          rw [MvPolynomial.coeff_monomial]
          split_ifs with h
          · exact absurd (Subtype.ext h) hm0
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
      · have h0 : vp.coeff s = 0 := by
          by_contra hne
          exact hs (by
            rw [Finsupp.degree_eq_weight_one]
            exact (MvPolynomial.mem_homogeneousSubmodule d vp).mp p.2 hne)
        rw [h0]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (h ▸ m.2) hs
        · rfl)
    right_inv := fun f ↦ funext fun m₀ ↦ by
      change (∑ m : ι, MvPolynomial.monomial m.1 (f m)).coeff m₀.1 = f m₀
      rw [← MvPolynomial.lcoeff_apply, map_sum (MvPolynomial.lcoeff ℤ m₀.1)]
      simp only [MvPolynomial.lcoeff_apply]
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hm0
        rw [MvPolynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (Subtype.ext h) hm0
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ m₀) hmem }

/-- Every homogeneous piece `ℤ[M₂ʳ]_d` is a finite-rank good `ℤ`-module. -/
theorem isGoodFiniteIntModule_matrixCoordDegObj (r d : ℕ) :
    IsGoodFiniteIntModule (matrixCoordDegObj ℤ r d) := by
  have : Finite { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d } := finite_degMonomial r d
  let _ : Fintype { m : (Fin r × Fin 2 × Fin 2) →₀ ℕ // m.degree = d } := Fintype.ofFinite _
  let e := matrixCoordDegEquivFun r d
  let _ : Module.Free ℤ (matrixCoordDegObj ℤ r d) := Module.Free.of_equiv e.symm
  have hFin : Module.Finite ℤ (matrixCoordDegObj ℤ r d) := Module.Finite.equiv e.symm
  have hFlat : Module.Flat ℤ (matrixCoordDegObj ℤ r d) := inferInstance
  refine ⟨hFlat, hFin, fun k _ _ ↦ ?_⟩
  exact hasGoodFiltration_of_iso (Classical.choice (gl2BaseChange_matrixCoordDegObj_iso ℤ r d))
    (hasGoodFiltration_matrixCoordDegObj k r d)

noncomputable def coordDegIncl (R : Type u) [CommRing R] (r d : ℕ) :
    matrixCoordDegObj R r d ⟶ matrixCoordObj R r :=
  { toLinearMap := { toFun := fun p ↦ p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    map_coact := LinearMap.ext fun p ↦ by
      erw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_def,
        TauCeti.Subcomodule.subtype_rTensor_coact]
      rfl }

/-- The matrix coordinate ring `ℤ[M₂ʳ]` is a good `ℤ`-module (`IsGoodIntModule`). -/
theorem isGoodIntModule_matrixCoordObj (r : ℕ) :
    IsGoodIntModule (matrixCoordObj ℤ r) := by
  let incl := coordDegIncl ℤ r
  have hinj (d : ℕ) : Function.Injective (toGL2LinearMap ℤ (incl d)) := fun a b h ↦ by
    change a.1 = b.1 at h
    exact Subtype.ext h
  let S (d : ℕ) : Submodule ℤ (matrixCoordObj ℤ r) := LinearMap.range (toGL2LinearMap ℤ (incl d))
  let valObj : matrixCoordObj ℤ r →ₗ[ℤ] matrixCoordRing ℤ r :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hint : DirectSum.IsInternal S := by
    change Function.Bijective (DirectSum.coeLinearMap S)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      let projS : ℕ → DirectSum ℕ (fun d ↦ S d) →ₗ[ℤ] matrixCoordRing ℤ r := fun d₀ ↦
        ((MvPolynomial.homogeneousComponent d₀).comp valObj).comp (DirectSum.coeLinearMap S)
      have hproj (y : DirectSum ℕ (fun d ↦ S d)) (d₀ : ℕ) : projS d₀ y = valObj (y d₀).1 := by
        induction y using DirectSum.induction_on with
        | zero => simp [projS]
        | of d s =>
          simp only [projS, LinearMap.comp_apply, DirectSum.coeLinearMap_of]
          rcases s with ⟨v, p, rfl⟩
          have hp_eq : valObj (toGL2LinearMap ℤ (incl d) p) = p.1 := rfl
          by_cases hdd : d = d₀
          · subst hdd
            rw [DirectSum.of_eq_same]
            change MvPolynomial.homogeneousComponent d (valObj (toGL2LinearMap ℤ (incl d) p)) =
              valObj (toGL2LinearMap ℤ (incl d) p)
            rw [hp_eq]
            exact congrArg Subtype.val (projDeg_mem ℤ r d p)
          · rw [DirectSum.of_eq_of_ne d d₀ _ (Ne.symm hdd)]
            change MvPolynomial.homogeneousComponent d₀ (valObj (toGL2LinearMap ℤ (incl d) p)) = 0
            rw [hp_eq]
            exact congrArg Subtype.val (projDeg_mem_ne ℤ r d₀ d (Ne.symm hdd) p)
        | add a b ha hb =>
          simp only [map_add, DirectSum.add_apply, ha, hb, Submodule.coe_add]
      refine DFinsupp.ext fun d₀ ↦ Subtype.ext ?_
      have h0 : valObj (x d₀).1 = 0 := by
        rw [← hproj x d₀]
        simp only [projS, LinearMap.comp_apply, hx, map_zero]
      exact h0
    · intro p
      let vp : matrixCoordRing ℤ r := valObj p
      let x : DirectSum ℕ (fun d ↦ S d) :=
        ∑ d ∈ Finset.range (vp.totalDegree + 1), DirectSum.of (fun d ↦ S d) d
          ⟨toGL2LinearMap ℤ (incl d) ⟨MvPolynomial.homogeneousComponent d vp,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.homogeneousComponent_isHomogeneous d vp)⟩,
            _, rfl⟩
      refine ⟨x, ?_⟩
      rw [map_sum]
      simp only [DirectSum.coeLinearMap_of]
      change (∑ d ∈ Finset.range (vp.totalDegree + 1), MvPolynomial.homogeneousComponent d vp) = vp
      exact MvPolynomial.sum_homogeneousComponent vp
  let eRing : matrixCoordObj ℤ r ≃ₗ[ℤ] matrixCoordRing ℤ r :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let _ : Module.Free ℤ (matrixCoordObj ℤ r) :=
    Module.Free.of_basis ((MvPolynomial.basisMonomials (Fin r × Fin 2 × Fin 2) ℤ).map eRing.symm)
  exact ⟨inferInstance, ℕ, inferInstance, matrixCoordDegObj ℤ r, incl, hinj, hint,
    isGoodFiniteIntModule_matrixCoordDegObj r⟩

lemma matrixCoordCoact_map (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀] (r : ℕ)
    (q : matrixCoordRing R r) :
    (Algebra.TensorProduct.map (MvPolynomial.mapAlgHom (Algebra.ofId R R₀)) (AlgHom.id R (OGL2 R)))
        (matrixCoordCoactAlgHom R R r q) =
      matrixCoordCoactAlgHom R R₀ r (MvPolynomial.map (algebraMap R R₀) q) := by
  let ψ : matrixCoordRing R r →ₐ[R] matrixCoordRing R₀ r :=
    MvPolynomial.mapAlgHom (Algebra.ofId R R₀)
  change (Algebra.TensorProduct.map ψ (AlgHom.id R (OGL2 R))).comp (matrixCoordCoactAlgHom R R r) q =
    (matrixCoordCoactAlgHom R R₀ r).comp ψ q
  refine AlgHom.congr_fun ?_ q
  refine MvPolynomial.algHom_ext fun ⟨i, a, b⟩ ↦ ?_
  simp only [AlgHom.comp_apply, matrixCoordCoactAlgHom_X, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hX (u : Fin r × Fin 2 × Fin 2) :
      ψ (MvPolynomial.X u) = MvPolynomial.X u := by
    change MvPolynomial.map (algebraMap R R₀) (MvPolynomial.X u) = MvPolynomial.X u
    exact MvPolynomial.map_X (algebraMap R R₀) u
  simp only [hX, matrixCoordCoactAlgHom_X]

noncomputable def degToRing (R : Type) [CommRing R] (r d : ℕ) :
    matrixCoordDegObj R r d →ₗ[R] matrixCoordRing R r :=
  { toFun := fun q ↦ q.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

lemma extDegIncl_coact (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (r₀ : R₀) (d : ℕ) (p : matrixCoordDegObj R r d) :
    TensorProduct.map
        ((LinearMap.mulLeft R (MvPolynomial.C r₀)).comp
          ((MvPolynomial.mapAlgHom (Algebra.ofId R R₀)).toLinearMap.comp (degToRing R r d)))
        (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) p) =
      matrixCoordCoactAlgHom R R₀ r (MvPolynomial.C r₀ * MvPolynomial.map (algebraMap R R₀) p.1) := by
  let φ : matrixCoordRing R r →ₐ[R] matrixCoordRing R₀ r :=
    MvPolynomial.mapAlgHom (Algebra.ofId R R₀)
  let iM := degToRing R r d
  let vp : matrixCoordRing R r := p.1
  have hsub : iM.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) p) =
      matrixCoordCoactAlgHom R R r vp := by
    erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
  have hL : ∀ y : matrixCoordDegObj R r d ⊗[R] OGL2 R,
      TensorProduct.map ((LinearMap.mulLeft R (MvPolynomial.C r₀)).comp (φ.toLinearMap.comp iM))
          (LinearMap.id : OGL2 R →ₗ[R] OGL2 R) y =
        (MvPolynomial.C r₀ ⊗ₜ[R] (1 : OGL2 R)) *
          Algebra.TensorProduct.map φ (AlgHom.id R (OGL2 R)) (iM.rTensor (OGL2 R) y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, map_add, map_add, mul_add, ha, hb]
    | tmul q g =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul]
      rfl
  change _ = matrixCoordCoactAlgHom R R₀ r
    (MvPolynomial.C r₀ * MvPolynomial.map (algebraMap R R₀) vp)
  rw [hL, hsub, matrixCoordCoact_map R R₀ r vp, map_mul, matrixCoordCoactAlgHom_C]

noncomputable def extDegIncl (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (r₀ : R₀) (d : ℕ) : matrixCoordDegObj R r d ⟶ matrixCoordExtObj R R₀ r :=
  letI := matrixCoordComodule R R₀ r
  let φ : matrixCoordRing R r →ₐ[R] matrixCoordRing R₀ r :=
    MvPolynomial.mapAlgHom (Algebra.ofId R R₀)
  let fLin : matrixCoordDegObj R r d →ₗ[R] matrixCoordRing R₀ r :=
    (LinearMap.mulLeft R (MvPolynomial.C r₀)).comp (φ.toLinearMap.comp (degToRing R r d))
  TauCeti.ComoduleCat.ofHom R (OGL2 R)
    { toLinearMap := fLin
      map_coact := LinearMap.ext (extDegIncl_coact R R₀ r r₀ d) }

lemma extDegIncl_apply (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (r₀ : R₀) (d : ℕ) (q : matrixCoordDegObj R r d) :
    (toGL2LinearMap R (extDegIncl R R₀ r r₀ d) q : matrixCoordRing R₀ r) =
      MvPolynomial.C r₀ * MvPolynomial.map (algebraMap R R₀) q.1 := rfl

lemma extDegCoeffMul (R₀ : Type) [CommRing R₀] (r : ℕ) (r₀ : R₀) (q : matrixCoordRing ℤ r)
    (m : (Fin r × Fin 2 × Fin 2) →₀ ℕ) :
    (MvPolynomial.C r₀ * MvPolynomial.map (algebraMap ℤ R₀) q).coeff m = q.coeff m • r₀ := by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, eq_intCast, mul_comm, zsmul_eq_mul]

lemma extDegHomDeg (R₀ : Type) [CommRing R₀] (r : ℕ) (r₀ : R₀) (d : ℕ)
    (q : matrixCoordDegObj ℤ r d) :
    (MvPolynomial.C r₀ * MvPolynomial.map (algebraMap ℤ R₀) q.1).IsHomogeneous d := by
  let vq : matrixCoordRing ℤ r := q.1
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ r₀).mul
    ((MvPolynomial.mem_homogeneousSubmodule d vq).mp q.2 |>.map _)

lemma extDegIncl_inj (R₀ : Type) [CommRing R₀] (r : ℕ) {ι₀ : Type}
    (b : Module.Basis ι₀ ℤ R₀) (p : ι₀ × ℕ) :
    Function.Injective (toGL2LinearMap ℤ (extDegIncl ℤ R₀ r (b p.1) p.2)) := by
  intro q₁ q₂ h
  apply Subtype.ext
  let v₁ : matrixCoordRing ℤ r := q₁.1
  let v₂ : matrixCoordRing ℤ r := q₂.1
  change v₁ = v₂
  ext m
  have hm := congrArg (fun f : matrixCoordExtObj ℤ R₀ r ↦
    b.repr ((f : matrixCoordRing R₀ r).coeff m) p.1) h
  rw [extDegIncl_apply, extDegIncl_apply] at hm
  change b.repr ((MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) v₁).coeff m) p.1 =
    b.repr ((MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) v₂).coeff m) p.1 at hm
  rw [extDegCoeffMul, extDegCoeffMul, map_zsmul, map_zsmul, Finsupp.smul_apply,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at hm
  exact hm

end MatrixGoodFiltrationHelper

end RationalGL2
