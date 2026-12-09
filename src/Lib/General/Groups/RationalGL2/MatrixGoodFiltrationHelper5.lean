module

public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper4
import Lib.General.Groups.RationalGL2.GL2Monoidal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 5 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

lemma projDeg_mem_ne (R : Type u) [CommRing R] (n k j : ℕ) (hkj : k ≠ j)
    (p : matrixCoordDegObj R n j) : projDeg R n k p.1 = 0 := by
  apply Subtype.ext
  let vp : matrixCoordRing R n := p.1
  change MvPolynomial.homogeneousComponent k vp = 0
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  simp only [AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hne
    have hdeg : m.degree = j := by
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule j vp).mp p.2 (by simpa using hne)
    exact hkj (hm.symm.trans hdeg)
  · rfl

noncomputable def splitDegIncl (R : Type u) [CommRing R] (r d : ℕ) (i : Fin (d + 1)) :
    tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)) ⟶
      matrixCoordDegObj R (r + 1) d :=
  let iR : matrixCoordDegObj R r i.1 →ₗ[R] matrixCoordRing R r :=
    { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let i1 : matrixCoordDegObj R 1 (d - i.1) →ₗ[R] matrixCoordRing R 1 :=
    { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let iRI : tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)) →ₗ[R]
      matrixCoordRing R r ⊗[R] matrixCoordRing R 1 :=
    { toFun := fun z ↦ TensorProduct.map iR i1 z
      map_add' := fun a b ↦ map_add (TensorProduct.map iR i1) a b
      map_smul' := fun c a ↦ map_smul (TensorProduct.map iR i1) c a }
  let gLin : tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)) →ₗ[R]
      matrixCoordRing R (r + 1) :=
    (splitCoordAlgEquiv R r).toLinearMap.comp iRI
  let fLin : tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)) →ₗ[R]
      matrixCoordDegObj R (r + 1) d :=
    { toFun := fun z ↦ ⟨gLin z, by
        have hmem : ∀ a : matrixCoordDegObj R r i.1, ∀ b : matrixCoordDegObj R 1 (d - i.1),
            splitCoordAlgEquiv R r (a.1 ⊗ₜ[R] b.1) ∈ matrixCoordDegSubcomodule R R (r + 1) d := fun a b ↦ by
          change coordSuccAlgHom R r a.1 * coordZeroAlgHom R r b.1 ∈
            MvPolynomial.homogeneousSubmodule _ R d
          have hdeg : i.1 + (d - i.1) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
          have hmul : (coordSuccAlgHom R r a.1 * coordZeroAlgHom R r b.1).IsHomogeneous (i.1 + (d - i.1)) :=
            MvPolynomial.IsHomogeneous.mul
              (MvPolynomial.IsHomogeneous.rename_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule i.1 a.1).mp a.2))
              (MvPolynomial.IsHomogeneous.rename_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule (d - i.1) b.1).mp b.2))
          rw [MvPolynomial.mem_homogeneousSubmodule]
          rwa [hdeg] at hmul
        let w : matrixCoordDegObj R r i.1 ⊗[R] matrixCoordDegObj R 1 (d - i.1) := z
        change splitCoordAlgEquiv R r (TensorProduct.map iR i1 w) ∈ matrixCoordDegSubcomodule R R (r + 1) d
        induction w using TensorProduct.inductionOn with
        | add _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
        | tmul a b => rw [TensorProduct.map_tmul]; exact hmem a b⟩
      map_add' := fun a b ↦ Subtype.ext (map_add gLin a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul gLin c a) }
  { toLinearMap := fLin
    map_coact := LinearMap.ext fun z ↦ by
      let iM : matrixCoordDegObj R (r + 1) d →ₗ[R] matrixCoordRing R (r + 1) :=
        { toFun := fun x ↦ x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      apply Module.Flat.rTensor_preserves_injective_linearMap iM Subtype.val_injective
      have hsub : ∀ x : matrixCoordDegObj R (r + 1) d,
          iM.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) x) =
            matrixCoordCoactAlgHom R R (r + 1) x.1 := fun x ↦ by
        erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hcomp : iM.comp fLin = gLin := LinearMap.ext fun _ ↦ rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hsub (fLin z), LinearMap.rTensor_def,
        ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, hcomp]
      change TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) z) =
        matrixCoordCoactAlgHom R R (r + 1) (gLin z)
      have h_lin :
          (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)).comp
              (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R _ _)) =
            (matrixCoordCoactAlgHom R R (r + 1)).toLinearMap.comp gLin := by
        refine TensorProduct.ext (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_)
        let va : matrixCoordRing R r := a.1
        let vb : matrixCoordRing R 1 := b.1
        have ha_sub : iR.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) a) =
            matrixCoordCoactAlgHom R R r va := by
          erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
        have hb_sub : i1.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) b) =
            matrixCoordCoactAlgHom R R 1 vb := by
          erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
        have hco : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R _ _) (a ⊗ₜ[R] b) =
            TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
              (TauCeti.Comodule.coact (R := R) (C := OGL2 R) a ⊗ₜ[R]
                TauCeti.Comodule.coact (R := R) (C := OGL2 R) b) := by
          change TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (a ⊗ₜ[R] b) = _
          rw [TauCeti.Comodule.tensorCoact_tmul]
        change (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R _ _) (a ⊗ₜ[R] b)) =
          matrixCoordCoactAlgHom R R (r + 1) (gLin (a ⊗ₜ[R] b))
        rw [hco]
        have hL_map :
            (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)).comp
                (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)) =
              (Algebra.TensorProduct.map (splitCoordAlgEquiv R r).toAlgHom (AlgHom.id R (OGL2 R))).toLinearMap.comp
                ((TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)).comp
                  (TensorProduct.map (iR.rTensor (OGL2 R)) (i1.rTensor (OGL2 R)))) := by
          let L₁ : (matrixCoordDegObj R r i.1 ⊗[R] OGL2 R) ⊗[R]
              (matrixCoordDegObj R 1 (d - i.1) ⊗[R] OGL2 R) →ₗ[R]
              matrixCoordRing R (r + 1) ⊗[R] OGL2 R :=
            (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)).comp
              (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R))
          let L₂ : (matrixCoordDegObj R r i.1 ⊗[R] OGL2 R) ⊗[R]
              (matrixCoordDegObj R 1 (d - i.1) ⊗[R] OGL2 R) →ₗ[R]
              matrixCoordRing R (r + 1) ⊗[R] OGL2 R :=
            (Algebra.TensorProduct.map (splitCoordAlgEquiv R r).toAlgHom (AlgHom.id R (OGL2 R))).toLinearMap.comp
              ((TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)).comp
                (TensorProduct.map (iR.rTensor (OGL2 R)) (i1.rTensor (OGL2 R))))
          change L₁ = L₂
          refine TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun a' ↦ LinearMap.ext fun g₁ ↦
            TensorProduct.ext (LinearMap.ext fun b' ↦ LinearMap.ext fun g₂ ↦ ?_)))
          change L₁ ((a' ⊗ₜ[R] g₁) ⊗ₜ[R] (b' ⊗ₜ[R] g₂)) = L₂ ((a' ⊗ₜ[R] g₁) ⊗ₜ[R] (b' ⊗ₜ[R] g₂))
          rw [show L₁ ((a' ⊗ₜ[R] g₁) ⊗ₜ[R] (b' ⊗ₜ[R] g₂)) =
              (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
                (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) ((a' ⊗ₜ[R] g₁) ⊗ₜ[R] (b' ⊗ₜ[R] g₂))) from rfl]
          rw [show L₂ ((a' ⊗ₜ[R] g₁) ⊗ₜ[R] (b' ⊗ₜ[R] g₂)) =
              (Algebra.TensorProduct.map (splitCoordAlgEquiv R r).toAlgHom (AlgHom.id R (OGL2 R)))
                (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
                  (iR.rTensor (OGL2 R) (a' ⊗ₜ[R] g₁) ⊗ₜ[R] i1.rTensor (OGL2 R) (b' ⊗ₜ[R] g₂))) from rfl]
          rw [TauCeti.Comodule.tensorCombine_tmul_tmul]
          let ab : tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)) := a' ⊗ₜ[R] b'
          change (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)) (ab ⊗ₜ[R] (g₁ * g₂)) = _
          rw [TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          rfl
        have hL := congrArg (fun φ ↦ φ (TauCeti.Comodule.coact (R := R) (C := OGL2 R) a ⊗ₜ[R]
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) b)) hL_map
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hL
        change (TensorProduct.map gLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
            (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
              (TauCeti.Comodule.coact (R := R) (C := OGL2 R) a ⊗ₜ[R]
                TauCeti.Comodule.coact (R := R) (C := OGL2 R) b)) =
          Algebra.TensorProduct.map (splitCoordAlgEquiv R r).toAlgHom (AlgHom.id R (OGL2 R))
            (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R)
              (iR.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) a) ⊗ₜ[R]
                i1.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) b))) at hL
        rw [hL, ha_sub, hb_sub, splitCoord_tensorCombine]
        change Algebra.TensorProduct.map (coordSuccAlgHom R r) (AlgHom.id R (OGL2 R))
            (matrixCoordCoactAlgHom R R r va) *
          Algebra.TensorProduct.map (coordZeroAlgHom R r) (AlgHom.id R (OGL2 R))
            (matrixCoordCoactAlgHom R R 1 vb) =
          matrixCoordCoactAlgHom R R (r + 1) (coordSuccAlgHom R r va * coordZeroAlgHom R r vb)
        rw [matrixCoordCoact_coordSucc, matrixCoordCoact_coordZero, map_mul]
      exact congrArg (fun φ ↦ φ z) h_lin }

lemma matrixCoordDegObj_succ_iso_pi (R : Type u) [CommRing R] (r d : ℕ) :
    Nonempty (matrixCoordDegObj R (r + 1) d ≅
      piObj R (fun i : Fin (d + 1) ↦ tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1)))) := by
  let V : Fin (d + 1) → GL2Mod R :=
    fun i ↦ tensorGL2 R (matrixCoordDegObj R r i.1) (matrixCoordDegObj R 1 (d - i.1))
  let Φ : piObj R V ⟶ matrixCoordDegObj R (r + 1) d :=
    ∑ i : Fin (d + 1), piProjHom R V i ≫ splitDegIncl R r d i
  let iDeg : matrixCoordDegObj R (r + 1) d →ₗ[R] matrixCoordRing R (r + 1) :=
    { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Ψi (i : Fin (d + 1)) : matrixCoordDegObj R (r + 1) d →ₗ[R] V i :=
    (TensorProduct.map (projDeg R r i.1) (projDeg R 1 (d - i.1))).comp
      ((splitCoordAlgEquiv R r).symm.toLinearMap.comp iDeg)
  let Ψ : matrixCoordDegObj R (r + 1) d →ₗ[R] piObj R V := LinearMap.pi Ψi
  have hΨi (x : matrixCoordDegObj R (r + 1) d) (i : Fin (d + 1)) :
      Ψ x i = (TensorProduct.map (projDeg R r i.1) (projDeg R 1 (d - i.1)))
        ((splitCoordAlgEquiv R r).symm x.1) := rfl
  refine ⟨(isoOfBijectiveHom R Φ ?_).symm⟩
  have hΦ_apply (f : piObj R V) : Φ f = ∑ i : Fin (d + 1), splitDegIncl R r d i (f i) := by
    let ev : (piObj R V ⟶ matrixCoordDegObj R (r + 1) d) →+ matrixCoordDegObj R (r + 1) d :=
      { toFun := fun φ ↦ φ f, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    calc Φ f = ev (∑ i : Fin (d + 1), piProjHom R V i ≫ splitDegIncl R r d i) := rfl
      _ = ∑ i : Fin (d + 1), ev (piProjHom R V i ≫ splitDegIncl R r d i) := map_sum ev _ Finset.univ
      _ = ∑ i : Fin (d + 1), splitDegIncl R r d i (f i) :=
            Finset.sum_congr rfl fun i _ ↦ congrArg (splitDegIncl R r d i) (piProjHom_apply R V i f)
  have hL : ∀ f : piObj R V, Ψ (Φ f) = f := fun f ↦ by
    apply funext; intro j
    rw [hΦ_apply, map_sum]
    have hsum_j : (∑ x : Fin (d + 1), Ψ (splitDegIncl R r d x (f x))) j =
        ∑ x : Fin (d + 1), Ψ (splitDegIncl R r d x (f x)) j := by
      calc (∑ x : Fin (d + 1), Ψ (splitDegIncl R r d x (f x))) j
          = piProjHom R V j (∑ x : Fin (d + 1), Ψ (splitDegIncl R r d x (f x))) :=
              (piProjHom_apply R V j _).symm
        _ = ∑ x : Fin (d + 1), piProjHom R V j (Ψ (splitDegIncl R r d x (f x))) :=
              map_sum (piProjHom R V j).toLinearMap _ Finset.univ
        _ = ∑ x : Fin (d + 1), Ψ (splitDegIncl R r d x (f x)) j :=
              Finset.sum_congr rfl fun x _ ↦ piProjHom_apply R V j _
    rw [hsum_j]
    change (∑ i : Fin (d + 1), (TensorProduct.map (projDeg R r j.1) (projDeg R 1 (d - j.1)))
      ((splitCoordAlgEquiv R r).symm ((splitDegIncl R r d i (f i)).1))) = f j
    rw [Finset.sum_eq_single j]
    · let z : matrixCoordDegObj R r j.1 ⊗[R] matrixCoordDegObj R 1 (d - j.1) := f j
      change (TensorProduct.map (projDeg R r j.1) (projDeg R 1 (d - j.1)))
          ((splitCoordAlgEquiv R r).symm (splitCoordAlgEquiv R r (TensorProduct.map _ _ z))) = z
      rw [AlgEquiv.symm_apply_apply]
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
      | tmul u v =>
        simp only [TensorProduct.map_tmul]
        change (projDeg R r j.1 u.1) ⊗ₜ[R] (projDeg R 1 (d - j.1) v.1) = u ⊗ₜ[R] v
        rw [projDeg_mem, projDeg_mem]
    · intro i _ hij
      let z : matrixCoordDegObj R r i.1 ⊗[R] matrixCoordDegObj R 1 (d - i.1) := f i
      change (TensorProduct.map (projDeg R r j.1) (projDeg R 1 (d - j.1)))
          ((splitCoordAlgEquiv R r).symm (splitCoordAlgEquiv R r (TensorProduct.map _ _ z))) = 0
      rw [AlgEquiv.symm_apply_apply]
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb, add_zero]
      | tmul u v =>
        simp only [TensorProduct.map_tmul]
        change (projDeg R r j.1 u.1) ⊗ₜ[R] (projDeg R 1 (d - j.1) v.1) = 0
        rw [projDeg_mem_ne R r j.1 i.1 (Fin.val_ne_of_ne hij.symm) u, TensorProduct.zero_tmul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : ∀ p : matrixCoordDegObj R (r + 1) d, Φ (Ψ p) = p := fun p ↦ by
    apply Subtype.ext
    have hsum : (p.1 : matrixCoordRing R (r + 1)) =
        ∑ m ∈ p.1.support, MvPolynomial.monomial m (p.1.coeff m) :=
      (p.1 : matrixCoordRing R (r + 1)).as_sum
    let val : matrixCoordDegObj R (r + 1) d →+ matrixCoordRing R (r + 1) :=
      (SMulMemClass.subtype (matrixCoordDegSubcomodule R R (r + 1) d)).toAddMonoidHom
    let inclR (i : Fin (d + 1)) : matrixCoordDegObj R r i.1 →ₗ[R] matrixCoordRing R r :=
      { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let incl1 (i : Fin (d + 1)) : matrixCoordDegObj R 1 (d - i.1) →ₗ[R] matrixCoordRing R 1 :=
      { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hΦ_val (x : matrixCoordDegObj R (r + 1) d) :
        (Φ (Ψ x)).1 = ∑ i : Fin (d + 1), splitCoordAlgEquiv R r (TensorProduct.map
          (inclR i) (incl1 i) (Ψ x i)) := by
      rw [hΦ_apply]
      exact map_sum val (fun i ↦ splitDegIncl R r d i (Ψ x i)) Finset.univ
    have hmon (m : (Fin (r + 1) × Fin 2 × Fin 2) →₀ ℕ) (hm : m.degree = d) (c : R) :
        ∑ i : Fin (d + 1), splitCoordAlgEquiv R r (TensorProduct.map
          (inclR i) (incl1 i)
          ((TensorProduct.map (projDeg R r i.1) (projDeg R 1 (d - i.1)))
            ((splitCoordAlgEquiv R r).symm (MvPolynomial.monomial m c)))) =
        MvPolynomial.monomial m c := by
      let fL : (Fin r × Fin 2 × Fin 2) → (Fin (r + 1) × Fin 2 × Fin 2) := fun ⟨i, a, b⟩ ↦ (i.succ, a, b)
      let fR : (Fin 1 × Fin 2 × Fin 2) → (Fin (r + 1) × Fin 2 × Fin 2) := fun ⟨_, a, b⟩ ↦ ((0 : Fin (r + 1)), a, b)
      have hfL : Function.Injective fL := fun ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ h ↦ by
        simp only [fL, Prod.mk.injEq] at h
        rcases h with ⟨hi, rfl, rfl⟩
        rw [Fin.succ_inj.mp hi]
      have hfR : Function.Injective fR := fun ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ h ↦ by
        simp only [fR, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        rw [Subsingleton.elim i₁ i₂]
      let mL : (Fin r × Fin 2 × Fin 2) →₀ ℕ := m.comapDomain fL (fun _ _ _ _ h ↦ hfL h)
      let mR : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ := m.comapDomain fR (fun _ _ _ _ h ↦ hfR h)
      have hm_eq : m = mL.mapDomain fL + mR.mapDomain fR := by
        have hnot_mem {α β} [DecidableEq β] (g : α → β) (l : α →₀ ℕ) (y : β) (hy : y ∉ Set.range g) :
            l.mapDomain g y = 0 := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [Finsupp.single_apply]; split_ifs with hxy
          · exact absurd ⟨x, hxy⟩ hy
          · rfl
        have hinj_mem {α β} [DecidableEq β] (g : α → β) (hg : Function.Injective g) (l : α →₀ ℕ) (x : α) :
            l.mapDomain g (g x) = l x := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
          rw [Finset.sum_eq_single x]
          · rw [Finsupp.single_apply]; split_ifs <;> [rfl; contradiction]
          · intro y _ hyx; rw [Finsupp.single_apply]; split_ifs with h
            · exact absurd (hg h) hyx
            · rfl
          · intro hx; rw [Finsupp.single_apply]; split_ifs
            · exact Finsupp.notMem_support_iff.mp hx
            · rfl
        ext ⟨i, a, b⟩
        rw [Finsupp.add_apply]
        refine Fin.cases ?_ ?_ i
        · have hnot : ((0 : Fin (r + 1)), a, b) ∉ Set.range fL := by
            rintro ⟨⟨j, _, _⟩, hj⟩
            exact Fin.succ_ne_zero j (Prod.mk.inj hj).1
          have hpt : ((0 : Fin (r + 1)), a, b) = fR (0, a, b) := rfl
          rw [hnot_mem fL mL _ hnot, zero_add, hpt, hinj_mem fR hfR mR (0, a, b)]
          rfl
        · intro j
          have hnot : (j.succ, a, b) ∉ Set.range fR := by
            rintro ⟨⟨_, _, _⟩, hj⟩
            exact Fin.succ_ne_zero j (Prod.mk.inj hj).1.symm
          have hpt : (j.succ, a, b) = fL (j, a, b) := rfl
          rw [hnot_mem fR mR _ hnot, add_zero, hpt, hinj_mem fL hfL mL (j, a, b)]
          rfl
      have hdeg_add : mL.degree + mR.degree = d := by
        rw [← hm, hm_eq, Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one,
          Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
      have hsymm : (splitCoordAlgEquiv R r).symm (MvPolynomial.monomial m c) =
          MvPolynomial.monomial mL c ⊗ₜ[R] MvPolynomial.monomial mR 1 := by
        rw [← AlgEquiv.eq_symm_apply]
        change MvPolynomial.monomial m c = coordSuccAlgHom R r (MvPolynomial.monomial mL c) *
          coordZeroAlgHom R r (MvPolynomial.monomial mR 1)
        simp only [coordSuccAlgHom, coordZeroAlgHom, MvPolynomial.rename_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
        exact congrArg (fun t ↦ MvPolynomial.monomial t c) hm_eq
      rw [hsymm]
      simp only [TensorProduct.map_tmul]
      let i₀ : Fin (d + 1) := ⟨mL.degree, Nat.lt_succ_of_le (by omega)⟩
      rw [Finset.sum_eq_single i₀]
      · have hmL : MvPolynomial.monomial mL c ∈ matrixCoordDegSubcomodule R R r i₀.1 :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr fun t ht ↦ by
            rw [MvPolynomial.coeff_monomial] at ht; split_ifs at ht with h
            · rw [← h, Pi.one_def, ← Finsupp.degree_eq_weight_one]
            · contradiction
        have hmR : MvPolynomial.monomial mR 1 ∈ matrixCoordDegSubcomodule R R 1 (d - i₀.1) :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr fun t ht ↦ by
            rw [MvPolynomial.coeff_monomial] at ht; split_ifs at ht with h
            · rw [← h, Pi.one_def, ← Finsupp.degree_eq_weight_one]; dsimp [i₀]; omega
            · contradiction
        change splitCoordAlgEquiv R r (inclR i₀ (projDeg R r i₀.1 (MvPolynomial.monomial mL c)) ⊗ₜ[R]
          incl1 i₀ (projDeg R 1 (d - i₀.1) (MvPolynomial.monomial mR 1))) = MvPolynomial.monomial m c
        rw [projDeg_mem R r i₀.1 ⟨MvPolynomial.monomial mL c, hmL⟩,
          projDeg_mem R 1 (d - i₀.1) ⟨MvPolynomial.monomial mR 1, hmR⟩]
        change splitCoordAlgEquiv R r (MvPolynomial.monomial mL c ⊗ₜ[R] MvPolynomial.monomial mR 1) =
          MvPolynomial.monomial m c
        rw [← hsymm, AlgEquiv.apply_symm_apply]
      · intro i _ hii
        have hmL : MvPolynomial.monomial mL c ∈ matrixCoordDegSubcomodule R R r i₀.1 :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr fun t ht ↦ by
            rw [MvPolynomial.coeff_monomial] at ht; split_ifs at ht with h
            · rw [← h, Pi.one_def, ← Finsupp.degree_eq_weight_one]
            · contradiction
        change splitCoordAlgEquiv R r (inclR i (projDeg R r i.1 (MvPolynomial.monomial mL c)) ⊗ₜ[R]
          incl1 i (projDeg R 1 (d - i.1) (MvPolynomial.monomial mR 1))) = 0
        rw [projDeg_mem_ne R r i.1 i₀.1 (Fin.val_ne_of_ne hii) ⟨MvPolynomial.monomial mL c, hmL⟩,
          map_zero, TensorProduct.zero_tmul, map_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have htot : (Φ (Ψ p)).1 = p.1 := by
      rw [hΦ_val]
      have hlin : (splitCoordAlgEquiv R r).symm p.1 =
          ∑ m ∈ p.1.support, (splitCoordAlgEquiv R r).symm (MvPolynomial.monomial m (p.1.coeff m)) := by
        conv_lhs => rw [hsum, map_sum]
      simp_rw [hΨi, hlin, map_sum, Finset.sum_comm (s := Finset.univ)]
      conv_rhs => rw [hsum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      exact hmon m (by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2 (MvPolynomial.mem_support_iff.mp hm)) _
    exact htot
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

end MatrixGoodFiltrationHelper

end RationalGL2
