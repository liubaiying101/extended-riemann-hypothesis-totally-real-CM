module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.RitterWeiss.MinusPlacesLattice
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Lemma

/-!
# Minus Part of the Place Lattice: Removing Infinite Places (DK §6.2)

Proves `baseChange_placeLattice_equiv_fin`: over `R = ℤ_ℓ[G]⁻` (`ℓ` odd) the base change of the
place lattice of `S_∞ ∪ S` agrees with that of the finite places above `S`, since complex
conjugation fixes the infinite places of the CM field `H`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

lemma baseChange_placeLattice_equiv_fin (hℓ_odd : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ e : (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        placeLatticeModule F H Finset.univ S) ≃ₗ[ellMinusGroupRing F H ℓ]
        (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
              (S : Set (HeightOneSpectrum (𝓞 F))))).asModule),
      ∀ w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))),
        e ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
          ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm
              (MonoidAlgebra.single (Sum.inr w) (1 : ℤ)))) =
          (1 : ellMinusGroupRing F H ℓ) ⊗ₜ
            ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
              ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
                (S : Set (HeightOneSpectrum (𝓞 F))))).asModuleEquiv.symm
                  (MonoidAlgebra.single w (1 : ℤ))) := by
  let toZBase := (MonoidAlgebra.basis (PlacesAbove F H Finset.univ S) ℤ).constr ℤ fun p ↦ match p with
    | .inl w => ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
        (MonoidAlgebra.single w 1), 0)
    | .inr w => (0, (Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
        (MonoidAlgebra.single w 1))
  let toZ : placeLatticeModule F H Finset.univ S →ₗ[ℤ]
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule ×
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule :=
    { toFun := fun m ↦ toZBase ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        (PlacesAbove F H Finset.univ S)).asModuleEquiv m)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_zsmul, RingHom.id_apply] }
  let invInfBase := (MonoidAlgebra.basis ↥(infPlacesAbove F H Finset.univ) ℤ).constr ℤ fun w ↦
    (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
      (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inl w) 1)
  let invFinBase := (MonoidAlgebra.basis ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
    (S : Set (HeightOneSpectrum (𝓞 F)))) ℤ).constr ℤ fun w ↦
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inr w) 1)
  let invZ : ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule ×
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) →ₗ[ℤ]
      placeLatticeModule F H Finset.univ S :=
    { toFun := fun p ↦ invInfBase ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv p.1) +
        invFinBase ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv p.2)
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, smul_add, RingHom.id_apply] }
  have htoZ_inl (w : ↥(infPlacesAbove F H Finset.univ)) :
      toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inl w) 1)) =
        ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            ↥(infPlacesAbove F H Finset.univ)).asModuleEquiv.symm (MonoidAlgebra.single w 1), 0) := by
    dsimp only [toZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  have htoZ_inr (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
        (S : Set (HeightOneSpectrum (𝓞 F))))) :
      toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inr w) 1)) =
        (0, (Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single w 1)) := by
    dsimp only [toZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  have hinvZ_inl (w : ↥(infPlacesAbove F H Finset.univ)) :
      invZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(infPlacesAbove F H Finset.univ)).asModuleEquiv.symm (MonoidAlgebra.single w 1), 0) =
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inl w) 1) := by
    dsimp only [invZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, map_zero, map_zero, add_zero, ← MonoidAlgebra.basis_apply,
      Module.Basis.constr_basis]
  have hinvZ_inr (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
        (S : Set (HeightOneSpectrum (𝓞 F))))) :
      invZ (0, (Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single w 1)) =
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (.inr w) 1) := by
    dsimp only [invZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.apply_symm_apply, map_zero, map_zero, zero_add, ← MonoidAlgebra.basis_apply,
      Module.Basis.constr_basis]
  have htoZ_smul : ∀ (g : H ≃ₐ[F] H) (m : placeLatticeModule F H Finset.univ S),
      toZ (MonoidAlgebra.single g (1 : ℤ) • m) = MonoidAlgebra.single g (1 : ℤ) • toZ m := by
    intro g m
    let lsmulSrc := Algebra.lsmul ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (placeLatticeModule F H Finset.univ S) (MonoidAlgebra.single g (1 : ℤ))
    let lsmulDst := Algebra.lsmul ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule ×
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule)
      (MonoidAlgebra.single g (1 : ℤ))
    have hcomp : toZ.toAddMonoidHom.comp lsmulSrc.toAddMonoidHom =
        lsmulDst.toAddMonoidHom.comp toZ.toAddMonoidHom := by
      refine ofMulAction_ext F H (toZ.toAddMonoidHom.comp lsmulSrc.toAddMonoidHom)
        (lsmulDst.toAddMonoidHom.comp toZ.toAddMonoidHom) fun p ↦ ?_
      dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, lsmulSrc, lsmulDst,
        Algebra.lsmul_coe]
      rw [smul_single_asModuleEquiv_symm]
      rcases p with w | w
      · change toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
            (MonoidAlgebra.single (.inl (g • w)) 1)) =
          MonoidAlgebra.single g (1 : ℤ) • toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            _).asModuleEquiv.symm (MonoidAlgebra.single (.inl w) 1))
        rw [htoZ_inl, htoZ_inl]
        change (_, (0 : _)) =
          (MonoidAlgebra.single g (1 : ℤ) • _, MonoidAlgebra.single g (1 : ℤ) • (0 : _))
        rw [smul_single_asModuleEquiv_symm, smul_zero]
      · change toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
            (MonoidAlgebra.single (.inr (g • w)) 1)) =
          MonoidAlgebra.single g (1 : ℤ) • toZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            _).asModuleEquiv.symm (MonoidAlgebra.single (.inr w) 1))
        rw [htoZ_inr, htoZ_inr]
        change ((0 : _), _) =
          (MonoidAlgebra.single g (1 : ℤ) • (0 : _), MonoidAlgebra.single g (1 : ℤ) • _)
        rw [smul_single_asModuleEquiv_symm, smul_zero]
    exact DFunLike.congr_fun hcomp m
  have hleft : ∀ m, invZ (toZ m) = m := DFunLike.congr_fun <|
    ofMulAction_ext F H (invZ.toAddMonoidHom.comp toZ.toAddMonoidHom) (AddMonoidHom.id _) fun p ↦ by
      dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddMonoidHom.id_apply]
      rcases p with w | w
      · rw [htoZ_inl, hinvZ_inl]
      · rw [htoZ_inr, hinvZ_inr]
  have hright : ∀ p, toZ (invZ p) = p := fun ⟨a, b⟩ ↦ by
    have h1 : toZ.toAddMonoidHom.comp (invZ.toAddMonoidHom.comp
          (LinearMap.inl ℤ _ _).toAddMonoidHom) =
        (LinearMap.inl ℤ _ _).toAddMonoidHom :=
      ofMulAction_ext F H
        (toZ.toAddMonoidHom.comp (invZ.toAddMonoidHom.comp (LinearMap.inl ℤ _ _).toAddMonoidHom))
        (LinearMap.inl ℤ _ _).toAddMonoidHom fun w ↦ by
          dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.inl_apply]
          rw [hinvZ_inl, htoZ_inl]
    have h2 : toZ.toAddMonoidHom.comp (invZ.toAddMonoidHom.comp
          (LinearMap.inr ℤ _ _).toAddMonoidHom) =
        (LinearMap.inr ℤ _ _).toAddMonoidHom :=
      ofMulAction_ext F H
        (toZ.toAddMonoidHom.comp (invZ.toAddMonoidHom.comp (LinearMap.inr ℤ _ _).toAddMonoidHom))
        (LinearMap.inr ℤ _ _).toAddMonoidHom fun w ↦ by
          dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.inr_apply]
          rw [hinvZ_inr, htoZ_inr]
    have hab : (a, b) = LinearMap.inl ℤ _ _ a + LinearMap.inr ℤ _ _ b := by ext <;> simp
    rw [hab, map_add, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun h1 a) (DFunLike.congr_fun h2 b)
  let eProd : placeLatticeModule F H Finset.univ S ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] _ :=
    { toZ with
      map_smul' := map_smul_monoidAlgebra toZ htoZ_smul
      invFun := invZ
      left_inv := hleft
      right_inv := hright }
  have : Subsingleton (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule) := by
    let lsmulConj := Algebra.lsmul ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ))
    refine subsingleton_tensor_of_cmConj_fix ℓ F H hℓ_odd (DFunLike.congr_fun <|
      ofMulAction_ext F H lsmulConj.toAddMonoidHom (AddMonoidHom.id _) fun w ↦ ?_)
    simp only [lsmulConj, LinearMap.toAddMonoidHom_coe, Algebra.lsmul_coe, AddMonoidHom.id_apply,
      smul_single_asModuleEquiv_symm, cmConjAut_smul_infPlace]
  let eSnd : ((ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).asModule) ×
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule)) ≃ₗ[ellMinusGroupRing F H ℓ]
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) :=
    { LinearMap.snd (ellMinusGroupRing F H ℓ) _ _ with
      invFun := fun y ↦ (0, y)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨(eProd.baseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)).trans
    ((TensorProduct.prodRight (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ) _ _).trans eSnd), fun w ↦ ?_⟩
  change eSnd (TensorProduct.prodRight (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ) _ _ ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        eProd ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm
            (MonoidAlgebra.single (Sum.inr w) 1)))) = _
  have heProd : eProd ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
      (PlacesAbove F H Finset.univ S)).asModuleEquiv.symm (MonoidAlgebra.single (Sum.inr w) 1)) =
      (0, (Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
        (MonoidAlgebra.single w 1)) := htoZ_inr w
  rw [heProd, TensorProduct.prodRight_tmul]
  rfl

end Lib.BrumerStark.RitterWeiss
