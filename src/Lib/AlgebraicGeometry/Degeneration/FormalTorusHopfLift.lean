module

public import Lib.AlgebraicGeometry.Degeneration.FormalTorusHopfBase
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Tactic.TypeStar

/-!
# Square-Zero Deformation Rigidity of Diagonalizable Bialgebras

Main lifting theorems:
- `existsUnique_groupLike_lift`: unique square-zero lift of a group-like unit.
- `existsUnique_monoidAlgebra_hopfEquiv_lift`: unique square-zero lift of an isomorphism with
  `MonoidAlgebra R M`.
-/

@[expose] public section

open TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

/-- Unique square-zero lift of a group-like unit. -/
theorem existsUnique_groupLike_lift {R B M : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] {I : Ideal R} (hI : I ^ 2 = ⊥) (H : CommBialgData R B) [CommMonoid M]
    (e₀ : (B ⧸ I.map (algebraMap R B)) ≃ₐ[R ⧸ I] MonoidAlgebra (R ⧸ I) M)
    (he₀ : (Algebra.TensorProduct.map e₀.toAlgHom e₀.toAlgHom).comp (H.quotient I).comul =
      (monoidAlgebraBialgData (R ⧸ I) M).comul.comp e₀.toAlgHom)
    (u₀ : (B ⧸ I.map (algebraMap R B))ˣ) (hu₀ : (H.quotient I).IsGroupLike (u₀ : _)) :
    ∃! u : Bˣ, H.IsGroupLike (u : B) ∧ Ideal.Quotient.mk (I.map (algebraMap R B)) (u : B) = (u₀ : _) := by
  let _ := Classical.decEq M
  let R₀ := R ⧸ I; let B₀ := B ⧸ I.map (algebraMap R B); let mkB := Ideal.Quotient.mk (I.map (algebraMap R B))
  let B2 := TensorProduct R B B; let mkB2 := Ideal.Quotient.mk (I.map (algebraMap R B2))
  let B3 := TensorProduct R B B2; let mkB3 := Ideal.Quotient.mk (I.map (algebraMap R B3))
  let q2 := quotientTensorEquiv I (A := B) (C := B); let q3 := quotientTensorEquiv I (A := B) (C := B2)
  let eB : B₀ ≃ₗ[R₀] (M →₀ R₀) := e₀.toLinearEquiv ≪≫ₗ MonoidAlgebra.coeffLinearEquiv R₀
  let e2 : (B2 ⧸ I.map (algebraMap R B2)) ≃ₗ[R₀] ((M × M) →₀ R₀) := q2.toLinearEquiv ≪≫ₗ
    TensorProduct.congr e₀.toLinearEquiv e₀.toLinearEquiv ≪≫ₗ MonoidAlgebra.tensorEquiv R₀ ≪≫ₗ MonoidAlgebra.coeffLinearEquiv R₀
  let e3 : (B3 ⧸ I.map (algebraMap R B3)) ≃ₗ[R₀] ((M × M × M) →₀ R₀) := q3.toLinearEquiv ≪≫ₗ
    TensorProduct.congr (.refl R₀ B₀) q2.toLinearEquiv ≪≫ₗ TensorProduct.congr e₀.toLinearEquiv (TensorProduct.congr e₀.toLinearEquiv e₀.toLinearEquiv) ≪≫ₗ
    TensorProduct.congr (.refl R₀ _) (MonoidAlgebra.tensorEquiv R₀) ≪≫ₗ MonoidAlgebra.tensorEquiv R₀ ≪≫ₗ MonoidAlgebra.coeffLinearEquiv R₀
  let a : M → B := fun m ↦ Classical.choose (Ideal.Quotient.mk_surjective (e₀.symm (MonoidAlgebra.single m 1)))
  have ha : ∀ m, mkB (a m) = e₀.symm (MonoidAlgebra.single m 1) := fun m ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective _)
  have ha_comul : ∀ m, H.comul (a m) - a m ⊗ₜ[R] a m ∈ I.map (algebraMap R B2) := fun m ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← q2.toAddEquiv.map_eq_zero_iff]; change q2 (mkB2 (H.comul (a m) - a m ⊗ₜ[R] a m)) = 0
    rw [quotientTensorEquiv_mk, map_sub, quotientMap2_tmul, ← CommBialgData.quotient_comul_mk]
    change (H.quotient I).comul (mkB (a m)) - mkB (a m) ⊗ₜ[R₀] mkB (a m) = 0
    rw [ha, isGroupLike_symm_single (H.quotient I) e₀ he₀ m, sub_self]
  have ha1 : a 1 - 1 ∈ I.map (algebraMap R B) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ha, ← MonoidAlgebra.one_def, map_one, sub_self]
  have ha2 : ∀ p : M × M, mkB2 (a p.1 ⊗ₜ[R] a p.2) = e2.symm (Finsupp.single p 1) := fun p ↦ by
    apply e2.injective; rw [LinearEquiv.apply_symm_apply]; dsimp only [e2, LinearEquiv.trans_apply]
    rw [AlgEquiv.toLinearEquiv_apply, quotientTensorEquiv_mk, quotientMap2_tmul]
    change (MonoidAlgebra.coeffLinearEquiv R₀) ((MonoidAlgebra.tensorEquiv R₀) (e₀ (mkB (a p.1)) ⊗ₜ[R₀] e₀ (mkB (a p.2)))) = _
    rw [ha, ha, e₀.apply_symm_apply, e₀.apply_symm_apply, MonoidAlgebra.tensorEquiv_single_tmul_single, mul_one]; rfl
  have ha3 : ∀ t : M × M × M, mkB3 (a t.1 ⊗ₜ[R] (a t.2.1 ⊗ₜ[R] a t.2.2)) = e3.symm (Finsupp.single t 1) := fun t ↦ by
    apply e3.injective; rw [LinearEquiv.apply_symm_apply]; dsimp only [e3, LinearEquiv.trans_apply]
    rw [AlgEquiv.toLinearEquiv_apply, quotientTensorEquiv_mk, quotientMap2_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AlgEquiv.coe_toLinearEquiv, quotientTensorEquiv_mk, quotientMap2_tmul]
    change (MonoidAlgebra.coeffLinearEquiv R₀) ((MonoidAlgebra.tensorEquiv R₀)
      (e₀ (mkB (a t.1)) ⊗ₜ[R₀] (MonoidAlgebra.tensorEquiv R₀) (e₀ (mkB (a t.2.1)) ⊗ₜ[R₀] e₀ (mkB (a t.2.2))))) = _
    rw [ha, ha, ha, e₀.apply_symm_apply, e₀.apply_symm_apply, e₀.apply_symm_apply,
      MonoidAlgebra.tensorEquiv_single_tmul_single, mul_one, MonoidAlgebra.tensorEquiv_single_tmul_single, mul_one]; rfl
  have htmul0 : ∀ {x : B}, x ∈ I.map (algebraMap R B) → x ⊗ₜ[R] x = 0 := fun {x} hx ↦ by
    rw [show x ⊗ₜ[R] x = (x ⊗ₜ[R] (1 : B)) * ((1 : B) ⊗ₜ[R] x) by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact mul_eq_zero_of_mem_map hI (linearMap_mem_idealMap ((TensorProduct.mk R B B).flip 1) hx) (linearMap_mem_idealMap (TensorProduct.mk R B B 1) hx)
  have hdiff_coord : ∀ {x : B} (hx : x ∈ I.map (algebraMap R B)) (hx_diff : H.comul x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x ∈ I.map (algebraMap R B2))
      (m₁ m₂ : M), flatIdealFinsuppEquiv hI e2 ⟨H.comul x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x, hx_diff⟩ (m₁, m₂) =
        (if m₁ = m₂ then flatIdealFinsuppEquiv hI eB ⟨x, hx⟩ m₁ else 0) -
        (if m₂ = 1 then flatIdealFinsuppEquiv hI eB ⟨x, hx⟩ m₁ else 0) - (if m₁ = 1 then flatIdealFinsuppEquiv hI eB ⟨x, hx⟩ m₂ else 0) := by
    intro x hx hx_diff m₁ m₂; let d := flatIdealFinsuppEquiv hI eB ⟨x, hx⟩
    have hsub : H.comul x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x = ((flatIdealFinsuppEquiv hI e2).symm
        (∑ m ∈ d.support, (Finsupp.single (m, m) (d m) - Finsupp.single (m, 1) (d m) - Finsupp.single (1, m) (d m))) : B2) := by
      have hx_eq : x = ∑ m ∈ d.support, (d m : R) • a m := flatIdeal_eq_sum hI eB a (fun m ↦ by simpa [eB] using ha m) hx
      conv_lhs => rw [hx_eq]; simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← Finset.sum_sub_distrib]
      rw [map_sum, coe_finset_sum_submodule]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [map_sub, Submodule.coe_sub, flatIdealFinsuppEquiv_symm_single hI e2 _ _ _ (ha2 _), ← TensorProduct.smul_tmul']
      have h1 := smul_linearMap_eq_of_sub_mem hI (d m).2 LinearMap.id (ha_comul m)
      have h2 := smul_linearMap_eq_of_sub_mem hI (d m).2 (TensorProduct.mk R B B (a m)) ha1
      have h3 := smul_linearMap_eq_of_sub_mem hI (d m).2 ((TensorProduct.mk R B B).flip (a m)) ha1
      dsimp only [LinearMap.id_apply, TensorProduct.mk_apply, LinearMap.flip_apply] at h1 h2 h3; rw [h1, ← h2, ← h3]
    have h1 := congrArg (fun z ↦ flatIdealFinsuppEquiv hI e2 z (m₁, m₂)) (Subtype.ext hsub :
      (⟨H.comul x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x, hx_diff⟩ : (I.map (algebraMap R B2) : Submodule B2 B2).restrictScalars R) = _)
    rw [LinearEquiv.apply_symm_apply] at h1; simp only [Finset.sum_sub_distrib, Finsupp.sub_apply] at h1
    rwa [sum_single_eq_ite d (fun m ↦ (m, m)) Prod.fst (fun p ↦ p.1 = p.2) (fun _ h ↦ Prod.ext rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sum_single_eq_ite d (fun m ↦ (m, 1)) Prod.fst (fun p ↦ p.2 = 1) (fun _ h ↦ Prod.ext rfl h.symm) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sum_single_eq_ite d (fun m ↦ (1, m)) Prod.snd (fun p ↦ p.1 = 1) (fun _ h ↦ Prod.ext h.symm rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)] at h1
  obtain ⟨u₁, hu₁⟩ := exists_unit_lift_of_sqZero hI u₀
  have hu₁_inv : mkB (↑u₁⁻¹ : B) = (↑u₀⁻¹ : B₀) := by
    rw [← mul_one (mkB (↑u₁⁻¹ : B)), ← u₀.mul_inv, ← mul_assoc, ← hu₁, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  let c_val : B2 := H.comul (u₁ : B) * ((↑u₁⁻¹ : B) ⊗ₜ[R] (↑u₁⁻¹ : B)) - 1
  have hc_mem : c_val ∈ I.map (algebraMap R B2) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← q2.toAddEquiv.map_eq_zero_iff]; change q2 (mkB2 c_val) = 0
    rw [quotientTensorEquiv_mk]; simp only [c_val, map_sub, map_mul, map_one, quotientMap2_tmul, ← CommBialgData.quotient_comul_mk]
    change (H.quotient I).comul (mkB (u₁ : B)) * (mkB (↑u₁⁻¹ : B) ⊗ₜ[R₀] mkB (↑u₁⁻¹ : B)) - 1 = 0
    rw [hu₁, hu₁_inv, hu₀, Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ← Algebra.TensorProduct.one_def, sub_self]
  let c : (M × M) →₀ I := flatIdealFinsuppEquiv hI e2 ⟨c_val, hc_mem⟩
  have hcomul_u : H.comul (u₁ : B) = (1 + c_val) * ((u₁ : B) ⊗ₜ[R] (u₁ : B)) := by
    dsimp [c_val]; rw [add_sub_cancel, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, ← Algebra.TensorProduct.one_def, mul_one]
  have hc_cocycle : ∀ m₁ m₂ m₃ : M, (if m₁ = m₂ then c (m₁, m₃) else 0) + (if m₃ = 1 then c (m₁, m₂) else 0) =
      (if m₂ = m₃ then c (m₁, m₂) else 0) + (if m₁ = 1 then c (m₂, m₃) else 0) := by
    let incL : B2 →ₐ[R] B3 := (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp (Algebra.TensorProduct.map H.comul (AlgHom.id R B))
    let incR : B2 →ₐ[R] B3 := Algebra.TensorProduct.map (AlgHom.id R B) H.comul
    let lhsMap : B2 →ₐ[R] B3 := (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp Algebra.TensorProduct.includeLeft
    let rhsMap : B2 →ₐ[R] B3 := Algebra.TensorProduct.includeRight.restrictScalars R
    let v₁ : B3 := (↑u₁⁻¹ : B) ⊗ₜ[R] ((↑u₁⁻¹ : B) ⊗ₜ[R] (↑u₁⁻¹ : B))
    have hmul_id : ∀ {x y : B3}, x ∈ I.map (algebraMap R B3) → y ∈ I.map (algebraMap R B3) →
        ((1 + x) * ((1 + y) * ((u₁ : B) ⊗ₜ[R] ((u₁ : B) ⊗ₜ[R] (u₁ : B))))) * v₁ = 1 + x + y := fun hx hy ↦ by
      have hvv : ((u₁ : B) ⊗ₜ[R] ((u₁ : B) ⊗ₜ[R] (u₁ : B))) * v₁ = 1 := by
        dsimp [v₁]; rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
      rw [mul_assoc, mul_assoc, hvv, mul_one, add_mul, one_mul, mul_add, mul_one, mul_eq_zero_of_mem_map hI hx hy, add_zero]; ring
    have hL1 : incL (H.comul (u₁ : B)) * v₁ = 1 + incL c_val + lhsMap c_val := by
      rw [hcomul_u, map_mul, map_add, map_one]
      have hinc_uu : incL ((u₁ : B) ⊗ₜ[R] (u₁ : B)) = (1 + lhsMap c_val) * ((u₁ : B) ⊗ₜ[R] ((u₁ : B) ⊗ₜ[R] (u₁ : B))) := by
        change (Algebra.TensorProduct.assoc R R R B B B) ((Algebra.TensorProduct.map H.comul (AlgHom.id R B)) ((u₁ : B) ⊗ₜ[R] (u₁ : B))) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomul_u,
          show ((1 + c_val) * ((u₁ : B) ⊗ₜ[R] (u₁ : B))) ⊗ₜ[R] (u₁ : B) = ((1 + c_val) ⊗ₜ[R] (1 : B)) * (((u₁ : B) ⊗ₜ[R] (u₁ : B)) ⊗ₜ[R] (u₁ : B)) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
          map_mul, Algebra.TensorProduct.assoc_tmul]
        change lhsMap (1 + c_val) * _ = _; rw [map_add, map_one]
      rw [hinc_uu]; exact hmul_id (linearMap_mem_idealMap incL.toLinearMap hc_mem) (linearMap_mem_idealMap lhsMap.toLinearMap hc_mem)
    have hR1 : incR (H.comul (u₁ : B)) * v₁ = 1 + incR c_val + rhsMap c_val := by
      rw [hcomul_u, map_mul, map_add, map_one]
      have hinc_uu : incR ((u₁ : B) ⊗ₜ[R] (u₁ : B)) = (1 + rhsMap c_val) * ((u₁ : B) ⊗ₜ[R] ((u₁ : B) ⊗ₜ[R] (u₁ : B))) := by
        change (Algebra.TensorProduct.map (AlgHom.id R B) H.comul) ((u₁ : B) ⊗ₜ[R] (u₁ : B)) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomul_u,
          show (u₁ : B) ⊗ₜ[R] ((1 + c_val) * ((u₁ : B) ⊗ₜ[R] (u₁ : B))) = ((1 : B) ⊗ₜ[R] (1 + c_val)) * ((u₁ : B) ⊗ₜ[R] ((u₁ : B) ⊗ₜ[R] (u₁ : B))) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        change (Algebra.TensorProduct.includeRight.restrictScalars R) (1 + c_val) * _ = _; rw [map_add, map_one]
      rw [hinc_uu]; exact hmul_id (linearMap_mem_idealMap incR.toLinearMap hc_mem) (linearMap_mem_idealMap rhsMap.toLinearMap hc_mem)
    have hco : incL c_val + lhsMap c_val = incR c_val + rhsMap c_val := by
      have hEq := congrArg (· * v₁) (AlgHom.congr_fun H.coassoc (u₁ : B)); change incL (H.comul (u₁ : B)) * v₁ = incR (H.comul (u₁ : B)) * v₁ at hEq
      rw [hL1, hR1] at hEq; exact add_left_cancel (a := (1 : B3)) (by simpa [add_assoc] using hEq)
    have hc_eq := flatIdeal_eq_sum hI e2 (fun p ↦ a p.1 ⊗ₜ[R] a p.2) ha2 hc_mem
    have hco3 : ∑ p ∈ c.support, Finsupp.single (p.1, p.1, p.2) (c p) + ∑ p ∈ c.support, Finsupp.single (p.1, p.2, 1) (c p) =
        ∑ p ∈ c.support, Finsupp.single (p.1, p.2, p.2) (c p) + ∑ p ∈ c.support, Finsupp.single (1, p.1, p.2) (c p) := by
      apply (flatIdealFinsuppEquiv hI e3).symm.injective; apply Subtype.ext
      simp only [map_add, map_sum, Submodule.coe_add, coe_finset_sum_submodule, flatIdealFinsuppEquiv_symm_single hI e3 _ _ _ (ha3 _)]
      have hLs : incL c_val = ∑ p ∈ c.support, (c p).1 • (a p.1 ⊗ₜ[R] (a p.1 ⊗ₜ[R] a p.2)) := by
        conv_lhs => rw [hc_eq]; simp only [incL, map_sum, map_smul, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        exact Finset.sum_congr rfl fun p _ ↦ smul_linearMap_eq_of_sub_mem hI (c p).2 ((Algebra.TensorProduct.assoc R R R B B B).toLinearMap.comp ((TensorProduct.mk R B2 B).flip (a p.2))) (ha_comul p.1)
      have hRs : incR c_val = ∑ p ∈ c.support, (c p).1 • (a p.1 ⊗ₜ[R] (a p.2 ⊗ₜ[R] a p.2)) := by
        conv_lhs => rw [hc_eq]; simp only [incR, map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        exact Finset.sum_congr rfl fun p _ ↦ smul_linearMap_eq_of_sub_mem hI (c p).2 (TensorProduct.mk R B B2 (a p.1)) (ha_comul p.2)
      have hlhs : lhsMap c_val = ∑ p ∈ c.support, (c p).1 • (a p.1 ⊗ₜ[R] (a p.2 ⊗ₜ[R] a 1)) := by
        conv_lhs => rw [hc_eq]; simp only [lhsMap, map_sum, map_smul, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.assoc_tmul]
        exact Finset.sum_congr rfl fun p _ ↦ (smul_linearMap_eq_of_sub_mem hI (c p).2 ((TensorProduct.mk R B B2 (a p.1)).comp (TensorProduct.mk R B B (a p.2))) ha1).symm
      have hrhs : rhsMap c_val = ∑ p ∈ c.support, (c p).1 • (a 1 ⊗ₜ[R] (a p.1 ⊗ₜ[R] a p.2)) := by
        conv_lhs => rw [hc_eq]; simp only [rhsMap, map_sum, map_smul, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
        exact Finset.sum_congr rfl fun p _ ↦ (smul_linearMap_eq_of_sub_mem hI (c p).2 ((TensorProduct.mk R B B2).flip (a p.1 ⊗ₜ[R] a p.2)) ha1).symm
      rwa [← hLs, ← hRs, ← hlhs, ← hrhs]
    intro m₁ m₂ m₃; have hpt := congrArg (fun f : (M × M × M) →₀ I ↦ f (m₁, m₂, m₃)) hco3; simp only [Finsupp.add_apply] at hpt
    rwa [sum_single_eq_ite c (fun p ↦ (p.1, p.1, p.2)) (fun t ↦ (t.1, t.2.2)) (fun t ↦ t.1 = t.2.1) (fun _ h ↦ Prod.ext rfl (Prod.ext h rfl)) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sum_single_eq_ite c (fun p ↦ (p.1, p.2, 1)) (fun t ↦ (t.1, t.2.1)) (fun t ↦ t.2.2 = 1) (fun _ h ↦ Prod.ext rfl (Prod.ext rfl h.symm)) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sum_single_eq_ite c (fun p ↦ (p.1, p.2, p.2)) (fun t ↦ (t.1, t.2.1)) (fun t ↦ t.2.1 = t.2.2) (fun _ h ↦ Prod.ext rfl (Prod.ext rfl h)) (fun _ ↦ rfl) (fun _ ↦ rfl),
      sum_single_eq_ite c (fun p ↦ (1, p.1, p.2)) (fun t ↦ t.2) (fun t ↦ t.1 = 1) (fun _ h ↦ Prod.ext h.symm rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)] at hpt
  let b : M →₀ I := Finsupp.onFinset (insert 1 (c.support.image Prod.fst))
    (fun m ↦ if m = 1 then c (1, 1) else -c (m, m)) (fun m hm ↦ by by_cases h1 : m = 1 <;> [simp [h1]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(m, m), by simpa [h1] using hm, rfl⟩)])
  let b_elt := (flatIdealFinsuppEquiv hI eB).symm b; let u : Bˣ := u₁ * sqZeroUnit hI b_elt.2
  have hu_gl : H.IsGroupLike (u : B) := by
    have hdiff_mem : H.comul b_elt.1 - b_elt.1 ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b_elt.1 ∈ I.map (algebraMap R B2) :=
      sub_mem (sub_mem (linearMap_mem_idealMap H.comul.toLinearMap b_elt.2) (linearMap_mem_idealMap ((TensorProduct.mk R B B).flip 1) b_elt.2)) (linearMap_mem_idealMap (TensorProduct.mk R B B 1) b_elt.2)
    have h0 : (⟨c_val, hc_mem⟩ : (I.map (algebraMap R B2) : Submodule B2 B2).restrictScalars R) + ⟨_, hdiff_mem⟩ = 0 :=
      (flatIdealFinsuppEquiv hI e2).injective (Finsupp.ext fun ⟨m₁, m₂⟩ ↦ by
        simp only [map_add, Finsupp.add_apply, map_zero, Finsupp.zero_apply]; rw [hdiff_coord b_elt.2 hdiff_mem m₁ m₂]; change c (m₁, m₂) + _ = 0
        rw [show flatIdealFinsuppEquiv hI eB ⟨b_elt.1, b_elt.2⟩ = b from LinearEquiv.apply_symm_apply _ _]
        convert hochschild_coboundary_explicit (fun x y ↦ c (x, y)) hc_cocycle m₁ m₂ using 1; abel)
    have hdiff : c_val + (H.comul b_elt.1 - b_elt.1 ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b_elt.1) = 0 := congrArg Subtype.val h0
    have hbb : (1 + b_elt.1) ⊗ₜ[R] (1 + b_elt.1) = 1 + b_elt.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b_elt.1 := by
      simp only [add_tmul, tmul_add, ← Algebra.TensorProduct.one_def, htmul0 b_elt.2, add_zero]
    rw [CommBialgData.IsGroupLike, Units.val_mul, map_mul]
    change H.comul (u₁ : B) * H.comul (1 + b_elt.1) = ((u₁ : B) * (1 + b_elt.1)) ⊗ₜ[R] ((u₁ : B) * (1 + b_elt.1))
    rw [hcomul_u, map_add, map_one, ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc ((1 + c_val) : B2) ((u₁ : B) ⊗ₜ[R] (u₁ : B)) _,
      mul_comm ((u₁ : B) ⊗ₜ[R] (u₁ : B)) (1 + H.comul b_elt.1), ← mul_assoc, hbb, mul_comm ((u₁ : B) ⊗ₜ[R] (u₁ : B)) _]; congr 1
    have hb_mul : c_val * H.comul b_elt.1 = 0 := mul_eq_zero_of_mem_map hI hc_mem (linearMap_mem_idealMap H.comul.toLinearMap b_elt.2)
    calc (1 + c_val) * (1 + H.comul b_elt.1) = 1 + c_val + H.comul b_elt.1 + c_val * H.comul b_elt.1 := by ring
      _ = 1 + b_elt.1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b_elt.1 := by rw [hb_mul, add_zero, ← sub_eq_zero, ← hdiff]; abel
  have hu_mk : mkB (u : B) = (u₀ : B₀) := by
    rw [show (u : B) = (u₁ : B) * (1 + b_elt.1) by rfl, map_mul, hu₁, map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr b_elt.2, add_zero, mul_one]
  refine ⟨u, ⟨hu_gl, hu_mk⟩, fun v ⟨hv_gl, hv_mk⟩ ↦ ?_⟩
  let w := v * u⁻¹; let d_val := (w : B) - 1
  have hd_mem : d_val ∈ I.map (algebraMap R B) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, show (w : B) = (v : B) * (↑u⁻¹ : B) by rfl,
      map_mul, hv_mk, ← hu_mk, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, sub_self]
  have hw_gl : H.IsGroupLike (w : B) := by
    have h1 : H.comul (w : B) * ((u : B) ⊗ₜ[R] (u : B)) = ((w : B) ⊗ₜ[R] (w : B)) * ((u : B) ⊗ₜ[R] (u : B)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, inv_mul_cancel_right, ← hu_gl, ← map_mul, ← Units.val_mul, inv_mul_cancel_right, hv_gl]
    have hu_inv : ((u : B) ⊗ₜ[R] (u : B)) * ((↑u⁻¹ : B) ⊗ₜ[R] (↑u⁻¹ : B)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ← Algebra.TensorProduct.one_def]
    rw [CommBialgData.IsGroupLike]; simpa [mul_assoc, hu_inv] using congrArg (· * ((↑u⁻¹ : B) ⊗ₜ[R] (↑u⁻¹ : B))) h1
  have hdd : H.comul d_val - d_val ⊗ₜ[R] 1 - 1 ⊗ₜ[R] d_val = 0 := by
    rw [CommBialgData.IsGroupLike, show (w : B) = 1 + d_val by simp [d_val], map_add, map_one, add_tmul, tmul_add, tmul_add, ← Algebra.TensorProduct.one_def, htmul0 hd_mem] at hw_gl
    calc H.comul d_val - d_val ⊗ₜ[R] 1 - 1 ⊗ₜ[R] d_val = (1 + H.comul d_val) - (1 + 1 ⊗ₜ[R] d_val + (d_val ⊗ₜ[R] 1 + 0)) := by abel
      _ = 0 := sub_eq_zero.mpr hw_gl
  have hd_zero : flatIdealFinsuppEquiv hI eB ⟨d_val, hd_mem⟩ = 0 := DFunLike.coe_injective <| hochschild_coboundary_eq_zero fun m₁ m₂ ↦ by
    have hdiff_mem : H.comul d_val - d_val ⊗ₜ[R] 1 - 1 ⊗ₜ[R] d_val ∈ I.map (algebraMap R B2) := by rw [hdd]; exact Submodule.zero_mem _
    have h2 := hdiff_coord hd_mem hdiff_mem m₁ m₂
    have h0 : (⟨H.comul d_val - d_val ⊗ₜ[R] 1 - 1 ⊗ₜ[R] d_val, hdiff_mem⟩ : (I.map (algebraMap R B2) : Submodule B2 B2).restrictScalars R) = 0 := Subtype.ext hdd
    rw [h0, map_zero, Finsupp.zero_apply] at h2; exact h2.symm
  exact mul_inv_eq_one.mp (Units.ext (sub_eq_zero.mp (congrArg Subtype.val ((flatIdealFinsuppEquiv hI eB).injective (by simpa using hd_zero)))))

/-- Unique square-zero lift of an isomorphism with a monoid algebra bialgebra. -/
theorem existsUnique_monoidAlgebra_hopfEquiv_lift {R B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] {I : Ideal R} (hI : I ^ 2 = ⊥) (H : CommBialgData R B) [CommGroup M]
    (e₀ : (B ⧸ I.map (algebraMap R B)) ≃ₐ[R ⧸ I] MonoidAlgebra (R ⧸ I) M)
    (he₀ : (Algebra.TensorProduct.map e₀.toAlgHom e₀.toAlgHom).comp (H.quotient I).comul =
      (monoidAlgebraBialgData (R ⧸ I) M).comul.comp e₀.toAlgHom) :
    ∃! e : B ≃ₐ[R] MonoidAlgebra R M,
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp H.comul = (monoidAlgebraBialgData R M).comul.comp e.toAlgHom ∧
      (monoidAlgebraBialgData R M).counit.comp e.toAlgHom = H.counit ∧
      ∀ b : B, MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk I) (e b) = e₀ (Ideal.Quotient.mk (I.map (algebraMap R B)) b) := by
  let _ := Classical.decEq M; let _ := Classical.decEq (R ⧸ I)
  let mkR := Ideal.Quotient.mk I; let mkB := Ideal.Quotient.mk (I.map (algebraMap R B))
  let eB : (B ⧸ I.map (algebraMap R B)) ≃ₗ[R ⧸ I] (M →₀ (R ⧸ I)) := e₀.toLinearEquiv ≪≫ₗ MonoidAlgebra.coeffLinearEquiv (R ⧸ I)
  let u₀ : M → (B ⧸ I.map (algebraMap R B))ˣ := fun m ↦ algEquivSingleUnit e₀ m
  have hu_ex : ∀ m, ∃! u : Bˣ, H.IsGroupLike (u : B) ∧ mkB (u : B) = (u₀ m : _) :=
    fun m ↦ existsUnique_groupLike_lift hI H e₀ he₀ (u₀ m) (isGroupLike_symm_single (H.quotient I) e₀ he₀ m)
  let u : M → Bˣ := fun m ↦ Classical.choose (hu_ex m).exists
  have hu : ∀ m, H.IsGroupLike (u m : B) ∧ mkB (u m : B) = (u₀ m : _) := fun m ↦ Classical.choose_spec (hu_ex m).exists
  have hu_uniq : ∀ (m : M) (v : Bˣ), H.IsGroupLike (v : B) → mkB (v : B) = (u₀ m : _) → v = u m := fun m v hv1 hv2 ↦ (hu_ex m).unique ⟨hv1, hv2⟩ (hu m)
  let φ : MonoidAlgebra R M →ₐ[R] B := MonoidAlgebra.lift R B M
    { toFun := fun m ↦ (u m : B)
      map_one' := congrArg Units.val (hu_uniq 1 1 H.isGroupLike_one (by simp [u₀, algEquivSingleUnit, ← MonoidAlgebra.one_def])).symm
      map_mul' := fun m₁ m₂ ↦ congrArg Units.val (hu_uniq (m₁ * m₂) (u m₁ * u m₂) (H.isGroupLike_mul (hu m₁).1 (hu m₂).1)
        (by rw [Units.val_mul, map_mul, (hu m₁).2, (hu m₂).2]; simp [u₀, algEquivSingleUnit, ← map_mul, MonoidAlgebra.single_mul_single])).symm }
  have hφ_single : ∀ m, φ (MonoidAlgebra.single m 1) = (u m : B) := fun m ↦ by simp [φ]
  have hφ_mod : ∀ p : MonoidAlgebra R M, mkB (φ p) = e₀.symm (MonoidAlgebra.mapRingHom M mkR p) := fun p ↦ by
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp | add p q hp hq => simp only [map_add, hp, hq]
    | single m r =>
      conv_lhs => rw [show MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : R) by simp, map_smul, hφ_single]
      rw [Algebra.smul_def, map_mul, (hu m).2]
      change algebraMap (R ⧸ I) _ (mkR r) * e₀.symm (MonoidAlgebra.single m 1) = e₀.symm (MonoidAlgebra.mapRingHom M mkR (MonoidAlgebra.single m r))
      rw [← Algebra.smul_def, ← map_smul, MonoidAlgebra.smul_single', mul_one]; simp
  let liftM : MonoidAlgebra (R ⧸ I) M → MonoidAlgebra R M :=
    fun p₀ ↦ (MonoidAlgebra.coeffLinearEquiv (R ⧸ I) p₀).sum fun m r₀ ↦ MonoidAlgebra.single m (if r₀ = 0 then 0 else r₀.out)
  have hmod_sub : ∀ y : B, y - φ (liftM (e₀ (mkB y))) ∈ I.map (algebraMap R B) := fun y ↦ by
    have hlift : MonoidAlgebra.mapRingHom M mkR (liftM (e₀ (mkB y))) = e₀ (mkB y) := by
      dsimp [liftM]; rw [Finsupp.sum, map_sum]
      conv_rhs => rw [← (MonoidAlgebra.coeffLinearEquiv (R ⧸ I)).symm_apply_apply (e₀ (mkB y)), ← Finsupp.sum_single (MonoidAlgebra.coeffLinearEquiv (R ⧸ I) (e₀ (mkB y))), Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; change MonoidAlgebra.mapRingHom M mkR (MonoidAlgebra.single m _) = _
      by_cases h0 : (e₀ (mkB y)).coeff m = 0 <;> simp [mkR, h0]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hφ_mod, hlift, AlgEquiv.symm_apply_apply, sub_self]
  have hφ_bij : Function.Bijective φ := ⟨fun p₁ p₂ hp ↦ by
    set p := p₁ - p₂; have hp0 : φ p = 0 := by simp [p, hp]
    let pf : M →₀ R := MonoidAlgebra.coeffLinearEquiv R p
    have hmod0 : MonoidAlgebra.mapRingHom M mkR p = 0 := e₀.symm.injective (by rw [← hφ_mod, hp0, map_zero, map_zero])
    have hp_mem : ∀ m, pf m ∈ I := fun m ↦ Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa [pf] using congrArg (fun q : MonoidAlgebra (R ⧸ I) M ↦ MonoidAlgebra.coeffLinearEquiv (R ⧸ I) q m) hmod0)
    have hp_sum : p = ∑ m ∈ pf.support, MonoidAlgebra.single m (pf m) := by
      simpa [pf, Finsupp.sum, map_sum] using (congrArg (MonoidAlgebra.coeffLinearEquiv R).symm (Finsupp.sum_single pf)).symm
    have hsum : ((flatIdealFinsuppEquiv hI eB).symm (∑ m ∈ pf.support, Finsupp.single m ⟨pf m, hp_mem m⟩) : B) = φ p := by
      rw [map_sum, coe_finset_sum_submodule]; conv_rhs => rw [hp_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [flatIdealFinsuppEquiv_symm_single hI eB m ⟨pf m, hp_mem m⟩ (u m : B) (by simpa [eB, u₀, algEquivSingleUnit] using (hu m).2)]
      conv_rhs => rw [show MonoidAlgebra.single m (pf m) = pf m • MonoidAlgebra.single m (1 : R) by simp, map_smul, hφ_single]; rfl
    have h0 : ∑ m ∈ pf.support, Finsupp.single m (⟨pf m, hp_mem m⟩ : I) = 0 :=
      (flatIdealFinsuppEquiv hI eB).symm.injective (Subtype.ext (by simpa [hp0] using hsum))
    have hpf0 : pf = 0 := Finsupp.ext fun m ↦ by
      have hm := congrArg (fun f : M →₀ I ↦ (f m).1) h0
      rw [finsupp_finset_sum_apply, coe_finset_sum_submodule, Finsupp.zero_apply, ZeroMemClass.coe_zero] at hm
      by_cases hmem : m ∈ pf.support
      · rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [Finsupp.single_eq_of_ne hk.symm]) (fun h ↦ (h hmem).elim), Finsupp.single_eq_same] at hm; exact hm
      · exact Finsupp.notMem_support_iff.mp hmem
    exact sub_eq_zero.mp ((MonoidAlgebra.coeffLinearEquiv R).injective (hpf0.trans (map_zero _).symm)), fun b ↦ by
    have hI_range : ∀ x ∈ I.map (algebraMap R B), ∃ q : MonoidAlgebra R M, φ q = x := fun x hx ↦ by
      have hx' : x ∈ I • (⊤ : Submodule R B) := by rwa [Ideal.smul_top_eq_map]
      exact Submodule.smul_induction_on hx' (fun r hr y _ ↦ ⟨r • liftM (e₀ (mkB y)), by
        have hr0 : r • (y - φ (liftM (e₀ (mkB y)))) = 0 := by rw [Algebra.smul_def]; exact mul_eq_zero_of_mem_map hI (Ideal.mem_map_of_mem _ hr) (hmod_sub y)
        rw [map_smul, ← sub_eq_zero, ← smul_sub, ← neg_sub, smul_neg, hr0, neg_zero]⟩)
        (fun _ _ ⟨q₁, h1⟩ ⟨q₂, h2⟩ ↦ ⟨q₁ + q₂, by rw [map_add, h1, h2]⟩)
    obtain ⟨q, hq⟩ := hI_range _ (hmod_sub b); exact ⟨liftM (e₀ (mkB b)) + q, by rw [map_add, hq, add_sub_cancel]⟩⟩
  let e := (AlgEquiv.ofBijective φ hφ_bij).symm
  have he_symm : ∀ p, e.symm p = φ p := fun _ ↦ rfl
  refine ⟨e, ⟨?_, ?_, ?_⟩, fun e' ⟨he'_comul, _, he'_mod⟩ ↦ ?_⟩
  · have hcom : (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp (monoidAlgebraBialgData R M).comul = H.comul.comp e.symm.toAlgHom := by
      apply (MonoidAlgebra.lift R _ M).symm.injective; ext m
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he_symm, monoidAlgebraBialgData_comul_single, Algebra.TensorProduct.map_tmul, hφ_single, MonoidAlgebra.lift_symm_apply]
      exact (hu m).1.symm
    apply AlgHom.ext; intro b; have h1 := AlgHom.congr_fun hcom (e b)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1; rw [AlgEquiv.symm_apply_apply] at h1
    have h2 := congrArg (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) h1.symm
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]; rwa [map_left_inv (f := e.toAlgHom) (g := e.symm.toAlgHom) e.apply_symm_apply] at h2
  · have hcou : (monoidAlgebraBialgData R M).counit = H.counit.comp e.symm.toAlgHom := by
      apply (MonoidAlgebra.lift R _ M).symm.injective; ext m; simp [he_symm, hφ_single, H.counit_eq_one_of_isUnit_of_isGroupLike (u m).isUnit (hu m).1]
    apply AlgHom.ext; intro b; simp [hcou]
  · intro b; conv_rhs => rw [← e.symm_apply_apply b, he_symm, hφ_mod, AlgEquiv.apply_symm_apply]
  · have hsymm : e'.symm.toAlgHom = φ := by
      apply (MonoidAlgebra.lift R B M).symm.injective; ext m
      exact congrArg Units.val (hu_uniq m (algEquivSingleUnit e' m) (isGroupLike_symm_single H e' he'_comul m)
        (e₀.injective (by
          change e₀ (mkB (e'.symm (MonoidAlgebra.single m 1))) = e₀ (e₀.symm (MonoidAlgebra.single m 1))
          rw [← he'_mod, e'.apply_symm_apply, e₀.apply_symm_apply]; simp [MonoidAlgebra.mapRingHom]))) |>.trans (hφ_single m).symm
    exact AlgEquiv.ext fun b ↦ e'.symm.injective (by rw [e'.symm_apply_apply]; exact ((AlgHom.congr_fun hsymm (e b)).trans (e.symm_apply_apply b)).symm)

end Lib.AlgebraicGeometry.Degeneration
