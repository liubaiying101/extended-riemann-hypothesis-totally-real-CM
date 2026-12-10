module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.Lemma

/-!
# Tensor closure of `HasGoodFiltration` over any field `k`

Provides `hasGoodFiltration_tensor_any` without an `[IsAlgClosed k]` hypothesis, using
`ClebschGordan.exists_shortExact_nabla_tensor` and the monoidal isomorphisms from
`GL2MonoidalDuality`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section GoodFiltrationAny

variable {k : Type u} [Field k]

private noncomputable def tensorDetPowIso (a b : ℤ) :
    tensorGL2 k (detPowModule k a) (detPowModule k b) ≅ detPowModule k (a + b) := by
  dsimp only [tensorGL2, detPowModule]
  refine TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) (TensorProduct.lid k k)
    (TensorProduct.ext' fun (r s : k) ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  have htc : @TauCeti.Comodule.coact k (OGL2 k) (k ⊗[k] k) _ _ _ _ _ _
      (@TauCeti.Comodule.tensor k (OGL2 k) k k _ _ _ _ _
        (TauCeti.Comodule.groupLike (detGroupLike k ^ a)) _ _
        (TauCeti.Comodule.groupLike (detGroupLike k ^ b))) (r ⊗ₜ[k] s) =
      TauCeti.Comodule.tensorCombine (R := k) (C := OGL2 k)
        ((r ⊗ₜ[k] ((detGroupLike k ^ a : GroupLike k (OGL2 k)) : OGL2 k)) ⊗ₜ[k]
          (s ⊗ₜ[k] ((detGroupLike k ^ b : GroupLike k (OGL2 k)) : OGL2 k))) :=
    (@TauCeti.Comodule.tensorCoact_tmul k (OGL2 k) k k _ _ _ _ _
      (TauCeti.Comodule.groupLike (detGroupLike k ^ a)) _ _
      (TauCeti.Comodule.groupLike (detGroupLike k ^ b)) r s).trans
      (by rw [TauCeti.Comodule.groupLike_coact_apply (R := k) (C := OGL2 k) (detGroupLike k ^ a) r,
        TauCeti.Comodule.groupLike_coact_apply (R := k) (C := OGL2 k) (detGroupLike k ^ b) s])
  have hab : @TauCeti.Comodule.coact k (OGL2 k) k _ _ _ _ _ _
      (TauCeti.Comodule.groupLike (detGroupLike k ^ (a + b))) (r • s) =
      (r • s) ⊗ₜ[k] ((detGroupLike k ^ (a + b) : GroupLike k (OGL2 k)) : OGL2 k) :=
    TauCeti.Comodule.groupLike_coact_apply (R := k) (C := OGL2 k) (detGroupLike k ^ (a + b)) (r • s)
  rw [htc, hab, TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← GroupLike.val_mul, ← zpow_add]

private noncomputable def detPowZeroIso : detPowModule k 0 ≅ trivialGL2 k := by
  dsimp only [detPowModule, trivialGL2]
  refine TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) (LinearEquiv.refl k k)
    (LinearMap.ext fun (r : k) ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have h0 : @TauCeti.Comodule.coact k (OGL2 k) k _ _ _ _ _ _
      (TauCeti.Comodule.groupLike (detGroupLike k ^ (0 : ℤ))) r = r ⊗ₜ[k] (1 : OGL2 k) :=
    (TauCeti.Comodule.groupLike_coact_apply (R := k) (C := OGL2 k) (detGroupLike k ^ (0 : ℤ)) r).trans
      (by rw [zpow_zero, GroupLike.val_one])
  have ht : @TauCeti.Comodule.coact k (OGL2 k) k _ _ _ _ _ _ TauCeti.Comodule.trivial r =
      r ⊗ₜ[k] (1 : OGL2 k) :=
    @TauCeti.Comodule.trivial_coact_apply k (OGL2 k) k _ _ _ _ _ r
  rw [h0, LinearEquiv.coe_coe, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply, LinearEquiv.refl_apply, ht]

private noncomputable def nablaIsoSymPowStd' (n : ℕ) : nabla k n ≅ symPowStd k n :=
  have h0 : (0 : ℤ) + (n : ℤ) = (n : ℤ) := zero_add _
  (eqToIso (by rw [nabla, h0])).trans
    ((Classical.choice (nablaWeight_iso_symPow_det k n 0)).trans
      ((tensorMapIso k (Iso.refl _) detPowZeroIso).trans (tensorRidIso k _)))

private lemma isZero_tensor_right' {A : GL2Mod k} (B : GL2Mod k) (hA : Limits.IsZero A) :
    Limits.IsZero (tensorGL2 k A B) :=
  (tensorRightGL2 k B).map_isZero hA

private lemma hasGoodFiltration_tensor_det_any {V : GL2Mod k} (hV : HasGoodFiltration k V) (m : ℤ) :
    HasGoodFiltration k (tensorGL2 k V (detPowModule k m)) := by
  induction hV with
  | zero h => exact .zero (isZero_tensor_right' (detPowModule k m) h)
  | @nabla V a b hab e =>
    let n := (b - a).toNat
    have hb : a + (n : ℤ) = b := by omega
    have hbm : (a + m) + (n : ℤ) = b + m := by omega
    have e₁ : nablaWeight k a b ≅ tensorGL2 k (symPowStd k n) (detPowModule k a) := by
      rw [← hb]; exact Classical.choice (nablaWeight_iso_symPow_det k n a)
    have e₃ : tensorGL2 k (symPowStd k n) (detPowModule k (a + m)) ≅ nablaWeight k (a + m) (b + m) := by
      rw [← hbm]; exact (Classical.choice (nablaWeight_iso_symPow_det k n (a + m))).symm
    exact .nabla (a + m) (b + m) (Int.add_le_add_right hab m)
      ((tensorMapIso k (e.trans e₁) (Iso.refl _)).trans
        ((tensorAssocIso k _ _ _).trans
          ((tensorMapIso k (Iso.refl _) (tensorDetPowIso a m)).trans e₃)))
  | @ext V S hS _ _ e ih₁ ih₃ =>
    exact .ext (tensorRightGL2_exact k (detPowModule k m) S hS) ih₁ ih₃
      (tensorMapIso k e (Iso.refl _))

private lemma hasGoodFiltration_tensor_nabla_any :
    ∀ (s n₁ n₂ : ℕ), n₁ + n₂ ≤ s → HasGoodFiltration k (tensorGL2 k (nabla k n₁) (nabla k n₂))
  | _, 0, n₂, _ =>
    .nabla 0 n₂ (Int.natCast_nonneg n₂)
      ((tensorMapIso k (Classical.choice (nabla_zero_iso_trivial k)) (Iso.refl _)).trans
        (tensorLidIso k _))
  | _, n₁, 0, _ =>
    .nabla 0 n₁ (Int.natCast_nonneg n₁)
      ((tensorMapIso k (Iso.refl _) (Classical.choice (nabla_zero_iso_trivial k))).trans
        (tensorRidIso k _))
  | 0, _ + 1, _ + 1, hs => by omega
  | s + 1, n₁ + 1, n₂ + 1, hs => by
    rcases le_total (n₁ + 1) (n₂ + 1) with hle | hle
    · obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_nabla_tensor k (Nat.succ_pos n₁) hle
      exact .ext hS
        (hasGoodFiltration_of_iso (e₁.trans (tensorCommIso k _ _))
          (hasGoodFiltration_tensor_det_any (hasGoodFiltration_tensor_nabla_any s n₁ n₂ (by omega)) 1))
        (.nabla 0 ((n₁ + 1 + (n₂ + 1) : ℕ) : ℤ) (Int.natCast_nonneg _) e₃) e₂.symm
    · obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_nabla_tensor k (Nat.succ_pos n₂) hle
      exact hasGoodFiltration_of_iso (tensorCommIso k _ _)
        (.ext hS
          (hasGoodFiltration_of_iso (e₁.trans (tensorCommIso k _ _))
            (hasGoodFiltration_tensor_det_any (hasGoodFiltration_tensor_nabla_any s n₂ n₁ (by omega)) 1))
          (.nabla 0 ((n₂ + 1 + (n₁ + 1) : ℕ) : ℤ) (Int.natCast_nonneg _) e₃) e₂.symm)

private lemma hasGoodFiltration_tensor_nablaWeight_any {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    HasGoodFiltration k (tensorGL2 k (nablaWeight k a₁ b₁) (nablaWeight k a₂ b₂)) := by
  let n₁ := (b₁ - a₁).toNat; let n₂ := (b₂ - a₂).toNat
  have hb₁ : a₁ + (n₁ : ℤ) = b₁ := by omega
  have hb₂ : a₂ + (n₂ : ℤ) = b₂ := by omega
  have e₁ : nablaWeight k a₁ b₁ ≅ tensorGL2 k (nabla k n₁) (detPowModule k a₁) := by
    rw [← hb₁]
    exact (Classical.choice (nablaWeight_iso_symPow_det k n₁ a₁)).trans
      (tensorMapIso k (nablaIsoSymPowStd' n₁).symm (Iso.refl _))
  have e₂ : nablaWeight k a₂ b₂ ≅ tensorGL2 k (nabla k n₂) (detPowModule k a₂) := by
    rw [← hb₂]
    exact (Classical.choice (nablaWeight_iso_symPow_det k n₂ a₂)).trans
      (tensorMapIso k (nablaIsoSymPowStd' n₂).symm (Iso.refl _))
  exact hasGoodFiltration_of_iso
    ((tensorMapIso k e₁ e₂).trans
      ((tensorAssocIso k _ _ _).trans
        ((tensorMapIso k (Iso.refl _)
          ((tensorAssocIso k _ _ _).symm.trans
            ((tensorMapIso k (tensorCommIso k _ _) (Iso.refl _)).trans
              (tensorAssocIso k _ _ _)))).trans
          ((tensorAssocIso k _ _ _).symm.trans
            (tensorMapIso k (Iso.refl _) (tensorDetPowIso a₁ a₂))))))
    (hasGoodFiltration_tensor_det_any (hasGoodFiltration_tensor_nabla_any (n₁ + n₂) n₁ n₂ le_rfl) (a₁ + a₂))

/-- Tensor products of good-filtration `GL₂`-modules over **any** field `k` (no `[IsAlgClosed k]`
required) have good filtrations. -/
theorem hasGoodFiltration_tensor_any (k : Type u) [Field k] {V W : GL2Mod k}
    (hV : HasGoodFiltration k V) (hW : HasGoodFiltration k W) :
    HasGoodFiltration k (tensorGL2 k V W) := by
  induction hV generalizing W with
  | zero h => exact .zero (isZero_tensor_right' W h)
  | @nabla V a₁ b₁ h₁ e₁ =>
    have hW_nw : ∀ U, HasGoodFiltration k U → HasGoodFiltration k (tensorGL2 k (nablaWeight k a₁ b₁) U) := by
      intro U hU
      induction hU with
      | zero h => exact .zero (Limits.IsZero.of_iso (isZero_tensor_right' _ h) (tensorCommIso k _ _))
      | nabla a₂ b₂ h₂ e₂ =>
        exact hasGoodFiltration_of_iso (tensorMapIso k (Iso.refl _) e₂)
          (hasGoodFiltration_tensor_nablaWeight_any h₁ h₂)
      | @ext U S hS _ _ e₂ ih₁ ih₃ =>
        exact .ext (tensorRightGL2_exact k (nablaWeight k a₁ b₁) S hS)
          (hasGoodFiltration_of_iso (tensorCommIso k _ _) ih₁)
          (hasGoodFiltration_of_iso (tensorCommIso k _ _) ih₃)
          ((tensorCommIso k _ U).trans (tensorMapIso k e₂ (Iso.refl _)))
    exact hasGoodFiltration_of_iso (tensorMapIso k e₁ (Iso.refl W)) (hW_nw W hW)
  | @ext V S hS _ _ e ih₁ ih₃ =>
    exact .ext (tensorRightGL2_exact k W S hS) (ih₁ hW) (ih₃ hW) (tensorMapIso k e (Iso.refl W))

end GoodFiltrationAny

end RationalGL2
