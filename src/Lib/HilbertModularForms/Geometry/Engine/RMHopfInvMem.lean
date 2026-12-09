module

public import Lib.HilbertModularForms.Geometry.Engine.RMHopfConv
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section
open TensorProduct
open Algebra.TensorProduct (map lmul' assoc comm lid rid includeLeft includeRight lift)
namespace Lib.HilbertModularForms.Geometry.Engine

lemma antipode_mem_frobeniusInvariant {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) {h : S} (hh : h ∈ rmHopfFrobInvSubalg H p) :
    H.antipode h ∈ rmHopfFrobInvSubalg H p := by
  change rmHopfComulQuot H p (H.antipode h) = H.antipode h ⊗ₜ[k] 1
  have hmap : (map (AlgHom.id k S) (rmHopfFrobQuotMap H p)).comp (map H.antipode H.antipode) =
      (map H.antipode (antipodeQuot H p)).comp (map (AlgHom.id k S) (rmHopfFrobQuotMap H p)) :=
    Algebra.TensorProduct.ext' fun a b ↦ rfl
  have h1 : rmHopfComulQuot H p (H.antipode h) =
      (map H.antipode (antipodeQuot H p)) (rmHopfComulQuot H p h) := by
    simp only [rmHopfComulQuot, AlgHom.comp_apply]
    rw [← AlgHom.comp_apply H.comul H.antipode, comul_antipode]
    exact AlgHom.congr_fun hmap (H.comul h)
  rw [h1, show rmHopfComulQuot H p h = h ⊗ₜ[k] 1 from hh]
  simp

lemma comul_mem_frobeniusInvariant {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) :
    ∃ r : S →ₗ[k] rmHopfFrobInvSubalg H p,
      (∀ h : rmHopfFrobInvSubalg H p, r h.1 = h) ∧
      (∀ h : rmHopfFrobInvSubalg H p,
        map (rmHopfFrobInvSubalg H p).val (rmHopfFrobInvSubalg H p).val
          (TensorProduct.map r r (H.comul h.1)) = H.comul h.1) := by
  let H_inv := rmHopfFrobInvSubalg H p
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl H_inv.toSubmodule
  let pH : S →ₗ[k] H_inv.toSubmodule := H_inv.toSubmodule.projectionOnto W hW
  let pW : S →ₗ[k] W := W.projectionOnto H_inv.toSubmodule hW.symm
  refine ⟨pH, fun h ↦ Subtype.ext (congrArg Subtype.val
    (H_inv.toSubmodule.projectionOnto_apply_left hW ⟨h.1, h.2⟩)), fun h ↦ ?_⟩
  let inc : S →ₗ[k] S ⊗[k] rmHopfFrobQuot H p :=
    (includeLeft (R := k) (A := S) (B := rmHopfFrobQuot H p)).toLinearMap
  let φ : S →ₗ[k] S ⊗[k] rmHopfFrobQuot H p := (rmHopfComulQuot H p).toLinearMap - inc
  have hφ_ker : ∀ s, φ s = 0 ↔ s ∈ H_inv := fun s ↦ by
    simp [φ, inc, sub_eq_zero, H_inv, rmHopfFrobInvSubalg]
  have hφW : Function.Injective (φ.comp W.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact Subtype.ext (Submodule.disjoint_def.mp hW.disjoint w.1 ((hφ_ker w.1).mp hw) w.2)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (φ.comp W.subtype))
  let g := LinearMap.linearProjOfIsCompl Q (φ.comp W.subtype) hφW hQ
  have hgφ : g.comp φ = pW := by
    ext x
    obtain ⟨a, b, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hW x
    have ha : φ a.1 = 0 := (hφ_ker a.1).mpr a.2
    have hb : g (φ b.1) = b := LinearMap.linearProjOfIsCompl_apply_left Q (φ.comp W.subtype) hφW hQ b
    simp [map_add, ha, hb, pW, Submodule.projectionOnto_apply_left]
  have hr_left : (LinearMap.lTensor S φ) (H.comul h.1) = 0 := by
    have h_eq : (map (AlgHom.id k S) (rmHopfComulQuot H p)).comp H.comul =
        (assoc k k k S S (rmHopfFrobQuot H p)).toAlgHom.comp
          ((map H.comul (AlgHom.id k (rmHopfFrobQuot H p))).comp (rmHopfComulQuot H p)) := by
      have hm : map (AlgHom.id k S) (rmHopfComulQuot H p) =
          (map (AlgHom.id k S) (map (AlgHom.id k S) (rmHopfFrobQuotMap H p))).comp
            (map (AlgHom.id k S) H.comul) := Algebra.TensorProduct.ext' fun a b ↦ by simp [rmHopfComulQuot]
      have hm2 : (map (AlgHom.id k S) (map (AlgHom.id k S) (rmHopfFrobQuotMap H p))).comp
          (assoc k k k S S S).toAlgHom =
          (assoc k k k S S (rmHopfFrobQuot H p)).toAlgHom.comp
            (map (AlgHom.id k (S ⊗[k] S)) (rmHopfFrobQuotMap H p)) := by
        apply Algebra.TensorProduct.ext'; intro ab c
        induction ab using TensorProduct.inductionOn <;> simp_all [add_tmul, map_add]
      have hm3 : (map (AlgHom.id k (S ⊗[k] S)) (rmHopfFrobQuotMap H p)).comp
          (map H.comul (AlgHom.id k S)) =
          (map H.comul (AlgHom.id k (rmHopfFrobQuot H p))).comp
            (map (AlgHom.id k S) (rmHopfFrobQuotMap H p)) :=
        Algebra.TensorProduct.ext' fun a b ↦ by simp
      rw [hm, AlgHom.comp_assoc, ← H.coassoc, ← AlgHom.comp_assoc, hm2, AlgHom.comp_assoc,
        ← AlgHom.comp_assoc _ (map H.comul (AlgHom.id k S)), hm3]
      simp only [rmHopfComulQuot, AlgHom.comp_assoc]
    have hl1 := AlgHom.congr_fun h_eq h.1
    simp only [AlgHom.comp_apply] at hl1
    rw [show rmHopfComulQuot H p h.1 = h.1 ⊗ₜ[k] 1 from h.2] at hl1
    have hl2 : (LinearMap.lTensor S inc) (H.comul h.1) =
        (assoc k k k S S (rmHopfFrobQuot H p)).toAlgHom
          ((map H.comul (AlgHom.id k (rmHopfFrobQuot H p))) (h.1 ⊗ₜ[k] 1)) := by
      simp only [Algebra.TensorProduct.map_tmul, map_one]
      generalize H.comul h.1 = u
      induction u using TensorProduct.inductionOn <;>
        simp_all [inc, add_tmul, map_add, Algebra.TensorProduct.assoc_tmul]
    rw [show φ = (rmHopfComulQuot H p).toLinearMap - inc from rfl, LinearMap.lTensor_sub,
      LinearMap.sub_apply]
    change (map (AlgHom.id k S) (rmHopfComulQuot H p)) (H.comul h.1) -
      (LinearMap.lTensor S inc) (H.comul h.1) = 0
    rw [hl1, ← hl2, sub_self]
  have hr_right : (LinearMap.rTensor S φ) (H.comul h.1) = 0 := by
    have hcc : (TensorProduct.comm k S (S ⊗[k] rmHopfFrobQuot H p)).toLinearMap.comp
        ((LinearMap.lTensor S φ).comp (TensorProduct.comm k S S).toLinearMap) =
        (LinearMap.rTensor S φ) := by ext a b; simp
    have hcomm : (TensorProduct.comm k S S).toLinearMap (H.comul h.1) = H.comul h.1 :=
      AlgHom.congr_fun H.cocomm h.1
    rw [← hcc, LinearMap.comp_apply, LinearMap.comp_apply, hcomm, hr_left, map_zero]
  have hid : H_inv.toSubmodule.subtype.comp pH + W.subtype.comp pW = LinearMap.id := by
    ext x
    obtain ⟨a, b, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hW x
    simp [pH, pW, Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right]; rfl
  have h_r : (LinearMap.rTensor S (H_inv.toSubmodule.subtype.comp pH)) (H.comul h.1) =
      H.comul h.1 := by
    have hW0 : (LinearMap.rTensor S pW) (H.comul h.1) = 0 := by
      rw [show pW = g.comp φ from hgφ.symm, LinearMap.rTensor_comp, LinearMap.comp_apply,
        hr_right, map_zero]
    have hW1 : (LinearMap.rTensor S (W.subtype.comp pW)) (H.comul h.1) = 0 := by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hW0, map_zero]
    have hsum := LinearMap.congr_fun (congrArg (LinearMap.rTensor S) hid) (H.comul h.1)
    rw [LinearMap.rTensor_add, LinearMap.rTensor_id, LinearMap.add_apply, LinearMap.id_apply,
      hW1, add_zero] at hsum
    exact hsum
  have h_l : (LinearMap.lTensor S (H_inv.toSubmodule.subtype.comp pH)) (H.comul h.1) =
      H.comul h.1 := by
    have hW0 : (LinearMap.lTensor S pW) (H.comul h.1) = 0 := by
      rw [show pW = g.comp φ from hgφ.symm, LinearMap.lTensor_comp, LinearMap.comp_apply,
        hr_left, map_zero]
    have hW1 : (LinearMap.lTensor S (W.subtype.comp pW)) (H.comul h.1) = 0 := by
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hW0, map_zero]
    have hsum := LinearMap.congr_fun (congrArg (LinearMap.lTensor S) hid) (H.comul h.1)
    rw [LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.add_apply, LinearMap.id_apply,
      hW1, add_zero] at hsum
    exact hsum
  have hcomp : (TensorProduct.map H_inv.toSubmodule.subtype H_inv.toSubmodule.subtype).comp
      (TensorProduct.map pH pH) =
      (LinearMap.lTensor S (H_inv.toSubmodule.subtype.comp pH)).comp
        (LinearMap.rTensor S (H_inv.toSubmodule.subtype.comp pH)) := by
    ext a b; rfl
  change ((TensorProduct.map H_inv.toSubmodule.subtype H_inv.toSubmodule.subtype).comp
    (TensorProduct.map pH pH)) (H.comul h.1) = H.comul h.1
  rw [hcomp, LinearMap.comp_apply, h_r, h_l]


end Lib.HilbertModularForms.Geometry.Engine
