module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-!
# Helpers for Projective Embeddings over Commutative Noetherian Rings

Helper lemmas split out from `AmpleCommRingGOne.lean` to keep file sizes small.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.DegreeOne

def symCoord (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] (i : ι) :
    _root_.SymmetricAlgebra R (ι → R) :=
  _root_.SymmetricAlgebra.ι R (ι → R) (Pi.single i 1)

lemma symCoord_def (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] (i : ι) :
    symCoord R i = _root_.SymmetricAlgebra.ι R (ι → R) (Pi.single i 1) := rfl

lemma symCoord_mem (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] (i : ι) :
    symCoord R i ∈ homogeneousSubmodule R (ι → R) 1 :=
  ι_mem_homogeneousSubmodule R (ι → R) _

lemma res_c_eq_mul_cr {X : Scheme.{0}} {M : InvertibleSheaf X} {N : ℕ}
    (σ : Fin (N + 1) → Γ(M.obj, ⊤)) (c : ∀ k _ : Fin (N + 1), Γ(X, M.obj.nonvanishingLocus (σ k)))
    (hc : ∀ k l, c k l • M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ k) =
      M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ l))
    {k k' l : Fin (N + 1)} {W : X.Opens}
    (hWk : W ≤ M.obj.nonvanishingLocus (σ k)) (hWk' : W ≤ M.obj.nonvanishingLocus (σ k')) :
    X.presheaf.map (homOfLE hWk).op (c k l) =
      X.presheaf.map (homOfLE hWk).op (c k k') * X.presheaf.map (homOfLE hWk').op (c k' l) := by
  have hW : W ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map W.leTop.op (σ k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hWk
  apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hW
  have hmap (a : Fin (N + 1)) (hWa : W ≤ M.obj.nonvanishingLocus (σ a)) (b : Fin (N + 1)) :
      X.presheaf.map (homOfLE hWa).op (c a b) • M.obj.presheaf.map W.leTop.op (σ a) =
        M.obj.presheaf.map W.leTop.op (σ b) := by
    have h := congrArg (M.obj.presheaf.map (homOfLE hWa).op) (hc a b)
    rw [Scheme.Modules.map_smul, ← M.obj.presheaf.map_comp_apply, ← op_comp,
      ← M.obj.presheaf.map_comp_apply, ← op_comp] at h
    simpa only [Subsingleton.elim (homOfLE hWa ≫ _) W.leTop] using h
  calc X.presheaf.map (homOfLE hWk).op (c k l) • M.obj.presheaf.map W.leTop.op (σ k)
      = M.obj.presheaf.map W.leTop.op (σ l) := hmap k hWk l
    _ = X.presheaf.map (homOfLE hWk').op (c k' l) • M.obj.presheaf.map W.leTop.op (σ k') :=
        (hmap k' hWk' l).symm
    _ = _ := by rw [← hmap k hWk k', smul_smul, mul_comm]

lemma appLE_comp_topIso_inv_cr {X Y : Scheme.{0}} (f : X ⟶ Y) (U : X.Opens) (h : U ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ U h ≫ U.topIso.inv = (U.ι ≫ f).appTop := by
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop, Scheme.Hom.appTop, Scheme.Hom.appLE,
    Category.assoc, Scheme.Opens.topIso_inv]
  congr 1; exact (X.presheaf.map_comp _ _).symm.trans
    (congrArg (X.presheaf.map ∘ Quiver.Hom.op) (Subsingleton.elim _ _))

lemma iso_of_local_bases_cr {X : Scheme.{0}} (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {ι : Type} (V : ι → X.Opens) (hcov : ⨆ k, V k = ⊤) (σ : ι → Γ(M, ⊤)) (s_tw : ι → Γ(N, ⊤))
    (hV_M : ∀ k, M.nonvanishingLocus (σ k) = V k) (hV_N : ∀ k, N.nonvanishingLocus (s_tw k) = V k)
    (c : ∀ k _ : ι, Γ(X, V k))
    (hc : ∀ k l, c k l • M.presheaf.map (V k).leTop.op (σ k) = M.presheaf.map (V k).leTop.op (σ l))
    (htw : ∀ k l, N.presheaf.map (V k).leTop.op (s_tw l) = c k l • N.presheaf.map (V k).leTop.op (s_tw k)) :
    Nonempty (M ≅ N) := by
  let M' : SheafOfModules X.ringCatSheaf := M; let N' : SheafOfModules X.ringCatSheaf := N
  let σk (k : ι) : M'.val.obj (op (V k)) := M.presheaf.map (V k).leTop.op (σ k)
  let sk (k : ι) : N'.val.obj (op (V k)) := N.presheaf.map (V k).leTop.op (s_tw k)
  let eM (k : ι) := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul (σk k) fun W j ↦ by
    change Function.Bijective (fun r : Γ(X, W) ↦ r • M.presheaf.map j.op (M.presheaf.map (V k).leTop.op (σ k)))
    simpa only [← M.presheaf.map_comp_apply, ← op_comp] using
      (Scheme.Modules.le_nonvanishingLocus_iff (σ k) (V k).leTop).mp (hV_M k).ge W j
  let eN (k : ι) := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul (sk k) fun W j ↦ by
    change Function.Bijective (fun r : Γ(X, W) ↦ r • N.presheaf.map j.op (N.presheaf.map (V k).leTop.op (s_tw k)))
    simpa only [← N.presheaf.map_comp_apply, ← op_comp] using
      (Scheme.Modules.le_nonvanishingLocus_iff (s_tw k) (V k).leTop).mp (hV_N k).ge W j
  let ψ_loc (k : ι) : M'.over (V k) ⟶ N'.over (V k) := (eM k).inv ≫ (eN k).hom
  have hψ_app (k : ι) {W : X.Opens} (hWk : W ≤ V k) (r : Γ(X, W)) :
      (ψ_loc k).val.app (op (Over.mk (homOfLE hWk))) (r • M.presheaf.map W.leTop.op (σ k)) =
        r • N.presheaf.map W.leTop.op (s_tw k) := by
    let Y := op (Over.mk (homOfLE hWk))
    have hM : (eM k).hom.val.app Y r = r • M.presheaf.map W.leTop.op (σ k) := by
      rw [TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app]
      change r • M.presheaf.map (homOfLE hWk).op (M.presheaf.map (V k).leTop.op (σ k)) = _
      rw [← M.presheaf.map_comp_apply, ← op_comp]; rfl
    have hN : (eN k).hom.val.app Y r = r • N.presheaf.map W.leTop.op (s_tw k) := by
      rw [TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app]
      change r • N.presheaf.map (homOfLE hWk).op (N.presheaf.map (V k).leTop.op (s_tw k)) = _
      rw [← N.presheaf.map_comp_apply, ← op_comp]; rfl
    have hid := congrArg (fun f : SheafOfModules.unit (X.ringCatSheaf.over (V k)) ⟶ _ ↦
      f.val.app Y (show (SheafOfModules.unit (X.ringCatSheaf.over (V k))).val.obj Y from r))
      (eM k).hom_inv_id
    change (eM k).inv.val.app Y ((eM k).hom.val.app Y r) = r at hid
    rw [← hM]; change (eN k).hom.val.app Y ((eM k).inv.val.app Y ((eM k).hom.val.app Y r)) = _
    rw [hid, hN]
  have hψ_compat : ∀ k k' (W : X.Opens) (hk : W ≤ V k) (hk' : W ≤ V k') (m : M.val.obj (op W)),
      (ψ_loc k).val.app (op (Over.mk (homOfLE hk))) m =
        (ψ_loc k').val.app (op (Over.mk (homOfLE hk'))) m := by
    intro k k' W hk hk' m
    have hWk' : W ≤ M.nonvanishingLocus (M.presheaf.map W.leTop.op (σ k')) := by
      rw [Scheme.Modules.nonvanishingLocus_map, hV_M]; exact le_inf le_rfl hk'
    obtain ⟨r, rfl⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hWk' m; dsimp only
    have h1 := congrArg (M.presheaf.map (homOfLE hk).op) (hc k k')
    have h2 := congrArg (N.presheaf.map (homOfLE hk).op) (htw k k').symm
    rw [Scheme.Modules.map_smul, ← M.presheaf.map_comp_apply, ← op_comp, ← M.presheaf.map_comp_apply,
      ← op_comp, Subsingleton.elim (homOfLE hk ≫ (V k).leTop) W.leTop] at h1
    rw [Scheme.Modules.map_smul, ← N.presheaf.map_comp_apply, ← op_comp, ← N.presheaf.map_comp_apply,
      ← op_comp, Subsingleton.elim (homOfLE hk ≫ (V k).leTop) W.leTop] at h2
    conv_lhs => rw [← h1, smul_smul, hψ_app k hk, ← smul_smul, h2]
    rw [hψ_app k' hk']
  let Ψ : M ⟶ N := SheafOfModules.glueOfOpenCover M' N' V hcov ψ_loc hψ_compat
  have : IsIso Ψ := Scheme.Modules.isIso_of_forall_exists_bijective_smul Ψ fun x ↦ by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
    refine ⟨V k, hk, M.presheaf.map (V k).leTop.op (σ k), fun W j ↦ ?_⟩
    have hΨ_k : Ψ.app (V k) (M.presheaf.map (V k).leTop.op (σ k)) = N.presheaf.map (V k).leTop.op (s_tw k) := by
      have h2 : (ψ_loc k).val.app (op (Over.mk (homOfLE le_rfl))) (σk k) = N.presheaf.map (V k).leTop.op (s_tw k) := by
        dsimp only [σk]; simpa only [one_smul] using hψ_app k le_rfl 1
      exact (SheafOfModules.glueOfOpenCover_app M' N' V hcov ψ_loc hψ_compat k (V k) le_rfl (σk k)).trans h2
    rw [hΨ_k]; change Function.Bijective (fun r : Γ(X, W) ↦ r • N.presheaf.map j.op (N.presheaf.map (V k).leTop.op (s_tw k)))
    simpa only [← N.presheaf.map_comp_apply, ← op_comp] using
      (Scheme.Modules.le_nonvanishingLocus_iff (s_tw k) (V k).leTop).mp (hV_N k).ge W j
  exact ⟨asIso Ψ⟩

end Lib.HilbertModularForms.Silliman.DegreeOne
