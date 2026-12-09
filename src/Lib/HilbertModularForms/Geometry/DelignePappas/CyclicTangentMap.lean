module

public import Lib.HilbertModularForms.Geometry.DelignePappas.DualNumberTangentLift
public import Lib.HilbertModularForms.Geometry.DelignePappas.FrobeniusEquivariantBound
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Kodaira–Spencer Tangent Injection and Kähler Differential Dimension Identity

Constructs the injective `L`-linear tangent map
`Derivation (ZMod p) S L →ₗ[L] equivariantMaps g N hstab` on an affine neighborhood of a point of
`DPLocalModelSpecialFiber F p`, and identifies `dim_K (K ⊗[S] Ω[S/k]) = dim_L (Derivation k S L)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

theorem finrank_derivation_le_equivariantMaps
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {L S : Type} [Field L] [Algebra (ZMod p) L] [CommRing S] [Algebra (ZMod p) S]
    [Algebra.FiniteType (ZMod p) S]
    (φL : S →ₐ[ZMod p] L)
    (v : Spec (.of S) ⟶ DPLocalModelSpecialFiber F p)
    (hv : v ≫ DPLocalModelSpecialFiberToSpec F p =
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) S)))
    (hv_mono : Mono v)
    (N : Module.Grassmannian L
      (L ⊗[ZMod p] ((ZMod p ⊗[ℤ] 𝓞 F) × Module.Dual (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F)))
      (Module.finrank ℚ F))
    (hN : Spec.map (CommRingCat.ofHom (φL : S →+* L)) ≫ v ≫
        (dpLocalModelIdeal (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)).subschemeι =
      Module.Grassmannian.toSchemeHom N)
    (hstab : ∀ a : ZMod p ⊗[ℤ] 𝓞 F, N.toSubmodule ∈ Module.End.invtSubmodule
      ((algActionEnd (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) a).baseChange L)) :
    letI : Algebra S L := φL.toRingHom.toAlgebra
    Module.finrank L (Derivation (ZMod p) S L) ≤
      Module.finrank L (equivariantMaps (Module.finrank ℚ F) N hstab) := by
  let _ : Algebra S L := φL.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) S L := .of_algebraMap_eq fun r ↦ (φL.commutes r).symm
  let k := ZMod p
  let A₀ := k ⊗[ℤ] 𝓞 F
  let V₀ := A₀ × Module.Dual k A₀
  let g := Module.finrank ℚ F
  let M := L ⊗[k] V₀
  let ι : DPLocalModelSpecialFiber F p ⟶ Module.Grassmannian.scheme k V₀ g :=
    (dpLocalModelIdeal k A₀ g).subschemeι
  have hcomp_eq {B : Type} [CommRing B] [Algebra k B] (χ : S →ₐ[k] B) :
      (Spec.map (CommRingCat.ofHom (χ : S →+* B)) ≫ v ≫ ι) ≫
        Module.Grassmannian.toSpec k V₀ g =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    have hf₀ : ι ≫ Module.Grassmannian.toSpec k V₀ g = DPLocalModelSpecialFiberToSpec F p := rfl
    rw [Category.assoc, Category.assoc, hf₀, hv, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) χ.comp_algebraMap
  let ptOf {B : Type} [CommRing B] [Algebra k B] (χ : S →ₐ[k] B) :
      Module.Grassmannian B (B ⊗[k] V₀) g :=
    (Module.Grassmannian.schemeHomEquiv k V₀ g B).symm
      ⟨Spec.map (CommRingCat.ofHom (χ : S →+* B)) ≫ v ≫ ι, hcomp_eq χ⟩
  have hptOf_hom {B : Type} [CommRing B] [Algebra k B] (χ : S →ₐ[k] B) :
      Module.Grassmannian.toSchemeHom (ptOf χ) =
        Spec.map (CommRingCat.ofHom (χ : S →+* B)) ≫ v ≫ ι :=
    Module.Grassmannian.toSchemeHom_schemeHomEquiv_symm_apply _
  have hptOf_map {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
      (f : B →ₐ[k] C) (χ : S →ₐ[k] B) :
      Module.Grassmannian.map f (ptOf χ) = ptOf (f.comp χ) := by
    apply Module.Grassmannian.toSchemeHom_injective
    rw [Module.Grassmannian.toSchemeHom_map, hptOf_hom, hptOf_hom, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hpt_L : ptOf φL = N := by
    apply Module.Grassmannian.toSchemeHom_injective; rw [hptOf_hom, hN]
  have hfst_algOfDer (D : Derivation k S L) : (fstD k L).comp (algHomOfDer D) = φL := by
    ext s; simp [fstD, algHomOfDer]; rfl
  have hinl_comp : ((inlD k L).comp φL : S →ₐ[k] DualNumber L) = algHomOfDer 0 := by
    refine AlgHom.ext fun s ↦ TrivSqZeroExt.ext ?_ ?_
    · change (inlD k L (φL s)).fst =
        (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((0 : Derivation k S L) s)).fst
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]; rfl
    · change (inlD k L (φL s)).snd =
        (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((0 : Derivation k S L) s)).snd
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]; rfl
  have hND_stab (D : Derivation k S L) (a : A₀) :
      (ptOf (algHomOfDer D)).toSubmodule ∈
        Module.End.invtSubmodule ((algActionEnd k A₀ a).baseChange (DualNumber L)) := by
    have hker : dpLocalModelIdeal k A₀ g ≤
        (Module.Grassmannian.toSchemeHom (ptOf (algHomOfDer D))).ker := by
      rw [hptOf_hom]
      exact (Scheme.IdealSheafData.ker_subschemeι _).ge.trans
        ((Scheme.Hom.le_ker_comp _ _).trans (Scheme.Hom.le_ker_comp _ _))
    exact ((dpLocalModelIdeal_le_ker_iff (ptOf (algHomOfDer D))).mp hker).2 a
  have hfst_pt (D : Derivation k S L) :
      Module.Grassmannian.map (fstD k L) (ptOf (algHomOfDer D)) = N := by
    rw [hptOf_map, hfst_algOfDer, hpt_L]
  have h_lift (D : Derivation k S L) (n : N.toSubmodule) :
      ∃ u : M, inlM k L V₀ n.val + inrM k L V₀ u ∈ (ptOf (algHomOfDer D)).toSubmodule := by
    obtain ⟨x, hx, hfx⟩ := grassmannian_surj_lift (fstD k L) (inlD k L) (fun _ ↦ rfl) N
      (ptOf (algHomOfDer D)) (hfst_pt D) n.val n.property
    refine ⟨sndM k L V₀ x, ?_⟩
    rw [← hfx]
    change inlM k L V₀ (fstM k L V₀ x) + inrM k L V₀ (sndM k L V₀ x) ∈ _
    rwa [dualNumber_decomp]
  have h_tang_wd (D : Derivation k S L) {n₁ n₂ : M} {u₁ u₂ : M} (hn : n₁ = n₂)
      (h₁ : inlM k L V₀ n₁ + inrM k L V₀ u₁ ∈ (ptOf (algHomOfDer D)).toSubmodule)
      (h₂ : inlM k L V₀ n₂ + inrM k L V₀ u₂ ∈ (ptOf (algHomOfDer D)).toSubmodule) :
      Submodule.Quotient.mk (p := N.toSubmodule) u₁ = Submodule.Quotient.mk u₂ := by
    rw [Submodule.Quotient.eq]
    apply inrM_mem_of_dualNumber_lift N (ptOf (algHomOfDer D)) (hfst_pt D)
    have hsub := (ptOf (algHomOfDer D)).toSubmodule.sub_mem h₁ h₂
    have heq : inrM k L V₀ (u₁ - u₂) =
        (inlM k L V₀ n₁ + inrM k L V₀ u₁) - (inlM k L V₀ n₂ + inrM k L V₀ u₂) := by
      subst hn; rw [map_sub]; abel
    rw [heq]; exact hsub
  let tangOf (D : Derivation k S L) : equivariantMaps g N hstab := by
    refine ⟨{
      toFun n := Submodule.Quotient.mk (h_lift D n).choose
      map_add' n₁ n₂ := by
        refine h_tang_wd D (n₁ := (n₁ + n₂).val) (n₂ := n₁.val + n₂.val) rfl
          (h_lift D (n₁ + n₂)).choose_spec ?_
        have hadd : inlM k L V₀ (n₁.val + n₂.val) +
              inrM k L V₀ ((h_lift D n₁).choose + (h_lift D n₂).choose) =
            (inlM k L V₀ n₁.val + inrM k L V₀ (h_lift D n₁).choose) +
              (inlM k L V₀ n₂.val + inrM k L V₀ (h_lift D n₂).choose) := by
          rw [map_add, map_add, add_add_add_comm]
        rw [hadd]
        exact (ptOf (algHomOfDer D)).toSubmodule.add_mem
          (h_lift D n₁).choose_spec (h_lift D n₂).choose_spec
      map_smul' c n := by
        refine h_tang_wd D (n₁ := (c • n).val) (n₂ := c • n.val) rfl
          (h_lift D (c • n)).choose_spec ?_
        have hsm : inlM k L V₀ (c • n.val) + inrM k L V₀ (c • (h_lift D n).choose) =
            inlD k L c • (inlM k L V₀ n.val + inrM k L V₀ (h_lift D n).choose) := by
          rw [smul_add, inlD_smul_inlM, inlD_smul_inrM]
        change inlM k L V₀ (c • n.val) + inrM k L V₀ (c • (h_lift D n).choose) ∈
          (ptOf (algHomOfDer D)).toSubmodule
        rw [hsm]
        exact (ptOf (algHomOfDer D)).toSubmodule.smul_mem (inlD k L c) (h_lift D n).choose_spec },
      fun a n ↦ ?_⟩
    change Submodule.Quotient.mk (h_lift D ⟨_, hstab a n.property⟩).choose =
      Submodule.Quotient.mk ((algActionEnd k A₀ a).baseChange L (h_lift D n).choose)
    refine h_tang_wd D rfl (h_lift D _).choose_spec ?_
    have heq : inlM k L V₀ ((algActionEnd k A₀ a).baseChange L n.val) +
          inrM k L V₀ ((algActionEnd k A₀ a).baseChange L (h_lift D n).choose) =
        (algActionEnd k A₀ a).baseChange (DualNumber L)
          (inlM k L V₀ n.val + inrM k L V₀ (h_lift D n).choose) := by
      rw [map_add, baseChange_inlM, baseChange_inrM]
    rw [heq]; exact hND_stab D a (h_lift D n).choose_spec
  let tangMap : Derivation k S L →ₗ[L] equivariantMaps g N hstab :=
    { toFun := tangOf
      map_add' D₁ D₂ := by
        ext1
        refine LinearMap.ext fun n ↦ ?_
        let algPair : S →ₐ[k] TrivSqZeroExt L (L × L) :=
          { toFun s := TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)
            map_one' := TrivSqZeroExt.ext
              (by rw [tsze_fst, TrivSqZeroExt.fst_one, map_one])
              (Prod.ext
                (by rw [tsze_snd, TrivSqZeroExt.snd_one, D₁.map_one_eq_zero]; rfl)
                (by rw [tsze_snd, TrivSqZeroExt.snd_one, D₂.map_one_eq_zero]; rfl))
            map_mul' a b := by
              have h1 : D₁ (a * b) = φL a * D₁ b + φL b * D₁ a := by rw [D₁.leibniz]; rfl
              have h2 : D₂ (a * b) = φL a * D₂ b + φL b * D₂ a := by rw [D₂.leibniz]; rfl
              refine TrivSqZeroExt.ext
                (by rw [tsze_fst, TrivSqZeroExt.fst_mul, tsze_fst, tsze_fst, map_mul])
                (Prod.ext ?_ ?_)
              · rw [tsze_snd, TrivSqZeroExt.snd_mul, tsze_fst, tsze_fst, tsze_snd, tsze_snd]
                change D₁ (a * b) = φL a • D₁ b + MulOpposite.op (φL b) • D₁ a
                rw [smul_eq_mul, op_smul_eq_mul, h1]; ring
              · rw [tsze_snd, TrivSqZeroExt.snd_mul, tsze_fst, tsze_fst, tsze_snd, tsze_snd]
                change D₂ (a * b) = φL a • D₂ b + MulOpposite.op (φL b) • D₂ a
                rw [smul_eq_mul, op_smul_eq_mul, h2]; ring
            map_zero' := TrivSqZeroExt.ext
              (by rw [tsze_fst, TrivSqZeroExt.fst_zero, map_zero])
              (Prod.ext
                (by rw [tsze_snd, TrivSqZeroExt.snd_zero]; change D₁ 0 = 0; rw [map_zero])
                (by rw [tsze_snd, TrivSqZeroExt.snd_zero]; change D₂ 0 = 0; rw [map_zero]))
            map_add' a b := TrivSqZeroExt.ext
              (by rw [tsze_fst, TrivSqZeroExt.fst_add, tsze_fst, tsze_fst, map_add])
              (Prod.ext
                (by rw [tsze_snd, TrivSqZeroExt.snd_add, tsze_snd, tsze_snd]; change D₁ (a + b) = D₁ a + D₁ b; rw [map_add])
                (by rw [tsze_snd, TrivSqZeroExt.snd_add, tsze_snd, tsze_snd]; change D₂ (a + b) = D₂ a + D₂ b; rw [map_add]))
            commutes' r := by
              rw [IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L (L × L))]
              refine TrivSqZeroExt.ext
                (by rw [tsze_fst, φL.commutes]; change _ = (TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L (L × L)).fst; rw [TrivSqZeroExt.fst_inl])
                (Prod.ext
                  (by rw [tsze_snd]; change D₁ (algebraMap k S r) = (TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L (L × L)).snd.1; rw [TrivSqZeroExt.snd_inl, D₁.map_algebraMap]; rfl)
                  (by rw [tsze_snd]; change D₂ (algebraMap k S r) = (TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L (L × L)).snd.2; rw [TrivSqZeroExt.snd_inl, D₂.map_algebraMap]; rfl)) }
        have hfp : (fstP k L).comp algPair = φL := by
          ext s; change (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst = φL s
          rw [tsze_fst]
        have hp1 : (proj₁D k L).comp algPair = algHomOfDer D₁ :=
          AlgHom.ext fun s ↦ TrivSqZeroExt.ext
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.1).fst = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s)).fst; simp only [tsze_fst])
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.1).snd = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s)).snd; simp only [tsze_snd])
        have hp2 : (proj₂D k L).comp algPair = algHomOfDer D₂ :=
          AlgHom.ext fun s ↦ TrivSqZeroExt.ext
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.2).fst = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₂ s)).fst; simp only [tsze_fst])
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.2).snd = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₂ s)).snd; simp only [tsze_snd])
        have hpa : (projAddD k L).comp algPair = algHomOfDer (D₁ + D₂) :=
          AlgHom.ext fun s ↦ TrivSqZeroExt.ext
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr ((TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.1 + (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.2)).fst = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((D₁ + D₂) s)).fst; simp only [tsze_fst])
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).fst + TrivSqZeroExt.inr ((TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.1 + (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D₁ s, D₂ s)).snd.2)).snd = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((D₁ + D₂) s)).snd; simp only [tsze_snd]; rfl)
        have hNP : Module.Grassmannian.map (fstP k L) (ptOf algPair) = N := by
          rw [hptOf_map, hfp, hpt_L]
        obtain ⟨z, hz, hfz⟩ := grassmannian_surj_lift (fstP k L) (inlP k L) (fun _ ↦ rfl) N
          (ptOf algPair) hNP n.val n.property
        obtain ⟨d1, d2, da⟩ := proj_decomp z
        rw [hfz] at d1 d2 da
        have hm1 : inlM k L V₀ n.val + inrM k L V₀ ((sndP₁L k L).rTensor V₀ z) ∈
            (ptOf (algHomOfDer D₁)).toSubmodule := by
          rw [← d1, ← hp1, ← hptOf_map]; exact Module.Grassmannian.rTensor_mem_map (proj₁D k L) hz
        have hm2 : inlM k L V₀ n.val + inrM k L V₀ ((sndP₂L k L).rTensor V₀ z) ∈
            (ptOf (algHomOfDer D₂)).toSubmodule := by
          rw [← d2, ← hp2, ← hptOf_map]; exact Module.Grassmannian.rTensor_mem_map (proj₂D k L) hz
        have hma : inlM k L V₀ n.val +
              inrM k L V₀ ((sndP₁L k L).rTensor V₀ z + (sndP₂L k L).rTensor V₀ z) ∈
            (ptOf (algHomOfDer (D₁ + D₂))).toSubmodule := by
          rw [← da, ← hpa, ← hptOf_map]
          exact Module.Grassmannian.rTensor_mem_map (projAddD k L) hz
        have e1 := h_tang_wd D₁ rfl (h_lift D₁ n).choose_spec hm1
        have e2 := h_tang_wd D₂ rfl (h_lift D₂ n).choose_spec hm2
        have ea := h_tang_wd (D₁ + D₂) rfl (h_lift (D₁ + D₂) n).choose_spec hma
        change Submodule.Quotient.mk (p := N.toSubmodule) (h_lift (D₁ + D₂) n).choose =
          Submodule.Quotient.mk (p := N.toSubmodule) (h_lift D₁ n).choose +
            Submodule.Quotient.mk (p := N.toSubmodule) (h_lift D₂ n).choose
        rw [ea, Submodule.Quotient.mk_add, ← e1, ← e2]
      map_smul' c D := by
        ext1
        refine LinearMap.ext fun n ↦ ?_
        have hsc : (scaleD k L c).comp (algHomOfDer D) = algHomOfDer (c • D) :=
          AlgHom.ext fun s ↦ TrivSqZeroExt.ext
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D s)).fst + TrivSqZeroExt.inr (c * (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D s)).snd)).fst = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((c • D) s)).fst; simp only [tsze_fst])
            (by change (TrivSqZeroExt.inl (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D s)).fst + TrivSqZeroExt.inr (c * (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr (D s)).snd)).snd = (TrivSqZeroExt.inl (φL s) + TrivSqZeroExt.inr ((c • D) s)).snd; simp only [tsze_snd]; rfl)
        have hmem : (scaleD k L c).toLinearMap.rTensor V₀
              (inlM k L V₀ n.val + inrM k L V₀ (h_lift D n).choose) ∈
            (ptOf (algHomOfDer (c • D))).toSubmodule := by
          rw [← hsc, ← hptOf_map]
          exact Module.Grassmannian.rTensor_mem_map (scaleD k L c) (h_lift D n).choose_spec
        have hact_sc : (scaleD k L c).toLinearMap.rTensor V₀
              (inlM k L V₀ n.val + inrM k L V₀ (h_lift D n).choose) =
            inlM k L V₀ n.val + inrM k L V₀ (c • (h_lift D n).choose) := by
          have hs1 (m : M) : (scaleD k L c).toLinearMap.rTensor V₀ (inlM k L V₀ m) = inlM k L V₀ m := by
            induction m using TensorProduct.inductionOn with
            | tmul l v => change (TrivSqZeroExt.inl l + TrivSqZeroExt.inr (c * 0)) ⊗ₜ[k] v = TrivSqZeroExt.inl l ⊗ₜ[k] v; simp
            | add _ _ hu hv => simp [map_add, hu, hv]
          have hs2 (m : M) : (scaleD k L c).toLinearMap.rTensor V₀ (inrM k L V₀ m) = inrM k L V₀ (c • m) := by
            induction m using TensorProduct.inductionOn with
            | tmul l v => change (TrivSqZeroExt.inl (0 : L) + TrivSqZeroExt.inr (c * l)) ⊗ₜ[k] v = TrivSqZeroExt.inr (c * l) ⊗ₜ[k] v; simp
            | add _ _ hu hv => simp [map_add, smul_add, hu, hv]
          rw [map_add, hs1, hs2]
        rw [hact_sc] at hmem
        have ec := h_tang_wd (c • D) rfl (h_lift (c • D) n).choose_spec hmem
        change Submodule.Quotient.mk (p := N.toSubmodule) (h_lift (c • D) n).choose =
          c • Submodule.Quotient.mk (p := N.toSubmodule) (h_lift D n).choose
        rw [ec, Submodule.Quotient.mk_smul] }
  have hinj : Function.Injective tangMap := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    have hle : (Module.Grassmannian.map (inlD k L) N).toSubmodule ≤
        (ptOf (algHomOfDer D)).toSubmodule := by
      rw [Module.Grassmannian.map_toSubmodule_eq_span, Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : Submodule.Quotient.mk (p := N.toSubmodule) (h_lift D ⟨n, hn⟩).choose = 0 :=
        congrArg (fun f ↦ f.val ⟨n, hn⟩) hD
      have hu_mem : (h_lift D ⟨n, hn⟩).choose ∈ N.toSubmodule := by
        rw [← Submodule.Quotient.mk_eq_zero]; exact hn0
      obtain ⟨v', hv'⟩ := h_lift D ⟨(h_lift D ⟨n, hn⟩).choose, hu_mem⟩
      have h_inr : inrM k L V₀ (h_lift D ⟨n, hn⟩).choose ∈ (ptOf (algHomOfDer D)).toSubmodule := by
        have hsm := (ptOf (algHomOfDer D)).toSubmodule.smul_mem (DualNumber.eps : DualNumber L) hv'
        have heq : inrM k L V₀ (h_lift D ⟨n, hn⟩).choose =
            (DualNumber.eps : DualNumber L) •
              (inlM k L V₀ (h_lift D ⟨n, hn⟩).choose + inrM k L V₀ v') := by
          rw [smul_add, eps_smul_inlM, eps_smul_inrM, add_zero]
        rw [heq]; exact hsm
      have h_sub := (ptOf (algHomOfDer D)).toSubmodule.sub_mem (h_lift D ⟨n, hn⟩).choose_spec h_inr
      rw [add_sub_cancel_right] at h_sub; exact h_sub
    have heq_pt : Module.Grassmannian.map (inlD k L) N = ptOf (algHomOfDer D) :=
      Module.Grassmannian.eq_of_le hle
    have heq0 : ptOf (algHomOfDer 0) = ptOf (algHomOfDer D) := by
      rw [← hinl_comp, ← hptOf_map, hpt_L, heq_pt]
    have hscheme : (Spec.map (CommRingCat.ofHom ((algHomOfDer 0 : S →ₐ[k] DualNumber L) : S →+* DualNumber L)) ≫ v) ≫ ι =
        (Spec.map (CommRingCat.ofHom ((algHomOfDer D : S →ₐ[k] DualNumber L) : S →+* DualNumber L)) ≫ v) ≫ ι := by
      rw [Category.assoc, Category.assoc, ← hptOf_hom, ← hptOf_hom, heq0]
    have : IsClosedImmersion (dpLocalModelIdeal k A₀ g).subschemeι := inferInstance
    have : Mono ι := inferInstanceAs (Mono (dpLocalModelIdeal k A₀ g).subschemeι)
    have hspec : Spec.map (CommRingCat.ofHom ((algHomOfDer 0 : S →ₐ[k] DualNumber L) : S →+* DualNumber L)) =
        Spec.map (CommRingCat.ofHom ((algHomOfDer D : S →ₐ[k] DualNumber L) : S →+* DualNumber L)) :=
      (cancel_mono v).mp ((cancel_mono ι).mp hscheme)
    have hring := congrArg CommRingCat.Hom.hom (Opposite.op_injective (Scheme.Spec.map_injective hspec))
    ext s
    have hs := congrArg (fun f : S →+* DualNumber L ↦ (f s).snd) hring
    simpa [algHomOfDer, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr] using hs.symm
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem finrank_tensor_kaehler_eq_derivation {k S K L : Type} [CommRing k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] [Field K] [Algebra k K] [Field L] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L]
    (φK : S →ₐ[k] K) (φL : S →ₐ[k] L)
    (hφL : φL.toRingHom = (algebraMap K L).comp φK.toRingHom) :
    letI := φK.toRingHom.toAlgebra
    letI := φL.toRingHom.toAlgebra
    Module.finrank K (K ⊗[S] Ω[S⁄k]) = Module.finrank L (Derivation k S L) := by
  let _ : Algebra S K := φK.toRingHom.toAlgebra
  let _ : Algebra S L := φL.toRingHom.toAlgebra
  have : IsScalarTower S K L := IsScalarTower.of_algebraMap_eq fun s ↦ by
    change φL s = algebraMap K L (φK s)
    exact congrArg (fun f : S →+* L ↦ f s) hφL
  have : Module.Finite S Ω[S⁄k] := inferInstance
  have : Module.Finite L (L ⊗[S] Ω[S⁄k]) := inferInstance
  let eBC : (L ⊗[K] (K ⊗[S] Ω[S⁄k])) ≃ₗ[L] (L ⊗[S] Ω[S⁄k]) :=
    AlgebraTensorModule.cancelBaseChange S K L L Ω[S⁄k]
  let eDual : Module.Dual L (L ⊗[S] Ω[S⁄k]) ≃ₗ[L] (Ω[S⁄k] →ₗ[S] L) :=
    { toFun f :=
        { toFun w := f ((1 : L) ⊗ₜ[S] w)
          map_add' x y := by rw [TensorProduct.tmul_add, map_add]
          map_smul' s x := by
            change f ((1 : L) ⊗ₜ[S] (s • x)) = s • f ((1 : L) ⊗ₜ[S] x)
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
              ← mul_one (algebraMap S L s), ← smul_eq_mul, ← TensorProduct.smul_tmul', f.map_smul]; rfl }
      invFun g := AlgebraTensorModule.lift
        { toFun l := l • g
          map_add' x y := LinearMap.ext fun w ↦ by simp [add_smul]
          map_smul' c x := LinearMap.ext fun w ↦ by simp [smul_smul] }
      left_inv f := LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul l w =>
          change AlgebraTensorModule.lift _ (l ⊗ₜ[S] w) = f (l ⊗ₜ[S] w)
          rw [AlgebraTensorModule.lift_tmul]
          have hl : l ⊗ₜ[S] w = l • ((1 : L) ⊗ₜ[S] w) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hl, map_smul]; rfl
        | add _ _ hx hy => simp only [map_add, hx, hy]
      right_inv g := LinearMap.ext fun w ↦ by simp
      map_add' _ _ := LinearMap.ext fun w ↦ by simp
      map_smul' _ _ := LinearMap.ext fun w ↦ by simp }
  let eDer : (Ω[S⁄k] →ₗ[S] L) ≃ₗ[L] Derivation k S L :=
    { toEquiv := (KaehlerDifferential.linearMapEquivDerivation (R := k) (S := S) (M := L)).toEquiv
      map_add' x y :=
        (KaehlerDifferential.linearMapEquivDerivation (R := k) (S := S) (M := L)).map_add x y
      map_smul' c x := rfl }
  classical
  let b := Module.Basis.ofVectorSpace K (K ⊗[S] Ω[S⁄k])
  have hfin_LK : Module.finrank K (K ⊗[S] Ω[S⁄k]) =
      Module.finrank L (L ⊗[K] (K ⊗[S] Ω[S⁄k])) := by
    let bL := Algebra.TensorProduct.basis L b
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bL]
  calc Module.finrank K (K ⊗[S] Ω[S⁄k])
      = Module.finrank L (L ⊗[K] (K ⊗[S] Ω[S⁄k])) := hfin_LK
    _ = Module.finrank L (L ⊗[S] Ω[S⁄k]) := eBC.finrank_eq
    _ = Module.finrank L (Module.Dual L (L ⊗[S] Ω[S⁄k])) := (Subspace.dual_finrank_eq).symm
    _ = Module.finrank L (Derivation k S L) := (eDual.trans eDer).finrank_eq

end Lib.HilbertModularForms.Geometry.DelignePappas
