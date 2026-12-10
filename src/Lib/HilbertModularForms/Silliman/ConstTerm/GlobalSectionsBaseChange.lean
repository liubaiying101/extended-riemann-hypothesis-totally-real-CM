module

public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Global Sections of Finite Free Base Change

For any scheme `Y` over `Spec O` (`s : Y ⟶ Spec (.of O)`) and any finite free `O`-algebra `R'`,
glues the affine base-change isomorphism `bijective_pullbackTensorHom_of_isAffineOpen` over the
cover of `Y` by affine opens (without quasi-compactness or separatedness) to obtain:

1. `bijective_pullbackTensorHom_top`: `pullbackTensorHom s R' ⊤ : Γ(Y, ⊤) ⊗[O] R' →ₐ[O] Γ(Y', ⊤)`
   is bijective.
2. `pullbackGlobalSectionsEquiv`: `Γ(Y, ⊤) ⊗[O] R' ≃ₐ[O] Γ(Y', ⊤)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section GlobalSections

variable {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
  [Module.Finite O R'] [Module.Free O R'] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

/-- For any open `W` of `Y`, the affine opens contained in `W` cover `W`. -/
private theorem le_iSup_affineOpens_le (W : Y.Opens) :
    W ≤ ⨆ (c : {a : Y.affineOpens // a.1 ≤ W}), c.1.1 := by
  intro y hy
  obtain ⟨U, hU, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset hy
  exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hyU⟩

/-- For any finite free `O`-algebra `R'` and any scheme `Y` over `Spec O`,
`pullbackTensorHom s R' ⊤ : Γ(Y, ⊤) ⊗[O] R' →ₐ[O] Γ(Y', p ⁻¹ᵁ ⊤)` is bijective. -/
theorem bijective_pullbackTensorHom_top :
    letI := openAlgebraO s ⊤
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ ⊤)
    Function.Bijective (pullbackTensorHom s R' ⊤) := by
  classical
  let _ := openAlgebraO s ⊤
  let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ ⊤)
  rcases subsingleton_or_nontrivial O with hsub | hnt
  · have : Subsingleton R' := Module.subsingleton O R'
    have : Subsingleton Γ(Y, ⊤) := Module.subsingleton O Γ(Y, ⊤)
    have : Subsingleton Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ ⊤) :=
      Module.subsingleton O Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ ⊤)
    have : Subsingleton (Γ(Y, ⊤) ⊗[O] R') := inferInstance
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  let ι := Module.Free.ChooseBasisIndex O R'
  let b : Module.Basis ι O R' := Module.Free.chooseBasis O R'
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let coord (U : Y.Opens) : (ι → Γ(Y, U)) ≃ (letI := openAlgebraO s U; Γ(Y, U) ⊗[O] R') :=
    letI := openAlgebraO s U
    (Algebra.TensorProduct.basis Γ(Y, U) b).equivFun.symm.toEquiv
  have hcoord (U : Y.Opens) (f : ι → Γ(Y, U)) :
      letI := openAlgebraO s U
      coord U f = ∑ i : ι, f i ⊗ₜ[O] b i := by
    let _ := openAlgebraO s U
    change (Algebra.TensorProduct.basis Γ(Y, U) b).equivFun.symm (Equiv.refl _ f) = _
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.refl_apply, Algebra.TensorProduct.basis_apply]
    change f i • ((1 : Γ(Y, U)) ⊗ₜ[O] b i) = f i ⊗ₜ[O] b i
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let Ψ (U : Y.Opens) (f : ι → Γ(Y, U)) : Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ U) :=
    letI := openAlgebraO s U
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    pullbackTensorHom s R' U (coord U f)
  let preLE {U W : Y.Opens} (hUW : U ≤ W) : bcFst s R' ⁻¹ᵁ U ⟶ bcFst s R' ⁻¹ᵁ W :=
    homOfLE (Set.preimage_mono hUW : bcFst s R' ⁻¹ᵁ U ≤ bcFst s R' ⁻¹ᵁ W)
  have hΨ_res {U W : Y.Opens} (hUW : U ≤ W) (f : ι → Γ(Y, W)) :
      (bcScheme s R').presheaf.map (preLE hUW).op (Ψ W f) =
        Ψ U (fun i ↦ Y.presheaf.map (homOfLE hUW).op (f i)) := by
    let _ := openAlgebraO s W; let _ := openAlgebraO s U
    let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ W); let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    have h := pullbackTensorHom_res s R' hUW (coord W f)
    refine h.trans ?_
    change pullbackTensorHom s R' U _ = pullbackTensorHom s R' U (coord U _)
    congr 1
    rw [hcoord W, hcoord U, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  have hΨ_bij {U : Y.Opens} (hU : IsAffineOpen U) : Function.Bijective (Ψ U) :=
    (bijective_pullbackTensorHom_of_isAffineOpen (R' := R') s hU).comp (coord U).bijective
  have hcoverY : (⊤ : Y.Opens) ≤ ⨆ a : Y.affineOpens, a.1 := by
    intro y _
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by simp)
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
  have hcoverY' : (bcFst s R' ⁻¹ᵁ ⊤ : (bcScheme s R').Opens) ≤
      ⨆ a : Y.affineOpens, bcFst s R' ⁻¹ᵁ a.1 := by
    intro y' _
    obtain ⟨U, hU, hyU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (bcFst s R').base y') (by simp)
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
  have hΨ_top : Function.Bijective (Ψ ⊤) := by
    refine ⟨?_, ?_⟩
    · intro f g hfg
      funext i
      refine Y.sheaf.eq_of_locally_eq' (fun a : Y.affineOpens ↦ a.1) ⊤
        (fun a ↦ homOfLE le_top) hcoverY (f i) (g i) fun a ↦ ?_
      have hres := congrArg ((bcScheme s R').presheaf.map (preLE (le_top (a := a.1))).op) hfg
      rw [hΨ_res, hΨ_res] at hres
      exact congrFun ((hΨ_bij a.2).1 hres) i
    · intro s'
      have hloc (a : Y.affineOpens) : ∃ fa : ι → Γ(Y, a.1),
          Ψ a.1 fa = (bcScheme s R').presheaf.map (preLE (le_top (a := a.1))).op s' :=
        (hΨ_bij a.2).2 _
      choose fa hfa using hloc
      have hcompat (i : ι) : TopCat.Presheaf.IsCompatible Y.presheaf
          (fun a : Y.affineOpens ↦ a.1) (fun a ↦ fa a i) := by
        intro a b
        refine Y.sheaf.eq_of_locally_eq'
          (fun c : {d : Y.affineOpens // d.1 ≤ a.1 ⊓ b.1} ↦ c.1.1) (a.1 ⊓ b.1)
          (fun c ↦ homOfLE c.2) (le_iSup_affineOpens_le (a.1 ⊓ b.1)) _ _ fun c ↦ ?_
        have hca : c.1.1 ≤ a.1 := c.2.trans inf_le_left
        have hcb : c.1.1 ≤ b.1 := c.2.trans inf_le_right
        have heq_a : Ψ c.1.1 (fun j ↦ Y.presheaf.map (homOfLE hca).op (fa a j)) =
            (bcScheme s R').presheaf.map (preLE (le_top (a := c.1.1))).op s' := by
          rw [← hΨ_res hca, hfa a]
          change ((bcScheme s R').presheaf.map (preLE (le_top (a := a.1))).op ≫
            (bcScheme s R').presheaf.map (preLE hca).op) s' = _
          rw [← Functor.map_comp]; rfl
        have heq_b : Ψ c.1.1 (fun j ↦ Y.presheaf.map (homOfLE hcb).op (fa b j)) =
            (bcScheme s R').presheaf.map (preLE (le_top (a := c.1.1))).op s' := by
          rw [← hΨ_res hcb, hfa b]
          change ((bcScheme s R').presheaf.map (preLE (le_top (a := b.1))).op ≫
            (bcScheme s R').presheaf.map (preLE hcb).op) s' = _
          rw [← Functor.map_comp]; rfl
        have hcoord_eq := congrFun ((hΨ_bij c.1.2).1 (heq_a.trans heq_b.symm)) i
        have hL : (Y.presheaf.map (homOfLE (inf_le_left : a.1 ⊓ b.1 ≤ a.1)).op ≫
            Y.presheaf.map (homOfLE c.2).op) (fa a i) = Y.presheaf.map (homOfLE hca).op (fa a i) := by
          rw [← Functor.map_comp]; rfl
        have hR : (Y.presheaf.map (homOfLE (inf_le_right : a.1 ⊓ b.1 ≤ b.1)).op ≫
            Y.presheaf.map (homOfLE c.2).op) (fa b i) = Y.presheaf.map (homOfLE hcb).op (fa b i) := by
          rw [← Functor.map_comp]; rfl
        exact hL.trans (hcoord_eq.trans hR.symm)
      have hglue (i : ι) : ∃ f : Γ(Y, ⊤), ∀ a : Y.affineOpens,
          Y.presheaf.map (homOfLE le_top).op f = fa a i := by
        obtain ⟨f, hf, -⟩ := Y.sheaf.existsUnique_gluing' (fun a : Y.affineOpens ↦ a.1) ⊤
          (fun a ↦ homOfLE le_top) hcoverY (fun a ↦ fa a i) (hcompat i)
        exact ⟨f, hf⟩
      choose f hf using hglue
      refine ⟨f, ?_⟩
      refine (bcScheme s R').sheaf.eq_of_locally_eq' (fun a : Y.affineOpens ↦ bcFst s R' ⁻¹ᵁ a.1)
        (bcFst s R' ⁻¹ᵁ ⊤) (fun a ↦ preLE (le_top (a := a.1))) hcoverY' (Ψ ⊤ f) s' fun a ↦ ?_
      change (bcScheme s R').presheaf.map (preLE (le_top (a := a.1))).op (Ψ ⊤ f) =
        (bcScheme s R').presheaf.map (preLE (le_top (a := a.1))).op s'
      rw [hΨ_res (le_top (a := a.1))]
      have hfun : (fun i ↦ Y.presheaf.map (homOfLE le_top).op (f i)) = fa a :=
        funext fun i ↦ hf i a
      rw [hfun, hfa a]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have := hΨ_top.1 (show Ψ ⊤ ((coord ⊤).symm x) = Ψ ⊤ ((coord ⊤).symm y) by
      change pullbackTensorHom s R' ⊤ (coord ⊤ ((coord ⊤).symm x)) =
        pullbackTensorHom s R' ⊤ (coord ⊤ ((coord ⊤).symm y))
      simpa using hxy)
    exact (coord ⊤).symm.injective this
  · obtain ⟨f, hf⟩ := hΨ_top.2 y
    exact ⟨coord ⊤ f, hf⟩

/-- Global sections of a finite free base change: `Γ(Y, ⊤) ⊗[O] R' ≃ₐ[O] Γ(Y', p ⁻¹ᵁ ⊤)`. -/
def pullbackGlobalSectionsEquiv :
    letI := openAlgebraO s ⊤
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ ⊤)
    Γ(Y, ⊤) ⊗[O] R' ≃ₐ[O] Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ ⊤) :=
  letI := openAlgebraO s ⊤
  letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ ⊤)
  AlgEquiv.ofBijective (pullbackTensorHom s R' ⊤) (bijective_pullbackTensorHom_top s)

end GlobalSections

end Lib.HilbertModularForms.Silliman.ConstTerm
