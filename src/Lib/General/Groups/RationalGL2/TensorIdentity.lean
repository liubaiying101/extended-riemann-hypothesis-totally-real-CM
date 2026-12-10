module

public import Lib.General.Groups.RationalGL2.TensorIdentityCofree
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Tensor identity `Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Ind_B^{GL₂}(M)` for flat `V`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma isIso_of_kernelFork {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {A₁ B₁ C₁ A₂ B₂ C₂ : C}
    {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ C₁} {h₁ : f₁ ≫ g₁ = 0}
    {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ C₂} {h₂ : f₂ ≫ g₂ = 0}
    [Mono f₁] [Mono f₂]
    (hf₁ : Limits.IsLimit (Limits.KernelFork.ofι f₁ h₁))
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (γ : C₁ ⟶ C₂)
    (w₁ : α ≫ f₂ = f₁ ≫ β) (w₂ : β ≫ g₂ = g₁ ≫ γ) [IsIso β] [IsIso γ] : IsIso α := by
  have hzero : (f₂ ≫ inv β) ≫ g₁ = 0 := by
    rw [Category.assoc, ← cancel_mono γ, Category.assoc, Limits.zero_comp,
      Category.assoc, ← w₂, IsIso.inv_hom_id_assoc, h₂]
  let α' : A₂ ⟶ A₁ := hf₁.lift (Limits.KernelFork.ofι (f₂ ≫ inv β) hzero)
  have hfac : α' ≫ f₁ = f₂ ≫ inv β := Limits.Fork.IsLimit.lift_ι hf₁
  refine ⟨⟨α', ?_, ?_⟩⟩
  · rw [← cancel_mono f₁, Category.assoc, hfac, ← Category.assoc, w₁, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono f₂, Category.assoc, w₁, ← Category.assoc, hfac, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private noncomputable def isLimitKernelForkOfExactMono {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C} (hS : S.Exact) [Mono S.f] :
    Limits.IsLimit (Limits.KernelFork.ofι S.f S.zero) :=
  have : Mono S.toCycles := mono_of_mono_fac S.toCycles_i
  have : Epi S.toCycles := hS.epi_toCycles
  have : IsIso S.toCycles := isIso_of_mono_of_epi _
  Limits.IsLimit.ofIsoLimit S.cyclesIsKernel
    (Limits.Fork.ext (asIso S.toCycles).symm (by simp))

private noncomputable def mapKernelForkLimit {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : f ≫ g = 0}
    (hf : Limits.IsLimit (Limits.KernelFork.ofι f h))
    [Limits.PreservesLimit (Limits.parallelPair g 0) F] :
    Limits.IsLimit (Limits.KernelFork.ofι (F.map f) (by rw [← Functor.map_comp, h, Functor.map_zero])) :=
  let α : Limits.parallelPair g 0 ⋙ F ≅ Limits.parallelPair (F.map g) 0 :=
    NatIso.ofComponents (fun j ↦ match j with | .zero => Iso.refl _ | .one => Iso.refl _)
      (fun {j k} u ↦ match u with
        | .left => by simp | .right => by simp | .id _ => by simp)
  (Limits.IsLimit.equivOfNatIsoOfIso α (F.mapCone (Limits.KernelFork.ofι f h))
    (Limits.KernelFork.ofι (F.map f) (by rw [← Functor.map_comp, h, Functor.map_zero]))
    (Limits.Fork.ext (Iso.refl _) (by
      dsimp [Limits.Fork.ι, Limits.KernelFork.ofι, Limits.Fork.ofι, α]; simp))).toFun
    (Limits.isLimitOfPreserves F hf)

private noncomputable def tensorH {H : Type u} [CommRing H] [HopfAlgebra R H]
    (V A : TauCeti.ComoduleCat.{u, u, u} R H) : TauCeti.ComoduleCat.{u, u, u} R H :=
  letI := TauCeti.Comodule.tensor R H V A; TauCeti.ComoduleCat.of R H (V ⊗[R] A)

private noncomputable def tensorMapH {H : Type u} [CommRing H] [HopfAlgebra R H]
    {V W A B : TauCeti.ComoduleCat.{u, u, u} R H} (f : V ⟶ W) (g : A ⟶ B) :
    tensorH R V A ⟶ tensorH R W B :=
  letI := (tensorH R V A).instComodule; letI := (tensorH R W B).instComodule
  TauCeti.Comodule.Hom.tensorMap f g

private lemma flat_lTensor_comp_zero {H : Type u} [CommRing H] [HopfAlgebra R H]
    (V : TauCeti.ComoduleCat.{u, u, u} R H)
    {A B C : TauCeti.ComoduleCat.{u, u, u} R H} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0) :
    tensorMapH R (𝟙 V) f ≫ tensorMapH R (𝟙 V) g = 0 := by
  refine TauCeti.Comodule.Hom.toLinearMap_injective (LinearMap.ext fun z ↦ ?_)
  have h0 : g.toLinearMap ∘ₗ f.toLinearMap = 0 := congr_arg TauCeti.Comodule.Hom.toLinearMap hfg
  have h1 := LinearMap.congr_fun (TensorProduct.map_comp
    (LinearMap.id : V →ₗ[R] V) g.toLinearMap
    (LinearMap.id : V →ₗ[R] V) f.toLinearMap) z
  rw [LinearMap.comp_id, h0, TensorProduct.map_zero_right] at h1
  exact h1.symm

private lemma flat_lTensor_exact_mono {H : Type u} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
    (V : TauCeti.ComoduleCat.{u, u, u} R H) [Module.Flat R V]
    {A B C : TauCeti.ComoduleCat.{u, u, u} R H} (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact) [Mono f] :
    Mono (tensorMapH R (𝟙 V) f) ∧
      (ShortComplex.mk (tensorMapH R (𝟙 V) f) (tensorMapH R (𝟙 V) g)
        (flat_lTensor_comp_zero R V hfg)).Exact := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective f := (ModuleCat.mono_iff_injective _).mp
      ((forget₂ (TauCeti.ComoduleCat R H) (ModuleCat.{u} R)).map_mono f)
    exact (forget₂ (TauCeti.ComoduleCat R H) (ModuleCat.{u} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).mpr
        (Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hinj))
  · have hfn := (ShortComplex.comoduleCat_exact_iff_function_exact (ShortComplex.mk f g hfg)).mp hex
    exact TauCeti.ComoduleCat.shortComplex_exact _ (Module.Flat.lTensor_exact V hfn)

lemma isIso_tensorIdHom (V : GL2Mod R) [Module.Flat R V] (M : BMod R) :
    IsIso (tensorIdHom R V M) := by
  let cofreeObj (X : BMod R) : BMod R :=
    (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R X)
  let cofreeUnitHom (X : BMod R) : X ⟶ cofreeObj X :=
    (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).unit.app X
  have hmono (X : BMod R) : Mono (cofreeUnitHom X) := by
    have : IsSplitMono ((forget₂ (BMod R) (ModuleCat.{u} R)).map (cofreeUnitHom X)) :=
      ⟨⟨{ retraction := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app _
          id := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).left_triangle_components X }⟩⟩
    exact (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map inferInstance
  let ι₀ := cofreeUnitHom M
  have : Mono ι₀ := hmono M
  let Q := Limits.cokernel ι₀
  let π := Limits.cokernel.π ι₀
  let ι₁ := cofreeUnitHom Q
  have : Mono ι₁ := hmono Q
  let d : cofreeObj M ⟶ cofreeObj Q := π ≫ ι₁
  have hd : ι₀ ≫ d = 0 := by
    dsimp only [d]; rw [← Category.assoc, Limits.cokernel.condition, Limits.zero_comp]
  have hSπ : (ShortComplex.mk ι₀ π (Limits.cokernel.condition ι₀)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel ι₀)
  have hforkπ := isLimitKernelForkOfExactMono hSπ
  have hforkB : Limits.IsLimit (Limits.KernelFork.ofι ι₀ hd) :=
    Limits.KernelFork.IsLimit.ofι ι₀ hd
      (fun k hk ↦ hforkπ.lift (Limits.KernelFork.ofι k (by
        rw [← cancel_mono ι₁, Category.assoc, Limits.zero_comp]; exact hk)))
      (fun k hk ↦ Limits.Fork.IsLimit.lift_ι hforkπ)
      (fun k hk b hb ↦ Limits.Fork.IsLimit.hom_ext hforkπ
        (by rw [Limits.Fork.IsLimit.lift_ι]; exact hb))
  have : (indBToGL2 R).IsRightAdjoint := ⟨_, ⟨frobeniusReciprocity R⟩⟩
  have hforkInd := mapKernelForkLimit (indBToGL2 R) hforkB
  have : Mono ((indBToGL2 R).map ι₀) := Limits.Fork.IsLimit.mono hforkInd
  have hExInd : (ShortComplex.mk ((indBToGL2 R).map ι₀) ((indBToGL2 R).map d)
      (by rw [← Functor.map_comp, hd, Functor.map_zero])).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hforkInd
  obtain ⟨hMonoTop, hExTop⟩ := flat_lTensor_exact_mono R V _ _ _ hExInd
  have : Mono (tensorMapG R (𝟙 V) ((indBToGL2 R).map ι₀)) := hMonoTop
  have hforkTop := isLimitKernelForkOfExactMono hExTop
  have hExB : (ShortComplex.mk ι₀ d hd).Exact := ShortComplex.exact_of_f_is_kernel _ hforkB
  have : Module.Flat R ((resB R).obj V) := ‹Module.Flat R V›
  obtain ⟨hMonoBot0, hExBot0⟩ := flat_lTensor_exact_mono R ((resB R).obj V) ι₀ d hd hExB
  have : Mono (tensorMapB R (𝟙 ((resB R).obj V)) ι₀) := hMonoBot0
  have hforkBot0 := isLimitKernelForkOfExactMono hExBot0
  have hforkBot := mapKernelForkLimit (indBToGL2 R) hforkBot0
  have : Mono ((indBToGL2 R).map (tensorMapB R (𝟙 ((resB R).obj V)) ι₀)) :=
    Limits.Fork.IsLimit.mono hforkBot
  have : IsIso (tensorIdHom R V ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R M))) :=
    isIso_tensorIdHom_cofree R V _
  have : IsIso (tensorIdHom R V ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R Q))) :=
    isIso_tensorIdHom_cofree R V _
  have hbot0 : tensorMapB R (𝟙 ((resB R).obj V)) ι₀ ≫ tensorMapB R (𝟙 ((resB R).obj V)) d = 0 := by
    exact flat_lTensor_comp_zero R ((resB R).obj V) hd
  exact @isIso_of_kernelFork (GL2Mod R) _ _ _ _ _ _ _ _
    (tensorMapH R (𝟙 V) ((indBToGL2 R).map ι₀))
    (tensorMapH R (𝟙 V) ((indBToGL2 R).map d))
    (flat_lTensor_comp_zero R V (by rw [← Functor.map_comp, hd, Functor.map_zero]))
    ((indBToGL2 R).map (tensorMapB R (𝟙 ((resB R).obj V)) ι₀))
    ((indBToGL2 R).map (tensorMapB R (𝟙 ((resB R).obj V)) d))
    (by rw [← Functor.map_comp, hbot0, Functor.map_zero])
    hMonoTop (by assumption) hforkTop
    (tensorIdHom R V M) (tensorIdHom R V (cofreeObj M)) (tensorIdHom R V (cofreeObj Q))
    (by exact (tensorIdHom_natural_right R V ι₀).symm)
    (by exact (tensorIdHom_natural_right R V d).symm) (by assumption) (by assumption)

/-- **Tensor identity** (Jantzen I.4.8): for any `R`-flat `GL₂`-module `V` and any `B`-module `M`,
`Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Ind_B^{GL₂}(M)`. Flatness of `V` is required over non-field rings `R`
so that `V ⊗ -` commutes with the cotensor equalizer. -/
theorem tensor_identity (V : GL2Mod R) [Module.Flat R V] (M : BMod R) :
    Nonempty ((indBToGL2 R).obj (tensorB R ((resB R).obj V) M) ≅
      tensorGL2 R V ((indBToGL2 R).obj M)) :=
  have := isIso_tensorIdHom R V M
  ⟨(asIso (tensorIdHom R V M)).symm⟩


end RationalGL2
