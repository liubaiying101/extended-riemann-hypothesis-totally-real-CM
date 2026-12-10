module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Invariants functor `fixedFunctor`

The left-exact additive invariants functor `M ↦ Mᴴ` on comodules over a flat bialgebra `H`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RationalGL2

universe u

section FixedFunctor

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [Bialgebra R H]

/-- The invariants functor `M ↦ Mᴴ` from right `H`-comodules to `R`-modules. -/
noncomputable def fixedFunctor :
    TauCeti.ComoduleCat.{u, u, u} R H ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (TauCeti.Comodule.fixedSubcomodule R H M)
  map f := ModuleCat.ofHom f.fixedMap
  map_id _ := by
    apply ModuleCat.hom_ext
    exact TauCeti.Comodule.Hom.fixedMap_id
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    exact TauCeti.Comodule.Hom.fixedMap_comp _ _

instance : (fixedFunctor R H).Additive where
  map_add {M N f g} := by
    apply ModuleCat.hom_ext
    ext x
    let x' : TauCeti.Comodule.fixedSubcomodule R H M := x
    apply Subtype.ext
    change (((f + g).fixedMap x' : _) : N) =
      (((f.fixedMap x' + g.fixedMap x' : _) : N))
    rw [TauCeti.Comodule.Hom.fixedMap_apply, Submodule.coe_add,
      TauCeti.Comodule.Hom.fixedMap_apply, TauCeti.Comodule.Hom.fixedMap_apply]
    rfl

instance instPreservesKernels_fixedFunctor [Module.Flat R H]
    {M N : TauCeti.ComoduleCat.{u, u, u} R H} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (fixedFunctor R H) := by
  let c : KernelFork f := KernelFork.ofι
    (TauCeti.ComoduleCat.ofHom (R := R) (C := H) (TauCeti.Subcomodule.subtype f.ker))
    (by
      apply TauCeti.Comodule.Hom.ext
      intro x
      change f (TauCeti.Subcomodule.subtype f.ker x) = 0
      rw [TauCeti.Subcomodule.subtype_apply]
      exact TauCeti.Comodule.Hom.mem_ker.mp x.property)
  have hc : IsLimit c :=
    Fork.IsLimit.mk _
      (fun s ↦ TauCeti.ComoduleCat.ofHom (R := R) (C := H)
        (s.ι.codRestrict f.ker fun x ↦ TauCeti.Comodule.Hom.mem_ker.mpr
          (congrArg (fun g : s.pt ⟶ N ↦ g x) s.condition)))
      (fun s ↦ TauCeti.Comodule.Hom.subtype_comp_codRestrict s.ι f.ker _)
      (fun s m h ↦ by
        ext x
        apply Subtype.ext
        have hx : TauCeti.Subcomodule.subtype f.ker (m x) = s.ι x :=
          congrArg (fun g : s.pt ⟶ M ↦ g x) h
        exact (TauCeti.Subcomodule.subtype_apply f.ker (m x)).symm.trans
          (hx.trans (TauCeti.Comodule.Hom.codRestrict_apply s.ι f.ker _ x).symm))
  apply preservesLimit_of_preserves_limit_cone hc
  apply (isLimitMapConeForkEquiv' (fixedFunctor R H) c.condition).symm.toFun
  apply ModuleCat.isLimitKernelFork
  · intro x
    let x' : TauCeti.Comodule.fixedSubcomodule R H M := x
    constructor
    · intro hx
      have hfx : f x'.1 = 0 := by
        have h1 : ((f.fixedMap x' : _) : N) = 0 :=
          congrArg (fun y : TauCeti.Comodule.fixedSubcomodule R H N ↦ (y : N)) hx
        rwa [TauCeti.Comodule.Hom.fixedMap_apply] at h1
      have hinj : Function.Injective (TauCeti.Subcomodule.subtype f.ker) := by
        intro a b hab
        apply Subtype.ext
        simpa only [TauCeti.Subcomodule.subtype_apply] using hab
      let kx : f.ker := ⟨x'.1, TauCeti.Comodule.Hom.mem_ker.mpr hfx⟩
      have hmem : kx ∈ TauCeti.Comodule.fixedSubcomodule R H f.ker :=
        (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective
          (TauCeti.Subcomodule.subtype f.ker) hinj kx).mp
          (by rw [TauCeti.Subcomodule.subtype_apply]; exact x'.2)
      refine ⟨(⟨kx, hmem⟩ : TauCeti.Comodule.fixedSubcomodule R H f.ker), ?_⟩
      apply Subtype.ext
      change (((TauCeti.ComoduleCat.ofHom (R := R) (C := H)
        (TauCeti.Subcomodule.subtype f.ker)).fixedMap ⟨kx, hmem⟩ : _) : M) = x'.1
      rw [TauCeti.Comodule.Hom.fixedMap_apply]
      exact TauCeti.Subcomodule.subtype_apply f.ker kx
    · rintro ⟨y, hy⟩
      let y' : TauCeti.Comodule.fixedSubcomodule R H f.ker := y
      apply Subtype.ext
      change ((f.fixedMap x' : _) : N) = (0 : N)
      rw [TauCeti.Comodule.Hom.fixedMap_apply]
      have hy' : y'.1.1 = x'.1 := by
        have h1 : (((TauCeti.ComoduleCat.ofHom (R := R) (C := H)
            (TauCeti.Subcomodule.subtype f.ker)).fixedMap y' : _) : M) = x'.1 :=
          congrArg (fun z : TauCeti.Comodule.fixedSubcomodule R H M ↦ (z : M)) hy
        rw [TauCeti.Comodule.Hom.fixedMap_apply] at h1
        exact (TauCeti.Subcomodule.subtype_apply f.ker y'.1).symm.trans h1
      rw [← hy']
      exact TauCeti.Comodule.Hom.mem_ker.mp y'.1.2
  · intro x y hxy
    let x' : TauCeti.Comodule.fixedSubcomodule R H f.ker := x
    let y' : TauCeti.Comodule.fixedSubcomodule R H f.ker := y
    have h1 : (((TauCeti.ComoduleCat.ofHom (R := R) (C := H)
        (TauCeti.Subcomodule.subtype f.ker)).fixedMap x' : _) : M) =
        (((TauCeti.ComoduleCat.ofHom (R := R) (C := H)
        (TauCeti.Subcomodule.subtype f.ker)).fixedMap y' : _) : M) :=
      congrArg (fun z : TauCeti.Comodule.fixedSubcomodule R H M ↦ (z : M)) hxy
    rw [TauCeti.Comodule.Hom.fixedMap_apply, TauCeti.Comodule.Hom.fixedMap_apply] at h1
    apply Subtype.ext
    apply Subtype.ext
    exact (TauCeti.Subcomodule.subtype_apply f.ker x'.1).symm.trans
      (h1.trans (TauCeti.Subcomodule.subtype_apply f.ker y'.1))

instance instPreservesFiniteLimits_fixedFunctor [Module.Flat R H] :
    PreservesFiniteLimits (fixedFunctor R H) :=
  Functor.preservesFiniteLimits_of_preservesKernels (fixedFunctor R H)

end FixedFunctor

end RationalGL2
