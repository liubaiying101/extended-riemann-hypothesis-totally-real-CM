module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.HeckeCommAlgebra
import Lib.HilbertModularForms.Newforms.PrimeUnderBotCore

/-!
# Eigenform lifting for primes of `heckeAlgebraOn` lying over `⊥`

Specializes `exists_qExp_eigenform_of_commRing` to `Lib.BrumerStark.heckeAlgebraOn` via
`HeckeWrap`, yielding `exists_qExp_eigenform_of_prime_under_bot`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem exists_qExp_eigenform_of_prime_under_bot
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (O R : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [CharZero O]
    [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R)) [Module.Finite R M]
    (hMle : M ≤ formsOver P k (K1 𝔫) R)
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (K' : Type) [Field K']
    (φq : Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM →+* K')
    (hbot : (RingHom.ker φq).comap (algebraMap O _) = ⊥) :
    let φR : R →+* K' := φq.comp (algebraMap R _)
    ∃ c ∈ Submodule.span K' ((QExpansion.map φR) '' (M : Set (QExpansion F R))),
      c ≠ 0 ∧ ∀ v : S,
        heckeQ k 𝔫 ((Units.map φR.toMonoidHom).comp ψ) (primeIdeal0 v.1) c =
          φq (heckeAlgGen k 𝔫 ψ S M hM v) • c := by
  let 𝕋₀ := Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM
  let h𝕋₀ : CommRing 𝕋₀ := heckeAlgCommRing k 𝔫 ψ S M hM
  let e : 𝕋₀ ≃ HeckeWrap 𝕋₀ := ⟨HeckeWrap.mk, HeckeWrap.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : CommRing (HeckeWrap 𝕋₀) := @Equiv.commRing (HeckeWrap 𝕋₀) 𝕋₀ e.symm h𝕋₀
  let eRing : 𝕋₀ ≃+* HeckeWrap 𝕋₀ :=
    { e with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let : Algebra R (HeckeWrap 𝕋₀) := (eRing.toRingHom.comp (algebraMap R 𝕋₀)).toAlgebra
  let : Algebra O (HeckeWrap 𝕋₀) :=
    ((algebraMap R (HeckeWrap 𝕋₀)).comp (algebraMap O R)).toAlgebra
  have : IsScalarTower O R (HeckeWrap 𝕋₀) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Module (HeckeWrap 𝕋₀) M := Module.compHom M eRing.symm.toRingHom
  have : IsScalarTower R (HeckeWrap 𝕋₀) M := ⟨fun r t m ↦ by
    change (algebraMap R 𝕋₀ r * t.val) • m = r • (t.val • m)
    refine (mul_smul (algebraMap R 𝕋₀ r) t.val m).trans ?_
    change (algebraMap R (Module.End R M) r) (t.val • m) = r • (t.val • m)
    simp⟩
  have hfinR : Module.Finite R (HeckeWrap 𝕋₀) := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
    let emb : HeckeWrap 𝕋₀ →ₗ[R] (Fin n → M) :=
      ⟨⟨fun t i ↦ t.val.1 (g (Pi.single i 1)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hemb : Function.Injective emb := fun t₁ t₂ h ↦ by
      have h1 : t₁.val = t₂.val := Subtype.ext <| LinearMap.ext fun m ↦ by
        obtain ⟨w, rfl⟩ := hg m
        have hw : w = ∑ i, w i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hw, map_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [map_smul]; exact congrArg (w i • ·) (congrFun h i)
      cases t₁; cases t₂; congr 1
    have : IsNoetherianRing R := isNoetherian_of_tower O (inferInstance : IsNoetherian O R)
    exact Module.Finite.of_injective emb hemb
  have hfinO : Module.Finite O (HeckeWrap 𝕋₀) := Module.Finite.trans R (HeckeWrap 𝕋₀)
  let φq' : HeckeWrap 𝕋₀ →+* K' := φq.comp eRing.symm.toRingHom
  have hbot' : (RingHom.ker φq').comap (algebraMap O (HeckeWrap 𝕋₀)) = ⊥ :=
    eq_bot_iff.mpr fun a ha ↦ by
      have ha1 : φq' (algebraMap O (HeckeWrap 𝕋₀) a) = 0 :=
        RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)
      have ha2 : φq (algebraMap O 𝕋₀ a) = 0 := by
        have hcomp : algebraMap O (HeckeWrap 𝕋₀) a = eRing (algebraMap O 𝕋₀ a) :=
          congrArg eRing (IsScalarTower.algebraMap_apply O R 𝕋₀ a).symm
        rw [hcomp] at ha1; exact ha1
      exact hbot ▸ RingHom.mem_ker.mpr ha2
  exact exists_qExp_eigenform_of_commRing F P k 𝔫 O R ψ S M hMle K' (HeckeWrap 𝕋₀)
    (fun t h ↦ by have h1 : t.val = 0 := Subtype.ext (LinearMap.ext h); cases t; congr 1)
    φq' hbot' (fun v ↦ eRing (heckeAlgGen k 𝔫 ψ S M hM v)) (fun _ _ ↦ rfl)

end Lib.HilbertModularForms
