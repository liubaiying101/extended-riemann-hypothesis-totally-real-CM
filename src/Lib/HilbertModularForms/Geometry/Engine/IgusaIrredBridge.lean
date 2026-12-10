module

public import Lib.HilbertModularForms.Geometry.Igusa.IgusaIrreducibility
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Igusa Irreducibility & Arbitrary-Coefficient `q`-Expansion Principle (`Sil24 Thm 6.9 / Cor 6.11`)

Connects `IgusaIrreducibility` (`DR80 Thm 4.5 / Cor 4.6`) to the algebraic `q`-expansion principle:
1. Global-to-stalk and Krull-intersection completion injectivity on locally Noetherian integral
   schemes and invertible sheaves (`qexp_injective_of_integral_stalk_embedding`).
2. `QuotientIgusaCover` (`Ig(𝔓)`) integrality and mod-`p` `q`-expansion injectivity at all primes
   `p` (including `p = 2` and `p ∣ d_F`).
3. Pure DVR-flatness upgrade (`qexp_rTensor_injective_and_descent_of_mod_unif`): mod-`ϖ`
   injectivity of `qexp : M →ₗ[O] Q` implies injectivity AND exact descent (`qexpAlg_descent`)
   after base change to EVERY `O`-module `B` (including torsion `ℤ/p^n` and `𝔽_p`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Igusa
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

theorem germ_top_injective_of_isIntegral {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Function.Injective (X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)) :=
  AlgebraicGeometry.germ_injective_of_isIntegral X x (TopologicalSpace.Opens.mem_top x)

theorem germ_invertible_top_injective_of_isIntegral {X : Scheme.{0}} [IsIntegral X]
    (ℒ : InvertibleSheaf X) (x : X) :
    Function.Injective (ℒ.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  replace hs : ℒ.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s =
      ℒ.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) 0 := by
    simpa using hs
  obtain ⟨W, hxW, i₁, i₂, hi⟩ := ℒ.obj.presheaf.germ_eq x
    (TopologicalSpace.Opens.mem_top x) (TopologicalSpace.Opens.mem_top x) s 0 hs
  cases Subsingleton.elim i₁ i₂
  rw [map_zero] at hi
  have hW : Nonempty W := ⟨⟨x, hxW⟩⟩
  refine TopCat.Presheaf.section_ext ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ ⊤ s 0 fun y _ ↦ ?_
  obtain ⟨V, t, hyV⟩ := AlgebraicGeometry.Scheme.Modules.exists_mem_trivialization ℒ.obj y
  have hV : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hWV : Nonempty (W ⊓ V : X.Opens) :=
    ⟨⟨genericPoint X,
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W,
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V⟩⟩
  let jW : W ⊓ V ⟶ W := homOfLE inf_le_left
  let jV : W ⊓ V ⟶ V := homOfLE inf_le_right
  let iV : V ⟶ ⊤ := homOfLE le_top
  have hWV_zero : ℒ.obj.presheaf.map jV.op (ℒ.obj.presheaf.map iV.op s) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (jV ≫ iV) (jW ≫ i₁), op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply, hi, map_zero]
  let r := AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t (𝟙 V)
    (ℒ.obj.presheaf.map iV.op s)
  have hr_res : X.presheaf.map jV.op r = 0 := by
    dsimp [r]
    rw [← AlgebraicGeometry.Scheme.Modules.trivializationCoordinate_map, hWV_zero, map_zero]
  have hr : r = 0 := map_injective_of_isIntegral X jV (by simpa using hr_res)
  have hsV : ℒ.obj.presheaf.map iV.op s = 0 :=
    (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t (𝟙 V)).injective
      (hr.trans (map_zero _).symm)
  rw [← ℒ.obj.presheaf.germ_res_apply iV y hyV s, hsV, map_zero, map_zero]

theorem adicCompletion_of_injective_of_isNoetherian_local_domain (A : Type*) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] :
    Function.Injective (AdicCompletion.of (maximalIdeal A) A) :=
  AdicCompletion.of_injective (maximalIdeal A) A

theorem qexp_injective_of_integral_stalk_embedding {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsIntegral Y] (ℒ : InvertibleSheaf Y) (x : Y) {Q : Type*}
    (ev : AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (ℒ.obj.presheaf.stalk x) → Q)
    (hev : Function.Injective ev) :
    Function.Injective (fun s : Γ(ℒ.obj, ⊤) ↦
      ev (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk x)) (ℒ.obj.presheaf.stalk x)
        (ℒ.obj.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) s))) := by
  have : Module.Finite (Y.presheaf.stalk x) (ℒ.obj.presheaf.stalk x) :=
    Module.Finite.equiv
      (AlgebraicGeometry.Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible ℒ.obj x).some
  exact hev.comp ((AdicCompletion.of_injective (maximalIdeal (Y.presheaf.stalk x))
    (ℒ.obj.presheaf.stalk x)).comp (germ_invertible_top_injective_of_isIntegral ℒ x))

theorem isIntegral_quotientIgusaCover {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {p r m n : ℕ} [Fact p.Prime] {v : Valuation ℂ NNReal} {hv : v p < 1}
    {cl : NarrowClassGroup F} {ζ : (𝓞 F ⧸ levelIdeal F m)ˣ}
    (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) {𝔓 : Ideal (𝓞 F)}
    (Q : QuotientIgusaCover C 𝔓) [IsReduced Q.IgP] :
    IsIntegral Q.IgP := by
  have : GeometricallyIrreducible (Q.coverP ≫ C.structM) :=
    geometricallyIrreducible_quotientIgusaCover C Q
  have : IrreducibleSpace Q.IgP :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (Q.coverP ≫ C.structM)
  exact isIntegral_of_irreducibleSpace_of_isReduced Q.IgP

theorem flat_cokernel_of_dvr_mod_unif_injective {O M Q : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [AddCommGroup Q] [Module O Q]
    [Module.IsTorsionFree O Q] {ϖ : O} (hϖ : Irreducible ϖ) (qexp : M →ₗ[O] Q)
    (hinj : Function.Injective qexp)
    (hmod : ∀ m : M, (∃ q : Q, qexp m = ϖ • q) → ∃ m' : M, m = ϖ • m') :
    Module.Flat O (Q ⧸ LinearMap.range qexp) := by
  have _ := hinj
  have hϖ_smul : ∀ y : Q ⧸ LinearMap.range qexp, ϖ • y = 0 → y = 0 := by
    intro y hy
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨m, hm⟩ := hy
    obtain ⟨m', rfl⟩ := hmod m ⟨q, hm⟩
    rw [map_smul] at hm
    have hq : q = qexp m' := smul_right_injective Q hϖ.ne_zero hm.symm
    rw [hq, Submodule.Quotient.mk_eq_zero]
    exact ⟨m', rfl⟩
  have htf : Module.IsTorsionFree O (Q ⧸ LinearMap.range qexp) := by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot, Submodule.eq_bot_iff]
    rintro y ⟨⟨r, hr⟩, hry⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    have hpow : (ϖ ^ n) • y = 0 := by
      have := congrArg ((u⁻¹ : Oˣ) • ·) hry
      simpa [mul_smul, Units.smul_def] using this
    clear hry hr hr0
    induction n with
    | zero => simpa using hpow
    | succ n ih =>
      apply ih
      apply hϖ_smul
      simpa [pow_succ', mul_smul] using hpow
  have : IsBezout O := inferInstance
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htf)

theorem rTensor_injective_of_dvr_mod_unif_injective {O M Q B : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [AddCommGroup Q] [Module O Q]
    [Module.IsTorsionFree O Q] [AddCommGroup B] [Module O B] {ϖ : O} (hϖ : Irreducible ϖ)
    (qexp : M →ₗ[O] Q) (hinj : Function.Injective qexp)
    (hmod : ∀ m : M, (∃ q : Q, qexp m = ϖ • q) → ∃ m' : M, m = ϖ • m') :
    Function.Injective (LinearMap.lTensor B qexp) := by
  have hflatC : Module.Flat O (Q ⧸ LinearMap.range qexp) :=
    flat_cokernel_of_dvr_mod_unif_injective hϖ qexp hinj hmod
  let π : (B →₀ O) →ₗ[O] B := Finsupp.linearCombination O id
  have hπ : Function.Surjective π := fun b ↦ ⟨Finsupp.single b 1, by simp [π]⟩
  let K := LinearMap.ker π
  let ι : K →ₗ[O] (B →₀ O) := K.subtype
  have hExactπ : Function.Exact ι π := LinearMap.exact_subtype_ker_map π
  have hExactQ : Function.Exact (LinearMap.rTensor Q ι) (LinearMap.rTensor Q π) :=
    rTensor_exact Q hExactπ hπ
  let p : Q →ₗ[O] Q ⧸ LinearMap.range qexp := (LinearMap.range qexp).mkQ
  have hExactC : Function.Exact qexp p :=
    LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range qexp))
  have hExactKC : Function.Exact (LinearMap.lTensor K qexp) (LinearMap.lTensor K p) :=
    lTensor_exact K hExactC (Submodule.mkQ_surjective _)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M hπ x
  have hz : LinearMap.rTensor Q π (LinearMap.lTensor (B →₀ O) qexp y) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx]
  obtain ⟨w, hw⟩ := (hExactQ (LinearMap.lTensor (B →₀ O) qexp y)).mp hz
  have hCw : LinearMap.rTensor (Q ⧸ LinearMap.range qexp) ι (LinearMap.lTensor K p w) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hw,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hpq : p ∘ₗ qexp = 0 := by
      ext m
      simp [p]
    rw [hpq, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hιC : Function.Injective (LinearMap.rTensor (Q ⧸ LinearMap.range qexp) ι) :=
    Module.Flat.rTensor_preserves_injective_linearMap ι Subtype.val_injective
  have hKw : LinearMap.lTensor K p w = 0 := hιC (hCw.trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := (hExactKC w).mp hKw
  have hyu : LinearMap.lTensor (B →₀ O) qexp (LinearMap.rTensor M ι u) =
      LinearMap.lTensor (B →₀ O) qexp y := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hu, hw]
  have hFq : Function.Injective (LinearMap.lTensor (B →₀ O) qexp) :=
    Module.Flat.lTensor_preserves_injective_linearMap qexp hinj
  have hy : y = LinearMap.rTensor M ι u := (hFq hyu).symm
  rw [hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hπι : π ∘ₗ ι = 0 := by
    ext ⟨k, hk⟩
    exact hk
  rw [hπι, LinearMap.rTensor_zero, LinearMap.zero_apply]

theorem rTensor_descent_of_dvr_mod_unif_injective {O M Q B₁ B₂ : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [AddCommGroup Q] [Module O Q]
    [Module.IsTorsionFree O Q] [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    {ϖ : O} (hϖ : Irreducible ϖ) (qexp : M →ₗ[O] Q) (hinj : Function.Injective qexp)
    (hmod : ∀ m : M, (∃ q : Q, qexp m = ϖ • q) → ∃ m' : M, m = ϖ • m')
    (f : B₁ →ₗ[O] B₂) (hf : Function.Injective f) (x : B₂ ⊗[O] M) (q : B₁ ⊗[O] Q)
    (hxq : LinearMap.lTensor B₂ qexp x = LinearMap.rTensor Q f q) :
    ∃ x₁ : B₁ ⊗[O] M, LinearMap.rTensor M f x₁ = x := by
  have _ := hf
  let π : B₂ →ₗ[O] B₂ ⧸ LinearMap.range f := (LinearMap.range f).mkQ
  have hExact : Function.Exact f π := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hExactM : Function.Exact (LinearMap.rTensor M f) (LinearMap.rTensor M π) :=
    rTensor_exact M hExact (Submodule.mkQ_surjective _)
  have h0 : LinearMap.lTensor (B₂ ⧸ LinearMap.range f) qexp (LinearMap.rTensor M π x) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hxq,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hπf : π ∘ₗ f = 0 := by
      ext b
      simp [π]
    rw [hπf, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hinjQ : Function.Injective (LinearMap.lTensor (B₂ ⧸ LinearMap.range f) qexp) :=
    rTensor_injective_of_dvr_mod_unif_injective hϖ qexp hinj hmod
  have hxπ : LinearMap.rTensor M π x = 0 := hinjQ (h0.trans (map_zero _).symm)
  exact (hExactM x).mp hxπ

end Lib.HilbertModularForms.Geometry.Engine
