module

public import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspPointStalk
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Completed Stalk Identification for `cuspSkyscraperSheaf` at Closed & Generic Points (`CuspMap`)

Decomposes the `𝔪_y`-adic completed stalk of `cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)`
at EVERY point `y : Y_O` (both closed char `p` and generic char `0`) via the finite-biproduct
structure of `isLimit_cuspSkyscraperFan`:
1. `CuspFiberIndex sec y`: the subtype of `p`-unramified cusps whose section passes through `y`.
2. `cuspSkyscraperIncl` & `cuspSkyscraper_total`: finite-biproduct inclusions `ι_c` satisfying
   `ι_c ≫ π_{c'} = δ_{c, c'}` and `∑ c, π_c ≫ ι_c = 𝟙 𝒬`.
3. `cuspSkyscraperCompletedStalkEquiv`: canonical additive equivalence
   `AdicCompletion 𝔪_y 𝒬_y ≃+ (CuspFiberIndex sec y → cuspPointRing O s_O y)`, intertwining
   `𝒪_{Y_O, y}^`-scalar action (`secCompletedEval`), `φ_O`-factor projections, and the
   `NarrowRayClassGroup 𝔫`-diamond action (`cuspSkyscraperDiaAct`, `cuspSkyscraperDiaAct_rayClassMk`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section CuspFiberBiproduct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The fiber of `p`-unramified cusps whose section `sec c : Spec O ⟶ Y_O` passes through `y`. -/
abbrev CuspFiberIndex {O : Type} [CommRing O] {Y_O : Scheme.{0}} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)) (y : Y_O) : Type :=
  { c : CuspPUnramFin p 𝔫 // y ∈ Set.range (sec c).base }

variable {O : Type} [CommRing O] {Y_O : Scheme.{0}}
  {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} (P : PolarizationData F)
  {k : ℤ} (hk : ¬ Even k) {𝔫 : (Ideal (𝓞 F))⁰}
  {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
  (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
  (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
    0 < Algebra.norm ℚ ((u : 𝓞 F) : F))

/-- Finite-biproduct inclusion `cuspFactorSheaf sec c ⟶ cuspSkyscraperSheaf CB.iBdry_O C_pkSpace`. -/
def cuspSkyscraperIncl (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    cuspFactorSheaf sec c ⟶ cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O) :=
  letI := cuspBdryModule k CB.σ_O
  (isLimit_cuspSkyscraperFan P hk CB hpos).lift <|
    Fan.mk (cuspFactorSheaf sec c) fun c' ↦
      if h : c = c' then eqToHom (congrArg (cuspFactorSheaf sec) h) else 0

theorem cuspSkyscraperIncl_proj_self (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperIncl P hk CB hpos c ≫ cuspSkyscraperProj k CB c = 𝟙 _ := by
  let _ := cuspBdryModule k CB.σ_O
  have hfac := (isLimit_cuspSkyscraperFan P hk CB hpos).fac
    (Fan.mk (cuspFactorSheaf sec c) fun c' ↦
      if h : c = c' then eqToHom (congrArg (cuspFactorSheaf sec) h) else 0) ⟨c⟩
  simpa only [cuspSkyscraperIncl, cuspSkyscraperFan, Fan.mk, Fan.proj, Discrete.natTrans_app,
    dite_eq_left, eqToHom_refl] using hfac

theorem cuspSkyscraperIncl_proj_ne {c c' : CuspPUnramFin p 𝔫} (hne : c ≠ c') :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperIncl P hk CB hpos c ≫ cuspSkyscraperProj k CB c' = 0 := by
  let _ := cuspBdryModule k CB.σ_O
  have hfac := (isLimit_cuspSkyscraperFan P hk CB hpos).fac
    (Fan.mk (cuspFactorSheaf sec c) fun c'' ↦
      if h : c = c'' then eqToHom (congrArg (cuspFactorSheaf sec) h) else 0) ⟨c'⟩
  simpa only [cuspSkyscraperIncl, cuspSkyscraperFan, Fan.mk, Fan.proj, Discrete.natTrans_app,
    dite_eq_right, hne, not_false_eq_true, IsEmpty.forall_iff] using hfac

theorem cuspSkyscraper_total :
    letI := cuspBdryModule k CB.σ_O
    letI : Fintype (CuspPUnramFin p 𝔫) := @Fintype.ofFinite (CuspPUnramFin p 𝔫)
      (finite_cuspPUnramFin P p 𝔫)
    ∑ c : CuspPUnramFin p 𝔫,
        cuspSkyscraperProj k CB c ≫ cuspSkyscraperIncl P hk CB hpos c = 𝟙 _ := by
  let _ := cuspBdryModule k CB.σ_O
  let _ : Fintype (CuspPUnramFin p 𝔫) := @Fintype.ofFinite (CuspPUnramFin p 𝔫)
    (finite_cuspPUnramFin P p 𝔫)
  refine (isLimit_cuspSkyscraperFan P hk CB hpos).hom_ext fun ⟨c'⟩ ↦ ?_
  change (∑ c : CuspPUnramFin p 𝔫,
      cuspSkyscraperProj k CB c ≫ cuspSkyscraperIncl P hk CB hpos c) ≫
      cuspSkyscraperProj k CB c' = 𝟙 _ ≫ cuspSkyscraperProj k CB c'
  rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single c']
  · rw [Category.assoc, cuspSkyscraperIncl_proj_self, Category.comp_id]
  · intro c _ hc
    rw [Category.assoc, cuspSkyscraperIncl_proj_ne P hk CB hpos hc, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ c') h

end CuspFiberBiproduct

section CuspStalkCompletion

private lemma stalkₗ_sum {X : Scheme.{0}} {M N : X.Modules} (y : X) {ι : Type*}
    (t : Finset ι) (g : ι → (M ⟶ N)) :
    (∑ i ∈ t, (g i).stalkₗ y) = (∑ i ∈ t, g i).stalkₗ y := by
  induction t using Finset.induction_on with
  | empty => simp [Scheme.Modules.Hom.stalkₗ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext z
    obtain ⟨W, hyW, w, rfl⟩ := M.presheaf.exists_germ_eq z
    simp only [LinearMap.add_apply, Scheme.Modules.Hom.stalkₗ_germ]
    exact (map_add _ _ _).symm

private lemma adicCompletion_map_add {R : Type*} [CommRing R] (I : Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N) (x : AdicCompletion I M) :
    AdicCompletion.map I (f + g) x = AdicCompletion.map I f x + AdicCompletion.map I g x := by
  apply AdicCompletion.ext; intro n
  induction h : x.val n using Submodule.Quotient.induction_on with
  | H m =>
    have hf : (AdicCompletion.map I f x).val n = Submodule.Quotient.mk (f m) := by
      simp [AdicCompletion.map_val_apply, h]
    have hg : (AdicCompletion.map I g x).val n = Submodule.Quotient.mk (g m) := by
      simp [AdicCompletion.map_val_apply, h]
    have hfg : (AdicCompletion.map I (f + g) x).val n = Submodule.Quotient.mk ((f + g) m) := by
      simp [AdicCompletion.map_val_apply, h]
    change (AdicCompletion.map I (f + g) x).val n =
      (AdicCompletion.map I f x).val n + (AdicCompletion.map I g x).val n
    rw [hfg, hf, hg, LinearMap.add_apply, ← Submodule.Quotient.mk_add]

private lemma adicCompletion_map_sum {R : Type*} [CommRing R] (I : Ideal R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (t : Finset ι) (f : ι → (M →ₗ[R] N)) (x : AdicCompletion I M) :
    ∑ i ∈ t, AdicCompletion.map I (f i) x = AdicCompletion.map I (∑ i ∈ t, f i) x := by
  induction t using Finset.induction_on with
  | empty => simp [AdicCompletion.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, adicCompletion_map_add]

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]
  {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} [IsProper s_O]
  {p : ℕ} (P : PolarizationData F)
  {k : ℤ} (hk : ¬ Even k) {𝔫 : (Ideal (𝓞 F))⁰}
  {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
  (hsec_over : ∀ c, sec c ≫ s_O = 𝟙 (Spec (.of O)))
  (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
  (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
    0 < Algebra.norm ℚ ((u : 𝓞 F) : F))

/-- Completed stalk equivalence
`AdicCompletion 𝔪_y (𝒬_y) ≃+ (CuspFiberIndex sec y → cuspPointRing O s_O y)`
at EVERY point `y : Y_O` (closed char `p` and generic char `0` uniformly). -/
def cuspSkyscraperCompletedStalkEquiv (y : Y_O) :
    letI := cuspBdryModule k CB.σ_O
    AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y))
        ((cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)).presheaf.stalk y) ≃+
      (CuspFiberIndex sec y → cuspPointRing O s_O y) := by
  let _ := cuspBdryModule k CB.σ_O
  have : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let _ : Fintype (CuspPUnramFin p 𝔫) := @Fintype.ofFinite (CuspPUnramFin p 𝔫) this
  let _ : Fintype (CuspFiberIndex sec y) := Fintype.ofFinite _
  let I := maximalIdeal (Y_O.presheaf.stalk y)
  exact
    { toFun := fun x i ↦
        cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2
          (AdicCompletion.map I ((cuspSkyscraperProj k CB i.1).stalkₗ y) x)
      invFun := fun v ↦
        ∑ i : CuspFiberIndex sec y,
          AdicCompletion.map I ((cuspSkyscraperIncl P hk CB hpos i.1).stalkₗ y)
            ((cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2).symm (v i))
      left_inv := fun x ↦ by
        have hsimp : ∀ i : CuspFiberIndex sec y,
            AdicCompletion.map I ((cuspSkyscraperIncl P hk CB hpos i.1).stalkₗ y)
              ((cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2).symm
                (cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2
                  (AdicCompletion.map I ((cuspSkyscraperProj k CB i.1).stalkₗ y) x))) =
            AdicCompletion.map I
              ((cuspSkyscraperProj k CB i.1 ≫ cuspSkyscraperIncl P hk CB hpos i.1).stalkₗ y) x := by
          intro i
          rw [AddEquiv.symm_apply_apply, AdicCompletion.map_comp_apply,
            ← Scheme.Modules.Hom.stalkₗ_comp]
        simp_rw [hsimp]
        have hsum_all :
            ∑ i : CuspFiberIndex sec y,
              AdicCompletion.map I
                ((cuspSkyscraperProj k CB i.1 ≫ cuspSkyscraperIncl P hk CB hpos i.1).stalkₗ y) x =
            ∑ c : CuspPUnramFin p 𝔫,
              AdicCompletion.map I
                ((cuspSkyscraperProj k CB c ≫ cuspSkyscraperIncl P hk CB hpos c).stalkₗ y) x := by
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun c ↦ y ∈ Set.range (sec c).base))]
          · refine Finset.sum_bij (fun i _ ↦ i.1)
              (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          · intro c _ hc
            have hnot : y ∉ Set.range (sec c).base := fun hy ↦
              hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
            have : IsClosedImmersion (sec c) := isClosedImmersion_sec (sec c) (hsec_over c)
            have hsub : Subsingleton ((cuspFactorSheaf sec c).presheaf.stalk y) :=
              subsingleton_stalk_pushforward_of_notMem_range (sec c) _ hnot
            have hzero : (cuspSkyscraperProj k CB c).stalkₗ y = 0 :=
              LinearMap.ext fun _ ↦ @Subsingleton.elim _ hsub _ 0
            rw [Scheme.Modules.Hom.stalkₗ_comp, hzero, LinearMap.comp_zero,
              AdicCompletion.map_zero, LinearMap.zero_apply]
        rw [hsum_all, adicCompletion_map_sum, stalkₗ_sum, cuspSkyscraper_total P hk CB hpos,
          Scheme.Modules.Hom.stalkₗ_id, AdicCompletion.map_id, LinearMap.id_apply]
      right_inv := fun v ↦ by
        funext i
        dsimp only
        rw [map_sum, map_sum, Finset.sum_eq_single i]
        · rw [AdicCompletion.map_comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp,
            cuspSkyscraperIncl_proj_self, Scheme.Modules.Hom.stalkₗ_id, AdicCompletion.map_id,
            LinearMap.id_apply, AddEquiv.apply_symm_apply]
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
          rw [AdicCompletion.map_comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp,
            cuspSkyscraperIncl_proj_ne P hk CB hpos hne, Scheme.Modules.Hom.stalkₗ_zero,
            AdicCompletion.map_zero, LinearMap.zero_apply, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_add' := fun x₁ x₂ ↦ by funext i; simp [map_add] }

theorem cuspSkyscraperCompletedStalkEquiv_apply (y : Y_O)
    (x : letI := cuspBdryModule k CB.σ_O
      AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y))
        ((cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)).presheaf.stalk y))
    (i : CuspFiberIndex sec y) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y x i =
      cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2
        (AdicCompletion.map (maximalIdeal (Y_O.presheaf.stalk y))
          ((cuspSkyscraperProj k CB i.1).stalkₗ y) x) := rfl

theorem cuspSkyscraperCompletedStalkEquiv_smul (y : Y_O)
    (a : AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y)) (Y_O.presheaf.stalk y))
    (x : letI := cuspBdryModule k CB.σ_O
      AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y))
        ((cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)).presheaf.stalk y))
    (i : CuspFiberIndex sec y) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y (a • x) i =
      secCompletedEval s_O (sec i.1) (hsec_over i.1) i.2 a *
        cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y x i := by
  let _ := cuspBdryModule k CB.σ_O
  rw [cuspSkyscraperCompletedStalkEquiv_apply, LinearMap.map_smul,
    cuspFactorCompletedStalkEquiv_smul, cuspSkyscraperCompletedStalkEquiv_apply]

theorem cuspSkyscraperCompletedStalkEquiv_comp_factor (y : Y_O) {ℰ : Y_O.Modules}
    (φ : letI := cuspBdryModule k CB.σ_O
      ℰ ⟶ cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O))
    (x : AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y)) (ℰ.presheaf.stalk y))
    (i : CuspFiberIndex sec y) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y
        (AdicCompletion.map (maximalIdeal (Y_O.presheaf.stalk y)) (φ.stalkₗ y) x) i =
      cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2
        (AdicCompletion.map (maximalIdeal (Y_O.presheaf.stalk y))
          ((φ ≫ cuspSkyscraperProj k CB i.1).stalkₗ y) x) := by
  let _ := cuspBdryModule k CB.σ_O
  rw [cuspSkyscraperCompletedStalkEquiv_apply, AdicCompletion.map_comp_apply,
    ← Scheme.Modules.Hom.stalkₗ_comp]

/-- `NarrowRayClassGroup 𝔫`-action on `CuspFiberIndex sec y → cuspPointRing O s_O y` induced by
`cuspSkyscraperAction` via `cuspSkyscraperCompletedStalkEquiv`. -/
def cuspSkyscraperDiaAct (y : Y_O) :
    NarrowRayClassGroup 𝔫 →* AddMonoid.End (CuspFiberIndex sec y → cuspPointRing O s_O y) :=
  letI := cuspBdryModule k CB.σ_O
  let e := cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y
  let ρ := adicCompletionAction (maximalIdeal (Y_O.presheaf.stalk y))
    (stalkAction y (cuspSkyscraperAction CB.iBdry_O
      (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia)))
  { toFun := fun g ↦ (e.toAddMonoidHom.comp (ρ g).toAddMonoidHom).comp e.symm.toAddMonoidHom
    map_one' := by
      ext v i
      change e (ρ 1 (e.symm v)) i = v i
      rw [map_one]
      exact congrFun (e.apply_symm_apply v) i
    map_mul' := fun g h ↦ by
      ext v i
      change e (ρ (g * h) (e.symm v)) i = e (ρ g (e.symm (e (ρ h (e.symm v))))) i
      rw [map_mul, e.symm_apply_apply]
      rfl }

theorem cuspSkyscraperCompletedStalkEquiv_diamond (y : Y_O) (g : NarrowRayClassGroup 𝔫)
    (x : letI := cuspBdryModule k CB.σ_O
      AdicCompletion (maximalIdeal (Y_O.presheaf.stalk y))
        ((cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)).presheaf.stalk y)) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y
        (adicCompletionAction (maximalIdeal (Y_O.presheaf.stalk y))
          (stalkAction y (cuspSkyscraperAction CB.iBdry_O
            (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia))) g x) =
      cuspSkyscraperDiaAct P hk hsec_over CB hpos y g
        (cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y x) := by
  let _ := cuspBdryModule k CB.σ_O
  change _ = cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y
    (adicCompletionAction (maximalIdeal (Y_O.presheaf.stalk y))
      (stalkAction y (cuspSkyscraperAction CB.iBdry_O
        (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia))) g
      ((cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y).symm
        (cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y x)))
  rw [AddEquiv.symm_apply_apply]

/-- Explicit coordinate formula for `cuspSkyscraperDiaAct` on every ray-class generator `𝔞`:
permuting the cusp fiber by `cuspDiaAct p 𝔞` and scaling by `cuspDiaBorelSign p k 𝔞`. -/
theorem cuspSkyscraperDiaAct_rayClassMk
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (y : Y_O) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (v : CuspFiberIndex sec y → cuspPointRing O s_O y) (i : CuspFiberIndex sec y) :
    cuspSkyscraperDiaAct P hk hsec_over CB hpos y (rayClassMk (narrowRayModulus 𝔫) 𝔞) v i =
      algebraMap O (cuspPointRing O s_O y) (cuspDiaBorelSign p k 𝔞 i.1) *
        v ⟨cuspDiaAct p 𝔞 i.1, by rw [sec_cuspDiaAct hsec_dia 𝔞 i.1]; exact i.2⟩ := by
  let _ := cuspBdryModule k CB.σ_O
  let e := cuspSkyscraperCompletedStalkEquiv P hk hsec_over CB hpos y
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [← cuspSkyscraperCompletedStalkEquiv_diamond, cuspSkyscraperCompletedStalkEquiv_apply]
  change cuspFactorCompletedStalkEquiv s_O (sec i.1) (hsec_over i.1) i.2
      (AdicCompletion.map (maximalIdeal (Y_O.presheaf.stalk y))
        ((cuspSkyscraperProj k CB i.1).stalkₗ y)
        (AdicCompletion.map (maximalIdeal (Y_O.presheaf.stalk y))
          (((cuspSkyscraperAction CB.iBdry_O
            (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia)
            (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom).stalkₗ y) x)) = _
  rw [AdicCompletion.map_comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp,
    cuspSkyscraperProj_diamond k CB hsec_dia 𝔞 i.1, Scheme.Modules.Hom.stalkₗ_comp,
    Scheme.Modules.Hom.stalkₗ_comp, ← AdicCompletion.map_comp_apply,
    ← AdicCompletion.map_comp_apply,
    cuspFactorCompletedStalkEquiv_congr s_O (sec_cuspDiaAct hsec_dia 𝔞 i.1)
      (hsec_over (cuspDiaAct p 𝔞 i.1)) (hsec_over i.1)
      (by rw [sec_cuspDiaAct hsec_dia 𝔞 i.1]; exact i.2) i.2]
  dsimp only [cuspFactorSmul]
  rw [cuspFactorCompletedStalkEquiv_lsmul]
  rfl

end CuspStalkCompletion

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
