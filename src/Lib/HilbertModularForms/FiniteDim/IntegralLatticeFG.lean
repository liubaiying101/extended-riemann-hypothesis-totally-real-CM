module

public import Lib.HilbertModularForms.Analytic.GroupRing
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.Tactic.TypeStar

/-!
# Finite generation, freeness, and saturated projections of integral `q`-expansion lattices

From `FiniteDimensional ℂ (qExpImage P k (ModularForms k (K1 𝔫)))`, this file proves:
* `moduleFinite_integralQExp`, `moduleFree_integralQExp`: `integralQExp P k (K1 𝔫)` is a finitely
  generated free `ℤ`-module (and likewise for `integralCuspQExp` and `integralForms`).
* `moduleFinite_formsOver`, `moduleFinite_cuspFormsOver`: `formsOver P k (K1 𝔫) A` and
  `cuspFormsOver P k (K1 𝔫) A` are finitely generated `A`-modules for every commutative ring `A`.
* `moduleFinite_formsOverChar`, `moduleFinite_cuspFormsOverChar`: for any Noetherian ring `A`
  (in particular any finite `ℤ_p`-algebra `R`), `formsOverChar P k 𝔫 A ψ` and
  `cuspFormsOverChar P k 𝔫 A ψ` are finitely generated `A`-modules.
* `exists_finset_qExp_retraction` and `exists_finset_qExp_saturated_projection`: existence of a
  finite set `J` of `q`-expansion coordinates such that `integralQExp → (J → ℤ)` is split
  injective with torsion-free cokernel (used in `GroupRingQExpPrinciple`).
* `formsOverChar_of_specializations'`: unconditional algebraic Lemma 7.2 (Dasgupta–Kakde 2023).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The index set of all coordinates `(c(𝔪), c_λ(0))` of a formal `q`-expansion. -/
abbrev QExpIndex (F : Type*) [Field F] [NumberField F] : Type _ :=
  (Ideal (𝓞 F))⁰ ⊕ NarrowClassGroup F

/-- Linear equivalence identifying `QExpansion F A` with functions `QExpIndex F → A`. -/
def qExpToFun {A : Type*} [CommRing A] : QExpansion F A ≃ₗ[A] (QExpIndex F → A) where
  toFun c := Sum.elim c.1 c.2
  invFun f := (fun 𝔪 ↦ f (Sum.inl 𝔪), fun cl ↦ f (Sum.inr cl))
  left_inv _ := by ext <;> rfl
  right_inv f := by ext i; cases i <;> rfl
  map_add' _ _ := by ext i; cases i <;> rfl
  map_smul' _ _ := by ext i; cases i <;> rfl

/-- Coordinate projection of a formal `q`-expansion onto a finite subset `J` of `QExpIndex F`. -/
def qExpRestrict {A : Type*} [CommRing A] (J : Finset (QExpIndex F)) :
    QExpansion F A →ₗ[A] (J → A) where
  toFun c j := qExpToFun c j.1
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- `integralQExp P k (K1 𝔫)` is a finitely generated `ℤ`-module. -/
theorem moduleFinite_integralQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralQExp P k (K1 𝔫)) := by
  let V : Submodule ℂ (QExpIndex F → ℂ) :=
    (qExpImage P k (ModularForms k (K1 𝔫))).map (qExpToFun (F := F) (A := ℂ)).toLinearMap
  have : FiniteDimensional ℂ V := Module.Finite.map _ _
  obtain ⟨J, hJ⟩ := exists_finset_injective_of_finiteDimensional V
  let φ : integralQExp P k (K1 𝔫) →ₗ[ℤ] (J → ℤ) :=
    (qExpRestrict (F := F) (A := ℤ) J).comp (integralQExp P k (K1 𝔫)).toIntSubmodule.subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hV : qExpToFun (QExpansion.map (Int.castRingHom ℂ) x.1) ∈ V :=
      Submodule.mem_map_of_mem x.2
    have h0 : qExpToFun (QExpansion.map (Int.castRingHom ℂ) x.1) = 0 :=
      hJ _ hV fun i hi ↦ by
        have hxi : qExpToFun x.1 i = 0 := congr_fun hx ⟨i, hi⟩
        cases i with
        | inl 𝔪 =>
          change ((x.1.1 𝔪 : ℤ) : ℂ) = 0
          exact_mod_cast hxi
        | inr cl =>
          change ((x.1.2 cl : ℤ) : ℂ) = 0
          exact_mod_cast hxi
    ext 𝔪
    · have h1 := congr_fun h0 (Sum.inl 𝔪)
      change ((x.1.1 𝔪 : ℤ) : ℂ) = 0 at h1
      exact Int.cast_injective (α := ℂ) (by simpa using h1)
    · have h2 := congr_fun h0 (Sum.inr 𝔪)
      change ((x.1.2 𝔪 : ℤ) : ℂ) = 0 at h2
      exact Int.cast_injective (α := ℂ) (by simpa using h2)
  exact Module.Finite.of_injective φ hφ

instance instModuleFinite_integralQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralQExp P k (K1 𝔫)) :=
  moduleFinite_integralQExp P k 𝔫

/-- `integralQExp P k (K1 𝔫)` is a free `ℤ`-module. -/
theorem moduleFree_integralQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralQExp P k (K1 𝔫)) :=
  Module.free_of_finite_type_torsion_free'

instance instModuleFree_integralQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralQExp P k (K1 𝔫)) :=
  moduleFree_integralQExp P k 𝔫

/-- `integralCuspQExp P k (K1 𝔫)` is a finitely generated `ℤ`-module. -/
theorem moduleFinite_integralCuspQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralCuspQExp P k (K1 𝔫)) := by
  have : Module.Finite ℤ (integralQExp P k (K1 𝔫)).toIntSubmodule :=
    instModuleFinite_integralQExp P k 𝔫
  have hle : (integralCuspQExp P k (K1 𝔫)).toIntSubmodule ≤
      (integralQExp P k (K1 𝔫)).toIntSubmodule := fun _ hc ↦
    Submodule.map_mono (Submodule.comap_mono (CuspForms_le_ModularForms k (K1 𝔫))) hc
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

instance instModuleFinite_integralCuspQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralCuspQExp P k (K1 𝔫)) :=
  moduleFinite_integralCuspQExp P k 𝔫

/-- `integralCuspQExp P k (K1 𝔫)` is a free `ℤ`-module. -/
theorem moduleFree_integralCuspQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralCuspQExp P k (K1 𝔫)) :=
  Module.free_of_finite_type_torsion_free'

instance instModuleFree_integralCuspQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralCuspQExp P k (K1 𝔫)) :=
  moduleFree_integralCuspQExp P k 𝔫

/-- Additive equivalence `M_k(K₁(𝔫), ℤ) ≃+ integralQExp P k (K₁(𝔫))` given by `qExp_injOn`. -/
def integralFormsEquivQExp (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    integralForms P k (K1 𝔫) ≃+ integralQExp P k (K1 𝔫) := by
  have hmap_inj : Function.Injective (QExpansion.map (F := F) (Int.castRingHom ℂ)) := fun _ _ h ↦
    Prod.ext (funext fun 𝔪 ↦ Int.cast_injective (congr_fun (congrArg Prod.fst h) 𝔪))
      (funext fun cl ↦ Int.cast_injective (congr_fun (congrArg Prod.snd h) cl))
  let toQ : integralForms P k (K1 𝔫) →+ integralQExp P k (K1 𝔫) :=
    { toFun := fun f ↦
        ⟨Classical.choose ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).2,
          (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mpr
            ⟨f.1, ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).1,
              (Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).2).symm⟩⟩
      map_zero' := Subtype.ext <| hmap_inj <|
        ((Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp
          (integralForms P k (K1 𝔫)).zero_mem).2).trans (qExpLinear P k).map_zero).trans
          (map_zero (QExpansion.map (F := F) (Int.castRingHom ℂ))).symm
      map_add' := fun f g ↦ Subtype.ext <| hmap_inj <| by
        have hfg := Classical.choose_spec
          ((mem_integralForms_iff P k (K1 𝔫)).mp ((integralForms P k (K1 𝔫)).add_mem f.2 g.2)).2
        have hf := Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).2
        have hg := Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp g.2).2
        have hqadd : qExp P k (f.1 + g.1) = qExp P k f.1 + qExp P k g.1 :=
          (qExpLinear P k).map_add
            ⟨f.1, ModularForms_le_holomorphic k (K1 𝔫) ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).1⟩
            ⟨g.1, ModularForms_le_holomorphic k (K1 𝔫) ((mem_integralForms_iff P k (K1 𝔫)).mp g.2).1⟩
        simpa [map_add, hf, hg] using hfg.trans hqadd }
  refine AddEquiv.ofBijective toQ ⟨fun f g hfg ↦ Subtype.ext ?_, fun c ↦ ?_⟩
  · have hf := Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).2
    have hg := Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp g.2).2
    have hc : Classical.choose ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).2 =
        Classical.choose ((mem_integralForms_iff P k (K1 𝔫)).mp g.2).2 := congrArg Subtype.val hfg
    rw [hc] at hf
    exact qExp_injOn P k 𝔫 ((mem_integralForms_iff P k (K1 𝔫)).mp f.2).1
      ((mem_integralForms_iff P k (K1 𝔫)).mp g.2).1 (hf.symm.trans hg)
  · obtain ⟨f, hfM, hfq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp c.2
    have hfI : f ∈ integralForms P k (K1 𝔫) :=
      (mem_integralForms_iff P k (K1 𝔫)).mpr ⟨hfM, c.1, hfq.symm⟩
    exact ⟨⟨f, hfI⟩, Subtype.ext <| hmap_inj <|
      (Classical.choose_spec ((mem_integralForms_iff P k (K1 𝔫)).mp hfI).2).trans hfq⟩

/-- `M_k(K₁(𝔫), ℤ)` is a finitely generated `ℤ`-module. -/
theorem moduleFinite_integralForms (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralForms P k (K1 𝔫)) :=
  Module.Finite.equiv (integralFormsEquivQExp P k 𝔫).symm.toIntLinearEquiv

instance instModuleFinite_integralForms (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Finite ℤ (integralForms P k (K1 𝔫)) :=
  moduleFinite_integralForms P k 𝔫

/-- `M_k(K₁(𝔫), ℤ)` is a free `ℤ`-module. -/
theorem moduleFree_integralForms (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralForms P k (K1 𝔫)) :=
  Module.Free.of_equiv (integralFormsEquivQExp P k 𝔫).symm.toIntLinearEquiv

instance instModuleFree_integralForms (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Module.Free ℤ (integralForms P k (K1 𝔫)) :=
  moduleFree_integralForms P k 𝔫

omit [NumberField.IsTotallyReal F] in
private theorem moduleFinite_span_map_of_finite {L : AddSubgroup (QExpansion F ℤ)}
    [Module.Finite ℤ L] (A : Type*) [CommRing A] :
    Module.Finite A (Submodule.span A
      ((QExpansion.map (Int.castRingHom A)) '' (L : Set (QExpansion F ℤ)))) := by
  classical
  obtain ⟨_, S, hS⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
  refine Module.Finite.iff_fg.mpr
    ⟨Finset.univ.image (fun i ↦ QExpansion.map (Int.castRingHom A) (S i).1),
      le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · intro y hy
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hy
    rcases hy with ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(S i).1, (S i).2, rfl⟩
  · rintro _ ⟨x, hxL, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hS.symm ▸ Submodule.mem_top : (⟨x, hxL⟩ : L) ∈ Submodule.span ℤ (Set.range S))
    have hx_eq : x = ∑ i, c i • (S i).1 := by
      simpa [Finsupp.sum_fintype] using (congrArg Subtype.val hc).symm
    rw [hx_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul A]
    exact Submodule.smul_mem _ (c i : A)
      (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- `M_k(K₁(𝔫), A)` is a finitely generated `A`-module for every commutative ring `A`. -/
theorem moduleFinite_formsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] :
    Module.Finite A (formsOver P k (K1 𝔫) A) :=
  moduleFinite_span_map_of_finite (L := integralQExp P k (K1 𝔫)) A

instance instModuleFinite_formsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] :
    Module.Finite A (formsOver P k (K1 𝔫) A) :=
  moduleFinite_formsOver P k 𝔫 A

/-- `S_k(K₁(𝔫), A)` is a finitely generated `A`-module for every commutative ring `A`. -/
theorem moduleFinite_cuspFormsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] :
    Module.Finite A (cuspFormsOver P k (K1 𝔫) A) :=
  moduleFinite_span_map_of_finite (L := integralCuspQExp P k (K1 𝔫)) A

instance instModuleFinite_cuspFormsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] :
    Module.Finite A (cuspFormsOver P k (K1 𝔫) A) :=
  moduleFinite_cuspFormsOver P k 𝔫 A

/-- `M_k(𝔫, A, ψ)` is a finitely generated `A`-module for every Noetherian ring `A`. -/
theorem moduleFinite_formsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] [IsNoetherianRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Module.Finite A (formsOverChar P k 𝔫 A ψ) :=
  Module.Finite.of_injective
    (Submodule.inclusion (formsOverChar_le_formsOver P k 𝔫 A ψ))
    (Submodule.inclusion_injective _)

instance instModuleFinite_formsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] [IsNoetherianRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Module.Finite A (formsOverChar P k 𝔫 A ψ) :=
  moduleFinite_formsOverChar P k 𝔫 A ψ

/-- `S_k(𝔫, A, ψ)` is a finitely generated `A`-module for every Noetherian ring `A`. -/
theorem moduleFinite_cuspFormsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] [IsNoetherianRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ) :=
  Module.Finite.of_injective
    (Submodule.inclusion (cuspFormsOverChar_le_cuspFormsOver P k 𝔫 A ψ))
    (Submodule.inclusion_injective _)

instance instModuleFinite_cuspFormsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] [IsNoetherianRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ) :=
  moduleFinite_cuspFormsOverChar P k 𝔫 A ψ

/-- Split finite-coordinate projection: there exist a finite coordinate set `J` and a `ℤ`-linear
retraction `p : (J → ℤ) →ₗ[ℤ] integralQExp P k (K₁(𝔫))` inverting `qExpRestrict J`. -/
theorem exists_finset_qExp_retraction (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ (J : Finset (QExpIndex F))
      (p : (J → ℤ) →ₗ[ℤ] (integralQExp P k (K1 𝔫)).toIntSubmodule),
      ∀ x : (integralQExp P k (K1 𝔫)).toIntSubmodule,
        p (qExpRestrict (F := F) (A := ℤ) J x.1) = x := by
  let eQ := qExpToFun (F := F) (A := ℤ)
  let L : Submodule ℤ (QExpIndex F → ℤ) :=
    (integralQExp P k (K1 𝔫)).toIntSubmodule.map eQ.toLinearMap
  have : Module.Finite ℤ (integralQExp P k (K1 𝔫)).toIntSubmodule :=
    instModuleFinite_integralQExp P k 𝔫
  have : Module.Finite ℤ L := Module.Finite.map _ _
  have hL_sat : ∀ (n : ℤ) (x : QExpIndex F → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L := by
    intro n x hn hnx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hnx
    have heq : n • eQ.symm x = y := eQ.injective (by rw [map_zsmul, eQ.apply_symm_apply, ← hyx]; rfl)
    exact Submodule.mem_map.mpr ⟨eQ.symm x,
      integralQExp_saturated P k (K1 𝔫) hn (by rw [heq]; exact hy), eQ.apply_symm_apply x⟩
  obtain ⟨J, pL, hpL⟩ := exists_finset_saturated_retraction L hL_sat
  let fL : (integralQExp P k (K1 𝔫)).toIntSubmodule →ₗ[ℤ] L :=
    { toFun := fun x ↦ ⟨eQ x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (eQ.map_add x.1 y.1)
      map_smul' := fun m x ↦ Subtype.ext (eQ.map_smul m x.1) }
  let eL : (integralQExp P k (K1 𝔫)).toIntSubmodule ≃ₗ[ℤ] L :=
    LinearEquiv.ofBijective fL
      ⟨fun _ _ h ↦ Subtype.ext (eQ.injective (congrArg Subtype.val h)),
       fun ⟨_, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨J, eL.symm.toLinearMap.comp pL, fun x ↦ ?_⟩
  change eL.symm (pL (fun j ↦ (eL x).1 j.1)) = x
  rw [hpL (eL x), eL.symm_apply_apply]

/-- Saturated finite-coordinate projection (feeding `GroupRingQExpPrinciple` (a2) in W3):
there exists a finite coordinate set `J` such that `integralQExp P k (K₁(𝔫)) → (J → ℤ)` is
injective with torsion-free cokernel. -/
theorem exists_finset_qExp_saturated_projection (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ J : Finset (QExpIndex F),
      Function.Injective
        ((qExpRestrict (F := F) (A := ℤ) J).comp
          (integralQExp P k (K1 𝔫)).toIntSubmodule.subtype) ∧
      Module.IsTorsionFree ℤ
        ((J → ℤ) ⧸ (integralQExp P k (K1 𝔫)).toIntSubmodule.map
          (qExpRestrict (F := F) (A := ℤ) J)) := by
  obtain ⟨J, p, hp⟩ := exists_finset_qExp_retraction P k 𝔫
  refine ⟨J, fun x y hxy ↦ by simpa [hp] using congrArg p hxy, ?_⟩
  let M : Submodule ℤ (J → ℤ) :=
    (integralQExp P k (K1 𝔫)).toIntSubmodule.map (qExpRestrict (F := F) (A := ℤ) J)
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro m q hmq
  rw [or_iff_not_imp_left]
  intro hm
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective M q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmq
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨x, hxL, hxy⟩ := Submodule.mem_map.mp hmq
  have hpx : p (m • y) = ⟨x, hxL⟩ := hxy ▸ hp ⟨x, hxL⟩
  have hmy : m • y = m • qExpRestrict (F := F) (A := ℤ) J (p y).1 := by
    calc m • y = qExpRestrict (F := F) (A := ℤ) J x := hxy.symm
      _ = qExpRestrict (F := F) (A := ℤ) J (p (m • y)).1 := by rw [hpx]
      _ = m • qExpRestrict (F := F) (A := ℤ) J (p y).1 := by
        rw [map_smul, Submodule.coe_smul_of_tower, map_smul]
  exact Submodule.mem_map.mpr ⟨(p y).1, (p y).2, (smul_right_injective (J → ℤ) hm hmy).symm⟩

/-- Unconditional algebraic Lemma 7.2: discharges `[Module.Finite ℤ (integralQExp P k (K1 𝔫))]` in
`formsOverChar_of_specializations`. -/
theorem formsOverChar_of_specializations' (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {A O J : Type*} [CommRing A] [CommRing O] [Finite J]
    (ι : A →+* (J → O)) (hι : Function.Injective ι)
    (hfac : ∀ φ : A →+* ℂ, ∃ (j : J) (φ' : O →+* ℂ),
      φ = φ'.comp ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι))
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (c : QExpansion F A)
    (hO : ∀ j : J, QExpansion.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι) c ∈
        formsOverChar P k 𝔫 O
          ((Units.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι).toMonoidHom).comp ψ)) :
    c ∈ formsOverChar P k 𝔫 A ψ :=
  formsOverChar_of_specializations P k 𝔫 ι hι hfac ψ c hO

end TotallyReal

end Lib.HilbertModularForms
