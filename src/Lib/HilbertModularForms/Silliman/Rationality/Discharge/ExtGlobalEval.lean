module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.WeightKSubspace
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Global Bounded Denominators and `ℂ`-Analytification Equivalences (`ExtGlobalEval`)

1. `hbdd_qLComp` and `hbdd_qLFull`: uniform `ℤ`-denominator clearing for `qLComp` and `qLFull` into `O_glob`.
2. `tensorPiEquiv`: base-change equivalence across finite dependent products (`LFull`).
3. `anCompEquiv` / `anFullEquiv`: `ℂ`-linear isomorphisms from `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp/LFull)`
   to `ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section BoundedDenom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Common positive integer clearing all `normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl`. -/
def denomNF (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  ∏ cl : NarrowClassGroup F,
    (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl).den

lemma denomNF_pos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    0 < denomNF P 𝔫 d_glob := by
  dsimp only [denomNF]
  exact Finset.prod_pos fun cl _ ↦ (normFactor_rat P _ cl).pos

lemma denomNF_ne_zero (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    (denomNF P 𝔫 d_glob : ℤ) ≠ 0 :=
  Int.natCast_ne_zero.mpr (denomNF_pos P 𝔫 d_glob).ne'

lemma denomNF_mul_normFactor_int (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    ∃ m : ℤ, (m : ℚ) = (denomNF P 𝔫 d_glob : ℚ) *
      normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl := by
  let q := normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  have hdvd : q.den ∣ denomNF P 𝔫 d_glob := by
    dsimp only [denomNF]
    exact Finset.dvd_prod_of_mem (fun c ↦ (normFactor_rat P _ c).den) (Finset.mem_univ cl)
  obtain ⟨k, hk⟩ := hdvd
  let q := normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hk' : (denomNF P 𝔫 d_glob : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  refine ⟨(k : ℤ) * q.num, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hk', ← hq]; ring

theorem hbdd_qLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (x : LComp P 𝔫 d_glob cl) (ν : PosSupport (P.t cl)) :
    ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) =
      ((denomNF P 𝔫 d_glob : ℤ) : K_glob P 𝔫) * (qLComp P 𝔫 d_glob cl x).coeff ν := by
  induction x using LComp.inductionOn with
  | tmul o s =>
    obtain ⟨m, hm⟩ := denomNF_mul_normFactor_int P 𝔫 d_glob cl
    let qc : O_ext (ep_fn P 𝔫 cl) :=
      (qOExt (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) s.val).1.coeff
        ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩
    refine ⟨(m : O_glob P 𝔫) * (o * jO P 𝔫 cl qc), ?_⟩
    rw [qLComp_mk]
    have hmK : (m : K_glob P 𝔫) =
        ((denomNF P 𝔫 d_glob : ℤ) : K_glob P 𝔫) *
          (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫) := by
      simpa using congrArg (Rat.cast : ℚ → K_glob P 𝔫) hm
    have hmO : ((m : O_glob P 𝔫) : K_glob P 𝔫) = (m : K_glob P 𝔫) := by simp
    change ((m : O_glob P 𝔫) : K_glob P 𝔫) *
        ((o : K_glob P 𝔫) * ((jO P 𝔫 cl qc : O_glob P 𝔫) : K_glob P 𝔫)) = _
    rw [hmO, hmK, jO_coe]; ring
  | add x y hx hy =>
    obtain ⟨a₁, ha₁⟩ := hx; obtain ⟨a₂, ha₂⟩ := hy
    refine ⟨a₁ + a₂, ?_⟩
    rw [map_add]; change (a₁ : K_glob P 𝔫) + (a₂ : K_glob P 𝔫) =
      ((denomNF P 𝔫 d_glob : ℤ) : K_glob P 𝔫) *
        ((qLComp P 𝔫 d_glob cl x).coeff ν + (qLComp P 𝔫 d_glob cl y).coeff ν)
    rw [ha₁, ha₂]; ring

theorem hbdd_qLFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (l : LFull P 𝔫 d_glob) :
    ∃ d : ℤ, d ≠ 0 ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * (qLFull P 𝔫 d_glob l).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * (qLFull P 𝔫 d_glob l).2 cl) :=
  ⟨(denomNF P 𝔫 d_glob : ℤ), denomNF_ne_zero P 𝔫 d_glob,
    fun 𝔪 ↦ hbdd_qLComp P 𝔫 d_glob (posGeneratorClass 𝔪) (l _) _,
    fun cl ↦ hbdd_qLComp P 𝔫 d_glob cl (l cl) _⟩

end BoundedDenom

section AnalyticEquivs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma weight_eq_cl (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    ((extIndexInOne (ep_fn P 𝔫 cl) * d_cl P 𝔫 d_glob cl * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) =
      ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) := by
  have h1 : extIndexInOne (ep_fn P 𝔫 cl) * d_cl P 𝔫 d_glob cl * (2 * 2 ^ Module.finrank ℚ F) =
      d_glob * W_tot P 𝔫 := by
    rw [extIndexInOne_mul_d_cl P 𝔫 d_glob cl, mul_comm (E_all P 𝔫) d_glob, mul_assoc]
    rfl
  rw [h1]

/-- Linear equivalence between `ClassicalSubgroupForms Γ w₁` and `ClassicalSubgroupForms Γ w₂`
when `w₁ = w₂`. -/
def castSubgroupForms (Γ : Subgroup (GL (Fin 2) F)) {w₁ w₂ : ℤ} (h : w₁ = w₂) :
    ClassicalSubgroupForms Γ w₁ ≃ₗ[ℂ] ClassicalSubgroupForms Γ w₂ where
  toFun f := ⟨f.1, h ▸ f.2⟩
  invFun f := ⟨f.1, h.symm ▸ f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Dependent finite-Pi tensor product equivalence `S ⊗[R] (∀ i, M i) ≃ₗ[S] (∀ i, S ⊗[R] M i)`. -/
def tensorPiEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (S ⊗[R] (∀ i, M i)) ≃ₗ[S] (∀ i, S ⊗[R] M i) :=
  letI : Fintype ι := Fintype.ofFinite ι
  let toF : S ⊗[R] (∀ i, M i) →ₗ[S] (∀ i, S ⊗[R] M i) :=
    LinearMap.pi fun i ↦ LinearMap.baseChange S (LinearMap.proj i)
  let invF : (∀ i, S ⊗[R] M i) →ₗ[S] S ⊗[R] (∀ i, M i) :=
    { toFun f := ∑ i : ι, LinearMap.baseChange S (LinearMap.single R M i) (f i)
      map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' s f := by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (LinearMap.baseChange S (LinearMap.single R M i)).map_smul s (f i) }
  { toFun := toF
    invFun := invF
    left_inv x := by
      induction x using TensorProduct.inductionOn with
      | tmul s f =>
        change (∑ i : ι, LinearMap.baseChange S (LinearMap.single R M i)
            (LinearMap.baseChange S (LinearMap.proj i) (s ⊗ₜ[R] f))) = s ⊗ₜ[R] f
        simp only [LinearMap.baseChange_tmul, LinearMap.proj_apply, LinearMap.single_apply]
        rw [← TensorProduct.tmul_sum, Finset.univ_sum_single f]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    right_inv f := by
      ext i
      change LinearMap.baseChange S (LinearMap.proj i)
          (∑ j : ι, LinearMap.baseChange S (LinearMap.single R M j) (f j)) = f i
      rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)]
      · induction (f i) using TensorProduct.inductionOn with
        | tmul s m =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LinearMap.single_apply, LinearMap.proj_apply, Pi.single_eq_same]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      · induction (f j) using TensorProduct.inductionOn with
        | tmul s m =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LinearMap.single_apply, LinearMap.proj_apply, Pi.single_eq_of_ne (Ne.symm hji),
            TensorProduct.tmul_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    map_add' := toF.map_add
    map_smul' := toF.map_smul }

lemma tensorPiEquiv_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (s : S) (f : ∀ i, M i) :
    tensorPiEquiv R S M (s ⊗ₜ[R] f) = fun i ↦ s ⊗ₜ[R] f i := rfl

def LComp.equivTensor (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
    LComp P 𝔫 d_glob cl ≃ₗ[O_glob P 𝔫]
      (O_glob P 𝔫 ⊗[O_ext (ep_fn P 𝔫 cl)] LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) where
  toFun := LComp.val
  invFun := LComp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def LExtSec.equivVal {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    LExtSec ep D ≃ₗ[O_ext ep] Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
  { toFun := LExtSec.val
    invFun := LExtSec.mk
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def compCancelLeft (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    letI : Algebra (O_ext (ep_fn P 𝔫 cl)) ℂ := (ιO_ext (ep_fn P 𝔫 cl)).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)) ≃ₗ[ℂ]
      (ℂ ⊗[O_ext (ep_fn P 𝔫 cl)] LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :=
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  letI : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  letI : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  haveI : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  (AlgebraTensorModule.cancelBaseChange (O_glob P 𝔫) (K_glob P 𝔫) ℂ ℂ (LComp P 𝔫 d_glob cl)).trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) (LComp.equivTensor P 𝔫 d_glob cl)).trans
      (AlgebraTensorModule.cancelBaseChange (O_ext ep) (O_glob P 𝔫) ℂ ℂ (LExtSec ep D)))

def compAnRight (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F) :
    let ep := ep_fn P 𝔫 cl
    let D := D_cl P 𝔫 d_glob cl
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (ℂ ⊗[O_ext ep] LExtSec ep D) ≃ₗ[ℂ]
      ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) :=
  let ep := ep_fn P 𝔫 cl
  let pkg := pkg_fn hF P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
  letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  haveI : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hd_cl := d_cl_pos P 𝔫 hd cl
  have hsurj : Function.Surjective (an_ext hF ep pkg hd_cl) := by
    obtain ⟨eGAGA, heGAGA⟩ := exists_extGAGA_equiv hF ep pkg hd_cl
    exact fun y ↦ ⟨eGAGA.symm y, by rw [← heGAGA, eGAGA.apply_symm_apply]⟩
  (AlgebraTensorModule.cancelBaseChange (O_ext ep) (K_ext ep) ℂ ℂ (LExtSec ep D)).symm.trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
      (AlgebraTensorModule.congr (LinearEquiv.refl (K_ext ep) (K_ext ep))
        (LExtSec.equivVal ep D))).trans
      ((extBaseChangeSectionsEquiv ep D).trans
        ((LinearEquiv.ofBijective (an_ext hF ep pkg hd_cl)
          ⟨an_ext_injective hF ep pkg hd_cl, hsurj⟩).trans
          (castSubgroupForms pkg.Γ₀ (weight_eq_cl P 𝔫 d_glob cl)))))

/-- Componentwise `ℂ`-linear isomorphism `(ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp)) ≃ₗ[ℂ] ClassicalSubgroupForms`. -/
def anCompEquiv (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)) ≃ₗ[ℂ]
      ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) ℂ := (ιO_ext (ep_fn P 𝔫 cl)).toAlgebra
  (compCancelLeft P 𝔫 d_glob cl).trans (compAnRight hF P 𝔫 hd cl)

lemma compAnRight_one_tmul (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :
    let ep := ep_fn P 𝔫 cl
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (compAnRight hF P 𝔫 hd cl ((1 : ℂ) ⊗ₜ[O_ext ep] s)).1 =
      (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep (D_cl P 𝔫 d_glob cl) s.val)).1 := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  let : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
  let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsym : (AlgebraTensorModule.cancelBaseChange (O_ext ep) (K_ext ep) ℂ ℂ (LExtSec ep D)).symm
      ((1 : ℂ) ⊗ₜ[O_ext ep] s) = (1 : ℂ) ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s) := by
    apply (AlgebraTensorModule.cancelBaseChange (O_ext ep) (K_ext ep) ℂ ℂ (LExtSec ep D)).injective
    rw [LinearEquiv.apply_symm_apply, AlgebraTensorModule.cancelBaseChange_tmul]
    simp [Algebra.smul_def]
  dsimp only [compAnRight, LinearEquiv.trans_apply]
  rw [hsym, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  dsimp only [castSubgroupForms, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LExtSec.equivVal, an_ext, extBaseSectionC]
  rfl

lemma anCompEquiv_tmul (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (c : ℂ) (k : K_glob P 𝔫) (o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (anCompEquiv hF P 𝔫 hd cl (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s))).1 =
      fun τ ↦ (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) *
        (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 hd cl)
          (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) s.val)).1 τ := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  have h1 : compCancelLeft P 𝔫 d_glob cl
      (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s)) =
      (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) ⊗ₜ[O_ext ep] s := by
    dsimp only [compCancelLeft, LinearEquiv.trans_apply]
    rw [AlgebraTensorModule.cancelBaseChange_tmul]
    change (AlgebraTensorModule.cancelBaseChange (O_ext ep) (O_glob P 𝔫) ℂ ℂ (LExtSec ep D))
      ((k • c) ⊗ₜ[O_glob P 𝔫] (o ⊗ₜ[O_ext ep] s)) = _
    rw [AlgebraTensorModule.cancelBaseChange_tmul]
    change (ιO_glob P 𝔫 o • (ιK_glob P 𝔫 k • c)) ⊗ₜ[O_ext ep] s = _
    rw [smul_eq_mul, smul_eq_mul]; congr 1; ring
  have h2 : (compAnRight hF P 𝔫 hd cl ((c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) ⊗ₜ[O_ext ep] s)).1 =
      fun τ ↦ (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) *
        (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D s.val)).1 τ := by
    let sc : ℂ := c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o
    rw [show sc ⊗ₜ[O_ext ep] s = sc • ((1 : ℂ) ⊗ₜ[O_ext ep] s) from by
        rw [TensorProduct.smul_tmul']; simp,
      map_smul, Submodule.coe_smul, compAnRight_one_tmul]
    rfl
  change (compAnRight hF P 𝔫 hd cl (compCancelLeft P 𝔫 d_glob cl
    (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s)))).1 = _
  rw [h1, h2]

/-- Global `ℂ`-linear isomorphism across all narrow class components `cl : NarrowClassGroup F`. -/
def anFullEquiv (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)) ≃ₗ[ℂ]
      (∀ cl : NarrowClassGroup F,
        ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  (AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
    (tensorPiEquiv (O_glob P 𝔫) (K_glob P 𝔫) (fun cl ↦ LComp P 𝔫 d_glob cl))).trans
    ((tensorPiEquiv (K_glob P 𝔫) ℂ (fun cl ↦ K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)).trans
      (LinearEquiv.piCongrRight fun cl ↦ anCompEquiv hF P 𝔫 hd cl))

lemma anFullEquiv_proj (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) (c : ℂ) (k : K_glob P 𝔫) (l : LFull P 𝔫 d_glob)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    anFullEquiv hF P 𝔫 hd (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] l)) cl =
      anCompEquiv hF P 𝔫 hd cl (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] l cl)) := by
  simp only [anFullEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, tensorPiEquiv_tmul, LinearEquiv.piCongrRight_apply]

end AnalyticEquivs

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
