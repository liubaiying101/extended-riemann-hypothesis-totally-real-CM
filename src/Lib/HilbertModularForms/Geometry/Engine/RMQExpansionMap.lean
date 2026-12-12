module

public import Lib.HilbertModularForms.Geometry.Engine.FormalQExpDKBridge
public import Lib.HilbertModularForms.Geometry.Engine.LeftExactCechBaseChange
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
public import Lib.HilbertModularForms.Geometry.Engine.RMHasseGlobalInstance
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Geometry.Engine.AlgHMFAssembler
import Lib.HilbertModularForms.Geometry.Engine.CuspOrbitAlgebra
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Algebraic `q`-Expansion Maps on Čech Sections, Integral-Cusp Injectivity, and Hasse `q`-Expansion

1. `CechQExp`: `rTensorFormalQSeries`, functorial `cechQExp`, `cechQExp_map`, `cechQExp_mul`.
2. `QExpInjectivity`: `cechQExp_injective_of_integral_cusp_charts`, `formalRingQ0QuotEquivOfEquiv`,
   and DVR / `ℤ_[p]` arbitrary-module injectivity & descent (`cechQExp_injective_and_descent_padic`).
3. `HasseQExp`: global Hasse section `H` and all powers `H^n` (`globalCartierHassePow`) have
   `q`-expansion `(0, fun _ ↦ 1)` and constant terms `= 1` at every prime `p` (incl. `p = 2, p ∣ d_F`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain.FiniteAdeleRing IsLocalRing LinearMap
  NumberField Opposite TensorProduct TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section CechQExp
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma formalQSeries_constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A : Type*} [CommRing A]
    (a : A) (f : FormalQSeries F M A) (ν : PosSupport M) : (FormalQSeries.constHom a * f).coeff ν = a * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 = a * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun ⟨x, y⟩ hxy hne ↦ by
    by_cases hx : x = PosSupport.zero M
    · have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy; rw [hx] at hsum
      exact absurd (Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))) hne
    · simp [hx]) fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) h]; simp

/-- `O`-linear `q`-expansion pushforward along `f : B₁ →ₗ[O] B₂` (defeq `qExpPush` when `O = ℤ_[p]`). -/
def qExpPushLinear {O : Type*} [CommRing O] {B₁ B₂ : Type*} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (f : B₁ →ₗ[O] B₂) : QExpansion F B₁ →ₗ[O] QExpansion F B₂ where
  toFun q := (fun 𝔪 ↦ f (q.1 𝔪), fun c ↦ f (q.2 c))
  map_add' _ _ := Prod.ext (funext fun _ ↦ map_add f _ _) (funext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ map_smul f _ _) (funext fun _ ↦ map_smul f _ _)
/-- Projection from a `Cl⁺(F)`-tuple of `B`-valued formal `q`-series to `QExpansion F B`. -/
def formalTupleToQExpFun (P : PolarizationData F) {B : Type*} (f : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) B) : QExpansion F B :=
  (fun 𝔪 ↦ (f (posGeneratorClass 𝔪)).coeff (posGeneratorSupport P 𝔪), fun c ↦ (f c).coeff (PosSupport.zero (P.t c)))

section RTensorQSeries
variable {O : Type*} [CommRing O] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
/-- Coefficient-wise `O`-linear evaluation `B ⊗[O] FormalQSeries F M O →ₗ[O] (PosSupport M → B)`. -/
def rTensorFormalQSeriesCoeff (B : Type*) [AddCommGroup B] [Module O B] : B ⊗[O] FormalQSeries F M O →ₗ[O] (PosSupport M → B) :=
  TensorProduct.lift
    { toFun := fun b ↦
        { toFun := fun f ν ↦ f.coeff ν • b
          map_add' := fun _ _ ↦ funext fun _ ↦ add_smul _ _ _
          map_smul' := fun r f ↦ funext fun ν ↦ by change (FormalQSeries.constHom r * f).coeff ν • b = _; rw [formalQSeries_constHom_mul_coeff, mul_smul]; rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ smul_add _ _ _
      map_smul' := fun r b ↦ LinearMap.ext fun f ↦ funext fun ν ↦ smul_comm (f.coeff ν) r b }
/-- Tensor evaluation `B ⊗[O] FormalQSeries F M O → FormalQSeries F M B`, `b ⊗ f ↦ ⟨f.coeff · • b⟩`. -/
def rTensorFormalQSeries (B : Type*) [AddCommGroup B] [Module O B] (x : B ⊗[O] FormalQSeries F M O) : FormalQSeries F M B := ⟨rTensorFormalQSeriesCoeff M B x⟩
@[simp] theorem rTensorFormalQSeries_tmul (B : Type*) [AddCommGroup B] [Module O B] (b : B) (f : FormalQSeries F M O) (ν : PosSupport M) :
    (rTensorFormalQSeries M B (b ⊗ₜ[O] f)).coeff ν = f.coeff ν • b := rfl
theorem rTensorFormalQSeries_map {B₁ B₂ : Type*} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (φ : B₁ →ₗ[O] B₂) (x : B₁ ⊗[O] FormalQSeries F M O) (ν : PosSupport M) :
    (rTensorFormalQSeries M B₂ (LinearMap.rTensor (FormalQSeries F M O) φ x)).coeff ν = φ ((rTensorFormalQSeries M B₁ x).coeff ν) := by
  induction x with
  | tmul _ _ => simp [rTensorFormalQSeries, rTensorFormalQSeriesCoeff]
  | add x₁ x₂ h₁ h₂ =>
    change rTensorFormalQSeriesCoeff M B₂ (LinearMap.rTensor _ φ (x₁ + x₂)) ν = φ (rTensorFormalQSeriesCoeff M B₁ (x₁ + x₂) ν)
    rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add]; exact congrArg₂ (· + ·) h₁ h₂
theorem rTensorFormalQSeries_alg_tmul (A : Type*) [CommRing A] [Algebra O A] (a : A) (f : FormalQSeries F M O) :
    rTensorFormalQSeries M A (a ⊗ₜ[O] f) = FormalQSeries.constHom a * TateCuspData.mapFormalQSeries (algebraMap O A) f := by
  ext ν; rw [rTensorFormalQSeries_tmul, formalQSeries_constHom_mul_coeff, Algebra.smul_def, mul_comm]; rfl
theorem rTensorFormalQSeries_add (A : Type*) [CommRing A] [Algebra O A] (x y : A ⊗[O] FormalQSeries F M O) :
    rTensorFormalQSeries M A (x + y) = rTensorFormalQSeries M A x + rTensorFormalQSeries M A y := by
  ext ν; change rTensorFormalQSeriesCoeff M A (x + y) ν = _; rw [map_add]; rfl
theorem rTensorFormalQSeries_mul (A : Type*) [CommRing A] [Algebra O A] (x y : A ⊗[O] FormalQSeries F M O) :
    rTensorFormalQSeries M A (x * y) = rTensorFormalQSeries M A x * rTensorFormalQSeries M A y := by
  induction x with
  | tmul a₁ f₁ => induction y with
    | tmul a₂ f₂ => rw [Algebra.TensorProduct.tmul_mul_tmul, rTensorFormalQSeries_alg_tmul, rTensorFormalQSeries_alg_tmul, rTensorFormalQSeries_alg_tmul, map_mul, map_mul]; ring
    | add _ _ h₁ h₂ => rw [mul_add, rTensorFormalQSeries_add, h₁, h₂, rTensorFormalQSeries_add, mul_add]
  | add _ _ h₁ h₂ => rw [add_mul, rTensorFormalQSeries_add, h₁, h₂, rTensorFormalQSeries_add, add_mul]
theorem rTensorFormalQSeries_mem_formalRingQ0 (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (A : Type*) [CommRing A] [Algebra O A]
    {N : Type*} [AddCommGroup N] [Module O N] (e : N →ₗ[O] FormalQSeries F M O) (he : ∀ n, e n ∈ FormalRingQ0 M U hU O) (z : A ⊗[O] N) :
    rTensorFormalQSeries M A (LinearMap.lTensor A e z) ∈ FormalRingQ0 M U hU A := by
  induction z with
  | tmul a n => rw [LinearMap.lTensor_tmul, rTensorFormalQSeries_alg_tmul]; refine (FormalRingQ0 M U hU A).mul_mem (constHom_mem_formalRingQ0 M U hU a) fun u ↦ ?_
                ext ν; exact congrArg (algebraMap O A) (congrArg (fun s : FormalQSeries F M O ↦ s.coeff ν) (he n u))
  | add _ _ h₁ h₂ => rw [map_add, rTensorFormalQSeries_add]; exact (FormalRingQ0 M U hU A).add_mem h₁ h₂
end RTensorQSeries

section CechBase
variable {O : Type} [CommRing O] (P : PolarizationData F) (D : FlatCechDatum O)
  (ev : ∀ c, (∀ i : D.I, D.M i) →ₗ[O] FormalQSeries F (P.t c) O)
/-- Component `M_i →ₗ[O] FormalQSeries F (P.t c) O` of a `Cl⁺(F)`-indexed Čech evaluation `ev`. -/
def cechEvalEntry (i : D.I) (c : NarrowClassGroup F) : D.M i →ₗ[O] FormalQSeries F (P.t c) O := open Classical in (ev c).comp (LinearMap.single O D.M i)
/-- Tensor-level base-changed evaluation `(∀ i, B ⊗ M_i) →ₗ[O] (B ⊗ FormalQSeries F (P.t c) O)`. -/
def cechEvalTensor (B : Type) [AddCommGroup B] [Module O B] (c : NarrowClassGroup F) : (∀ i : D.I, B ⊗[O] D.M i) →ₗ[O] (B ⊗[O] FormalQSeries F (P.t c) O) :=
  ∑ i : D.I, (LinearMap.lTensor B (cechEvalEntry P D ev i c)).comp (LinearMap.proj i)
/-- Functorial `O`-linear `q`-expansion map `cechSections D B →ₗ[O] QExpansion F B` across ALL `O`-modules `B`. -/
def cechQExp (B : Type) [AddCommGroup B] [Module O B] : cechSections D B →ₗ[O] QExpansion F B where
  toFun x := formalTupleToQExpFun P fun c ↦ rTensorFormalQSeries (P.t c) B (cechEvalTensor P D ev B c x.1)
  map_add' x y := Prod.ext (funext fun _ ↦ by change rTensorFormalQSeriesCoeff _ B (cechEvalTensor P D ev B _ (x.1 + y.1)) _ = _; rw [map_add, map_add]; rfl)
    (funext fun c ↦ by change rTensorFormalQSeriesCoeff _ B (cechEvalTensor P D ev B c (x.1 + y.1)) _ = _; rw [map_add, map_add]; rfl)
  map_smul' r x := Prod.ext (funext fun _ ↦ by change rTensorFormalQSeriesCoeff _ B (cechEvalTensor P D ev B _ (r • x.1)) _ = _; rw [map_smul, map_smul]; rfl)
    (funext fun c ↦ by change rTensorFormalQSeriesCoeff _ B (cechEvalTensor P D ev B c (r • x.1)) _ = _; rw [map_smul, map_smul]; rfl)
/-- Naturality of `cechQExp` under EVERY `O`-linear map `f : B₁ →ₗ[O] B₂`. -/
theorem cechQExp_map {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) :
    cechQExp P D ev B₂ (cechMap D f x) = qExpPushLinear f (cechQExp P D ev B₁ x) := by
  have hev (c : NarrowClassGroup F) : cechEvalTensor P D ev B₂ c (cechMap D f x).1 = LinearMap.rTensor (FormalQSeries F (P.t c) O) f (cechEvalTensor P D ev B₁ c x.1) := by
    simp only [cechEvalTensor, cechMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> (change (rTensorFormalQSeries _ B₂ (cechEvalTensor P D ev B₂ _ (cechMap D f x).1)).coeff _ = _; rw [hev, rTensorFormalQSeries_map]; rfl)
theorem cechEvalTensor_mem_formalRingQ0 (hinv : ∀ c m, ev c m ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl O)
    (A : Type) [CommRing A] [Algebra O A] (c : NarrowClassGroup F) (y : ∀ i : D.I, A ⊗[O] D.M i) :
    rTensorFormalQSeries (P.t c) A (cechEvalTensor P D ev A c y) ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl A := by
  classical
  have hsum : rTensorFormalQSeries (P.t c) A (cechEvalTensor P D ev A c y) = ∑ i : D.I, rTensorFormalQSeries (P.t c) A (LinearMap.lTensor A (cechEvalEntry P D ev i c) (y i)) := by
    simp only [cechEvalTensor, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    induction (Finset.univ : Finset D.I) using Finset.induction_on with
    | empty => ext ν; change rTensorFormalQSeriesCoeff _ A 0 ν = _; rw [map_zero]; rfl
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, rTensorFormalQSeries_add, ih]
  rw [hsum]; exact (FormalRingQ0 _ _ _ A).sum_mem fun i _ ↦ rTensorFormalQSeries_mem_formalRingQ0 _ _ _ A (cechEvalEntry P D ev i c) (fun m ↦ hinv c _) (y i)
end CechBase

/-- Čech evaluation factoring through a designated cusp chart `i_c : D.I` per component `c`. -/
def cechEvalOfChart {O : Type} [CommRing O] (P : PolarizationData F) (D : FlatCechDatum O) (i_c : NarrowClassGroup F → D.I)
    (evChart : ∀ c, D.M (i_c c) →ₗ[O] FormalQSeries F (P.t c) O) : ∀ c, (∀ i : D.I, D.M i) →ₗ[O] FormalQSeries F (P.t c) O :=
  fun c ↦ (evChart c).comp (LinearMap.proj (i_c c))
theorem cechEvalTensor_ofChart {O : Type} [CommRing O] (P : PolarizationData F) (D : FlatCechDatum O)
    (i_c : NarrowClassGroup F → D.I) (evChart : ∀ c, D.M (i_c c) →ₗ[O] FormalQSeries F (P.t c) O)
    (B : Type) [AddCommGroup B] [Module O B] (c : NarrowClassGroup F) (y : ∀ i : D.I, B ⊗[O] D.M i) :
    cechEvalTensor P D (cechEvalOfChart P D i_c evChart) B c y = LinearMap.lTensor B (evChart c) (y (i_c c)) := by
  classical
  simp only [cechEvalTensor, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (i_c c) (fun i _ hi ↦ by
    rw [show cechEvalEntry P D (cechEvalOfChart P D i_c evChart) i c = 0 from by ext m; simp [cechEvalEntry, cechEvalOfChart, Pi.single_eq_of_ne (Ne.symm hi)],
      LinearMap.lTensor_zero, LinearMap.zero_apply]) fun h ↦ absurd (Finset.mem_univ _) h]
  congr 1; ext m; simp [cechEvalEntry, cechEvalOfChart]
/-- Specialization of `cechQExp_map` to `O = ℤ_[p]` matching `GeometricHMFModelData.qexp_map`. -/
theorem cechQExp_map_padic {p : ℕ} [Fact p.Prime] (P : PolarizationData F) (D : FlatCechDatum ℤ_[p])
    (ev : ∀ c, (∀ i : D.I, D.M i) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]) {B₁ B₂ : Type} [AddCommGroup B₁]
    [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : cechSections D B₁) :
    cechQExp P D ev B₂ (cechMap D f x) = qExpPush f (cechQExp P D ev B₁ x) := cechQExp_map P D ev f x
/-- Multiplicativity of `cechQExp` over any `O`-algebra `A` on `U⁺`-invariant multiplicative `ev`. -/
theorem cechQExp_mul {O : Type} [CommRing O] (P : PolarizationData F) {D₁ D₂ D₁₂ : FlatCechDatum O}
    (ev₁ : ∀ c, (∀ i : D₁.I, D₁.M i) →ₗ[O] FormalQSeries F (P.t c) O)
    (ev₂ : ∀ c, (∀ i : D₂.I, D₂.M i) →ₗ[O] FormalQSeries F (P.t c) O)
    (ev₁₂ : ∀ c, (∀ i : D₁₂.I, D₁₂.M i) →ₗ[O] FormalQSeries F (P.t c) O)
    (hinv₁ : ∀ c m, ev₁ c m ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl O)
    (hinv₂ : ∀ c m, ev₂ c m ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl O)
    (A : Type) [CommRing A] [Algebra O A] (x : cechSections D₁ A) (y : cechSections D₂ A) (xy : cechSections D₁₂ A)
    (hmul : ∀ c, cechEvalTensor P D₁₂ ev₁₂ A c xy.1 = cechEvalTensor P D₁ ev₁ A c x.1 * cechEvalTensor P D₂ ev₂ A c y.1) :
    cechQExp P D₁₂ ev₁₂ A xy = QExpansion.mul P (cechQExp P D₁ ev₁ A x) (cechQExp P D₂ ev₂ A y) := by
  let f c := rTensorFormalQSeries (P.t c) A (cechEvalTensor P D₁ ev₁ A c x.1)
  let g c := rTensorFormalQSeries (P.t c) A (cechEvalTensor P D₂ ev₂ A c y.1)
  have hfg : (fun c ↦ rTensorFormalQSeries (P.t c) A (cechEvalTensor P D₁₂ ev₁₂ A c xy.1)) = fun c ↦ f c * g c :=
    funext fun c ↦ by rw [hmul c, rTensorFormalQSeries_mul]
  have h1 : cechQExp P D₁₂ ev₁₂ A xy = formalTupleToQExp P A fun c ↦ f c * g c := congrArg (formalTupleToQExpFun P) hfg
  rw [h1]; exact formalTupleToQExp_mul P A f g
    (fun c ↦ cechEvalTensor_mem_formalRingQ0 P D₁ ev₁ hinv₁ A c x.1)
    (fun c ↦ cechEvalTensor_mem_formalRingQ0 P D₂ ev₂ hinv₂ A c y.1)
end CechQExp

section QExpInjectivity

private theorem germ_invertible_top_injective_of_isIntegral {X : Scheme.{0}} [IsIntegral X]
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

private theorem qexp_injective_of_integral_stalk_embedding {Y : Scheme.{0}} [IsLocallyNoetherian Y]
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

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section IntegralCuspCharts
variable (P : PolarizationData F) (R : Type) [CommRing R] (Y : NarrowClassGroup F → Scheme.{0})
  [∀ c, IsLocallyNoetherian (Y c)] [∀ c, IsIntegral (Y c)] (ℒ : ∀ c, InvertibleSheaf (Y c)) (x : ∀ c, Y c)
  (evHat : ∀ c, AdicCompletion (maximalIdeal ((Y c).presheaf.stalk (x c))) ((ℒ c).obj.presheaf.stalk (x c)) →
    FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl R)
  (hevHat : ∀ c, Function.Injective (evHat c))
  (qexpComp : ∀ c, Γ((ℒ c).obj, ⊤) → FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl R)
  (hfac : ∀ c s, qexpComp c s = evHat c (AdicCompletion.of (maximalIdeal ((Y c).presheaf.stalk (x c)))
    ((ℒ c).obj.presheaf.stalk (x c)) ((ℒ c).obj.presheaf.germ ⊤ (x c) (TopologicalSpace.Opens.mem_top (x c)) s)))
include hevHat hfac

/-- Completed-stalk injectivity on locally Noetherian integral components `Y_c` implies injectivity
of `formalTupleToQExp ∘ (∏_c qexp_c)` on `∏_c Γ(ℒ_c, ⊤)`. -/
theorem qexp_pi_injective_of_integral_cusp_charts :
    Function.Injective (fun s : ∀ c, Γ((ℒ c).obj, ⊤) ↦ formalTupleToQExp P R fun c ↦ (qexpComp c (s c)).1) := by
  intro s₁ s₂ hs; dsimp only at hs
  let d : ∀ c, FormalQSeries F (P.t c) R := fun c ↦ (qexpComp c (s₁ c)).1 - (qexpComp c (s₂ c)).1
  have heq := formalTupleToQExp_injective_of_unitInvariant P R
    (fun c ↦ (FormalRingQ0 _ _ _ R).sub_mem (qexpComp c (s₁ c)).2 (qexpComp c (s₂ c)).2)
    (show formalTupleToQExp P R d = 0 from by
      change formalTupleToQExp P R ((fun c ↦ (qexpComp c (s₁ c)).1) - (fun c ↦ (qexpComp c (s₂ c)).1)) = 0; rw [map_sub, hs, sub_self])
  funext c; have hcomp : qexpComp c (s₁ c) = qexpComp c (s₂ c) := Subtype.ext (sub_eq_zero.mp (congrFun heq c))
  rw [hfac c, hfac c] at hcomp; exact qexp_injective_of_integral_stalk_embedding (ℒ c) (x c) (evHat c) (hevHat c) hcomp
/-- `cechQExp` is injective on `cechSections D R` via integral cusp charts on `Y_c`. -/
theorem cechQExp_injective_of_integral_cusp_charts {O : Type} [CommRing O] [Algebra O R] (D : FlatCechDatum O)
    (ev : ∀ c, (∀ i : D.I, D.M i) →ₗ[O] FormalQSeries F (P.t c) O) (comp : cechSections D R → ∀ c, Γ((ℒ c).obj, ⊤))
    (hcomp : Function.Injective comp) (hcompat : ∀ s, cechQExp P D ev R s = formalTupleToQExp P R fun c ↦ (qexpComp c (comp s c)).1) :
    Function.Injective (cechQExp P D ev R) := fun _ _ hs ↦ by
  rw [hcompat, hcompat] at hs; exact hcomp (qexp_pi_injective_of_integral_cusp_charts P R Y ℒ x evHat hevHat qexpComp hfac hs)
end IntegralCuspCharts

/-- Transfer `R̂ ≃+* FormalRingQ0 M U hU O` (`ϖ_hat ↦ ϖ`) to `R̂ / (ϖ_hat) ≃+* FormalRingQ0 M U hU k`. -/
def formalRingQ0QuotEquivOfEquiv {Rhat O k : Type*} [CommRing Rhat] [CommRing O] [CommRing k]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (π : O →+* k) (hπ : Function.Surjective π) {ϖ : O} (hker : RingHom.ker π = Ideal.span {ϖ})
    (e : Rhat ≃+* FormalRingQ0 M U hU O) (ϖ_hat : Rhat) (hϖ_hat : e ϖ_hat = formalRingQ0Const M U hU ϖ) :
    Rhat ⧸ Ideal.span {ϖ_hat} ≃+* FormalRingQ0 M U hU k :=
  (Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, hϖ_hat])).trans
    (formalRingQ0_quot_equiv M U hU π hπ hker)

section DvrDescent
variable {O : Type} [CommRing O] (P : PolarizationData F) (D : FlatCechDatum O)
  (ev : ∀ c, (∀ i : D.I, D.M i) →ₗ[O] FormalQSeries F (P.t c) O)
private def cechQExpFun (B : Type) [AddCommGroup B] [Module O B] : cechSections D B →ₗ[O] (QExpIndex F → B) :=
  (qExpEquivFun O B).toLinearMap.comp (cechQExp P D ev B)
private lemma cechQExpFun_nat {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QExpIndex F) :
    cechQExpFun P D ev B₂ (cechMap D f x) idx = f (cechQExpFun P D ev B₁ x idx) := by
  simp only [cechQExpFun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cechQExp_map]; cases idx <;> rfl
/-- DVR arbitrary-module `q`-expansion injectivity via `cechSections_qexp_injective_all_of_dvr`. -/
theorem cechQExp_injective_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (hinjO : Function.Injective (cechQExp P D ev O)) (hinjK : Function.Injective (cechQExp P D ev (O ⧸ Ideal.span {ϖ})))
    (B : Type) [AddCommGroup B] [Module O B] : Function.Injective (cechQExp P D ev B) :=
  let hinj := cechSections_qexp_injective_all_of_dvr D hϖ (QExpIndex F) (cechQExpFun P D ev) (cechQExpFun_nat P D ev)
    ((qExpEquivFun O O).injective.comp hinjO) ((qExpEquivFun O (O ⧸ Ideal.span {ϖ})).injective.comp hinjK) B
  fun _ _ hxy ↦ hinj (congrArg (qExpEquivFun O B) hxy)
/-- DVR arbitrary-module `q`-expansion descent via `cechSections_qexp_descent_all_of_dvr`. -/
theorem cechQExp_descent_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (hinjO : Function.Injective (cechQExp P D ev O)) (hinjK : Function.Injective (cechQExp P D ev (O ⧸ Ideal.span {ϖ})))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (f : B₁ →ₗ[O] B₂)
    (hf : Function.Injective f) (x : cechSections D B₂) (q : QExpansion F B₁)
    (hxq : cechQExp P D ev B₂ x = qExpPushLinear f q) : ∃ x₁ : cechSections D B₁, cechMap D f x₁ = x := by
  refine cechSections_qexp_descent_all_of_dvr D hϖ (QExpIndex F) (cechQExpFun P D ev) (cechQExpFun_nat P D ev)
    ((qExpEquivFun O O).injective.comp hinjO) ((qExpEquivFun O (O ⧸ Ideal.span {ϖ})).injective.comp hinjK) f hf x (qExpEquivFun O B₁ q) ?_
  rw [show cechQExpFun P D ev B₂ x = qExpEquivFun O B₂ (cechQExp P D ev B₂ x) from rfl, hxq]; funext idx; cases idx <;> rfl
end DvrDescent

/-- `ℤ_[p]` / `PadicResidue p` arbitrary-module injectivity and `qExpPush`-descent directly from
`(qexp_inj_padic, qexp_inj_residue)` for `GeometricHMFModelData`. -/
theorem cechQExp_injective_and_descent_padic {p : ℕ} [Fact p.Prime] (P : PolarizationData F) (D : FlatCechDatum ℤ_[p])
    (ev : ∀ c, (∀ i : D.I, D.M i) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p])
    (hinjPadic : Function.Injective (cechQExp P D ev ℤ_[p])) (hinjRes : Function.Injective (cechQExp P D ev (PadicResidue p))) :
    (∀ (B : Type) [AddCommGroup B] [Module ℤ_[p] B], Function.Injective (cechQExp P D ev B)) ∧
    (∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂),
      Function.Injective f → ∀ (x : cechSections D B₂) (q : QExpansion F B₁),
      cechQExp P D ev B₂ x = qExpPush f q → ∃ x₁ : cechSections D B₁, cechMap D f x₁ = x) := by
  let e : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃ₗ[ℤ_[p]] PadicResidue p :=
    { Ideal.quotEquivOfEq (PadicInt.maximalIdeal_eq_span_p (p := p)).symm with
      map_smul' := fun _ x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl }
  have hinjQ : Function.Injective (cechQExp P D ev (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := fun _ _ hxy ↦
    cechMap_injective_of_injective D e.injective (hinjRes (by rw [cechQExp_map, cechQExp_map, hxy]))
  exact ⟨cechQExp_injective_all_of_dvr P D ev (PadicInt.irreducible_p (p := p)) hinjPadic hinjQ,
    fun f hf x q hxq ↦ cechQExp_descent_all_of_dvr P D ev (PadicInt.irreducible_p (p := p)) hinjPadic hinjQ f hf x q hxq⟩
end QExpInjectivity

section HasseQExp
open AlgebraicGeometry.Scheme.Modules

section HasseCharts
variable {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω)
/-- Unique local coordinate of `s : Γ(ω^{⊗ m}, ⊤)` on `C.opens i` relative to `tensorPowBasisSection`. -/
def tensorPowBasisCoord (m : ℕ) (i : C.ι) (s : Γ((TauCeti.tensorPow ω m).obj, ⊤)) : Γ(S, C.opens i) :=
  ((tensorPow_basis_bijective ω C m i (C.opens i) (𝟙 (C.opens i))).surjective ((TauCeti.tensorPow ω m).obj.presheaf.map (C.opens i).leTop.op s)).choose
theorem tensorPowBasisCoord_eq_of_smul (m : ℕ) (i : C.ι) (s : Γ((TauCeti.tensorPow ω m).obj, ⊤)) {r : Γ(S, C.opens i)}
    (hr : (TauCeti.tensorPow ω m).obj.presheaf.map (C.opens i).leTop.op s = r • tensorPowBasisSection ω C m i) : tensorPowBasisCoord ω C m i s = r := by
  have h : tensorPowBasisCoord ω C m i s • (TauCeti.tensorPow ω m).obj.presheaf.map (𝟙 (C.opens i)).op (tensorPowBasisSection ω C m i) =
      (TauCeti.tensorPow ω m).obj.presheaf.map (C.opens i).leTop.op s := ((tensorPow_basis_bijective ω C m i (C.opens i) (𝟙 (C.opens i))).surjective _).choose_spec
  apply (tensorPow_basis_bijective ω C m i (C.opens i) (𝟙 (C.opens i))).injective; dsimp only; rw [h, hr, op_id, (TauCeti.tensorPow ω m).obj.presheaf.map_id, ConcreteCategory.id_apply]
/-- Evaluation of `s : Γ(ω^{⊗ m}, ⊤)` on a Tate cusp chart `f : Spec (.of R) ⟶ S` inside `C.opens i`. -/
def tateChartEval (m : ℕ) {R : Type} [CommRing R] (f : Spec (.of R) ⟶ S) (i : C.ι) (hf : ⊤ ≤ f ⁻¹ᵁ C.opens i)
    (s : Γ((TauCeti.tensorPow ω m).obj, ⊤)) : R := (Scheme.ΓSpecIso (.of R)).hom (f.appLE (C.opens i) ⊤ hf (tensorPowBasisCoord ω C m i s))
private lemma tensorPowBasisSection_eq_coord_smul' (k : ℕ) (i : C.ι) : tensorPowBasisSection ω C k i =
    tensorPowCoord ω C k i • trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) := by
  have h := eq_trivializationCoordinate_smul_map_trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) (𝟙 (C.opens i)) (tensorPowBasisSection ω C k i)
  rwa [op_id, (TauCeti.tensorPow ω k).obj.presheaf.map_id, ConcreteCategory.id_apply] at h
private lemma tensorPowUnit_mul_coord' (k : ℕ) (i : C.ι) : tensorPowUnit ω C k i * tensorPowCoord ω C k i = 1 := by
  have hgen : tensorPowUnit ω C k i • (TauCeti.tensorPow ω k).obj.presheaf.map (𝟙 (C.opens i)).op (tensorPowBasisSection ω C k i) =
      trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) := ((tensorPow_basis_bijective ω C k i (C.opens i) (𝟙 (C.opens i))).surjective _).choose_spec
  rw [op_id, (TauCeti.tensorPow ω k).obj.presheaf.map_id, ConcreteCategory.id_apply] at hgen
  have h2 := congrArg (trivializationCoordinate (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) (𝟙 (C.opens i)))
    (show (tensorPowUnit ω C k i * tensorPowCoord ω C k i) • trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) =
      trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) by rw [mul_smul, ← tensorPowBasisSection_eq_coord_smul', hgen])
  rwa [LinearEquiv.map_smul, trivializationCoordinate_trivializationGenerator, smul_eq_mul, mul_one] at h2
end HasseCharts

section HassePowLocal
variable {S : Scheme.{0}} {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {g : ℕ}
  {A : AbelianScheme S} [SmoothOfRelativeDimension g A.toOver.hom] {ω : InvertibleSheaf S} (D : AbelianCartierHasseData p hS g A ω)
/-- Glued `n`-th power `H^n ∈ Γ(ω^{⊗ n(p-1)}, ⊤)` with `H^n|_{U_i} = det(C_i)^n • (gen_i)^{⊗ n(p-1)}`. -/
theorem exists_globalCartierHassePow_local (n : ℕ) :
    ∃ Hn : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤), ∀ i : D.ι, (TauCeti.tensorPow ω (n * (p - 1))).obj.presheaf.map (D.opens i).leTop.op Hn =
        (localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) ^ n • tensorPowBasisSection ω D.toInvertibleTrivCover (n * (p - 1)) i := by
  let C := D.toInvertibleTrivCover; let m := n * (p - 1); let sec (i : D.ι) := (localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) ^ n * tensorPowCoord ω C m i
  obtain ⟨Hn, hHn, -⟩ := exists_unique_globalSection_of_cocycle (TauCeti.tensorPow ω m) (tensorPowTrivCover ω C m) sec fun i j ↦ by
    let pL := (homOfLE (inf_le_left : D.opens i ⊓ D.opens j ≤ D.opens i)).op; let pR := (homOfLE (inf_le_right : D.opens i ⊓ D.opens j ≤ D.opens j)).op
    have huc : S.presheaf.map pL (tensorPowUnit ω C m i) * S.presheaf.map pL (tensorPowCoord ω C m i) = 1 := by rw [← map_mul, tensorPowUnit_mul_coord', map_one]
    have hgl : S.presheaf.map pR ((localCartierHasse Γ(S, D.opens j) (D.cartierMat j)) ^ n) = (D.transMat i j : Matrix (Fin g) (Fin g) _).det ^ m *
        S.presheaf.map pL ((localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) ^ n) := by rw [map_pow, map_pow, D.toGlobalCartierHasseData.gluing i j, mul_pow, ← pow_mul, mul_comm (p - 1) n]
    change S.presheaf.map pR (sec j) = (S.presheaf.map pL (tensorPowUnit ω C m i) * (D.transMat i j : Matrix (Fin g) (Fin g) _).det ^ m * S.presheaf.map pR (tensorPowCoord ω C m j)) * S.presheaf.map pL (sec i)
    dsimp only [sec]; rw [map_mul, map_mul, hgl]
    calc _ = (1 : Γ(S, D.opens i ⊓ D.opens j)) * _ := (one_mul _).symm
      _ = (S.presheaf.map pL (tensorPowUnit ω C m i) * S.presheaf.map pL (tensorPowCoord ω C m i)) * _ := by rw [huc]
      _ = _ := by ring
  exact ⟨Hn, fun i ↦ by rw [hHn i, mul_smul, ← tensorPowBasisSection_eq_coord_smul']⟩
/-- Canonical `n`-th power `H^n ∈ Γ(ω^{⊗ n(p-1)}, ⊤)` of the global Cartier–Hasse invariant. -/
def globalCartierHassePow (n : ℕ) : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤) := Classical.choose (exists_globalCartierHassePow_local D n)
theorem globalCartierHassePow_local (n : ℕ) (i : D.ι) : (TauCeti.tensorPow ω (n * (p - 1))).obj.presheaf.map (D.opens i).leTop.op (globalCartierHassePow D n) =
    (localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) ^ n • tensorPowBasisSection ω D.toInvertibleTrivCover (n * (p - 1)) i :=
  Classical.choose_spec (exists_globalCartierHassePow_local D n) i
theorem tateChartEval_globalCartierHasseSection_eq_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {R : Type} [CommRing R] [CharP R p]
    (f : Spec (.of R) ⟶ S) (i : D.ι) (hf : ⊤ ≤ f ⁻¹ᵁ D.opens i) (hg : g = Module.finrank ℚ F)
    (htate : (D.cartierMat i).map ((Scheme.ΓSpecIso (.of R)).hom.hom.comp (f.appLE (D.opens i) ⊤ hf).hom) = hg ▸ tateCartierMatrix F R p) :
    tateChartEval ω D.toInvertibleTrivCover (p - 1) f i hf D.globalCartierHasseSection = 1 := by
  unfold tateChartEval; rw [tensorPowBasisCoord_eq_of_smul ω D.toInvertibleTrivCover (p - 1) i D.globalCartierHasseSection (D.globalCartierHasseSection_local i)]
  exact (pullback_cartierHasse_chart_and_tate D f i hf).2 hg htate
theorem tateChartEval_globalCartierHassePow_eq_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (n : ℕ) {R : Type} [CommRing R] [CharP R p]
    (f : Spec (.of R) ⟶ S) (i : D.ι) (hf : ⊤ ≤ f ⁻¹ᵁ D.opens i) (hg : g = Module.finrank ℚ F)
    (htate : (D.cartierMat i).map ((Scheme.ΓSpecIso (.of R)).hom.hom.comp (f.appLE (D.opens i) ⊤ hf).hom) = hg ▸ tateCartierMatrix F R p) :
    tateChartEval ω D.toInvertibleTrivCover (n * (p - 1)) f i hf (globalCartierHassePow D n) = 1 := by
  unfold tateChartEval; rw [tensorPowBasisCoord_eq_of_smul ω D.toInvertibleTrivCover (n * (p - 1)) i (globalCartierHassePow D n) (globalCartierHassePow_local D n i),
    map_pow, map_pow, (pullback_cartierHasse_chart_and_tate D f i hf).2 hg htate, one_pow]
end HassePowLocal

/-- `FormalRingQ0 M U hU k` inherits characteristic `p` from `k`. -/
theorem charP_formalRingQ0 {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (k : Type*) [CommRing k] (p : ℕ) [CharP k p] : CharP (FormalRingQ0 M U hU k) p := by
  refine charP_of_injective_algebraMap (R := k) (A := FormalRingQ0 M U hU k) (fun a b hab ↦ ?_) p
  have h := congrArg (fun s : FormalRingQ0 M U hU k ↦ FormalQSeries.constCoeffHom s.1) hab
  have hc (r : k) : FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r := by classical exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
  change FormalQSeries.constCoeffHom (FormalQSeries.constHom a) = FormalQSeries.constCoeffHom (FormalQSeries.constHom b) at h; rwa [hc, hc] at h
private lemma qexp_one_of_eval_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : Type) [CommRing k]
    {t : ∀ c, FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k} (ht : ∀ c, t c = 1) :
    formalTupleToQExp P k (fun c ↦ (t c).1) = (0, fun _ ↦ 1) ∧ ∀ c, FormalQSeries.constCoeffHom (t c).1 = 1 :=
  ⟨by rw [show (fun c ↦ (t c).1) = fun _ ↦ (1 : FormalQSeries F _ k) from funext fun c ↦ congrArg Subtype.val (ht c)]; exact formalTupleToQExp_one P k,
   fun c ↦ by rw [ht c]; exact map_one _⟩

section HasseGlobalTuple
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p]
  {g : ℕ} (hg : g = Module.finrank ℚ F) (Y : NarrowClassGroup F → Scheme.{0}) (hY : ∀ c, (p : Γ(Y c, ⊤)) = 0) (A : ∀ c, AbelianScheme (Y c))
  [∀ c, SmoothOfRelativeDimension g (A c).toOver.hom] (ω : ∀ c, InvertibleSheaf (Y c)) (D : ∀ c, AbelianCartierHasseData p (hY c) g (A c) (ω c))
  (f : ∀ c, Spec (.of (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k)) ⟶ Y c) (i : ∀ c, (D c).ι) (hf : ∀ c, ⊤ ≤ (f c) ⁻¹ᵁ (D c).opens (i c))
  (htate : ∀ c, ((D c).cartierMat (i c)).map ((Scheme.ΓSpecIso _).hom.hom.comp ((f c).appLE ((D c).opens (i c)) ⊤ (hf c)).hom) =
    hg ▸ tateCartierMatrix F (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k) p)
include hg htate
/-- Global Hasse invariant `q`-expansion `= (0, fun _ ↦ 1)` AND every constant term `= 1` at every `p`. -/
theorem qexp_globalCartierHasseSection_eq_one :
    formalTupleToQExp P k (fun c ↦ (tateChartEval (ω c) (D c).toInvertibleTrivCover (p - 1) (f c) (i c) (hf c) (D c).globalCartierHasseSection).1) = (0, fun _ ↦ 1) ∧
    ∀ c, FormalQSeries.constCoeffHom (tateChartEval (ω c) (D c).toInvertibleTrivCover (p - 1) (f c) (i c) (hf c) (D c).globalCartierHasseSection).1 = 1 :=
  qexp_one_of_eval_one P k fun c ↦
    let _ : CharP (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k) p := charP_formalRingQ0 _ _ _ k p
    tateChartEval_globalCartierHasseSection_eq_one (D c) (f c) (i c) (hf c) hg (htate c)
/-- Higher-power global Hasse invariant `q`-expansion: for EVERY `n : ℕ`, `H^n` has `q`-expansion `(0, fun _ ↦ 1)` and constant terms `= 1`. -/
theorem qexp_globalCartierHassePow_eq_one (n : ℕ) :
    formalTupleToQExp P k (fun c ↦ (tateChartEval (ω c) (D c).toInvertibleTrivCover (n * (p - 1)) (f c) (i c) (hf c) (globalCartierHassePow (D c) n)).1) = (0, fun _ ↦ 1) ∧
    ∀ c, FormalQSeries.constCoeffHom (tateChartEval (ω c) (D c).toInvertibleTrivCover (n * (p - 1)) (f c) (i c) (hf c) (globalCartierHassePow (D c) n)).1 = 1 :=
  qexp_one_of_eval_one P k fun c ↦
    let _ : CharP (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k) p := charP_formalRingQ0 _ _ _ k p
    tateChartEval_globalCartierHassePow_eq_one (D c) n (f c) (i c) (hf c) hg (htate c)
end HasseGlobalTuple

/-- Constant `1` on `GL₂(𝔸ᶠ)` lies in `C_pkSpace p (n * (p - 1)) 1 k` over char `p` (incl. `p = 2`). -/
theorem const_one_mem_C_pkSpace_hassePow {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (k : Type*) [CommRing k] [CharP k p] :
    (fun _ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (1 : k)) ∈ C_pkSpace p ((n * (p - 1) : ℕ) : ℤ) 1 k := by
  by_cases hp2 : p = 2
  · subst hp2; have hneg1 : (-1 : k) = 1 := by have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2; linear_combination -h2
    have h0 := const_one_mem_C_pkSpace_levelOne (F := F) (p := 2) (k := 0) ⟨0, rfl⟩ k
    exact ⟨h0.1, h0.2.1, fun _ b _ ↦ by unfold borelSign; split_ifs <;> simp [hneg1]⟩
  · obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    exact const_one_mem_C_pkSpace_levelOne ⟨n * m, by have hsub : p - 1 = 2 * m := (by omega); rw [hsub]; push_cast; ring⟩ k
end HasseQExp
end Lib.HilbertModularForms.Geometry.Engine
