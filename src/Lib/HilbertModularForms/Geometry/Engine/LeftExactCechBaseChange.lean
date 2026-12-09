module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma

/-!
# Left-Exact Čech Base-Change Functor `B ↦ ker(∏ B ⊗ M_i → ∏ B ⊗ N_j)` & Arbitrary-Module Descent

Provides the exact algebraic engine for defining `AlgHMF k 𝔫 B` over EVERY `O`-module `B`
(including `p = 2`, weight `k = 1`, torsion `ℤ/p^n`, and non-f.g. modules like `FractionRing O`)
without forcing mod-`p` forms like the Hasse invariant `H` to lift to characteristic `0`:
1. `cechSections D B` is functorial and left-exact in `B`.
2. DVR PID dévissage (`cechSections_qexp_injective_all_of_dvr`): injectivity of `qexp` on `O` and
   on the residue field `O ⧸ (ϖ)` implies injectivity on EVERY `O`-module `B`.
3. Exact `q`-expansion descent (`cechSections_qexp_descent_all_of_dvr`) for every injective
   `f : B₁ →ₗ[O] B₂` (directly discharging `AlgHMFData.qexpAlg_injective` & `qexpAlg_descent`).
-/

@[expose] public section

noncomputable section

open LinearMap TensorProduct
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Finite flat affine Čech presentation of global sections `ker(δ : ∏ M_i → ∏ N_j)` over `O`. -/
structure FlatCechDatum (O : Type) [CommRing O] where
  I : Type
  J : Type
  [instFintypeI : Fintype I]
  [instFintypeJ : Fintype J]
  M : I → Type
  N : J → Type
  [instAddM : ∀ i, AddCommGroup (M i)]
  [instModM : ∀ i, Module O (M i)]
  [instFlatM : ∀ i, Module.Flat O (M i)]
  [instAddN : ∀ j, AddCommGroup (N j)]
  [instModN : ∀ j, Module O (N j)]
  [instFlatN : ∀ j, Module.Flat O (N j)]
  δ : (∀ i, M i) →ₗ[O] (∀ j, N j)

attribute [instance] FlatCechDatum.instFintypeI FlatCechDatum.instFintypeJ
  FlatCechDatum.instAddM FlatCechDatum.instModM FlatCechDatum.instFlatM
  FlatCechDatum.instAddN FlatCechDatum.instModN FlatCechDatum.instFlatN

variable {O : Type} [CommRing O]

/-- Component matrix entry `M i →ₗ[O] N j` of `D.δ`. -/
def FlatCechDatum.entry (D : FlatCechDatum O) (i : D.I) (j : D.J) : D.M i →ₗ[O] D.N j :=
  open Classical in
  (LinearMap.proj j).comp (D.δ.comp (LinearMap.single O D.M i))

/-- Base-changed Čech differential `(∀ i, B ⊗[O] M i) →ₗ[O] (∀ j, B ⊗[O] N j)`. -/
def cechDiff (D : FlatCechDatum O) (B : Type) [AddCommGroup B] [Module O B] :
    (∀ i, B ⊗[O] D.M i) →ₗ[O] (∀ j, B ⊗[O] D.N j) :=
  LinearMap.pi fun j ↦
    ∑ i : D.I, (LinearMap.lTensor B (D.entry i j)).comp (LinearMap.proj i)

/-- Global sections with arbitrary `O`-module coefficients `B`: `ker(cechDiff D B)`. -/
abbrev cechSections (D : FlatCechDatum O) (B : Type) [AddCommGroup B] [Module O B] : Type :=
  LinearMap.ker (cechDiff D B)

/-- Functorial pushforward `cechSections D B₁ →ₗ[O] cechSections D B₂` along `f : B₁ →ₗ[O] B₂`. -/
def cechMap (D : FlatCechDatum O) {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁]
    [AddCommGroup B₂] [Module O B₂] (f : B₁ →ₗ[O] B₂) :
    cechSections D B₁ →ₗ[O] cechSections D B₂ where
  toFun x :=
    ⟨fun i ↦ LinearMap.rTensor (D.M i) f (x.1 i), by
      rw [LinearMap.mem_ker]
      ext j
      have hx : cechDiff D B₁ x.1 j = 0 := congrFun (LinearMap.mem_ker.mp x.2) j
      have h0 : LinearMap.rTensor (D.N j) f (cechDiff D B₁ x.1 j) = 0 := by rw [hx, map_zero]
      rw [Pi.zero_apply, ← h0]
      simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor]⟩
  map_add' x y := Subtype.ext <| funext fun i ↦ map_add (LinearMap.rTensor (D.M i) f) (x.1 i) (y.1 i)
  map_smul' r x := Subtype.ext <| funext fun i ↦ map_smul (LinearMap.rTensor (D.M i) f) r (x.1 i)

private lemma rTensor_cechDiff (D : FlatCechDatum O) {B₁ B₂ : Type}
    [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (y : ∀ i, B₁ ⊗[O] D.M i) (j : D.J) :
    LinearMap.rTensor (D.N j) f (cechDiff D B₁ y j) =
      cechDiff D B₂ (fun i ↦ LinearMap.rTensor (D.M i) f (y i)) j := by
  simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor]

private lemma exists_cechMap_eq_of_injective (D : FlatCechDatum O) {B₁ B₂ : Type}
    [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    {f : B₁ →ₗ[O] B₂} (hf : Function.Injective f) (x : cechSections D B₂)
    (hx : ∀ i, ∃ y : B₁ ⊗[O] D.M i, LinearMap.rTensor (D.M i) f y = x.1 i) :
    ∃ x₁ : cechSections D B₁, cechMap D f x₁ = x := by
  choose y hy using hx
  refine ⟨⟨y, LinearMap.mem_ker.mpr <| funext fun j ↦ ?_⟩, Subtype.ext <| funext hy⟩
  apply Module.Flat.rTensor_preserves_injective_linearMap f hf
  rw [rTensor_cechDiff, Pi.zero_apply, map_zero]
  convert congrFun (LinearMap.mem_ker.mp x.2) j using 2
  exact funext hy

theorem cechMap_id (D : FlatCechDatum O) (B : Type) [AddCommGroup B] [Module O B] :
    cechMap D (LinearMap.id : B →ₗ[O] B) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp [cechMap, LinearMap.rTensor_id]

theorem cechMap_comp (D : FlatCechDatum O) {B₁ B₂ B₃ : Type}
    [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    [AddCommGroup B₃] [Module O B₃] (g : B₂ →ₗ[O] B₃) (f : B₁ →ₗ[O] B₂) :
    cechMap D (g ∘ₗ f) = cechMap D g ∘ₗ cechMap D f :=
  LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp [cechMap, LinearMap.rTensor_comp]

theorem cechMap_injective_of_injective (D : FlatCechDatum O) {B₁ B₂ : Type}
    [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    {f : B₁ →ₗ[O] B₂} (hf : Function.Injective f) :
    Function.Injective (cechMap D f) := by
  intro x y hxy
  refine Subtype.ext <| funext fun i ↦ ?_
  have hi : LinearMap.rTensor (D.M i) f (x.1 i) = LinearMap.rTensor (D.M i) f (y.1 i) :=
    congrFun (congrArg Subtype.val hxy) i
  exact Module.Flat.rTensor_preserves_injective_linearMap f hf hi

theorem cechMap_exact_of_shortExact (D : FlatCechDatum O) {B₁ B₂ B₃ : Type}
    [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    [AddCommGroup B₃] [Module O B₃] {f : B₁ →ₗ[O] B₂} {g : B₂ →ₗ[O] B₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (cechMap D f) (cechMap D g) := by
  intro x
  constructor
  · intro hgx
    refine exists_cechMap_eq_of_injective D hf x fun i ↦ ?_
    have hi : LinearMap.rTensor (D.M i) g (x.1 i) = 0 := congrFun (congrArg Subtype.val hgx) i
    exact (rTensor_exact (D.M i) hex hg (x.1 i)).mp hi
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← cechMap_comp, hex.linearMap_comp_eq_zero]
    ext i
    simp [cechMap]

private lemma qexp_inj_of_shortExact (D : FlatCechDatum O) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    {B₁ B₂ B₃ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    [AddCommGroup B₃] [Module O B₃] {f : B₁ →ₗ[O] B₂} {g : B₂ →ₗ[O] B₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (h₁ : Function.Injective (qexp B₁)) (h₃ : Function.Injective (qexp B₃)) :
    Function.Injective (qexp B₂) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hgx : qexp B₃ (cechMap D g x) = 0 := funext fun idx ↦ by simp [hnat, hx]
  obtain ⟨y, rfl⟩ := (cechMap_exact_of_shortExact D hf hg hex x).mp
    ((injective_iff_map_eq_zero _).mp h₃ _ hgx)
  have hy : qexp B₁ y = 0 := funext fun idx ↦ hf <| by
    rw [Pi.zero_apply, ← hnat, hx, Pi.zero_apply, map_zero]
  rw [(injective_iff_map_eq_zero _).mp h₁ y hy, map_zero]

private lemma qexp_inj_of_basis (D : FlatCechDatum O) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    {R : Type} [CommRing R] [Algebra O R] (hinjR : Function.Injective (qexp R))
    {F : Type} [AddCommGroup F] [Module O F] [Module R F] [IsScalarTower O R F]
    {n : ℕ} (b : Module.Basis (Fin n) R F) :
    Function.Injective (qexp F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let π : Fin n → F →ₗ[O] R := fun k ↦ (b.coord k).restrictScalars O
  let σ : Fin n → R →ₗ[O] F := fun k ↦ (LinearMap.toSpanSingleton R F (b k)).restrictScalars O
  have hπ : ∀ k i, LinearMap.rTensor (D.M i) (π k) (x.1 i) = 0 := by
    intro k i
    have hqx : qexp R (cechMap D (π k) x) = 0 := funext fun idx ↦ by simp [hnat, hx]
    have hcx : cechMap D (π k) x = 0 := (injective_iff_map_eq_zero _).mp hinjR _ hqx
    exact congrFun (congrArg Subtype.val hcx) i
  refine Subtype.ext <| funext fun i ↦ ?_
  have hsum : ∀ u : F ⊗[O] D.M i,
      u = ∑ k : Fin n, LinearMap.rTensor (D.M i) (σ k) (LinearMap.rTensor (D.M i) (π k) u) := by
    intro u
    induction u with
    | tmul v m =>
      simp only [LinearMap.rTensor_tmul, π, σ, LinearMap.coe_restrictScalars,
        LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
      rw [← TensorProduct.sum_tmul, b.sum_equivFun v]
    | add u₁ u₂ ih₁ ih₂ =>
      simp_rw [map_add, Finset.sum_add_distrib, ← ih₁, ← ih₂]
  rw [hsum (x.1 i)]
  simp [hπ]

private lemma qexp_inj_of_pow_smul_eq_zero [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjK : Function.Injective (qexp (O ⧸ Ideal.span {ϖ})))
    (n : ℕ) :
    ∀ (T : Type) [AddCommGroup T] [Module O T] [Module.Finite O T],
      (∀ t : T, ϖ ^ n • t = 0) → Function.Injective (qexp T) := by
  induction n with
  | zero =>
    intro T _ _ _ hT
    have : Subsingleton T := ⟨fun a b ↦ by
      rw [← one_smul O a, ← pow_zero ϖ, hT a, ← one_smul O b, ← pow_zero ϖ, hT b]⟩
    have : ∀ i, Subsingleton (T ⊗[O] D.M i) := fun i ↦ ⟨fun u v ↦ by
      have hz : ∀ w : T ⊗[O] D.M i, w = 0 := fun w ↦ by
        induction w with
        | tmul t m => rw [Subsingleton.elim t 0, TensorProduct.zero_tmul]
        | add w₁ w₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [hz u, hz v]⟩
    have : Subsingleton (cechSections D T) := ⟨fun x y ↦ Subtype.ext <| funext fun _ ↦
      Subsingleton.elim _ _⟩
    exact Function.injective_of_subsingleton _
  | succ m ih =>
    intro T _ _ _ hT
    let K := Submodule.torsionBy O T ϖ
    have hK_inj : Function.Injective (qexp K) := by
      have : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
      let : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field (Ideal.span {ϖ})
      have : Module.Finite O K := inferInstance
      have : Module.Finite (O ⧸ Ideal.span {ϖ}) K := Module.Finite.of_restrictScalars_finite O _ _
      obtain ⟨_, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O ⧸ Ideal.span {ϖ}) (M := K)
      exact qexp_inj_of_basis D QIdx qexp hnat hinjK b
    have hQ_inj : Function.Injective (qexp (T ⧸ K)) := by
      refine ih (T ⧸ K) fun q ↦ ?_
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective K q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_torsionBy_iff, smul_smul, ← pow_succ', hT t]
    exact qexp_inj_of_shortExact D QIdx qexp hnat K.injective_subtype
      (Submodule.mkQ_surjective K) (LinearMap.exact_subtype_mkQ K) hK_inj hQ_inj

private lemma qexp_inj_fg_of_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjO : Function.Injective (qexp O))
    (hinjK : Function.Injective (qexp (O ⧸ Ideal.span {ϖ})))
    (B : Type) [AddCommGroup B] [Module O B] [Module.Finite O B] :
    Function.Injective (qexp B) := by
  let T := Submodule.torsion O B
  have hT_inj : Function.Injective (qexp T) := by
    have : Module.Finite O T := inferInstance
    obtain ⟨a, ha_ann, ha_nzd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
      (Submodule.torsion_isTorsion (R := O) (M := B))
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero ha_nzd) hϖ
    refine qexp_inj_of_pow_smul_eq_zero D hϖ QIdx qexp hnat hinjK n T fun t ↦ ?_
    have hat : ((u : O) * ϖ ^ n) • t = 0 := Submodule.mem_annihilator.mp ha_ann t Submodule.mem_top
    calc ϖ ^ n • t = (↑u⁻¹ : O) • (((u : O) * ϖ ^ n) • t) := by
          rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [hat, smul_zero]
  have hF_inj : Function.Injective (qexp (B ⧸ T)) := by
    obtain ⟨_, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := B ⧸ T)
    exact qexp_inj_of_basis D QIdx qexp hnat hinjO b
  exact qexp_inj_of_shortExact D QIdx qexp hnat T.injective_subtype
    (Submodule.mkQ_surjective T) (LinearMap.exact_subtype_mkQ T) hT_inj hF_inj

theorem cechSections_qexp_injective_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjO : Function.Injective (qexp O))
    (hinjK : Function.Injective (qexp (O ⧸ Ideal.span {ϖ})))
    (B : Type) [AddCommGroup B] [Module O B] :
    Function.Injective (qexp B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  choose J hJfg y hy using fun i ↦ Submodule.exists_fg_le_eq_rTensor_subtype (R := O) (x.1 i)
  let B₀ : Submodule O B := ⨆ i : D.I, J i
  have : Module.Finite O B₀ := Module.Finite.iff_fg.mpr (Submodule.fg_iSup J hJfg)
  obtain ⟨x₀, rfl⟩ := exists_cechMap_eq_of_injective D B₀.injective_subtype x fun i ↦
    ⟨LinearMap.rTensor (D.M i) (Submodule.inclusion (le_iSup J i)) (y i), by
      rw [← LinearMap.rTensor_comp_apply, hy i]; rfl⟩
  have hx₀ : qexp B₀ x₀ = 0 := funext fun idx ↦ B₀.injective_subtype <| by
    rw [Pi.zero_apply, ← hnat, hx, Pi.zero_apply, map_zero]
  rw [(injective_iff_map_eq_zero _).mp
    (qexp_inj_fg_of_dvr D hϖ QIdx qexp hnat hinjO hinjK B₀) x₀ hx₀, map_zero]

theorem cechSections_qexp_descent_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjO : Function.Injective (qexp O))
    (hinjK : Function.Injective (qexp (O ⧸ Ideal.span {ϖ})))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (hf : Function.Injective f) (x : cechSections D B₂) (q : QIdx → B₁)
    (hxq : qexp B₂ x = f ∘ q) :
    ∃ x₁ : cechSections D B₁, cechMap D f x₁ = x := by
  let g := (LinearMap.range f).mkQ
  have hex : Function.Exact f g := fun b₂ ↦
    (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range
  have hgx : qexp (B₂ ⧸ LinearMap.range f) (cechMap D g x) = 0 := funext fun idx ↦ by
    rw [hnat, hxq, Function.comp_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨q idx, rfl⟩
  have hinjQ := cechSections_qexp_injective_all_of_dvr D hϖ QIdx qexp hnat hinjO hinjK
    (B₂ ⧸ LinearMap.range f)
  exact (cechMap_exact_of_shortExact D hf (Submodule.mkQ_surjective _) hex x).mp
    ((injective_iff_map_eq_zero _).mp hinjQ _ hgx)

/-- `cechSections D B` is trivial when the coefficient module `B` is trivial. -/
theorem cechSections_subsingleton (D : FlatCechDatum O) (B : Type) [AddCommGroup B] [Module O B]
    [Subsingleton B] : Subsingleton (cechSections D B) := by
  have : ∀ i, Subsingleton (B ⊗[O] D.M i) := fun i ↦ ⟨fun u v ↦ by
    have hz : ∀ w : B ⊗[O] D.M i, w = 0 := fun w ↦ by
      induction w with
      | tmul t m => rw [Subsingleton.elim t 0, TensorProduct.zero_tmul]
      | add w₁ w₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    rw [hz u, hz v]⟩
  exact ⟨fun x y ↦ Subtype.ext <| funext fun _ ↦ Subsingleton.elim _ _⟩

/-- Residue-field injectivity of `qexp` alone gives injectivity on EVERY `O`-module killed by a
power of the uniformizer; no injectivity on `O` itself is needed. -/
theorem cechSections_qexp_injective_of_pow_smul_eq_zero [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjK : Function.Injective (qexp (O ⧸ Ideal.span {ϖ}))) (n : ℕ)
    (B : Type) [AddCommGroup B] [Module O B] (hB : ∀ b : B, ϖ ^ n • b = 0) :
    Function.Injective (qexp B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  choose J hJfg y hy using fun i ↦ Submodule.exists_fg_le_eq_rTensor_subtype (R := O) (x.1 i)
  let B₀ : Submodule O B := ⨆ i : D.I, J i
  have : Module.Finite O B₀ := Module.Finite.iff_fg.mpr (Submodule.fg_iSup J hJfg)
  obtain ⟨x₀, rfl⟩ := exists_cechMap_eq_of_injective D B₀.injective_subtype x fun i ↦
    ⟨LinearMap.rTensor (D.M i) (Submodule.inclusion (le_iSup J i)) (y i), by
      rw [← LinearMap.rTensor_comp_apply, hy i]; rfl⟩
  have hx₀ : qexp B₀ x₀ = 0 := funext fun idx ↦ B₀.injective_subtype <| by
    rw [Pi.zero_apply, ← hnat, hx, Pi.zero_apply, map_zero]
  have hB₀ : ∀ t : B₀, ϖ ^ n • t = 0 := fun t ↦ Subtype.ext <| by
    rw [Submodule.coe_smul, hB, Submodule.coe_zero]
  rw [(injective_iff_map_eq_zero _).mp
    (qexp_inj_of_pow_smul_eq_zero D hϖ QIdx qexp hnat hinjK n B₀ hB₀) x₀ hx₀, map_zero]

/-- `q`-expansion descent along an injective `f : B₁ →ₗ[O] B₂`, given injectivity of `qexp` on the
cokernel `B₂ ⧸ range f` only. -/
theorem cechSections_qexp_descent_of_injective_coker (D : FlatCechDatum O) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (hf : Function.Injective f)
    (hinjQ : Function.Injective (qexp (B₂ ⧸ LinearMap.range f)))
    (x : cechSections D B₂) (q : QIdx → B₁) (hxq : qexp B₂ x = f ∘ q) :
    ∃ x₁ : cechSections D B₁, cechMap D f x₁ = x := by
  let g := (LinearMap.range f).mkQ
  have hex : Function.Exact f g := fun b₂ ↦
    (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range
  have hgx : qexp (B₂ ⧸ LinearMap.range f) (cechMap D g x) = 0 := funext fun idx ↦ by
    rw [hnat, hxq, Function.comp_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨q idx, rfl⟩
  exact (cechMap_exact_of_shortExact D hf (Submodule.mkQ_surjective _) hex x).mp
    ((injective_iff_map_eq_zero _).mp hinjQ _ hgx)

end Lib.HilbertModularForms.Geometry.Engine
