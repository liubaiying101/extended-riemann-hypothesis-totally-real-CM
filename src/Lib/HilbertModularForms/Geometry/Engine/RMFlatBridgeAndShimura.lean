module
public import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
public import Lib.HilbertModularForms.Geometry.Engine.LeftExactCechBaseChange
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Geometry.Euclidean.Projection
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Lib.HilbertModularForms.Geometry.Engine.GaloisDescentQExp
import Lib.HilbertModularForms.Geometry.Engine.IntegralDiamondFromAlgHMF
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
/-! # `A6` Flat Bridges (`flatBridge_to` & `flatBridge_of`) and Shimura Rationality (`Clauses 1 & 2`) -/
@[expose] public section
noncomputable section
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields TensorProduct Lib.HilbertModularForms Lib.HilbertModularForms.Silliman Lib.BrumerStark
open scoped nonZeroDivisors NumberField TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. Linear-algebraic descent of `q`-expansions from `ℂ` to `K` -/
section QExpLinearDescent

theorem exists_finset_tmul_basis {K L M ι : Type*} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup M] [Module K M] (B : Module.Basis ι K L) (z : L ⊗[K] M) :
    ∃ (s : Finset ι) (m : ι → M), z = ∑ i ∈ s, B i ⊗ₜ[K] m i := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    refine ⟨(B.repr c).support, fun i ↦ B.repr c i • m, ?_⟩
    have hc : ∑ i ∈ (B.repr c).support, B.repr c i • B i = c := by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr c
    conv_lhs => rw [← hc]
    rw [TensorProduct.sum_tmul]; exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul (B.repr c i) (B i) m
  | add _ _ h₁ h₂ =>
    rcases h₁ with ⟨s₁, m₁, rfl⟩; rcases h₂ with ⟨s₂, m₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then m₁ i else 0) + (if i ∈ s₂ then m₂ i else 0), ?_⟩
    simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]; congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ hi ↦ by simp [hi])]; exact Finset.sum_congr rfl fun _ hi ↦ by simp [hi]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ hi ↦ by simp [hi])]; exact Finset.sum_congr rfl fun _ hi ↦ by simp [hi]

private lemma exists_basis_with_one (K L : Type*) [Field K] [Ring L] [Nontrivial L] [Algebra K L] :
    ∃ (s : Set L) (B : Module.Basis s K L) (e₀ : s), B e₀ = 1 := by
  have h1 : LinearIndepOn K id ({(1 : L)} : Set L) := by
    rw [linearIndepOn_iff']; intro s g hs hsum i hi; have hi1 : i = 1 := Set.mem_singleton_iff.mp (hs hi)
    rw [Finset.sum_eq_single 1 (fun _ hj hne ↦ absurd (Set.mem_singleton_iff.mp (hs hj)) hne) (fun h ↦ absurd (hi1 ▸ hi) h)] at hsum; subst hi1; simpa [Algebra.smul_def] using hsum
  exact ⟨_, Module.Basis.extend h1, ⟨1, h1.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)⟩, by simp [Module.Basis.extend_apply_self]⟩

/-- **Linear-algebraic `q`-expansion descent from `ℂ` to `K`.** -/
theorem exists_descent_of_qExp_in_field {F : Type} [Field F] [NumberField F] {K : Type*} [Field K] [Algebra K ℂ]
    {M : Type*} [AddCommGroup M] [Module K M] (qM : M →ₗ[K] QExpansion F K) (hqM : Function.Injective qM)
    (qC : (ℂ ⊗[K] M) →ₗ[ℂ] QExpansion F ℂ) (hqC : ∀ (c : ℂ) (m : M), qC (c ⊗ₜ[K] m) = c • QExpansion.map (algebraMap K ℂ) (qM m))
    {z : ℂ ⊗[K] M} {q : QExpansion F K} (hz : qC z = QExpansion.map (algebraMap K ℂ) q) :
    ∃! m : M, (1 : ℂ) ⊗ₜ[K] m = z ∧ qM m = q := by
  classical
  obtain ⟨ι, B, e₀, he₀⟩ := exists_basis_with_one K ℂ; obtain ⟨s, m₀, rfl⟩ := exists_finset_tmul_basis B z
  let s' : Finset ι := insert e₀ s; let m : ι → M := fun i ↦ if i ∈ s then m₀ i else 0
  have hz_eq : ∑ i ∈ s, B i ⊗ₜ[K] m₀ i = ∑ i ∈ s', B i ⊗ₜ[K] m i := by rw [← Finset.sum_subset (Finset.subset_insert e₀ s) (fun _ _ hi ↦ by simp [m, hi])]; exact Finset.sum_congr rfl fun _ hi ↦ by simp [m, hi]
  rw [hz_eq] at hz ⊢
  have hcoord : ∀ (f : QExpansion F K → K) (fC : QExpansion F ℂ →+ ℂ), (∀ c x, fC (c • QExpansion.map (algebraMap K ℂ) x) = c * algebraMap K ℂ (f x)) → ∀ i ∈ s', f (qM (m i)) = if i = e₀ then f q else 0 := fun f fC hf_smul i hi ↦ by
    have hsum_eq : ∑ j ∈ s', (f (qM (m j)) - if j = e₀ then f q else 0) • B j = 0 := by
      have h1 := congrArg fC hz; rw [map_sum qC, map_sum fC] at h1
      have hL : ∑ j ∈ s', fC (qC (B j ⊗ₜ[K] m j)) = ∑ j ∈ s', f (qM (m j)) • B j := Finset.sum_congr rfl fun j _ ↦ by rw [hqC, hf_smul, Algebra.smul_def, mul_comm]
      have hR : fC (QExpansion.map (algebraMap K ℂ) q) = ∑ j ∈ s', (if j = e₀ then f q else 0) • B j := by simp only [s', ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_insert_self, ↓reduceIte]; have h1s := hf_smul 1 q; rw [one_smul, one_mul] at h1s; rw [h1s, Algebra.smul_def, he₀, mul_one]
      rw [hL, hR] at h1; simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h1
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp B.linearIndependent) s' _ hsum_eq i hi)
  have hq_all : ∀ i ∈ s', qM (m i) = if i = e₀ then q else 0 := fun i hi ↦ by
    have h1 := fun 𝔪 ↦ hcoord (fun x ↦ x.1 𝔪) ⟨⟨fun x ↦ x.1 𝔪, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) i hi
    have h2 := fun cl ↦ hcoord (fun x ↦ x.2 cl) ⟨⟨fun x ↦ x.2 cl, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) i hi
    by_cases h : i = e₀ <;> (simp only [h, ↓reduceIte] at h1 h2 ⊢; exact Prod.ext (funext h1) (funext h2))
  have hme₀ : qM (m e₀) = q := by simpa using hq_all e₀ (Finset.mem_insert_self e₀ s)
  have hm_zero : ∀ i ∈ s', i ≠ e₀ → m i = 0 := fun i hi hne ↦ hqM (by rw [hq_all i hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), map_zero])
  refine ⟨m e₀, ⟨?_, hme₀⟩, fun m' ⟨_, hq'⟩ ↦ hqM (hq'.trans hme₀.symm)⟩
  rw [Finset.sum_eq_single e₀ (fun i hi hne ↦ by rw [hm_zero i hi hne, TensorProduct.tmul_zero]) (fun h ↦ absurd (Finset.mem_insert_self e₀ s) h), he₀]

/-- Base change of `ker cM` over a field `K`: every element of `ker (lTensor ℂ cM)` splits over `ker cM`. -/
theorem exists_finset_tmul_mem_ker_of_lTensor_eq_zero {K : Type*} [Field K] [Algebra K ℂ]
    {M C : Type*} [AddCommGroup M] [Module K M] [AddCommGroup C] [Module K C]
    (cM : M →ₗ[K] C) {z : ℂ ⊗[K] M} (hz : LinearMap.lTensor ℂ cM z = 0) :
    ∃ (n : ℕ) (b : Fin n → ℂ) (m : Fin n → M), (∀ i, m i ∈ LinearMap.ker cM) ∧ z = ∑ i : Fin n, b i ⊗ₜ[K] m i := by
  classical
  let B := Module.Basis.ofVectorSpace K ℂ; obtain ⟨s, m, rfl⟩ := exists_finset_tmul_basis B z; let e := s.equivFin
  have hm_ker : ∀ j ∈ s, m j ∈ LinearMap.ker cM := fun j hj ↦ by
    rw [LinearMap.mem_ker]; have h1 := congrArg (fun u ↦ (TensorProduct.lid K C) (LinearMap.rTensor C (B.coord j) u)) hz
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, TensorProduct.lid_tmul, map_zero] at h1
    rw [Finset.sum_eq_single j (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hj h)] at h1; simpa using h1
  refine ⟨s.card, fun k ↦ B (e.symm k).1, fun k ↦ m (e.symm k).1, fun k ↦ hm_ker _ (e.symm k).2, ?_⟩
  rw [← Finset.sum_attach s (fun x ↦ B x ⊗ₜ[K] m x)]; exact (Equiv.sum_comp e.symm (fun x : s ↦ B x.1 ⊗ₜ[K] m x.1)).symm

end QExpLinearDescent

/-! ### 2. Flat Čech base change and GAGA `flatBridge_of` / `flatBridge_to` -/
section FlatBridges

/-- Natural `B`-module structure on `cechSections D B` via `cechMap D (Algebra.lmul O₀ B b)`. -/
@[instance_reducible] def cechSectionsAlgModule {O₀ : Type} [CommRing O₀] (D : FlatCechDatum O₀) (B : Type) [CommRing B] [Algebra O₀ B] : Module B (cechSections D B) where
  smul b x := cechMap D (Algebra.lmul O₀ B b) x
  one_smul x := by change cechMap D (Algebra.lmul O₀ B 1) x = x; rw [map_one, show (1 : B →ₗ[O₀] B) = LinearMap.id from rfl, cechMap_id]; rfl
  mul_smul a b x := by change cechMap D (Algebra.lmul O₀ B (a * b)) x = _; rw [map_mul, show Algebra.lmul O₀ B a * Algebra.lmul O₀ B b = Algebra.lmul O₀ B a ∘ₗ Algebra.lmul O₀ B b from rfl, cechMap_comp]; rfl
  smul_zero _ := map_zero _; smul_add _ _ _ := map_add _ _ _
  add_smul a b x := Subtype.ext <| funext fun i ↦ by change LinearMap.rTensor (D.M i) (Algebra.lmul O₀ B (a + b)) (x.1 i) = _; rw [map_add, LinearMap.rTensor_add]; rfl
  zero_smul x := Subtype.ext <| funext fun i ↦ by change LinearMap.rTensor (D.M i) (Algebra.lmul O₀ B 0) (x.1 i) = 0; rw [map_zero, LinearMap.rTensor_zero]; rfl

instance instModuleCechSectionsComplex {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] ℂ] (D : FlatCechDatum ℤ_[p]) : Module ℂ (cechSections D ℂ) := cechSectionsAlgModule D ℂ

/-- Flat base-change equivalence `L ⊗[K] cechSections D K ≃ₗ[L] cechSections D L`. -/
def cechSectionsBaseChangeEquiv {O₀ : Type} [CommRing O₀] (D : FlatCechDatum O₀) (K : Type) [Field K] [Algebra O₀ K] (L : Type) [CommRing L] [Algebra O₀ L] [Algebra K L] [IsScalarTower O₀ K L] :
    letI := cechSectionsAlgModule D K; letI := cechSectionsAlgModule D L; (L ⊗[K] cechSections D K) ≃ₗ[L] cechSections D L := by
  classical
  letI : Module K (cechSections D K) := cechSectionsAlgModule D K; letI : Module L (cechSections D L) := cechSectionsAlgModule D L
  letI : Module K (cechSections D L) := Module.compHom (cechSections D L) (algebraMap K L); haveI : IsScalarTower K L (cechSections D L) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let inc : K →ₗ[O₀] L := (Algebra.linearMap K L).restrictScalars O₀
  let φ_c (c : L) : cechSections D K →ₗ[K] cechSections D L := { toFun := fun x ↦ c • cechMap D inc x, map_add' := fun _ _ ↦ by rw [map_add, smul_add], map_smul' := fun k x ↦ by change cechMap D (Algebra.lmul O₀ L c) (cechMap D inc (cechMap D (Algebra.lmul O₀ K k) x)) = cechMap D (Algebra.lmul O₀ L (algebraMap K L k)) (cechMap D (Algebra.lmul O₀ L c) (cechMap D inc x)); simp_rw [← LinearMap.comp_apply, ← cechMap_comp]; exact congrFun (congrArg DFunLike.coe (congrArg (cechMap D) (LinearMap.ext fun r ↦ by simp [inc, mul_left_comm]))) x }
  let φ : (L ⊗[K] cechSections D K) →ₗ[L] cechSections D L := AlgebraTensorModule.lift { toFun := φ_c, map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ add_smul c₁ c₂ _, map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ mul_smul c₁ c₂ _ }
  let B := Module.Basis.ofVectorSpace K L; let π := fun α ↦ (B.coord α).restrictScalars O₀; let σ := fun α ↦ (LinearMap.toSpanSingleton K L (B α)).restrictScalars O₀
  have hφ_basis : ∀ α (x : cechSections D K), φ (B α ⊗ₜ[K] x) = cechMap D (σ α) x := fun α x ↦ by change cechMap D (Algebra.lmul O₀ L (B α)) (cechMap D inc x) = cechMap D (σ α) x; rw [← LinearMap.comp_apply, ← cechMap_comp]; exact congrFun (congrArg DFunLike.coe (congrArg (cechMap D) (LinearMap.ext fun k ↦ by simp [σ, inc, Algebra.smul_def, mul_comm]))) x
  have hπσ : ∀ α β, (π β).comp (σ α) = if α = β then LinearMap.id else 0 := fun α β ↦ LinearMap.ext fun _ ↦ by by_cases h : α = β <;> simp [π, σ, h]
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz; obtain ⟨s, x, rfl⟩ := exists_finset_tmul_basis B z
    refine Finset.sum_eq_zero fun β hβ ↦ ?_; have h0 := congrArg (cechMap D (π β)) hz; rw [map_zero, map_sum, map_sum] at h0
    have hterm : ∀ α ∈ s, cechMap D (π β) (φ (B α ⊗ₜ[K] x α)) = if α = β then x α else 0 := fun α _ ↦ by
      rw [hφ_basis, ← LinearMap.comp_apply, ← cechMap_comp, hπσ]; split_ifs
      · rw [cechMap_id]; rfl
      · ext i; simp [cechMap]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s β x, ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)] at h0; rw [h0, TensorProduct.tmul_zero]
  · intro y
    have hfin : ∀ i : D.I, ∃ s : Finset _, ∀ s' : Finset _, s ⊆ s' → y.1 i = ∑ α ∈ s', LinearMap.rTensor (D.M i) (σ α) (LinearMap.rTensor (D.M i) (π α) (y.1 i)) := fun i ↦ by
      induction y.1 i using TensorProduct.inductionOn with
      | tmul c m => refine ⟨(B.repr c).support, fun s' hs' ↦ ?_⟩; have hc : ∑ α ∈ (B.repr c).support, B.repr c α • B α = c := by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr c
                    simp only [LinearMap.rTensor_tmul, π, σ, LinearMap.coe_restrictScalars, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply]; rw [← TensorProduct.sum_tmul, ← Finset.sum_subset hs' (fun α _ hα ↦ by rw [Finsupp.notMem_support_iff.mp hα, zero_smul]), hc]
      | add _ _ h₁ h₂ => obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂; refine ⟨s₁ ∪ s₂, fun s' hs' ↦ ?_⟩; simp_rw [map_add, Finset.sum_add_distrib]; rw [← hs₁ s' (Finset.subset_union_left.trans hs'), ← hs₂ s' (Finset.subset_union_right.trans hs')]
    choose sI hsI using hfin; let S : Finset _ := Finset.univ.biUnion sI; refine ⟨∑ α ∈ S, B α ⊗ₜ[K] cechMap D (π α) y, ?_⟩; rw [map_sum]; refine Subtype.ext <| funext fun i ↦ ?_
    rw [hsI i S (Finset.subset_biUnion_of_mem sI (Finset.mem_univ i))]; simp only [hφ_basis, Submodule.coe_sum, Finset.sum_apply, cechMap, LinearMap.coe_mk, AddHom.coe_mk]

@[simp] theorem cechSectionsBaseChangeEquiv_tmul {O₀ : Type} [CommRing O₀] (D : FlatCechDatum O₀) (K : Type) [Field K] [Algebra O₀ K] (L : Type) [CommRing L] [Algebra O₀ L] [Algebra K L] [IsScalarTower O₀ K L] (c : L) (x : cechSections D K) :
    letI := cechSectionsAlgModule D K; letI := cechSectionsAlgModule D L; cechSectionsBaseChangeEquiv D K L (c ⊗ₜ[K] x) = c • cechMap D ((Algebra.linearMap K L).restrictScalars O₀) x := rfl

private def qExpRetractProj {F : Type} [Field F] [NumberField F] (J : Finset (Lib.HilbertModularForms.QExpIndex F)) (vQ : J → QExpansion F ℤ) (A : Type*) [CommRing A] : QExpansion F A →ₗ[A] QExpansion F A where
  toFun d := ∑ j : J, qExpToFun d j.1 • QExpansion.map (Int.castRingHom A) (vQ j)
  map_add' _ _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, Pi.add_apply, add_smul]
  map_smul' _ _ := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Pi.smul_apply, smul_smul]; rfl

/-- Descent of `formsOver P k (K1 𝔫)` from `ℂ` to any ring `R` embedding into `ℂ`. -/
theorem mem_formsOver_of_injective_map_mem_formsOver_complex {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (hι : Function.Injective ι) {c : QExpansion F R} (hc : QExpansion.map ι c ∈ formsOver P k (K1 𝔫) ℂ) : c ∈ formsOver P k (K1 𝔫) R := by
  classical
  obtain ⟨J, p, hp⟩ := exists_finset_qExp_retraction P k 𝔫; let vQ : J → QExpansion F ℤ := fun j ↦ (p (Pi.single j 1)).1
  have hproj_C : ∀ d ∈ formsOver P k (K1 𝔫) ℂ, qExpRetractProj J vQ ℂ d = d := fun d hd ↦ by
    induction hd using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨u, hu, rfl⟩
      have hu_eq : u = ∑ j : J, qExpToFun u j.1 • vQ j := by
        have hdecomp : qExpRestrict (F := F) (A := ℤ) J u = ∑ j : J, qExpToFun u j.1 • Pi.single j (1 : ℤ) := by ext j; simp [qExpRestrict, Finset.sum_apply, Pi.single_apply]
        have hpu := congrArg Subtype.val (hp ⟨u, hu⟩); dsimp only at hpu; rw [hdecomp, map_sum, Submodule.coe_sum] at hpu; simp_rw [map_smul, Submodule.coe_smul_of_tower] at hpu; exact hpu.symm
      conv_rhs => rw [hu_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]; congr 1; cases j.1 <;> rfl
    | zero => simp | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂] | smul _ _ _ h => rw [map_smul, h]
  have hproj_map : QExpansion.map ι (qExpRetractProj J vQ R c) = qExpRetractProj J vQ ℂ (QExpansion.map ι c) := by
    change QExpansion.map ι (∑ j : J, _) = ∑ j : J, _; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← QExpansion.mapSemilinear_apply ι, (QExpansion.mapSemilinear ι).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show ι.comp (Int.castRingHom R) = Int.castRingHom ℂ from RingHom.ext_int _ _]; congr 1; cases j.1 <;> rfl
  have hmap_inj : Function.Injective (QExpansion.map (F := F) ι) := fun _ _ h ↦ Prod.ext (funext fun 𝔪 ↦ hι (congrFun (congrArg Prod.fst h) 𝔪)) (funext fun cl ↦ hι (congrFun (congrArg Prod.snd h) cl))
  rw [← hmap_inj (hproj_map.trans (hproj_C _ hc))]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨vQ j, (p (Pi.single j 1)).2, rfl⟩)

section GagaBridges
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (D : FlatCechDatum ℤ_[p])
  (diamondAlg : ∀ (B : Type) [AddCommGroup B] [Module ℤ_[p] B], NarrowRayClassGroup 𝔫 →* Module.End ℤ_[p] (cechSections D B))
  (hmap_diamond : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (a : NarrowRayClassGroup 𝔫) (x : cechSections D B₁), cechMap D f (diamondAlg B₁ a x) = diamondAlg B₂ a (cechMap D f x))
  (qexp : ∀ (B : Type) [AddCommGroup B] [Module ℤ_[p] B], cechSections D B →ₗ[ℤ_[p]] QExpansion F B)
  (hqexp_map : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : cechSections D B₁), qexp B₂ (cechMap D f x) = qExpPush f (qexp B₁ x))
  (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
  (const : ∀ (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B], cechSections D B →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B))
  (hconst_map : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [Module O B₁] [IsScalarTower ℤ_[p] O B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] [Module O B₂] [IsScalarTower ℤ_[p] O B₂] (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), const B₂ (cechMap D (f.restrictScalars ℤ_[p]) x) g = f (const B₁ x g))
include hmap_diamond hqexp_map hconst_map

omit [Module.Finite ℤ_[p] O] in
/-- **GAGA discharge of `GeometricHMFModelData.flatBridge_of`.** -/
theorem flatBridge_of_from_gaga [Algebra (FractionRing O) ℂ] [Algebra O ℂ] [Algebra ℤ_[p] ℂ]
    [IsScalarTower O (FractionRing O) ℂ] [IsScalarTower ℤ_[p] O ℂ] [IsScalarTower ℤ_[p] (FractionRing O) ℂ]
    (an : cechSections D ℂ →ₗ[ℂ] ModularForms (k : ℤ) (K1 𝔫)) (han_bij : Function.Bijective an)
    (han_qexp : ∀ y : cechSections D ℂ, qExp P (k : ℤ) (an y).1 = qexp ℂ y)
    (han_diamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (y : cechSections D ℂ), diamond 𝔫 𝔞 (an y).1 = (an (diamondAlg ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) y)).1)
    (han_const : ∀ (y : cechSections D ℂ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), constTermMap P p (k : ℤ) 𝔫 (an y).1 g = const ℂ y g)
    (ψ : NarrowRayClassGroup 𝔫 →* (FractionRing O)ˣ) {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar (k : ℤ) 𝔫 ((Units.map (algebraMap (FractionRing O) ℂ).toMonoidHom).comp ψ))
    (q : QExpansion F (FractionRing O)) (hq : qExp P (k : ℤ) f = QExpansion.map (algebraMap (FractionRing O) ℂ) q) :
    ∃ x : cechSections D (FractionRing O), qexp (FractionRing O) x = q ∧
      (∀ a, diamondAlg (FractionRing O) a x = cechMap D (Algebra.lmul ℤ_[p] (FractionRing O) (ψ a : FractionRing O)) x) ∧
      ∀ g, algebraMap (FractionRing O) ℂ (const (FractionRing O) x g) = constTermMap P p (k : ℤ) 𝔫 f g := by
  let K := FractionRing O; let _ : Module K (cechSections D K) := cechSectionsAlgModule D K; let ιK_lin : K →ₗ[ℤ_[p]] ℂ := (Algebra.linearMap K ℂ).restrictScalars ℤ_[p]; let ιK_O : K →ₗ[O] ℂ := (Algebra.linearMap K ℂ).restrictScalars O
  let qM : cechSections D K →ₗ[K] QExpansion F K := { toFun := qexp K, map_add' := (qexp K).map_add, map_smul' := fun _ x ↦ hqexp_map _ x }
  have hqC_smul : ∀ (c : ℂ) (y : cechSections D ℂ), qexp ℂ (c • y) = c • qexp ℂ y := fun c y ↦ by rw [← han_qexp, ← han_qexp, map_smul]; exact (qExpLinear P k).map_smul c ⟨(an y).1, ModularForms_le_holomorphic k (K1 𝔫) (an y).2⟩
  let e := cechSectionsBaseChangeEquiv D K ℂ; let qC : (ℂ ⊗[K] cechSections D K) →ₗ[ℂ] QExpansion F ℂ := LinearMap.comp { toFun := qexp ℂ, map_add' := (qexp ℂ).map_add, map_smul' := hqC_smul } e.toLinearMap
  have hqC_tmul : ∀ (c : ℂ) (x : cechSections D K), qC (c ⊗ₜ[K] x) = c • QExpansion.map (algebraMap K ℂ) (qM x) := fun c x ↦ by change qexp ℂ (cechSectionsBaseChangeEquiv D K ℂ (c ⊗ₜ[K] x)) = _; rw [cechSectionsBaseChangeEquiv_tmul, hqC_smul, hqexp_map]; rfl
  have hqM_inj : Function.Injective qM := fun _ _ hx ↦ by apply cechMap_injective_of_injective D (f := ιK_lin) (algebraMap K ℂ).injective; apply han_bij.1; apply Subtype.ext; refine qExp_injOn P (k : ℤ) 𝔫 (an _).2 (an _).2 ?_; rw [han_qexp, han_qexp, hqexp_map, hqexp_map]; exact congrArg (qExpPush ιK_lin) hx
  obtain ⟨y, hy⟩ := han_bij.2 ⟨f, ModularFormsChar_le (k : ℤ) 𝔫 _ hf⟩; have hy_val : (an y).1 = f := congrArg Subtype.val hy
  have hz : qC (e.symm y) = QExpansion.map (algebraMap K ℂ) q := by change qexp ℂ (e (e.symm y)) = _; rw [e.apply_symm_apply, ← han_qexp, hy_val, hq]
  obtain ⟨x, ⟨hx_tmul, hx_q⟩, -⟩ := exists_descent_of_qExp_in_field qM hqM_inj qC hqC_tmul hz
  have hxe : cechMap D ιK_lin x = y := by have h1 := congrArg e hx_tmul; rw [e.apply_symm_apply] at h1; simpa [e, cechSectionsBaseChangeEquiv_tmul, ιK_lin] using h1
  refine ⟨x, hx_q, fun a ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) a; apply cechMap_injective_of_injective D (f := ιK_lin) (algebraMap K ℂ).injective; apply han_bij.1; apply Subtype.ext; rw [hmap_diamond, hxe, ← han_diamond, hy_val]
    have hchar := (Submodule.mem_iInf _).mp hf.2 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hchar
    have hcomm : ιK_lin.comp (Algebra.lmul ℤ_[p] K (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : K)) = (Algebra.lmul ℤ_[p] ℂ (algebraMap K ℂ (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : K))).comp ιK_lin := LinearMap.ext fun r ↦ by simp [ιK_lin]
    rw [hchar, ← LinearMap.comp_apply, ← cechMap_comp, hcomm, cechMap_comp, LinearMap.comp_apply, hxe]; change _ = (an (algebraMap K ℂ (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : K) • y)).1; rw [map_smul]; simp [hy_val]
  · have hm := hconst_map ιK_O x g; change const ℂ (cechMap D ιK_lin x) g = algebraMap K ℂ (const K x g) at hm; rw [← hm, hxe, ← han_const, hy_val]

/-- **GAGA discharge of `GeometricHMFModelData.flatBridge_to`.** -/
theorem flatBridge_to_from_gaga (hFull : IntegralLatticeFull P (k : ℤ) 𝔫)
    (han : ∀ [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ], ∃ an : cechSections D ℂ →ₗ[ℂ] ModularForms (k : ℤ) (K1 𝔫), (∀ y, qExp P (k : ℤ) (an y).1 = qexp ℂ y) ∧
      (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (y : cechSections D ℂ), diamond 𝔫 𝔞 (an y).1 = (an (diamondAlg ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) y)).1) ∧ (∀ y, const ℂ y = 0 → constTermMap P p (k : ℤ) 𝔫 (an y).1 = 0))
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A] [Module.Finite ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A]
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (x : cechSections D A) (hx_dia : ∀ a, diamondAlg A a x = cechMap D (Algebra.lmul ℤ_[p] A (ψ a : A)) x) :
    qexp A x ∈ formsOverChar P (k : ℤ) 𝔫 A ψ ∧ (const A x = 0 → ∀ (φ : A →+* ℂ) (f : AdelicFn F), f ∈ ModularFormsChar (k : ℤ) 𝔫 ((Units.map φ.toMonoidHom).comp ψ) → qExp P (k : ℤ) f = QExpansion.map φ (qexp A x) →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P (k : ℤ) 𝔫 f 𝒜 = 0) := by
  have hforms_Z : ∀ y : cechSections D ℤ_[p], qexp ℤ_[p] y ∈ formsOver P (k : ℤ) (K1 𝔫) ℤ_[p] := fun y ↦ by
    obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := p) O; let ιO : O →+* ℂ := eℂ.toRingHom.comp ((algebraMap (FractionRing O) _).comp (algebraMap O (FractionRing O))); let ιZ : ℤ_[p] →+* ℂ := ιO.comp (algebraMap ℤ_[p] O)
    let _ : Algebra O ℂ := ιO.toAlgebra; let _ : Algebra ℤ_[p] ℂ := ιZ.toAlgebra; have _ : IsScalarTower ℤ_[p] O ℂ := IsScalarTower.of_algebraMap_eq' rfl; obtain ⟨an, han_q, -, -⟩ := han
    refine mem_formsOver_of_injective_map_mem_formsOver_complex P (k : ℤ) 𝔫 ιZ (eℂ.injective.comp ((algebraMap (FractionRing O) _).injective.comp ((IsFractionRing.injective O _).comp Ribet.algebraMap_padicInt_injective_of_dvr))) ?_
    refine hFull ((mem_qExpImage_iff P (k : ℤ) (ModularForms_le_holomorphic _ _)).mpr ?_); let yC := cechMap D (Algebra.linearMap ℤ_[p] ℂ) y; exact ⟨(an yC).1, (an yC).2, (han_q yC).trans (hqexp_map _ y)⟩
  have hφ_all : ∀ φ : A →+* ℂ, ∃ f' ∈ ModularFormsChar (k : ℤ) 𝔫 ((Units.map φ.toMonoidHom).comp ψ), qExp P (k : ℤ) f' = QExpansion.map φ (qexp A x) ∧ (const A x = 0 → constTermMap P p (k : ℤ) 𝔫 f' = 0) := fun φ ↦ by
    let _ : Algebra O ℂ := (φ.comp (algebraMap O A)).toAlgebra; let _ : Algebra ℤ_[p] ℂ := (φ.comp (algebraMap ℤ_[p] A)).toAlgebra; have _ : IsScalarTower ℤ_[p] O ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    obtain ⟨an, han_q, han_dia, han_c⟩ := han; let φO : A →ₗ[O] ℂ := { toFun := φ, map_add' := φ.map_add, map_smul' := fun _ _ ↦ by rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }; let φL : A →ₗ[ℤ_[p]] ℂ := φO.restrictScalars ℤ_[p]; let y := cechMap D φL x
    refine ⟨(an y).1, ⟨(an y).2, (Submodule.mem_iInf _).mpr fun 𝔞 ↦ ?_⟩, (han_q y).trans (hqexp_map φL x), fun hc0 ↦ han_c y (funext fun g ↦ by rw [hconst_map φO x g, hc0, Pi.zero_apply, map_zero]; rfl)⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, han_dia, ← hmap_diamond, hx_dia]
    have hcomm : φL.comp (Algebra.lmul ℤ_[p] A (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : A)) = (Algebra.lmul ℤ_[p] ℂ (φ (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : A))).comp φL := LinearMap.ext fun a ↦ by simp [φL, φO]
    rw [← LinearMap.comp_apply, ← cechMap_comp, hcomm, cechMap_comp, LinearMap.comp_apply]; change (an (φ (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : A) • y)).1 = _; rw [map_smul]; rfl
  refine ⟨(mem_formsOverChar_iff P (k : ℤ) 𝔫).mpr ⟨?_, fun φ ↦ ?_⟩, fun hc0 φ f hf hq 𝒜 h𝒜 ↦ ?_⟩
  · obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := A)
    have hx_sum : x = ∑ j : Fin n, cechMap D (LinearMap.toSpanSingleton ℤ_[p] A (b j)) (cechMap D (b.coord j) x) := by
      refine Subtype.ext <| funext fun i ↦ ?_; simp only [Submodule.coe_sum, Finset.sum_apply, cechMap, LinearMap.coe_mk, AddHom.coe_mk]
      induction x.1 i using TensorProduct.inductionOn with
      | tmul a m => simp only [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]; rw [← TensorProduct.sum_tmul, b.sum_equivFun a]
      | add _ _ hu hv => simp only [map_add, Finset.sum_add_distrib, ← hu, ← hv]
    rw [hx_sum, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [hqexp_map]
    have hpush : qExpPush (LinearMap.toSpanSingleton ℤ_[p] A (b j)) (qexp ℤ_[p] (cechMap D (b.coord j) x)) = b j • QExpansion.map (algebraMap ℤ_[p] A) (qexp ℤ_[p] (cechMap D (b.coord j) x)) := by ext 𝔪 <;> simp [qExpPush, QExpansion.map, Algebra.smul_def, mul_comm]
    rw [hpush]; exact Submodule.smul_mem _ (b j) (map_mem_formsOver P (k : ℤ) (K1 𝔫) (algebraMap ℤ_[p] A) (hforms_Z _))
  · obtain ⟨f', hf', hq', -⟩ := hφ_all φ; exact (mem_qExpImage_iff P (k : ℤ) ((ModularFormsChar_le _ _ _).trans (ModularForms_le_holomorphic _ _))).mpr ⟨f', hf', hq'⟩
  · obtain ⟨f', hf', hq', hc'⟩ := hφ_all φ; exact (constTermMap_eq_zero_iff_forall_normConstTerm P p (ModularFormsChar_le _ _ _ hf)).mp ((qExp_injOn P (k : ℤ) 𝔫 (ModularFormsChar_le _ _ _ hf) (ModularFormsChar_le _ _ _ hf') (hq.trans hq'.symm)) ▸ hc' hc0) 𝒜 h𝒜

end GagaBridges
end FlatBridges

/-! ### 3. Shimura rationality (`IntegralLatticeFull`, `cuspFormsOver`, `diamondIntegralCuspStable`) -/
section ShimuraRationality

private lemma exists_int_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) : ∃ d : ℤ, d ≠ 0 ∧ ∃ a : 𝓞 K, (a : K) = (d : K) * x := by
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x; let I : Ideal (𝓞 K) := Ideal.span {den}
  have hN0 : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [I, Ideal.span_singleton_eq_bot] using nonZeroDivisors.ne_zero hden)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I); refine ⟨(Ideal.absNorm I : ℤ), Int.natCast_ne_zero.mpr hN0, num * c, ?_⟩
  have hden0 : (den : K) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hden)
  have hN_K : ((Ideal.absNorm I : ℤ) : K) = (den : K) * (c : K) := by simpa using congrArg (algebraMap (𝓞 K) K) hc
  rw [hN_K]; push_cast; field_simp [hden0]

/-- Bounded `ℤ`-denominators in `𝓞 K` propagate from an `𝓞 K`-lattice `L` to `K ⊗[𝓞 K] L`. -/
theorem qExp_bddDenom_of_tensor_ringOfIntegers {F : Type} [Field F] [NumberField F] {K : Type*} [Field K] [NumberField K]
    {L : Type*} [AddCommGroup L] [Module (𝓞 K) L] (qL : L →ₗ[𝓞 K] QExpansion F K)
    (hbdd : ∀ l : L, ∃ d : ℤ, d ≠ 0 ∧ (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).1 𝔪) ∧ (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).2 cl))
    (qM : (K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K) (hqM : ∀ (c : K) (l : L), qM (c ⊗ₜ[𝓞 K] l) = c • qL l) (x : K ⊗[𝓞 K] L) :
    ∃ d : ℤ, d ≠ 0 ∧ (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * (qM x).1 𝔪) ∧ (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * (qM x).2 cl) := by
  have hdi (n : ℤ) : ((n : 𝓞 K) : K) = (n : K) := map_intCast (algebraMap (𝓞 K) K) n
  induction x using TensorProduct.inductionOn with
  | tmul c l =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := exists_int_mul_mem_ringOfIntegers c; obtain ⟨d₂, hd₂, h1, h2⟩ := hbdd l; refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
    · obtain ⟨a₂, ha₂⟩ := h1 𝔪; refine ⟨a₁ * a₂, ?_⟩; rw [hqM]; change (a₁ : K) * (a₂ : K) = _ * (c * (qL l).1 𝔪); rw [ha₁, ha₂]; push_cast; ring
    · obtain ⟨a₂, ha₂⟩ := h2 cl; refine ⟨a₁ * a₂, ?_⟩; rw [hqM]; change (a₁ : K) * (a₂ : K) = _ * (c * (qL l).2 cl); rw [ha₁, ha₂]; push_cast; ring
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨d₁, hd₁, h11, h12⟩ := hx₁; obtain ⟨d₂, hd₂, h21, h22⟩ := hx₂; refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, fun 𝔪 ↦ ?_, fun cl ↦ ?_⟩
    · obtain ⟨a₁, ha₁⟩ := h11 𝔪; obtain ⟨a₂, ha₂⟩ := h21 𝔪; refine ⟨(d₂ : 𝓞 K) * a₁ + (d₁ : 𝓞 K) * a₂, ?_⟩; rw [map_add]; change ((d₂ : 𝓞 K) : K) * (a₁ : K) + ((d₁ : 𝓞 K) : K) * (a₂ : K) = _ * ((qM x₁).1 𝔪 + (qM x₂).1 𝔪); rw [hdi, hdi, ha₁, ha₂]; push_cast; ring
    · obtain ⟨a₁, ha₁⟩ := h12 cl; obtain ⟨a₂, ha₂⟩ := h22 cl; refine ⟨(d₂ : 𝓞 K) * a₁ + (d₁ : 𝓞 K) * a₂, ?_⟩; rw [map_add]; change ((d₂ : 𝓞 K) : K) * (a₁ : K) + ((d₁ : 𝓞 K) : K) * (a₂ : K) = _ * ((qM x₁).2 cl + (qM x₂).2 cl); rw [hdi, hdi, ha₁, ha₂]; push_cast; ring

/-- **Clause 1 (`IntegralLatticeFull` & `cuspFormsOver`):** from a Galois number field `K / ℚ`, an `𝓞 K`-lattice `L`, a GAGA surjection matching `q`-expansions and `ker cM`, and `Gal(K/ℚ)`-stability. -/
theorem integralLatticeFull_and_cuspFormsOver_of_galois_model
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K ℂ] {L : Type*} [AddCommGroup L] [Module (𝓞 K) L] (qL : L →ₗ[𝓞 K] QExpansion F K)
    (hbdd_L : ∀ l : L, ∃ d : ℤ, d ≠ 0 ∧ (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).1 𝔪) ∧ (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).2 cl))
    (qM : (K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K) (hqM : ∀ (c : K) (l : L), qM (c ⊗ₜ[𝓞 K] l) = c • qL l) {C : Type*} [AddCommGroup C] [Module K C] (cM : (K ⊗[𝓞 K] L) →ₗ[K] C)
    (an : (ℂ ⊗[K] (K ⊗[𝓞 K] L)) →ₗ[ℂ] ModularForms k (K1 𝔫)) (han_surj : Function.Surjective an)
    (han_qExp : ∀ (c : ℂ) (m : K ⊗[𝓞 K] L), qExp P k (an (c ⊗ₜ[K] m)).1 = c • QExpansion.map (algebraMap K ℂ) (qM m))
    (han_cusp : ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] L), (an z).1 ∈ CuspForms k (K1 𝔫) → LinearMap.lTensor ℂ cM z = 0)
    (hgal_mod : ∀ (m : K ⊗[𝓞 K] L) (σ : K ≃ₐ[ℚ] K), QExpansion.map ((algebraMap K ℂ).comp σ.toRingHom) (qM m) ∈ qExpImage P k (ModularForms k (K1 𝔫)))
    (hgal_cusp : ∀ m ∈ LinearMap.ker cM, ∀ (σ : K ≃ₐ[ℚ] K), QExpansion.map ((algebraMap K ℂ).comp σ.toRingHom) (qM m) ∈ qExpImage P k (CuspForms k (K1 𝔫))) :
    IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  have hqExp_add (z₁ z₂ : ℂ ⊗[K] (K ⊗[𝓞 K] L)) : qExp P k (an (z₁ + z₂)).1 = qExp P k (an z₁).1 + qExp P k (an z₂).1 := by rw [map_add]; exact (qExpLinear P k).map_add ⟨(an z₁).1, ModularForms_le_holomorphic k (K1 𝔫) (an z₁).2⟩ ⟨(an z₂).1, ModularForms_le_holomorphic k (K1 𝔫) (an z₂).2⟩
  constructor
  · refine integralLatticeFull_of_galoisStable_integralSpan P k 𝔫 (algebraMap K ℂ) (Set.range qM) ?_ (by rintro _ ⟨m, rfl⟩ σ; exact hgal_mod m σ) (by rintro _ ⟨m, rfl⟩; exact qExp_bddDenom_of_tensor_ringOfIntegers qL hbdd_L qM hqM m)
    intro c hc; obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp hc; obtain ⟨z, hz⟩ := han_surj ⟨f, hf⟩; rw [show f = (an z).1 from (congrArg Subtype.val hz).symm]; clear hc hz hf f
    induction z using TensorProduct.inductionOn with
    | tmul a m => rw [han_qExp]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨qM m, ⟨m, rfl⟩, rfl⟩)
    | add _ _ h₁ h₂ => rw [hqExp_add]; exact Submodule.add_mem _ h₁ h₂
  · refine cuspFormsOver_ge_of_galoisStable_integralSpan P k 𝔫 (algebraMap K ℂ) (qM '' (LinearMap.ker cM : Set (K ⊗[𝓞 K] L))) ?_ (by rintro _ ⟨m, hm, rfl⟩ σ; exact hgal_cusp m hm σ) (by rintro _ ⟨m, _, rfl⟩; exact qExp_bddDenom_of_tensor_ringOfIntegers qL hbdd_L qM hqM m)
    intro c hc; obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp hc
    obtain ⟨z, hz⟩ := han_surj ⟨f, CuspForms_le_ModularForms k (K1 𝔫) hf⟩; have hf_eq : (an z).1 = f := congrArg Subtype.val hz
    obtain ⟨n, b, m, hm_ker, rfl⟩ := exists_finset_tmul_mem_ker_of_lTensor_eq_zero cM (han_cusp z (hf_eq.symm ▸ hf)); rw [← hf_eq]
    have hq_sum : ∀ t : Finset (Fin n), qExp P k (an (∑ i ∈ t, b i ⊗ₜ[K] m i)).1 ∈ Submodule.span ℂ (QExpansion.map (algebraMap K ℂ) '' (qM '' (LinearMap.ker cM : Set (K ⊗[𝓞 K] L)))) := by
      classical
      intro t; induction t using Finset.induction with
      | empty => rw [Finset.sum_empty, map_zero]; exact (show qExp P k 0 = 0 from (qExpLinear P k).map_zero) ▸ Submodule.zero_mem _
      | @insert i t hi ih => rw [Finset.sum_insert hi, hqExp_add, han_qExp]; exact Submodule.add_mem _ (Submodule.smul_mem _ (b i) (Submodule.subset_span ⟨qM (m i), ⟨m i, hm_ker i, rfl⟩, rfl⟩)) ih
    exact hq_sum Finset.univ

private def pSqIdeal {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : (Ideal (𝓞 F))⁰ :=
  ⟨Ideal.span {((p ^ 2 : ℕ) : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ (Fact.out : p.Prime).ne_zero (by simpa [Ideal.zero_eq_bot] using h0)⟩

private lemma isAdmissibleWeight_mul_pSq {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] : IsAdmissibleWeight p k (𝔫 * pSqIdeal p) B := by
  classical
  refine Or.inr (Or.inr fun u hu ↦ ?_)
  have hdvd : (pSqIdeal p).1 ∣ (pPartIdeal p (𝔫 * pSqIdeal p)).1 := by
    apply narrowRayModulus_dvd_of_exponent_le; intro v; rw [pPartIdeal, narrowRayModulus_exponent_prod_pow]
    by_cases hv : (p : 𝓞 F) ∈ v.asIdeal
    · have hv_mem : v ∈ (narrowRayModulus (𝔫 * pSqIdeal p)).support := by rw [Modulus.mem_support_iff, narrowRayModulus_finitePart]; refine dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))) _; show ((p ^ 2 : ℕ) : 𝓞 F) ∈ v.asIdeal; push_cast; rw [sq]; exact Ideal.mul_mem_right _ _ hv
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hv_mem, hv⟩) h), narrowRayModulus_exponent_mul]; omega
    · have h0 : (narrowRayModulus (pSqIdeal p)).exponent v = 0 := by by_contra hne; have hd := (Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne); rw [narrowRayModulus_finitePart] at hd; exact hv (v.isPrime.mem_of_pow_mem 2 (by simpa using (Ideal.le_of_dvd hd (Ideal.subset_span rfl) : ((p ^ 2 : ℕ) : 𝓞 F) ∈ v.asIdeal)))
      rw [h0]; exact Nat.zero_le _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (show (u : 𝓞 F) - 1 ∈ Ideal.span {((p ^ 2 : ℕ) : 𝓞 F)} from Ideal.le_of_dvd hdvd hu)
  have hu_eq : (u : 𝓞 F) = 1 + ((p ^ 2 : ℕ) : 𝓞 F) * a := eq_add_of_sub_eq' ha; let B₀ := RingOfIntegers.basis F
  have hmod : ((Algebra.norm ℤ (u : 𝓞 F) : ℤ) : ZMod (p ^ 2)) = 1 := by
    rw [Algebra.norm_eq_matrix_det B₀]
    have hlmul : Algebra.lmul ℤ (𝓞 F) (u : 𝓞 F) = 1 + ((p ^ 2 : ℕ) : ℤ) • Algebra.lmul ℤ (𝓞 F) a := LinearMap.ext fun x ↦ by change (u : 𝓞 F) * x = x + ((p ^ 2 : ℕ) : ℤ) • (a * x); rw [hu_eq, add_mul, one_mul, mul_assoc]; simp [zsmul_eq_mul]
    have hmap : (Int.castRingHom (ZMod (p ^ 2))).mapMatrix (Algebra.leftMulMatrix B₀ (u : 𝓞 F)) = 1 := by
      change (LinearMap.toMatrix B₀ B₀ (Algebra.lmul ℤ (𝓞 F) (u : 𝓞 F))).map (Int.castRingHom (ZMod (p ^ 2))) = 1; rw [hlmul, map_add, LinearMap.toMatrix_one, map_zsmul]; ext i j
      have hp0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]; simp [Matrix.one_apply, hp0]
    have hdet := congrArg Matrix.det hmap; rw [← RingHom.map_det, Matrix.det_one] at hdet; exact hdet
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 F) = 1 := (Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))).resolve_right fun hneg ↦ by
    rw [hneg, Int.cast_neg, Int.cast_one] at hmod; have h2 : ((2 : ℤ) : ZMod (p ^ 2)) = 0 := by have := congrArg (· + 1) hmod; norm_num at this; simpa using this.symm
    have hle : p ^ 2 ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 (p ^ 2)).mp h2)); have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; nlinarith
  rw [← Algebra.coe_norm_int (u : 𝓞 F), hnorm1]; norm_num

private lemma exists_cyclotomic_lift {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {m : ℕ} (hm : 0 < m) {ω₀ : O} (hω₀ : IsPrimitiveRoot ω₀ m) {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {m} ℚ L] (ιL : L →+* ℂ) (ιK : FractionRing O →+* ℂ) : ∃ j : L →+* FractionRing O, ιK.comp j = ιL := by
  have : NeZero m := ⟨hm.ne'⟩; have : CharZero (FractionRing O) := ⟨fun _ _ h ↦ CharZero.cast_injective <| Ribet.algebraMap_padicInt_injective_of_dvr (ℓ := p) (O := O) <| IsFractionRing.injective O (FractionRing O) (by simpa using h)⟩
  obtain ⟨ζL, hζL⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L (Set.mem_singleton m) hm.ne'
  have hωC : IsPrimitiveRoot ((ιK.comp (algebraMap O (FractionRing O))) ω₀) m := hω₀.map_of_injective (ιK.injective.comp (IsFractionRing.injective O (FractionRing O)))
  obtain ⟨b, -, hb⟩ := hωC.eq_pow_of_pow_eq_one (show (ιL ζL) ^ m = 1 by rw [← map_pow, hζL.pow_eq_one, map_one])
  let ω : FractionRing O := (algebraMap O (FractionRing O) ω₀) ^ b; have hιω : ιK ω = ιL ζL := by simpa [ω, map_pow] using hb
  have hω_prim : IsPrimitiveRoot ω m := (hιω.symm ▸ hζL.map_of_injective ιL.injective).of_map_of_injective ιK.injective; let pb := hζL.powerBasis ℚ
  have hroot : Polynomial.aeval ω (minpoly ℚ pb.gen) = 0 := by change Polynomial.aeval ω (minpoly ℚ ζL) = 0; rw [← hζL.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm), Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]; exact hω_prim.isRoot_cyclotomic hm
  let j : L →ₐ[ℚ] FractionRing O := pb.lift ω hroot; let ιK_a : FractionRing O →ₐ[ℚ] ℂ := { ιK with commutes' := fun _ ↦ by simp }; let ιL_a : L →ₐ[ℚ] ℂ := { ιL with commutes' := fun _ ↦ by simp }
  exact ⟨j.toRingHom, congrArg AlgHom.toRingHom (pb.algHom_ext (by change ιK (j pb.gen) = ιL pb.gen; rw [pb.lift_gen]; exact hιω) : ιK_a.comp j = ιL_a)⟩

/-- **Clause 2 (`diamondIntegralCuspStable`):** from `AlgHMFData p F P` at all primes `p`, `ℚ`-rationality of `diamond 𝔫 𝔞 f`, and eigen-decomposition over a cyclotomic field `L = ℚ(ζ_m)`. -/
theorem diamondIntegralCuspStable_of_all_algHMF
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}
    (hAlg : ∀ (p : ℕ) [Fact p.Prime], Nonempty (AlgHMFData p F P)) (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f)
    (hrat : ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f)) {m : ℕ} (hm : 0 < m) {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {m} ℚ L]
    (ιL : L →+* ℂ) {I : Type} [Fintype I] (ψ : I → NarrowRayClassGroup 𝔫 →* Lˣ) (fᵢ : I → AdelicFn F) (qᵢ : I → QExpansion F L)
    (hfᵢ : ∀ i, fᵢ i ∈ ModularFormsChar k 𝔫 ((Units.map ιL.toMonoidHom).comp (ψ i))) (hqᵢ : ∀ i, qExp P k (fᵢ i) = QExpansion.map ιL (qᵢ i)) (hsum : f = ∑ i : I, fᵢ i) :
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := by
  obtain ⟨c, hc⟩ := hc; let kN : ℕ := k.toNat; have hkN : (kN : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine diamond_int_of_rat_and_all_padic 𝔞 hrat fun p _ ↦ ?_; obtain ⟨D⟩ := hAlg p; let 𝔫' : (Ideal (𝓞 F))⁰ := 𝔫 * pSqIdeal p
  have hdiv : narrowRayModulus 𝔫 ∣ narrowRayModulus 𝔫' := narrowRayModulus_dvd_mul 𝔫 (pSqIdeal p); let π : NarrowRayClassGroup 𝔫' →* NarrowRayClassGroup 𝔫 := classMap hdiv
  obtain ⟨c', hc'⟩ := classMap_surjective hdiv (rayClassMk (narrowRayModulus 𝔫) 𝔞); obtain ⟨𝔞', h𝔞'⟩ := rayClassMk_surjective (narrowRayModulus 𝔫') c'
  have hπ𝔞' : π (rayClassMk (narrowRayModulus 𝔫') 𝔞') = rayClassMk (narrowRayModulus 𝔫) 𝔞 := h𝔞'.symm ▸ hc'
  obtain ⟨O, _, _, _, _, _, _, _, _, ξ, hξ⟩ := exists_finite_dvr_adjoin_roots (p := p) ℤ_[p] (mul_pos (cuspRootOrder_pos p 𝔫') hm)
  have hζ₀ : IsPrimitiveRoot (ξ ^ m) (cuspRootOrder p 𝔫') := by simpa [Nat.mul_div_cancel _ hm] using hξ.pow_of_dvd hm.ne' (dvd_mul_left _ _)
  have hω₀ : IsPrimitiveRoot (ξ ^ cuspRootOrder p 𝔫') m := by simpa [Nat.mul_div_cancel_left _ (cuspRootOrder_pos p 𝔫')] using hξ.pow_of_dvd (cuspRootOrder_pos p 𝔫').ne' (dvd_mul_right _ _)
  obtain ⟨ζ, hζ, ιK, -, hιζ⟩ := exists_canonical_embedding_with_primRoot (p := p) O (cuspRootOrder_pos p 𝔫') hζ₀; obtain ⟨j, hj⟩ := exists_cyclotomic_lift (p := p) O hm hω₀ ιL ιK
  let ψ' : I → NarrowRayClassGroup 𝔫' →* (FractionRing O)ˣ := fun i ↦ ((Units.map j.toMonoidHom).comp (ψ i)).comp π
  have hψ'_comp : ∀ i, (Units.map ιK.toMonoidHom).comp (ψ' i) = ((Units.map ιL.toMonoidHom).comp (ψ i)).comp π := fun i ↦ by ext x; simp [ψ', ← hj]
  have hfᵢ' : ∀ i, fᵢ i ∈ ModularFormsChar (kN : ℤ) 𝔫' ((Units.map ιK.toMonoidHom).comp (ψ' i)) := fun i ↦ by
    rw [hkN, hψ'_comp i]; have hfiM := ModularFormsChar_le k 𝔫 _ (hfᵢ i); refine ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (dvd_mul_right 𝔫.1 (pSqIdeal p).1))) hfiM, (Submodule.mem_iInf _).mpr fun 𝔟' ↦ ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]; let 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫) := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdiv) 𝔟'
    have hdia_eq : diamond 𝔫' 𝔟' (fᵢ i) = diamond 𝔫 𝔟 (fᵢ i) := diamond_eq_rightTranslate_scalarGL 𝔟 (by rw [toFractionalIdeal_primeToIdele 𝔫' 𝔟']; simp [𝔟, TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]) (fun v hv ↦ primeToIdele_apply_eq_one 𝔫' 𝔟' (dvd_mul_of_dvd_left hv _)) hfiM
    have hch := (Submodule.mem_iInf _).mp (hfᵢ i).2 𝔟; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hch; rw [hdia_eq, MonoidHom.comp_apply, classMap_rayClassMk hdiv 𝔟', hch]
  have hd_i : ∀ i, diamond 𝔫' 𝔞' (fᵢ i) = ιK (ψ' i (rayClassMk (narrowRayModulus 𝔫') 𝔞') : FractionRing O) • fᵢ i := fun i ↦ by have h1 := (Submodule.mem_iInf _).mp (hfᵢ' i).2 𝔞'; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h1
  have hdia_eq_f : diamond 𝔫' 𝔞' f = diamond 𝔫 𝔞 f := by
    rw [hsum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; have h2 := (Submodule.mem_iInf _).mp (hfᵢ i).2 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h2
    rw [hd_i i, h2]; congr 1; simpa [hπ𝔞'] using congrArg (fun χ : NarrowRayClassGroup 𝔫' →* ℂˣ ↦ (χ (rayClassMk (narrowRayModulus 𝔫') 𝔞') : ℂ)) (hψ'_comp i)
  have hhol : ∀ i, fᵢ i ∈ holomorphicSubmodule := fun i ↦ ModularForms_le_holomorphic _ _ (ModularFormsChar_le _ _ _ (hfᵢ' i))
  have hsum_q : qExp P (kN : ℤ) f = ∑ i : I, qExp P (kN : ℤ) (fᵢ i) := by simpa [qExpLinear, map_sum] using congrArg (qExpLinear P (kN : ℤ)) (Subtype.ext (by simp [hsum]) : (⟨f, hsum ▸ Submodule.sum_mem _ fun i _ ↦ hhol i⟩ : holomorphicSubmodule) = ∑ i : I, ⟨fᵢ i, hhol i⟩)
  have hsum_dia : qExp P (kN : ℤ) (diamond 𝔫' 𝔞' f) = ∑ i : I, ιK (ψ' i (rayClassMk (narrowRayModulus 𝔫') 𝔞') : FractionRing O) • qExp P (kN : ℤ) (fᵢ i) := by
    have hhol_d : diamond 𝔫' 𝔞' f ∈ holomorphicSubmodule := by rw [hsum, map_sum]; exact Submodule.sum_mem _ fun i _ ↦ by rw [hd_i i]; exact Submodule.smul_mem _ _ (hhol i)
    have hq := congrArg (qExpLinear P (kN : ℤ)) (Subtype.ext (by simp [hsum, map_sum, hd_i]) : (⟨diamond 𝔫' 𝔞' f, hhol_d⟩ : holomorphicSubmodule) = ∑ i : I, ιK (ψ' i (rayClassMk (narrowRayModulus 𝔫') 𝔞') : FractionRing O) • ⟨fᵢ i, hhol i⟩)
    rw [map_sum] at hq; simp only [map_smul] at hq; exact hq
  obtain ⟨qₚ, hqₚ⟩ := diamond_padicIntegral_of_algHMF D (by omega : 1 ≤ kN) 𝔞' O ζ hζ ιK hιζ (isAdmissibleWeight_mul_pSq p kN 𝔫 ℤ_[p]) (isAdmissibleWeight_mul_pSq p kN 𝔫 (FractionRing O)) (hkN ▸ hc) ψ' fᵢ (fun i ↦ QExpansion.map j (qᵢ i)) hfᵢ' (fun i ↦ by rw [hkN, hqᵢ i, ← QExpansion.map_comp, hj]) hsum hsum_q hsum_dia
  exact ⟨FractionRing O, inferInstance, inferInstance, ιK, qₚ, by rw [hqₚ, hkN, hdia_eq_f]⟩

end ShimuraRationality
end Lib.HilbertModularForms.Geometry.Engine
