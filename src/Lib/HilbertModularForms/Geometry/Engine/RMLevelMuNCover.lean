module

public import Lib.HilbertModularForms.Geometry.Engine.AlgHMFAssembler
public import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelNGroupAction
public import Lib.HilbertModularForms.Geometry.Engine.RMQExpansionMap
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Coherent.Basic
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PiTensorProduct

/-! # `μ_𝔫`-Level Splitting, Functorial Čech Constant Terms, and Geometric `AlgHMFData` Assembler -/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TensorProduct
  Lib.HilbertModularForms Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. Prime-to-`p` vs `p`-part Level Splitting and `NarrowRayClassGroup` Surjections -/
section LevelSplitting
variable {F : Type} [Field F] [NumberField F]

/-- Prime-to-`p` factor `𝔫' = ∏_{v ∣ 𝔫, p ∉ v} v^{v(𝔫)}` of a nonzero integral ideal `𝔫`. -/
def primeToPPartIdeal (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ := open Classical in ∏ v ∈ (narrowRayModulus 𝔫).support.filter (fun v ↦ (p : 𝓞 F) ∉ v.asIdeal), primeIdeal0 v ^ (narrowRayModulus 𝔫).exponent v
private lemma exists_pow_absNorm_of_mem (p : ℕ) [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hv : (p : 𝓞 F) ∈ v.asIdeal) : ∃ e : ℕ, Ideal.absNorm v.asIdeal = p ^ e := by
  have hnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℤ (𝓞 F) := by rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
  have hndvd : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 F) := by rw [← hnorm]; exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)))
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hndvd; exact ⟨e, he⟩
private lemma prime_dvd_absNorm_primeIdeal_iff (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) : p ∣ Ideal.absNorm v.asIdeal ↔ (p : 𝓞 F) ∈ v.asIdeal := by
  have hp : p.Prime := Fact.out; refine ⟨fun hdvd ↦ ?_, fun hmem ↦ ?_⟩
  · have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot; have : IsDomain (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.isDomain v.asIdeal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hdvd; obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using (mul_eq_zero.mp (by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero])).resolve_right fun h ↦ hp.ne_one (by rw [← hx, h, addOrderOf_zero]))
  · obtain ⟨e, he⟩ := exists_pow_absNorm_of_mem p hmem; rw [he]; exact dvd_pow_self p fun h0 ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by rw [he, h0, pow_zero]))
/-- Prime-to-`p` vs `p`-part splitting `𝔫 = 𝔫' * 𝔓`, `gcd(N(𝔫'), p) = 1`, and `cuspRootOrder p 𝔫 = N(𝔫')`. -/
theorem ideal_eq_primeToP_mul_pPart (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    𝔫 = primeToPPartIdeal p 𝔫 * pPartIdeal p 𝔫 ∧ Nat.Coprime (Ideal.absNorm (primeToPPartIdeal p 𝔫).1) p ∧ cuspRootOrder p 𝔫 = Ideal.absNorm (primeToPPartIdeal p 𝔫).1 := by
  classical
  have hp : p.Prime := Fact.out
  have hfac : 𝔫 = primeToPPartIdeal p 𝔫 * pPartIdeal p 𝔫 := ideal0_eq_of_forall_exponent_eq fun v ↦ by
    rw [narrowRayModulus_exponent_mul, primeToPPartIdeal, pPartIdeal, narrowRayModulus_exponent_prod_pow, narrowRayModulus_exponent_prod_pow]
    by_cases hv : v ∈ (narrowRayModulus 𝔫).support
    · by_cases hvp : (p : 𝓞 F) ∈ v.asIdeal <;> simp [hv, hvp]
    · simp [hv, not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hv)]
  have hcoe (S : Finset (HeightOneSpectrum (𝓞 F))) : ((∏ v ∈ S, primeIdeal0 v ^ (narrowRayModulus 𝔫).exponent v : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) = ∏ v ∈ S, v.asIdeal ^ (narrowRayModulus 𝔫).exponent v := by
    change (Submonoid.subtype (Ideal (𝓞 F))⁰) _ = _; rw [map_prod]; exact Finset.prod_congr rfl fun v _ ↦ by rw [map_pow]; rfl
  have hcop : Nat.Coprime (Ideal.absNorm (primeToPPartIdeal p 𝔫).1) p := by
    have hprod : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ S, (p : 𝓞 F) ∉ v.asIdeal) → Nat.Coprime (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ (narrowRayModulus 𝔫).exponent v)) p := fun S ↦ by
      induction S using Finset.induction with | empty => intro _; simp | @insert v S hv ih => intro hS; rw [Finset.prod_insert hv, map_mul, map_pow]; exact ((hp.coprime_iff_not_dvd.mpr ((prime_dvd_absNorm_primeIdeal_iff p v).not.mpr (hS v (Finset.mem_insert_self v S)))).symm.pow_left _).mul_left (ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw))
    rw [primeToPPartIdeal, hcoe]; exact hprod _ fun v hv ↦ (Finset.mem_filter.mp hv).2
  obtain ⟨e, he⟩ : ∃ e : ℕ, Ideal.absNorm (pPartIdeal p 𝔫).1 = p ^ e := by
    have hprod : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ S, (p : 𝓞 F) ∈ v.asIdeal) → ∃ e : ℕ, Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ (narrowRayModulus 𝔫).exponent v) = p ^ e := fun S ↦ by
      induction S using Finset.induction with | empty => intro _; exact ⟨0, by simp⟩ | @insert v S hv ih => intro hS; obtain ⟨e₁, he₁⟩ := exists_pow_absNorm_of_mem p (hS v (Finset.mem_insert_self v S)); obtain ⟨e₂, he₂⟩ := ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw); exact ⟨e₁ * (narrowRayModulus 𝔫).exponent v + e₂, by rw [Finset.prod_insert hv, map_mul, map_pow, he₁, he₂, ← pow_mul, ← pow_add]⟩
    rw [pPartIdeal, hcoe]; exact hprod _ fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hN : Ideal.absNorm 𝔫.1 = Ideal.absNorm (primeToPPartIdeal p 𝔫).1 * p ^ e := by conv_lhs => rw [hfac]; rw [Submonoid.coe_mul, map_mul, he]
  have hNe0 : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero (primeToPPartIdeal p 𝔫).2 (Ideal.absNorm_eq_zero_iff.mp h0)
  have hfact : (Ideal.absNorm 𝔫.1).factorization p = e := by rw [hN, Nat.factorization_mul hNe0 (pow_ne_zero e hp.ne_zero), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm), zero_add, hp.factorization_pow, Finsupp.single_eq_same]
  exact ⟨hfac, hcop, by rw [cuspRootOrder, hfact, hN, Nat.mul_div_cancel _ (pow_pos hp.pos e)]⟩

/-- `primeToPPartIdeal p 𝔫` and `pPartIdeal p 𝔫` are coprime ideals. -/
theorem isCoprime_primeToPPart_pPart (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : IsCoprime (primeToPPartIdeal p 𝔫).1 (pPartIdeal p 𝔫).1 := by
  classical
  refine isCoprime_of_disjoint_support (Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_)
  have h1 := (Modulus.mem_support_iff_exponent_ne_zero _ v).mp hv₁; have h2 := (Modulus.mem_support_iff_exponent_ne_zero _ v).mp hv₂
  rw [primeToPPartIdeal, narrowRayModulus_exponent_prod_pow] at h1; rw [pPartIdeal, narrowRayModulus_exponent_prod_pow] at h2
  split_ifs at h1 h2 with c1 c2
  · exact (Finset.mem_filter.mp c1).2 (Finset.mem_filter.mp c2).2
  all_goals first | exact h1 rfl | exact h2 rfl

theorem narrowRayToOne_surjective (𝔫 : (Ideal (𝓞 F))⁰) : Function.Surjective (narrowRayToOne (F := F) 𝔫) := classMap_surjective _
def narrowRayToPrimeToP (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup (primeToPPartIdeal p 𝔫) := classMap ((Modulus.dvd_iff (K := F)).mpr ⟨⟨(pPartIdeal p 𝔫).1, congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1⟩, Finset.Subset.refl _⟩)
def narrowRayToPPart (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup (pPartIdeal p 𝔫) := classMap ((Modulus.dvd_iff (K := F)).mpr ⟨⟨(primeToPPartIdeal p 𝔫).1, by rw [mul_comm]; exact congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1⟩, Finset.Subset.refl _⟩)
theorem narrowRayClassGroup_factor (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : Function.Surjective (narrowRayToPrimeToP p 𝔫) ∧ Function.Surjective (narrowRayToPPart p 𝔫) ∧ (narrowRayToOne (primeToPPartIdeal p 𝔫)).comp (narrowRayToPrimeToP p 𝔫) = narrowRayToOne 𝔫 ∧ (narrowRayToOne (pPartIdeal p 𝔫)).comp (narrowRayToPPart p 𝔫) = narrowRayToOne 𝔫 := ⟨classMap_surjective _, classMap_surjective _, classMap_comp_classMap _ _, classMap_comp_classMap _ _⟩
theorem rayClassMk_surjective_narrow (𝔫 : (Ideal (𝓞 F))⁰) : Function.Surjective (rayClassMk (narrowRayModulus 𝔫)) := rayClassMk_surjective _
end LevelSplitting

/-! ### 2. Functorial `piTensorMap` and Base-Changed Constant-Term Map `cechConst` -/
section CechConst
open Classical
section PiTensor
variable {O : Type} [CommRing O]
/-- Functorial base-change of a linear map between finite products of `O`-modules along `B ⊗[O] -`. -/
def piTensorMap {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] {M₁ : I₁ → Type} {M₂ : I₂ → Type} [∀ i, AddCommGroup (M₁ i)] [∀ i, Module O (M₁ i)] [∀ j, AddCommGroup (M₂ j)] [∀ j, Module O (M₂ j)] (B : Type) [AddCommGroup B] [Module O B] (T : (∀ i, M₁ i) →ₗ[O] (∀ j, M₂ j)) : (∀ i, B ⊗[O] M₁ i) →ₗ[O] (∀ j, B ⊗[O] M₂ j) :=
  LinearMap.pi fun j ↦ ∑ i : I₁, (LinearMap.lTensor B ((LinearMap.proj j).comp (T.comp (LinearMap.single O M₁ i)))).comp (LinearMap.proj i)
private lemma lTensor_sum (B : Type) [AddCommGroup B] [Module O B] {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[O] N) (u : B ⊗[O] M) : LinearMap.lTensor B (∑ i ∈ s, f i) u = ∑ i ∈ s, LinearMap.lTensor B (f i) u := by
  have hadd : ∀ (g h : M →ₗ[O] N) (v : B ⊗[O] M), LinearMap.lTensor B (g + h) v = LinearMap.lTensor B g v + LinearMap.lTensor B h v := fun g h v ↦ by induction v using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  induction s using Finset.induction with | empty => simp | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
theorem piTensorMap_id {I : Type} [Fintype I] {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module O (M i)] (B : Type) [AddCommGroup B] [Module O B] : piTensorMap (O := O) (M₁ := M) (M₂ := M) B LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun y ↦ funext fun j ↦ ?_; simp only [piTensorMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [show (LinearMap.proj j).comp (LinearMap.id.comp (LinearMap.single O M i)) = 0 from LinearMap.ext fun _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi)], LinearMap.lTensor_zero, LinearMap.zero_apply]) (fun h ↦ absurd (Finset.mem_univ j) h), show (LinearMap.proj j).comp (LinearMap.id.comp (LinearMap.single O M j)) = LinearMap.id from LinearMap.ext fun _ ↦ by simp, LinearMap.lTensor_id, LinearMap.id_apply]
theorem piTensorMap_comp {I₁ I₂ I₃ : Type} [Fintype I₁] [Fintype I₂] [Fintype I₃] {M₁ : I₁ → Type} {M₂ : I₂ → Type} {M₃ : I₃ → Type} [∀ i, AddCommGroup (M₁ i)] [∀ i, Module O (M₁ i)] [∀ j, AddCommGroup (M₂ j)] [∀ j, Module O (M₂ j)] [∀ k, AddCommGroup (M₃ k)] [∀ k, Module O (M₃ k)] (B : Type) [AddCommGroup B] [Module O B] (T₂ : (∀ j, M₂ j) →ₗ[O] (∀ k, M₃ k)) (T₁ : (∀ i, M₁ i) →ₗ[O] (∀ j, M₂ j)) : piTensorMap B (T₂.comp T₁) = (piTensorMap B T₂).comp (piTensorMap B T₁) := by
  refine LinearMap.ext fun y ↦ funext fun k ↦ ?_; simp only [piTensorMap, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← lTensor_sum]; congr 2; refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_sum, Finset.sum_apply]; change T₂ (T₁ (Pi.single i m)) k = ∑ j : I₂, T₂ (Pi.single j (T₁ (Pi.single i m) j)) k
  rw [← Finset.sum_apply k Finset.univ (fun j ↦ T₂ (Pi.single j (T₁ (Pi.single i m) j))), ← map_sum]
  exact congrArg (fun v ↦ T₂ v k) (funext fun j ↦ by rw [Finset.sum_apply, Finset.sum_eq_single j (fun j' _ hj' ↦ Pi.single_eq_of_ne hj'.symm _) (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same])
theorem piTensorMap_rTensor {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] {M₁ : I₁ → Type} {M₂ : I₂ → Type} [∀ i, AddCommGroup (M₁ i)] [∀ i, Module O (M₁ i)] [∀ j, AddCommGroup (M₂ j)] [∀ j, Module O (M₂ j)] {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (f : B₁ →ₗ[O] B₂) (T : (∀ i, M₁ i) →ₗ[O] (∀ j, M₂ j)) (y : ∀ i, B₁ ⊗[O] M₁ i) (j : I₂) : piTensorMap B₂ T (fun i ↦ LinearMap.rTensor (M₁ i) f (y i)) j = LinearMap.rTensor (M₂ j) f (piTensorMap B₁ T y j) := by
  simp only [piTensorMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
end PiTensor

section BaseChangedConst
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (O : Type) [CommRing O] [Algebra ℤ_[p] O]
section SingleDatum
variable (D : FlatCechDatum ℤ_[p]) (evConst : (∀ i : D.I, O ⊗[ℤ_[p]] D.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O))
/-- Chart-level `ℤ_[p]`-linear constant-term coefficient `D.M i →ₗ[ℤ_[p]] O` at `g ∈ GL₂(𝔸ᶠ)`. -/
def evConstEntry (i : D.I) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : D.M i →ₗ[ℤ_[p]] O where
  toFun m := evConst (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) g
  map_add' _ _ := by rw [TensorProduct.tmul_add, Pi.single_add, map_add]; rfl
  map_smul' r m := by rw [RingHom.id_apply, ← TensorProduct.smul_tmul, show r • (1 : O) = algebraMap ℤ_[p] O r • (1 : O) from (algebraMap_smul O r 1).symm, ← TensorProduct.smul_tmul', Pi.single_smul, evConst.map_smul]; change (algebraMap ℤ_[p] O r) * _ = r • _; exact (Algebra.smul_def r _).symm
def cechConstComp (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] (i : D.I) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : B ⊗[ℤ_[p]] D.M i →ₗ[ℤ_[p]] B :=
  TensorProduct.lift { toFun := fun b ↦ { toFun := fun m ↦ evConstEntry O D evConst i g m • b, map_add' := fun _ _ ↦ (by rw [map_add, add_smul]), map_smul' := fun r m ↦ (by rw [RingHom.id_apply, map_smul, Algebra.smul_def, mul_smul, algebraMap_smul]) }, map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ smul_add _ _ _, map_smul' := fun r b ↦ LinearMap.ext fun m ↦ (by change evConstEntry O D evConst i g m • (r • b) = r • (evConstEntry O D evConst i g m • b); rw [← algebraMap_smul O r b, ← algebraMap_smul O r (evConstEntry O D evConst i g m • b), smul_comm]) }
@[simp] theorem cechConstComp_tmul (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] (i : D.I) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : B) (m : D.M i) : cechConstComp O D evConst B i g (b ⊗ₜ[ℤ_[p]] m) = evConstEntry O D evConst i g m • b := rfl
def cechConstAmbient (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] : (∀ i : D.I, B ⊗[ℤ_[p]] D.M i) →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) where
  toFun y g := ∑ i : D.I, cechConstComp O D evConst B i g (y i)
  map_add' _ _ := funext fun _ ↦ by simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [map_smul, Finset.smul_sum]
/-- Functorial `ℤ_[p]`-linear constant-term map `cechSections D B →ₗ[ℤ_[p]] (GL₂(𝔸ᶠ) → B)`. -/
def cechConst (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] : cechSections D B →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) := (cechConstAmbient O D evConst B).comp (LinearMap.ker (cechDiff D B)).subtype
theorem cechConstAmbient_self (y : ∀ i : D.I, O ⊗[ℤ_[p]] D.M i) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConstAmbient O D evConst O y g = evConst y g := by
  have hy : y = ∑ i : D.I, Pi.single i (y i) := funext fun j ↦ by rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ Pi.single_eq_of_ne hi.symm _) (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  conv_rhs => rw [hy, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; induction y i using TensorProduct.inductionOn with
  | tmul a m => rw [cechConstComp_tmul, smul_eq_mul, mul_comm]; change a * evConst (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) g = evConst (Pi.single i (a ⊗ₜ[ℤ_[p]] m)) g; rw [show a ⊗ₜ[ℤ_[p]] m = a • ((1 : O) ⊗ₜ[ℤ_[p]] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], Pi.single_smul, evConst.map_smul]; rfl
  | add _ _ h₁ h₂ => rw [map_add, Pi.single_add, map_add, Pi.add_apply, h₁, h₂]
theorem cechConst_map {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [Module O B₁] [IsScalarTower ℤ_[p] O B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] [Module O B₂] [IsScalarTower ℤ_[p] O B₂] (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConst O D evConst B₂ (cechMap D (f.restrictScalars ℤ_[p]) x) g = f (cechConst O D evConst B₁ x g) := by
  change ∑ i : D.I, cechConstComp O D evConst B₂ i g (LinearMap.rTensor (D.M i) (f.restrictScalars ℤ_[p]) (x.1 i)) = f (∑ i : D.I, cechConstComp O D evConst B₁ i g (x.1 i))
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; induction x.1 i using TensorProduct.inductionOn with | tmul _ _ => simp [map_smul] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
theorem cechConst_mem_C_pkSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (hev : ∀ y, evConst y ∈ C_pkSpace p k 𝔫 O) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A] (x : cechSections D A) : cechConst O D evConst A x ∈ C_pkSpace p k 𝔫 A := by
  rw [show cechConst O D evConst A x = ∑ i : D.I, (fun g ↦ cechConstComp O D evConst A i g (x.1 i)) from funext fun _ ↦ by simp [cechConst, cechConstAmbient]]
  refine (C_pkSpace p k 𝔫 A).sum_mem fun i _ ↦ ?_; induction x.1 i using TensorProduct.inductionOn with
  | tmul a m => rw [show (fun g ↦ cechConstComp O D evConst A i g (a ⊗ₜ[ℤ_[p]] m)) = a • ((algebraMap O A) ∘ (evConst (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)))) from funext fun g ↦ by rw [cechConstComp_tmul, Pi.smul_apply, Function.comp_apply, Algebra.smul_def, smul_eq_mul, mul_comm]; rfl]; exact (C_pkSpace p k 𝔫 A).smul_mem a (C_pkSpace_map (algebraMap O A) (hev _))
  | add _ _ h₁ h₂ => rw [show (fun g ↦ cechConstComp O D evConst A i g (_ + _)) = _ + _ from funext fun _ ↦ map_add _ _ _]; exact (C_pkSpace p k 𝔫 A).add_mem h₁ h₂
end SingleDatum
theorem cechConstAmbient_piTensorMap {D₁ D₂ : FlatCechDatum ℤ_[p]} (ev₁ : (∀ i : D₁.I, O ⊗[ℤ_[p]] D₁.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (ev₂ : (∀ j : D₂.I, O ⊗[ℤ_[p]] D₂.M j) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (T : (∀ i : D₁.I, D₁.M i) →ₗ[ℤ_[p]] (∀ j : D₂.I, D₂.M j)) (w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hO : ∀ y g, ev₂ (piTensorMap O T y) g = w g * ev₁ y (φ g)) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] (y : ∀ i : D₁.I, B ⊗[ℤ_[p]] D₁.M i) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConstAmbient O D₂ ev₂ B (piTensorMap B T y) g = w g • cechConstAmbient O D₁ ev₁ B y (φ g) := by
  simp only [cechConstAmbient, piTensorMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; induction y i using TensorProduct.inductionOn with
  | tmul b m =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.proj_apply, cechConstComp_tmul, ← Finset.sum_smul, ← mul_smul]
    congr 1; have h1 := hO (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) g; rw [← cechConstAmbient_self O D₂ ev₂] at h1; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    have hp : piTensorMap O T (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) j = (1 : O) ⊗ₜ[ℤ_[p]] T (Pi.single i m) j := by simp only [piTensorMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by rw [Pi.single_eq_of_ne hi', map_zero]) (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]; rfl
    change evConstEntry O D₂ ev₂ j g (T (Pi.single i m) j) = cechConstComp O D₂ ev₂ O j g (piTensorMap O T (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) j); rw [hp, cechConstComp_tmul, smul_eq_mul, mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, smul_add, h₁, h₂]
theorem cechConst_diamond (D : FlatCechDatum ℤ_[p]) (𝔫 : (Ideal (𝓞 F))⁰) (evConst : (∀ i : D.I, O ⊗[ℤ_[p]] D.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (T : (∀ i : D.I, D.M i) →ₗ[ℤ_[p]] (∀ i : D.I, D.M i)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (hO : ∀ y, evConst (piTensorMap O T y) = diamondCusp 𝔫 𝔞 O (evConst y)) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A] (x x' : cechSections D A) (hxx' : x'.1 = piTensorMap A T x.1) : cechConst O D evConst A x' = diamondCusp 𝔫 𝔞 A (cechConst O D evConst A x) := funext fun g ↦ by
  change cechConstAmbient O D evConst A x'.1 g = cechConstAmbient O D evConst A x.1 (g * scalarGL (primeToIdele 𝔫 𝔞)); rw [hxx', cechConstAmbient_piTensorMap O evConst evConst T (fun _ ↦ 1) (fun g ↦ g * scalarGL (primeToIdele 𝔫 𝔞)) (fun y g ↦ by rw [one_mul]; exact congrFun (hO y) g) A x.1 g, one_smul]
theorem cechConst_mul {D₁ D₂ D₁₂ : FlatCechDatum ℤ_[p]} (ev₁ : (∀ i : D₁.I, O ⊗[ℤ_[p]] D₁.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (ev₂ : (∀ i : D₂.I, O ⊗[ℤ_[p]] D₂.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (ev₁₂ : (∀ i : D₁₂.I, O ⊗[ℤ_[p]] D₁₂.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (e₁ : D₁₂.I → D₁.I) (e₂ : D₁₂.I → D₂.I) (μ : ∀ i : D₁₂.I, D₁.M (e₁ i) →ₗ[ℤ_[p]] D₂.M (e₂ i) →ₗ[ℤ_[p]] D₁₂.M i) (hO : ∀ y₁ y₂ g, ev₁₂ (fun i ↦ tensorBilinear ℤ_[p] O (μ i) (y₁ (e₁ i)) (y₂ (e₂ i))) g = ev₁ y₁ g * ev₂ y₂ g) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A] (hker) (x₁ : cechSections D₁ A) (x₂ : cechSections D₂ A) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConst O D₁₂ ev₁₂ A (cechMul e₁ e₂ μ A hker x₁ x₂) g = cechConst O D₁ ev₁ A x₁ g * cechConst O D₂ ev₂ A x₂ g := by
  let L : (∀ i : D₁.I, A ⊗[ℤ_[p]] D₁.M i) →ₗ[ℤ_[p]] (∀ i : D₂.I, A ⊗[ℤ_[p]] D₂.M i) →ₗ[ℤ_[p]] A := { toFun := fun y₁ ↦ { toFun := fun y₂ ↦ ∑ i : D₁₂.I, cechConstComp O D₁₂ ev₁₂ A i g (tensorBilinear ℤ_[p] A (μ i) (y₁ (e₁ i)) (y₂ (e₂ i))), map_add' := fun _ _ ↦ (by simp [map_add, Finset.sum_add_distrib]), map_smul' := fun _ _ ↦ (by simp [map_smul, Finset.smul_sum]) }, map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [map_add, Finset.sum_add_distrib]), map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [map_smul, Finset.smul_sum]) }
  let R : (∀ i : D₁.I, A ⊗[ℤ_[p]] D₁.M i) →ₗ[ℤ_[p]] (∀ i : D₂.I, A ⊗[ℤ_[p]] D₂.M i) →ₗ[ℤ_[p]] A := { toFun := fun y₁ ↦ { toFun := fun y₂ ↦ cechConstAmbient O D₁ ev₁ A y₁ g * cechConstAmbient O D₂ ev₂ A y₂ g, map_add' := fun _ _ ↦ (by simp [map_add, mul_add]), map_smul' := fun _ _ ↦ (by simp [map_smul]) }, map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [map_add, add_mul]), map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [map_smul]) }
  change L x₁.1 x₂.1 = R x₁.1 x₂.1
  have hpi : ∀ {D : FlatCechDatum ℤ_[p]} (y : ∀ i : D.I, A ⊗[ℤ_[p]] D.M i), y = ∑ i : D.I, Pi.single i (y i) := fun y ↦ funext fun j ↦ by rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ Pi.single_eq_of_ne hi.symm _) (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  have hc (D : FlatCechDatum ℤ_[p]) (ev : (∀ i : D.I, O ⊗[ℤ_[p]] D.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (i : D.I) (a : A) (m : D.M i) : cechConstAmbient O D ev A (Pi.single i (a ⊗ₜ[ℤ_[p]] m)) g = ev (Pi.single i ((1 : O) ⊗ₜ[ℤ_[p]] m)) g • a := by change ∑ j : D.I, cechConstComp O D ev A j g (Pi.single (M := fun j ↦ A ⊗[ℤ_[p]] D.M j) i (a ⊗ₜ[ℤ_[p]] m) j) = _; rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero]) (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, cechConstComp_tmul]; rfl
  rw [hpi x₁.1, hpi x₂.1]; simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
  induction x₁.1 i₁ using TensorProduct.inductionOn with
  | tmul a₁ m₁ => induction x₂.1 i₂ using TensorProduct.inductionOn with
    | tmul a₂ m₂ =>
      have hL : L (Pi.single i₁ (a₁ ⊗ₜ[ℤ_[p]] m₁)) (Pi.single i₂ (a₂ ⊗ₜ[ℤ_[p]] m₂)) = ev₁₂ (fun i ↦ tensorBilinear ℤ_[p] O (μ i) (Pi.single (M := fun j ↦ O ⊗[ℤ_[p]] D₁.M j) i₁ ((1 : O) ⊗ₜ[ℤ_[p]] m₁) (e₁ i)) (Pi.single (M := fun j ↦ O ⊗[ℤ_[p]] D₂.M j) i₂ ((1 : O) ⊗ₜ[ℤ_[p]] m₂) (e₂ i))) g • (a₁ * a₂) := by
        rw [← cechConstAmbient_self O D₁₂ ev₁₂]; change ∑ i : D₁₂.I, _ = (∑ i : D₁₂.I, _) • (a₁ * a₂); rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases h1 : e₁ i = i₁
        · by_cases h2 : e₂ i = i₂
          · subst h1 h2; simp only [Pi.single_eq_same, tensorBilinear_tmul, cechConstComp_tmul, smul_eq_mul, mul_one]
          · simp [Pi.single_eq_of_ne h2]
        · simp [Pi.single_eq_of_ne h1]
      have hR : R (Pi.single i₁ (a₁ ⊗ₜ[ℤ_[p]] m₁)) (Pi.single i₂ (a₂ ⊗ₜ[ℤ_[p]] m₂)) = (ev₁ (Pi.single i₁ ((1 : O) ⊗ₜ[ℤ_[p]] m₁)) g * ev₂ (Pi.single i₂ ((1 : O) ⊗ₜ[ℤ_[p]] m₂)) g) • (a₁ * a₂) := by change cechConstAmbient O D₁ ev₁ A _ g * cechConstAmbient O D₂ ev₂ A _ g = _; rw [hc D₁, hc D₂, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
      rw [hL, hR, hO]
    | add _ _ h₁ h₂ => rw [Pi.single_add, map_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => rw [Pi.single_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
theorem cechConst_pullback {D₁ Dₙ : FlatCechDatum ℤ_[p]} (𝔫 : (Ideal (𝓞 F))⁰) (ev₁ : (∀ i : D₁.I, O ⊗[ℤ_[p]] D₁.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (evₙ : (∀ j : Dₙ.I, O ⊗[ℤ_[p]] Dₙ.M j) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (T : (∀ i : D₁.I, D₁.M i) →ₗ[ℤ_[p]] (∀ j : Dₙ.I, Dₙ.M j)) (hO : ∀ y g, evₙ (piTensorMap O T y) g = if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then ev₁ y g else 0) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] (x : cechSections D₁ B) (x' : cechSections Dₙ B) (hxx' : x'.1 = piTensorMap B T x.1) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConst O Dₙ evₙ B x' g = if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then cechConst O D₁ ev₁ B x g else 0 := by
  change cechConstAmbient O Dₙ evₙ B x'.1 g = _; rw [hxx', cechConstAmbient_piTensorMap O ev₁ evₙ T (fun g ↦ if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then 1 else 0) id (fun y g ↦ by rw [hO]; split_ifs <;> simp) B x.1 g]; split_ifs <;> simp [cechConst]
theorem cechConst_levelOne_map_any (D : FlatCechDatum ℤ_[p]) (evZ : (∀ i : D.I, ℤ_[p] ⊗[ℤ_[p]] D.M i) →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])) (evO : (∀ i : D.I, O ⊗[ℤ_[p]] D.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (hOZ : ∀ i m g, evConstEntry O D evO i g m = algebraMap ℤ_[p] O (evConstEntry ℤ_[p] D evZ i g m)) {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] [Module O B₂] [IsScalarTower ℤ_[p] O B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : cechSections D B₁) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConst O D evO B₂ (cechMap D f x) g = f (cechConst ℤ_[p] D evZ B₁ x g) := by
  change ∑ i : D.I, cechConstComp O D evO B₂ i g (LinearMap.rTensor (D.M i) f (x.1 i)) = f (∑ i : D.I, cechConstComp ℤ_[p] D evZ B₁ i g (x.1 i))
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; induction x.1 i using TensorProduct.inductionOn with | tmul _ _ => rw [LinearMap.rTensor_tmul, cechConstComp_tmul, cechConstComp_tmul, hOZ, algebraMap_smul, f.map_smul] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
theorem cechConst_levelOne_map (D : FlatCechDatum ℤ_[p]) (evZ : (∀ i : D.I, ℤ_[p] ⊗[ℤ_[p]] D.M i) →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])) (evO : (∀ i : D.I, O ⊗[ℤ_[p]] D.M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)) (hOZ : ∀ i m g, evConstEntry O D evO i g m = algebraMap ℤ_[p] O (evConstEntry ℤ_[p] D evZ i g m)) {B : Type} [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B] (f : ℤ_[p] →ₗ[ℤ_[p]] B) (x : cechSections D ℤ_[p]) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : cechConst O D evO B (cechMap D f x) g = f (cechConst ℤ_[p] D evZ ℤ_[p] x g) := cechConst_levelOne_map_any O D evZ evO hOZ f x g
end BaseChangedConst
end CechConst

/-! ### 3. Master Geometric Scheme-Cover Input → `GeometricHMFModelData` → `AlgHMFData` -/
section GeometricSchemeModel
/-- Flat affine-covered scheme `(Y, U, ω)` over a finite flat DVR `O_cov / ℤ_[p]` with graded multiplication `μ`. -/
structure RMSchemeCover (p : ℕ) [Fact p.Prime] : Type 1 where
  O_cov : Type
  [instCommRing : CommRing O_cov]
  [instDomain : IsDomain O_cov]
  [instDVR : IsDiscreteValuationRing O_cov]
  [instAlg : Algebra ℤ_[p] O_cov]
  [instFlatO : Module.Flat ℤ_[p] O_cov]
  Y : Scheme.{0}
  sY : Y ⟶ Spec (.of O_cov)
  [instFlatY : Flat sY]
  I : Type
  [instFintypeI : Fintype I]
  U : I → Y.Opens
  hU : ⨆ i, U i = ⊤
  hUa : ∀ i, IsAffineOpen (U i)
  hUai : ∀ i j, IsAffineOpen (U i ⊓ U j)
  ω : InvertibleSheaf Y
  μ : ∀ k₁ k₂ : ℕ, (TauCeti.tensorPow ω k₁).obj ⊗ (TauCeti.tensorPow ω k₂).obj ⟶ (TauCeti.tensorPow ω (k₁ + k₂)).obj
attribute [instance] RMSchemeCover.instCommRing RMSchemeCover.instDomain RMSchemeCover.instDVR RMSchemeCover.instAlg RMSchemeCover.instFlatO RMSchemeCover.instFlatY RMSchemeCover.instFintypeI

namespace RMSchemeCover
variable {p : ℕ} [Fact p.Prime] (C : RMSchemeCover p)
def schemeDatum (k : ℕ) : FlatCechDatum C.O_cov := schemeCechDatum C.O_cov C.sY C.U C.hU (TauCeti.tensorPow C.ω k).obj (fun i ↦ flat_sections_of_flat_invertible C.O_cov C.sY (TauCeti.tensorPow C.ω k) (C.hUa i)) (fun q ↦ flat_sections_of_flat_invertible C.O_cov C.sY (TauCeti.tensorPow C.ω k) (C.hUai q.1 q.2))
def baseDatum (k : ℕ) : FlatCechDatum ℤ_[p] := flatCechRestrictScalars (O := ℤ_[p]) (C.schemeDatum k)
instance instAddBaseM (k : ℕ) (i : C.I) : AddCommGroup ((C.baseDatum k).M i) := (C.baseDatum k).instAddM i
instance instModBaseM (k : ℕ) (i : C.I) : Module ℤ_[p] ((C.baseDatum k).M i) := (C.baseDatum k).instModM i
instance instAddBaseN (k : ℕ) (q : C.I × C.I) : AddCommGroup ((C.baseDatum k).N q) := (C.baseDatum k).instAddN q
instance instModBaseN (k : ℕ) (q : C.I × C.I) : Module ℤ_[p] ((C.baseDatum k).N q) := (C.baseDatum k).instModN q
def mulMap (k₁ k₂ : ℕ) (i : C.I) : (C.baseDatum k₁).M i →ₗ[ℤ_[p]] (C.baseDatum k₂).M i →ₗ[ℤ_[p]] (C.baseDatum (k₁ + k₂)).M i :=
  letI : C.Y.Over (Spec (.of C.O_cov)) := ⟨C.sY⟩; letI := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω k₁).obj (C.U i); letI := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω k₂).obj (C.U i); letI := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω (k₁ + k₂)).obj (C.U i)
  let f := schemeOpenMul (O := C.O_cov) (C.μ k₁ k₂) (C.U i)
  { toFun := fun s₁ ↦ { toFun := fun s₂ ↦ f s₁ s₂, map_add' := (f s₁).map_add, map_smul' := fun r s₂ ↦ let s₂' : Γ((TauCeti.tensorPow C.ω k₂).obj, C.U i) := s₂; (f s₁).map_smul (algebraMap ℤ_[p] C.O_cov r) s₂' }, map_add' := fun s₁ s₁' ↦ LinearMap.ext fun s₂ ↦ congrFun (congrArg DFunLike.coe (f.map_add s₁ s₁')) s₂, map_smul' := fun r s₁ ↦ LinearMap.ext fun s₂ ↦ let s₁' : Γ((TauCeti.tensorPow C.ω k₁).obj, C.U i) := s₁; congrFun (congrArg DFunLike.coe (f.map_smul (algebraMap ℤ_[p] C.O_cov r) s₁')) s₂ }
private def baseResL (k : ℕ) (i j : C.I) : (C.baseDatum k).M i →ₗ[ℤ_[p]] (C.baseDatum k).N (i, j) :=
  letI : C.Y.Over (Spec (.of C.O_cov)) := ⟨C.sY⟩; let ℱ := (TauCeti.tensorPow C.ω k).obj; letI := Scheme.Modules.sectionsBaseModule C.O_cov ℱ (C.U i); letI := Scheme.Modules.sectionsBaseModule C.O_cov ℱ (C.U i ⊓ C.U j)
  { toFun := schemeRes C.O_cov ℱ (homOfLE inf_le_left), map_add' := map_add _, map_smul' := fun r s ↦ let s' : Γ(ℱ, C.U i) := s; (schemeRes C.O_cov ℱ (homOfLE inf_le_left)).map_smul (algebraMap ℤ_[p] C.O_cov r) s' }
private def baseResR (k : ℕ) (i j : C.I) : (C.baseDatum k).M j →ₗ[ℤ_[p]] (C.baseDatum k).N (i, j) :=
  letI : C.Y.Over (Spec (.of C.O_cov)) := ⟨C.sY⟩; let ℱ := (TauCeti.tensorPow C.ω k).obj; letI := Scheme.Modules.sectionsBaseModule C.O_cov ℱ (C.U j); letI := Scheme.Modules.sectionsBaseModule C.O_cov ℱ (C.U i ⊓ C.U j)
  { toFun := schemeRes C.O_cov ℱ (homOfLE inf_le_right), map_add' := map_add _, map_smul' := fun r s ↦ let s' : Γ(ℱ, C.U j) := s; (schemeRes C.O_cov ℱ (homOfLE inf_le_right)).map_smul (algebraMap ℤ_[p] C.O_cov r) s' }
open Classical in
private lemma baseDatum_cechDiff_apply (k : ℕ) {B : Type} [AddCommGroup B] [Module ℤ_[p] B] (y : ∀ i : (C.baseDatum k).I, B ⊗[ℤ_[p]] (C.baseDatum k).M i) (i j : C.I) :
    cechDiff (C.baseDatum k) B y ((i, j) : (C.baseDatum k).J) = LinearMap.lTensor B (C.baseResL k i j) (y i) - LinearMap.lTensor B (C.baseResR k i j) (y j) := by
  let : C.Y.Over (Spec (.of C.O_cov)) := ⟨C.sY⟩; let ℱ := (TauCeti.tensorPow C.ω k).obj; let D := C.baseDatum k; let ij : D.J := (i, j); let iD : D.I := i; let jD : D.I := j
  let resL : D.M iD →ₗ[ℤ_[p]] D.N ij := C.baseResL k i j; let resR : D.M jD →ₗ[ℤ_[p]] D.N ij := C.baseResR k i j
  have hdiff : cechDiff D B y ij = ∑ r : D.I, LinearMap.lTensor B (D.entry r ij) (y r) := by simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hE (r : C.I) (m : Γ(ℱ, C.U r)) : D.entry r ij m = ℱ.presheaf.map (homOfLE inf_le_left).op (Pi.single (M := fun t ↦ Γ(ℱ, C.U t)) r m i) - ℱ.presheaf.map (homOfLE inf_le_right).op (Pi.single (M := fun t ↦ Γ(ℱ, C.U t)) r m j) :=
    Scheme.Modules.sectionsDiffPiBaseLinear_apply C.O_cov ℱ C.U (fun q : C.I × C.I ↦ C.U q.1 ⊓ C.U q.2) Prod.fst Prod.snd (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) (Pi.single (M := fun t ↦ Γ(ℱ, C.U t)) r m) (i, j)
  have hlSub : ∀ {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (f₁ f₂ : M →ₗ[ℤ_[p]] D.N ij) (u : B ⊗[ℤ_[p]] M), LinearMap.lTensor B (f₁ - f₂) u = LinearMap.lTensor B f₁ u - LinearMap.lTensor B f₂ u := fun f₁ f₂ u ↦ by induction u using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
  have hzero (r : D.I) (hri : r ≠ iD) (hrj : r ≠ jD) : D.entry r ij = 0 := LinearMap.ext fun (m : Γ(ℱ, C.U r)) ↦ (hE r m).trans (by rw [Pi.single_eq_of_ne (show i ≠ r from Ne.symm hri), Pi.single_eq_of_ne (show j ≠ r from Ne.symm hrj), map_zero, map_zero]; exact sub_self (0 : Γ(ℱ, C.U i ⊓ C.U j)))
  have hsum : ∑ r : D.I, LinearMap.lTensor B (D.entry r ij) (y r) = LinearMap.lTensor B resL (y iD) - LinearMap.lTensor B resR (y jD) := by
    by_cases hij : iD = jD
    · rw [Finset.sum_eq_single iD (fun r _ hr ↦ by rw [hzero r hr (hij ▸ hr), LinearMap.lTensor_zero, LinearMap.zero_apply]) (fun h ↦ absurd (Finset.mem_univ _) h), show D.entry iD ij = resL - (hij ▸ resR) from LinearMap.ext fun (m : Γ(ℱ, C.U i)) ↦ (hE i m).trans (by have heq : j = i := hij.symm; subst heq; rw [Pi.single_eq_same]; rfl), hlSub]; have heq : j = i := hij.symm; subst heq; rfl
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iD), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ jD⟩), Finset.sum_eq_zero (fun r hr ↦ by rw [hzero r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr), LinearMap.lTensor_zero, LinearMap.zero_apply]), add_zero, show D.entry iD ij = resL from LinearMap.ext fun (m : Γ(ℱ, C.U i)) ↦ (hE i m).trans (by rw [Pi.single_eq_same, Pi.single_eq_of_ne (show j ≠ i from Ne.symm hij), map_zero]; exact sub_zero _), show D.entry jD ij = -resR from LinearMap.ext fun (m : Γ(ℱ, C.U j)) ↦ (hE j m).trans (by rw [Pi.single_eq_same, Pi.single_eq_of_ne (show i ≠ j from hij), map_zero]; exact zero_sub _), ← zero_sub resR, hlSub, LinearMap.lTensor_zero, LinearMap.zero_apply, zero_sub, sub_eq_add_neg]
  exact hdiff.trans hsum
theorem baseMul_mem_ker (k₁ k₂ : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] (x₁ : cechSections (C.baseDatum k₁) A) (x₂ : cechSections (C.baseDatum k₂) A) :
    (fun i ↦ tensorBilinear ℤ_[p] A (C.mulMap k₁ k₂ i) (x₁.1 i) (x₂.1 i)) ∈ LinearMap.ker (cechDiff (C.baseDatum (k₁ + k₂)) A) := show cechDiff (C.baseDatum (k₁ + k₂)) A _ = 0 from funext fun q ↦ by
  let : C.Y.Over (Spec (.of C.O_cov)) := ⟨C.sY⟩; rcases show C.I × C.I from q with ⟨i, j⟩
  let := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω k₁).obj (C.U i ⊓ C.U j); let := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω k₂).obj (C.U i ⊓ C.U j); let := Scheme.Modules.sectionsBaseModule C.O_cov (TauCeti.tensorPow C.ω (k₁ + k₂)).obj (C.U i ⊓ C.U j)
  let f := schemeOpenMul (O := C.O_cov) (C.μ k₁ k₂) (C.U i ⊓ C.U j)
  let mulIJ : (C.baseDatum k₁).N (i, j) →ₗ[ℤ_[p]] (C.baseDatum k₂).N (i, j) →ₗ[ℤ_[p]] (C.baseDatum (k₁ + k₂)).N (i, j) :=
    { toFun := fun s₁ ↦ { toFun := fun s₂ ↦ f s₁ s₂, map_add' := (f s₁).map_add, map_smul' := fun r s₂ ↦ let s₂' : Γ((TauCeti.tensorPow C.ω k₂).obj, C.U i ⊓ C.U j) := s₂; (f s₁).map_smul (algebraMap ℤ_[p] C.O_cov r) s₂' }, map_add' := fun s₁ s₁' ↦ LinearMap.ext fun s₂ ↦ congrFun (congrArg DFunLike.coe (f.map_add s₁ s₁')) s₂, map_smul' := fun r s₁ ↦ LinearMap.ext fun s₂ ↦ let s₁' : Γ((TauCeti.tensorPow C.ω k₁).obj, C.U i ⊓ C.U j) := s₁; congrFun (congrArg DFunLike.coe (f.map_smul (algebraMap ℤ_[p] C.O_cov r) s₁')) s₂ }
  have hL := lTensor_tensorBilinear (C.baseResL k₁ i j) (C.baseResL k₂ i j) (C.baseResL (k₁ + k₂) i j) (C.mulMap k₁ k₂ i) mulIJ (fun a b ↦ schemeOpenMul_map C.O_cov (C.μ k₁ k₂) (homOfLE inf_le_left) a b) (x₁.1 i) (x₂.1 i)
  have hR := lTensor_tensorBilinear (C.baseResR k₁ i j) (C.baseResR k₂ i j) (C.baseResR (k₁ + k₂) i j) (C.mulMap k₁ k₂ j) mulIJ (fun a b ↦ schemeOpenMul_map C.O_cov (C.μ k₁ k₂) (homOfLE inf_le_right) a b) (x₁.1 j) (x₂.1 j)
  let ij₁ : (C.baseDatum k₁).J := (i, j); let ij₂ : (C.baseDatum k₂).J := (i, j)
  have e₁ := sub_eq_zero.mp ((C.baseDatum_cechDiff_apply k₁ x₁.1 i j).symm.trans ((congrFun (LinearMap.mem_ker.mp x₁.2) ij₁).trans (Pi.zero_apply ij₁)))
  have e₂ := sub_eq_zero.mp ((C.baseDatum_cechDiff_apply k₂ x₂.1 i j).symm.trans ((congrFun (LinearMap.mem_ker.mp x₂.2) ij₂).trans (Pi.zero_apply ij₂)))
  exact (C.baseDatum_cechDiff_apply (k₁ + k₂) _ i j).trans (by rw [hL, hR, e₁, e₂, sub_self]; rfl)
end RMSchemeCover

/-- Single-level scheme cover with finite Galois/deck group `H ◁ G` and residual diamond group `D_grp ≃* G ⧸ H`. -/
structure RMLevelCover (p : ℕ) [Fact p.Prime] (D_grp : Type) [Group D_grp] : Type 1 where
  base : RMSchemeCover p
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  H : Subgroup G
  [instNormalH : H.Normal]
  [instFintypeH : Fintype H]
  eDia : D_grp ≃* (G ⧸ H)
  σG : G →* Equiv.Perm base.I
  φG : ∀ (k : ℕ) (g : G) (i : base.I), (base.baseDatum k).M (σG g⁻¹ i) →ₗ[ℤ_[p]] (base.baseDatum k).M i
  φG_one : ∀ k (x : ∀ i, (base.baseDatum k).M i) i, φG k 1 i (x (σG 1⁻¹ i)) = x i
  φG_comp : ∀ k g₁ g₂ (x : ∀ i, (base.baseDatum k).M i) i, φG k (g₁ * g₂) i (x (σG (g₁ * g₂)⁻¹ i)) = φG k g₁ i (φG k g₂ (σG g₁⁻¹ i) (x (σG g₂⁻¹ (σG g₁⁻¹ i))))
  φG_diff : ∀ k (g : G), ∃ S : (∀ j, (base.baseDatum k).N j) →ₗ[ℤ_[p]] (∀ j, (base.baseDatum k).N j), (base.baseDatum k).δ.comp ((permCechGroupAction (base.baseDatum k) σG (φG k) (φG_one k) (φG_comp k)).act g) = S.comp (base.baseDatum k).δ
  φG_mul : ∀ k₁ k₂ (g : G) (i : base.I) m₁ m₂, φG (k₁ + k₂) g i (base.mulMap k₁ k₂ (σG g⁻¹ i) m₁ m₂) = base.mulMap k₁ k₂ i (φG k₁ g i m₁) (φG k₂ g i m₂)
attribute [instance] RMLevelCover.instGroupG RMLevelCover.instFintypeG RMLevelCover.instNormalH RMLevelCover.instFintypeH

namespace RMLevelCover
variable {p : ℕ} [Fact p.Prime] {D_grp : Type} [Group D_grp] (L : RMLevelCover p D_grp)
@[reducible] def ρG (k : ℕ) : FlatCechGroupAction (L.base.baseDatum k) L.G := permCechGroupAction (L.base.baseDatum k) L.σG (L.φG k) (L.φG_one k) (L.φG_comp k)
@[reducible] def ρH (k : ℕ) : FlatCechGroupAction (L.base.baseDatum k) L.H := restrictCechGroupAction (L.base.baseDatum k) (L.ρG k) L.H.subtype
def cechDatum (k : ℕ) : FlatCechDatum ℤ_[p] := galoisDescentCechDatum (L.base.schemeDatum k) (L.ρH k)
lemma pres_G (k : ℕ) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] (g : L.G) (x : cechSections (L.base.baseDatum k) B) : cechAmbientAct (L.base.baseDatum k) (L.ρG k) B g x.1 ∈ LinearMap.ker (cechDiff (L.base.baseDatum k) B) := by
  obtain ⟨S, hS⟩ := L.φG_diff k g; rw [LinearMap.mem_ker]; change piTensorMap B (L.base.baseDatum k).δ (piTensorMap B ((L.ρG k).act g) x.1) = 0; rw [← LinearMap.comp_apply, ← piTensorMap_comp, hS, piTensorMap_comp, LinearMap.comp_apply, show piTensorMap B (L.base.baseDatum k).δ x.1 = 0 from LinearMap.mem_ker.mp x.2, map_zero]
lemma act_mul_G (k : ℕ) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] (g₁ g₂ : L.G) (y : ∀ i, B ⊗[ℤ_[p]] (L.base.baseDatum k).M i) : cechAmbientAct (L.base.baseDatum k) (L.ρG k) B (g₁ * g₂) y = cechAmbientAct (L.base.baseDatum k) (L.ρG k) B g₁ (cechAmbientAct (L.base.baseDatum k) (L.ρG k) B g₂ y) := by change piTensorMap B ((L.ρG k).act (g₁ * g₂)) y = _; rw [map_mul, show (L.ρG k).act g₁ * (L.ρG k).act g₂ = ((L.ρG k).act g₁).comp ((L.ρG k).act g₂) from rfl, piTensorMap_comp]; rfl
lemma act_one_G (k : ℕ) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] (y : ∀ i, B ⊗[ℤ_[p]] (L.base.baseDatum k).M i) : cechAmbientAct (L.base.baseDatum k) (L.ρG k) B 1 y = y := by change piTensorMap B ((L.ρG k).act 1) y = y; rw [map_one, show (1 : Module.End ℤ_[p] _) = LinearMap.id from rfl, piTensorMap_id]; rfl
def diamondOp (k : ℕ) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] : D_grp →* Module.End ℤ_[p] (cechSections (L.cechDatum k) B) := (cechQuotientAct (L.base.baseDatum k) (L.ρG k) L.H B (L.pres_G k B) (L.act_mul_G k B) (L.act_one_G k B)).comp L.eDia.toMonoidHom
lemma diamondOp_val (k : ℕ) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] (a : D_grp) (g : L.G) (hg : QuotientGroup.mk g = L.eDia a) (x : cechSections (L.cechDatum k) B) : (L.diamondOp k B a x).1 = piTensorMap B ((L.ρG k).act g) x.1 := by
  change (cechQuotientAct (L.base.baseDatum k) (L.ρG k) L.H B (L.pres_G k B) (L.act_mul_G k B) (L.act_one_G k B) (L.eDia a) x).1 = _; rw [← hg]; exact cechQuotientAct_val (L.base.baseDatum k) (L.ρG k) L.H B (L.pres_G k B) (L.act_mul_G k B) (L.act_one_G k B) g x
theorem map_diamondOp {k : ℕ} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (a : D_grp) (x : cechSections (L.cechDatum k) B₁) : cechMap (L.cechDatum k) f (L.diamondOp k B₁ a x) = L.diamondOp k B₂ a (cechMap (L.cechDatum k) f x) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L.eDia a); refine Subtype.ext <| funext fun i ↦ ?_; change LinearMap.rTensor _ f ((L.diamondOp k B₁ a x).1 i) = (L.diamondOp k B₂ a (cechMap _ f x)).1 i; rw [L.diamondOp_val k B₁ a g hg x, L.diamondOp_val k B₂ a g hg (cechMap _ f x)]; exact (piTensorMap_rTensor f ((L.ρG k).act g) x.1 i).symm
def mulOp {k₁ k₂ : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (x₁ : cechSections (L.cechDatum k₁) A) (x₂ : cechSections (L.cechDatum k₂) A) : cechSections (L.cechDatum (k₁ + k₂)) A :=
  cechMul (D₁ := L.cechDatum k₁) (D₂ := L.cechDatum k₂) (D₁₂ := L.cechDatum (k₁ + k₂)) id id (fun i ↦ L.base.mulMap k₁ k₂ i) A (fun y₁ y₂ ↦ by
    have h1 := mem_cechInvariants_of_invariantsDatum (L.base.baseDatum k₁) (L.ρH k₁) A y₁; have h2 := mem_cechInvariants_of_invariantsDatum (L.base.baseDatum k₂) (L.ρH k₂) A y₂
    let z₁ : cechSections (L.base.baseDatum k₁) A := ⟨y₁.1, h1.1⟩; let z₂ : cechSections (L.base.baseDatum k₂) A := ⟨y₂.1, h2.1⟩
    let prod : cechSections (L.base.baseDatum (k₁ + k₂)) A := cechMul (D₁ := L.base.baseDatum k₁) (D₂ := L.base.baseDatum k₂) (D₁₂ := L.base.baseDatum (k₁ + k₂)) id id (fun i ↦ L.base.mulMap k₁ k₂ i) A (L.base.baseMul_mem_ker k₁ k₂ A) z₁ z₂
    have hinv : ∀ h : L.H, cechAmbientAct (L.base.baseDatum (k₁ + k₂)) (L.ρH (k₁ + k₂)) A h prod.1 = prod.1 := fun h ↦
      (cechMul_group_equivariant (O := ℤ_[p]) (D₁ := L.base.baseDatum k₁) (D₂ := L.base.baseDatum k₂) (D₁₂ := L.base.baseDatum (k₁ + k₂)) id id (fun i ↦ L.base.mulMap k₁ k₂ i) L.σG (L.φG k₁) (L.φG_one k₁) (L.φG_comp k₁) L.σG (L.φG k₂) (L.φG_one k₂) (L.φG_comp k₂) L.σG (L.φG (k₁ + k₂)) (L.φG_one (k₁ + k₂)) (L.φG_comp (k₁ + k₂)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (L.φG_mul k₁ k₂) A (L.base.baseMul_mem_ker k₁ k₂ A) h.1 z₁ z₂).trans (funext fun (i : L.base.I) ↦ by change tensorBilinear ℤ_[p] A (L.base.mulMap k₁ k₂ i) (cechAmbientAct _ (L.ρH k₁) A h y₁.1 i) (cechAmbientAct _ (L.ρH k₂) A h y₂.1 i) = _; rw [h1.2 h, h2.2 h]; rfl)
    let e := Classical.choose (nonempty_cechInvariants_equiv_cechSections (L.base.baseDatum (k₁ + k₂)) (L.ρH (k₁ + k₂)) A)
    have hmem : (e.symm ⟨prod, hinv⟩).1 ∈ LinearMap.ker (cechDiff (L.cechDatum (k₁ + k₂)) A) := (e.symm ⟨prod, hinv⟩).2
    have he : (e.symm ⟨prod, hinv⟩).1 = (fun i ↦ tensorBilinear ℤ_[p] A (L.base.mulMap k₁ k₂ i) (y₁.1 (id i)) (y₂.1 (id i))) := cechInvEquiv_symm_val (L.base.baseDatum (k₁ + k₂)) (L.ρH (k₁ + k₂)) A ⟨prod, hinv⟩
    exact he ▸ hmem) x₁ x₂
theorem diamondOp_mulOp {k₁ k₂ : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (a : D_grp) (x₁ : cechSections (L.cechDatum k₁) A) (x₂ : cechSections (L.cechDatum k₂) A) : L.diamondOp (k₁ + k₂) A a (L.mulOp x₁ x₂) = L.mulOp (L.diamondOp k₁ A a x₁) (L.diamondOp k₂ A a x₂) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L.eDia a); have h1 := mem_cechInvariants_of_invariantsDatum (L.base.baseDatum k₁) (L.ρH k₁) A x₁; have h2 := mem_cechInvariants_of_invariantsDatum (L.base.baseDatum k₂) (L.ρH k₂) A x₂
  let z₁ : cechSections (L.base.baseDatum k₁) A := ⟨x₁.1, h1.1⟩; let z₂ : cechSections (L.base.baseDatum k₂) A := ⟨x₂.1, h2.1⟩
  refine Subtype.ext ?_; rw [L.diamondOp_val (k₁ + k₂) A a g hg (L.mulOp x₁ x₂)]
  exact (cechMul_group_equivariant (O := ℤ_[p]) (D₁ := L.base.baseDatum k₁) (D₂ := L.base.baseDatum k₂) (D₁₂ := L.base.baseDatum (k₁ + k₂)) id id (fun i ↦ L.base.mulMap k₁ k₂ i) L.σG (L.φG k₁) (L.φG_one k₁) (L.φG_comp k₁) L.σG (L.φG k₂) (L.φG_one k₂) (L.φG_comp k₂) L.σG (L.φG (k₁ + k₂)) (L.φG_one (k₁ + k₂)) (L.φG_comp (k₁ + k₂)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (L.φG_mul k₁ k₂) A (L.base.baseMul_mem_ker k₁ k₂ A) g z₁ z₂).trans (funext fun (i : L.base.I) ↦ by change tensorBilinear ℤ_[p] A (L.base.mulMap k₁ k₂ i) (piTensorMap A ((L.ρG k₁).act g) x₁.1 i) (piTensorMap A ((L.ρG k₂).act g) x₂.1 i) = tensorBilinear ℤ_[p] A (L.base.mulMap k₁ k₂ i) ((L.diamondOp k₁ A a x₁).1 i) ((L.diamondOp k₂ A a x₂).1 i); rw [L.diamondOp_val k₁ A a g hg x₁, L.diamondOp_val k₂ A a g hg x₂])
end RMLevelCover

/-- Pure geometric scheme-cover tower input over `ℤ_[p]` assembling `GeometricHMFModelData p F P` & `AlgHMFData p F P`. -/
structure RMGeometricTowerInput (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F) : Type 1 where
  lvl : ∀ 𝔫 : (Ideal (𝓞 F))⁰, RMLevelCover p (NarrowRayClassGroup 𝔫)
  pb : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰), (∀ i, ((lvl 1).base.baseDatum k).M i) →ₗ[ℤ_[p]] (∀ j, ((lvl 𝔫).base.baseDatum k).M j)
  pb_diff : ∀ k 𝔫, ∃ S : (∀ j₁, ((lvl 1).base.baseDatum k).N j₁) →ₗ[ℤ_[p]] (∀ j₂, ((lvl 𝔫).base.baseDatum k).N j₂), ((lvl 𝔫).base.baseDatum k).δ.comp (pb k 𝔫) = S.comp ((lvl 1).base.baseDatum k).δ
  pb_G : ∀ k 𝔫 (g : (lvl 𝔫).G), ∃ g₁ : (lvl 1).G, QuotientGroup.mk g₁ = (lvl 1).eDia (narrowRayToOne 𝔫 ((lvl 𝔫).eDia.symm (QuotientGroup.mk g))) ∧ (((lvl 𝔫).ρG k).act g).comp (pb k 𝔫) = (pb k 𝔫).comp (((lvl 1).ρG k).act g₁)
  cuspChart : ∀ 𝔫, NarrowClassGroup F → (lvl 𝔫).base.I
  evChart : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F), ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]
  evChart_inv : ∀ k 𝔫 c m, evChart k 𝔫 c m ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl ℤ_[p]
  evChart_mul : ∀ k₁ k₂ 𝔫 c m₁ m₂, evChart (k₁ + k₂) 𝔫 c ((lvl 𝔫).base.mulMap k₁ k₂ (cuspChart 𝔫 c) m₁ m₂) = evChart k₁ 𝔫 c m₁ * evChart k₂ 𝔫 c m₂
  evChart_pb : ∀ k 𝔫 c m, evChart k 𝔫 c (pb k 𝔫 m (cuspChart 𝔫 c)) = evChart k 1 c (m (cuspChart 1 c))
  qexp_inj_padic : ∀ (k : ℕ), 1 ≤ k → ∀ 𝔫, IsAdmissibleWeight p k 𝔫 ℤ_[p] → Function.Injective (cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℤ_[p])
  qexp_inj_residue : ∀ (k : ℕ), 1 ≤ k → ∀ 𝔫, IsAdmissibleWeight p k 𝔫 (PadicResidue p) → Function.Injective (cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) (PadicResidue p))
  evConst : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (_hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)), (∀ i : ((lvl 𝔫).cechDatum k).I, O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)
  evConst_mem : ∀ (k : ℕ) 𝔫 O [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) y, evConst k 𝔫 O ζ hζ y ∈ C_pkSpace p (k : ℤ) 𝔫 O
  evConst_diamond : ∀ (k : ℕ) 𝔫 O [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (g : (lvl 𝔫).G) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)), (lvl 𝔫).eDia (rayClassMk (narrowRayModulus 𝔫) 𝔞) = QuotientGroup.mk g → ∀ y, evConst k 𝔫 O ζ hζ (piTensorMap O (((lvl 𝔫).ρG k).act g) y) = diamondCusp 𝔫 𝔞 O (evConst k 𝔫 O ζ hζ y)
  evConst_mul : ∀ (k₁ k₂ : ℕ) 𝔫 O [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) y₁ y₂ g, evConst (k₁ + k₂) 𝔫 O ζ hζ (fun i : (lvl 𝔫).base.I ↦ tensorBilinear ℤ_[p] O ((lvl 𝔫).base.mulMap k₁ k₂ i) (y₁ i) (y₂ i)) g = evConst k₁ 𝔫 O ζ hζ y₁ g * evConst k₂ 𝔫 O ζ hζ y₂ g
  evConst_pb : ∀ (k : ℕ) 𝔫 O [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) y g, evConst k 𝔫 O ζ hζ (piTensorMap O (pb k 𝔫) y) g = open Classical in if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then evConst k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) y g else 0
  evConst_levelOne : ∀ (k : ℕ) O [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] i m g, evConstEntry O ((lvl 1).cechDatum k) (evConst k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O)) i g m = algebraMap ℤ_[p] O (evConstEntry ℤ_[p] ((lvl 1).cechDatum k) (evConst k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p])) i g m)
  integralLatticeFull : ∀ (k : ℕ), 2 ≤ k → ∀ 𝔫, IntegralLatticeFull P (k : ℤ) 𝔫
  gaga : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ], ∃ an : cechSections ((lvl 𝔫).cechDatum k) ℂ ≃ₗ[ℂ] ModularForms (k : ℤ) (K1 𝔫), (∀ y, qExp P (k : ℤ) (an y).1 = cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℂ y) ∧ (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) y, diamond 𝔫 𝔞 (an y).1 = (an ((lvl 𝔫).diamondOp k ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) y)).1) ∧ (∀ y, cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y = 0 → constTermMap P p (k : ℤ) 𝔫 (an y).1 = 0) ∧ (algebraMap O ℂ ζ = Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)) → ∀ y g, constTermMap P p (k : ℤ) 𝔫 (an y).1 g = cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y g)
  hasseInv : cechSections ((lvl 1).cechDatum (p - 1)) (PadicResidue p)
  qexp_hasseInv : cechQExp P ((lvl 1).cechDatum (p - 1)) (cechEvalOfChart P _ (cuspChart 1) (evChart (p - 1) 1)) (PadicResidue p) hasseInv = (0, fun _ ↦ 1)
  const_hasseInv : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], cechConst ℤ_[p] ((lvl 1).cechDatum (p - 1)) (evConst (p - 1) 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p])) (PadicResidue p) hasseInv g = 1

namespace RMGeometricTowerInput
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} (T : RMGeometricTowerInput p F P)
def pullbackOp {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B] : cechSections ((T.lvl 1).cechDatum k) B →ₗ[ℤ_[p]] cechSections ((T.lvl 𝔫).cechDatum k) B where
  toFun x :=
    let y : ∀ i : ((T.lvl 1).base.baseDatum k).I, B ⊗[ℤ_[p]] ((T.lvl 1).base.baseDatum k).M i := x.1
    have hx := mem_cechInvariants_of_invariantsDatum ((T.lvl 1).base.baseDatum k) ((T.lvl 1).ρH k) B x
    have hker : piTensorMap B (T.pb k 𝔫) y ∈ LinearMap.ker (cechDiff ((T.lvl 𝔫).base.baseDatum k) B) := by
      obtain ⟨S, hS⟩ := T.pb_diff k 𝔫; rw [LinearMap.mem_ker]; change piTensorMap B ((T.lvl 𝔫).base.baseDatum k).δ (piTensorMap B (T.pb k 𝔫) y) = 0; rw [← LinearMap.comp_apply, ← piTensorMap_comp, hS, piTensorMap_comp, LinearMap.comp_apply, show piTensorMap B ((T.lvl 1).base.baseDatum k).δ y = 0 from LinearMap.mem_ker.mp hx.1, map_zero]
    have hinv : ∀ h : (T.lvl 𝔫).H, cechAmbientAct ((T.lvl 𝔫).base.baseDatum k) ((T.lvl 𝔫).ρH k) B h (piTensorMap B (T.pb k 𝔫) y) = piTensorMap B (T.pb k 𝔫) y := fun h ↦ by
      obtain ⟨g₁, hg₁, hcomm⟩ := T.pb_G k 𝔫 h.1; have hg₁H : g₁ ∈ (T.lvl 1).H := (QuotientGroup.eq_one_iff g₁).mp (by rw [hg₁, (QuotientGroup.eq_one_iff h.1).mpr h.2, map_one, map_one, map_one])
      change piTensorMap B (((T.lvl 𝔫).ρG k).act h.1) (piTensorMap B (T.pb k 𝔫) y) = _; rw [← LinearMap.comp_apply, ← piTensorMap_comp, hcomm, piTensorMap_comp, LinearMap.comp_apply]; exact congrArg (piTensorMap B (T.pb k 𝔫)) (hx.2 ⟨g₁, hg₁H⟩)
    let e := Classical.choose (nonempty_cechInvariants_equiv_cechSections ((T.lvl 𝔫).base.baseDatum k) ((T.lvl 𝔫).ρH k) B)
    have hmem : (e.symm ⟨⟨piTensorMap B (T.pb k 𝔫) y, hker⟩, hinv⟩).1 ∈ LinearMap.ker (cechDiff ((T.lvl 𝔫).cechDatum k) B) := (e.symm ⟨⟨_, hker⟩, hinv⟩).2
    have he : (e.symm ⟨⟨piTensorMap B (T.pb k 𝔫) y, hker⟩, hinv⟩).1 = piTensorMap B (T.pb k 𝔫) y := cechInvEquiv_symm_val ((T.lvl 𝔫).base.baseDatum k) ((T.lvl 𝔫).ρH k) B ⟨⟨_, hker⟩, hinv⟩
    ⟨piTensorMap B (T.pb k 𝔫) y, he ▸ hmem⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
/-- **Master assembler:** builds `GeometricHMFModelData p F P` from `RMGeometricTowerInput p F P`. -/
def toModelData : GeometricHMFModelData p F P where
  cech := fun k 𝔫 ↦ (T.lvl 𝔫).cechDatum k
  diamond := fun k 𝔫 B _ _ ↦ (T.lvl 𝔫).diamondOp k B
  map_diamond := fun f a x ↦ (T.lvl _).map_diamondOp f a x
  mul := fun x y ↦ (T.lvl _).mulOp x y
  diamond_mul := fun a x y ↦ (T.lvl _).diamondOp_mulOp a x y
  pullback := T.pullbackOp
  map_pullback := fun {k} 𝔫 {B₁ B₂ _ _ _ _} f x ↦ Subtype.ext <| funext fun i ↦ (piTensorMap_rTensor f (T.pb k 𝔫) x.1 i).symm
  diamond_pullback := fun {k} 𝔫 {B _ _} a x ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((T.lvl 𝔫).eDia a); obtain ⟨g₁, hg₁, hcomm⟩ := T.pb_G k 𝔫 g; have hg₁' : QuotientGroup.mk g₁ = (T.lvl 1).eDia (narrowRayToOne 𝔫 a) := by rw [hg₁, hg, MulEquiv.symm_apply_apply]
    let y : ∀ i : ((T.lvl 1).base.baseDatum k).I, B ⊗[ℤ_[p]] ((T.lvl 1).base.baseDatum k).M i := x.1
    refine Subtype.ext ?_; rw [(T.lvl 𝔫).diamondOp_val k B a g hg (T.pullbackOp 𝔫 x)]; change piTensorMap B (((T.lvl 𝔫).ρG k).act g) (piTensorMap B (T.pb k 𝔫) y) = piTensorMap B (T.pb k 𝔫) ((T.lvl 1).diamondOp k B (narrowRayToOne 𝔫 a) x).1; rw [(T.lvl 1).diamondOp_val k B (narrowRayToOne 𝔫 a) g₁ hg₁' x]; change (piTensorMap B (((T.lvl 𝔫).ρG k).act g) ∘ₗ piTensorMap B (T.pb k 𝔫)) y = (piTensorMap B (T.pb k 𝔫) ∘ₗ piTensorMap B (((T.lvl 1).ρG k).act g₁)) y; rw [← piTensorMap_comp, ← piTensorMap_comp, hcomm]
  qexp := fun k 𝔫 B _ _ ↦ cechQExp P ((T.lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (T.cuspChart 𝔫) (T.evChart k 𝔫)) B
  qexp_map := fun f x ↦ cechQExp_map_padic P _ _ f x
  qexp_mul := fun {k₁ k₂ 𝔫 A _ _} x y ↦ cechQExp_mul P _ _ _ (fun c _ ↦ T.evChart_inv k₁ 𝔫 c _) (fun c _ ↦ T.evChart_inv k₂ 𝔫 c _) A x y ((T.lvl 𝔫).mulOp x y) fun c ↦ by
    erw [cechEvalTensor_ofChart, cechEvalTensor_ofChart, cechEvalTensor_ofChart]
    let xi : A ⊗[ℤ_[p]] ((T.lvl 𝔫).base.baseDatum k₁).M (T.cuspChart 𝔫 c) := x.1 (T.cuspChart 𝔫 c); let yi : A ⊗[ℤ_[p]] ((T.lvl 𝔫).base.baseDatum k₂).M (T.cuspChart 𝔫 c) := y.1 (T.cuspChart 𝔫 c)
    change LinearMap.lTensor A (T.evChart (k₁ + k₂) 𝔫 c) (tensorBilinear ℤ_[p] A ((T.lvl 𝔫).base.mulMap k₁ k₂ (T.cuspChart 𝔫 c)) xi yi) = LinearMap.lTensor A (T.evChart k₁ 𝔫 c) xi * LinearMap.lTensor A (T.evChart k₂ 𝔫 c) yi
    induction xi using TensorProduct.inductionOn with
    | tmul a₁ m₁ => induction yi using TensorProduct.inductionOn with | tmul a₂ m₂ => rw [tensorBilinear_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, T.evChart_mul, Algebra.TensorProduct.tmul_mul_tmul] | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
  qexp_pullback := fun {k} 𝔫 {B _ _} x ↦ by
    have hev (c : NarrowClassGroup F) : cechEvalTensor P ((T.lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (T.cuspChart 𝔫) (T.evChart k 𝔫)) B c (T.pullbackOp 𝔫 x).1 = cechEvalTensor P ((T.lvl 1).cechDatum k) (cechEvalOfChart P _ (T.cuspChart 1) (T.evChart k 1)) B c x.1 := by
      classical
      let D1 := (T.lvl 1).base.baseDatum k; let Dn := (T.lvl 𝔫).base.baseDatum k; let y1 : ∀ i : D1.I, B ⊗[ℤ_[p]] D1.M i := x.1; let jn : Dn.I := T.cuspChart 𝔫 c; let j1 : D1.I := T.cuspChart 1 c
      erw [cechEvalTensor_ofChart, cechEvalTensor_ofChart]; change LinearMap.lTensor B (T.evChart k 𝔫 c) (piTensorMap B (T.pb k 𝔫) y1 jn) = LinearMap.lTensor B (T.evChart k 1 c) (y1 j1)
      simp only [piTensorMap, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [map_sum, Finset.sum_eq_single j1]
      · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; exact congrArg (fun f ↦ LinearMap.lTensor B f (y1 j1)) (LinearMap.ext fun m ↦ (T.evChart_pb k 𝔫 c (Pi.single j1 m)).trans (by rw [Pi.single_eq_same]))
      · intro i _ hi; rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, show (T.evChart k 𝔫 c).comp ((LinearMap.proj (R := ℤ_[p]) (φ := Dn.M) jn).comp ((T.pb k 𝔫).comp (LinearMap.single ℤ_[p] D1.M i))) = 0 from LinearMap.ext fun m ↦ (T.evChart_pb k 𝔫 c (Pi.single i m)).trans (by rw [Pi.single_eq_of_ne (Ne.symm hi), map_zero]; rfl), LinearMap.lTensor_zero, LinearMap.zero_apply]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact congrArg (formalTupleToQExpFun P) (funext fun c ↦ congrArg (rTensorFormalQSeries (P.t c) B) (hev c))
  qexp_inj_padic := T.qexp_inj_padic
  qexp_inj_residue := T.qexp_inj_residue
  const := fun k 𝔫 O _ _ _ _ _ ζ hζ B _ _ _ _ ↦ cechConst O ((T.lvl 𝔫).cechDatum k) (T.evConst k 𝔫 O ζ hζ) B
  const_map := fun {k 𝔫 O _ _ _ _ _ ζ} hζ {B₁ B₂ _ _ _ _ _ _ _ _} f x g ↦ cechConst_map O ((T.lvl 𝔫).cechDatum k) (T.evConst k 𝔫 O ζ hζ) f x g
  const_mem_C_pkSpace := fun {k 𝔫 O _ _ _ _ _ ζ} hζ {A _ _ _ _} x ↦ cechConst_mem_C_pkSpace O ((T.lvl 𝔫).cechDatum k) (T.evConst k 𝔫 O ζ hζ) k 𝔫 (T.evConst_mem k 𝔫 O ζ hζ) A x
  const_diamond := fun {k 𝔫 O _ _ _ _ _ ζ} hζ {A _ _ _ _} 𝔞 x ↦ by obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((T.lvl 𝔫).eDia (rayClassMk (narrowRayModulus 𝔫) 𝔞)); exact cechConst_diamond O ((T.lvl 𝔫).cechDatum k) 𝔫 (T.evConst k 𝔫 O ζ hζ) (((T.lvl 𝔫).ρG k).act g) 𝔞 (T.evConst_diamond k 𝔫 O ζ hζ g 𝔞 hg.symm) A x ((T.lvl 𝔫).diamondOp k A (rayClassMk (narrowRayModulus 𝔫) 𝔞) x) ((T.lvl 𝔫).diamondOp_val k A _ g hg x)
  const_mul := fun {k₁ k₂ 𝔫 O _ _ _ _ _ ζ} hζ {A _ _ _ _} x y g ↦ cechConst_mul O (T.evConst k₁ 𝔫 O ζ hζ) (T.evConst k₂ 𝔫 O ζ hζ) (T.evConst (k₁ + k₂) 𝔫 O ζ hζ) id id (fun i ↦ (T.lvl 𝔫).base.mulMap k₁ k₂ i) (T.evConst_mul k₁ k₂ 𝔫 O ζ hζ) A _ x y g
  const_pullback := fun {k} 𝔫 {O _ _ _ _ _ ζ} hζ {B _ _ _ _} x g ↦ cechConst_pullback O 𝔫 (T.evConst k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O)) (T.evConst k 𝔫 O ζ hζ) (T.pb k 𝔫) (T.evConst_pb k 𝔫 O ζ hζ) B x (T.pullbackOp 𝔫 x) rfl g
  const_levelOne_map := fun {k O _ _ _ _ _ B _ _ _ _} f x g ↦ cechConst_levelOne_map O ((T.lvl 1).cechDatum k) (T.evConst k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p])) (T.evConst k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O)) (T.evConst_levelOne k O) f x g
  flatBridge_to := fun k hk 𝔫 O _ _ _ _ _ ζ hζ A _ _ _ _ _ _ _ ψ x hx_dia ↦ flatBridge_to_from_gaga P k 𝔫 ((T.lvl 𝔫).cechDatum k) ((T.lvl 𝔫).diamondOp k) (fun f a x ↦ (T.lvl 𝔫).map_diamondOp f a x) (fun B _ _ ↦ cechQExp P ((T.lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (T.cuspChart 𝔫) (T.evChart k 𝔫)) B) (fun f x ↦ cechQExp_map_padic P _ _ f x) O (fun B _ _ _ _ ↦ cechConst O ((T.lvl 𝔫).cechDatum k) (T.evConst k 𝔫 O ζ hζ) B) (fun f x g ↦ cechConst_map O _ _ f x g) (T.integralLatticeFull k hk 𝔫) (fun [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ] ↦ by obtain ⟨an, hq, hdia, hc0, -⟩ := T.gaga k 𝔫 O ζ hζ; exact ⟨an.toLinearMap, hq, hdia, hc0⟩) A ψ x hx_dia
  flatBridge_of := fun k _ 𝔫 O _ _ _ _ _ ζ hζ ιK hζ_exp _ ψ f hf q hq ↦ by
    let : Algebra (FractionRing O) ℂ := ιK.toAlgebra; let : Algebra O ℂ := (ιK.comp (algebraMap O (FractionRing O))).toAlgebra; let : Algebra ℤ_[p] ℂ := (ιK.comp (algebraMap ℤ_[p] (FractionRing O))).toAlgebra
    have : IsScalarTower O (FractionRing O) ℂ := IsScalarTower.of_algebraMap_eq' rfl; have : IsScalarTower ℤ_[p] (FractionRing O) ℂ := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower ℤ_[p] O ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ by change ιK (algebraMap ℤ_[p] (FractionRing O) r) = ιK (algebraMap O (FractionRing O) (algebraMap ℤ_[p] O r)); rw [← IsScalarTower.algebraMap_apply]
    obtain ⟨an, hq_an, hdia_an, -, hconst_an⟩ := T.gaga k 𝔫 O ζ hζ
    exact flatBridge_of_from_gaga P k 𝔫 ((T.lvl 𝔫).cechDatum k) ((T.lvl 𝔫).diamondOp k) (fun f a x ↦ (T.lvl 𝔫).map_diamondOp f a x) (fun B _ _ ↦ cechQExp P ((T.lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (T.cuspChart 𝔫) (T.evChart k 𝔫)) B) (fun f x ↦ cechQExp_map_padic P _ _ f x) O (fun B _ _ _ _ ↦ cechConst O ((T.lvl 𝔫).cechDatum k) (T.evConst k 𝔫 O ζ hζ) B) (fun f x g ↦ cechConst_map O _ _ f x g) an.toLinearMap an.bijective hq_an hdia_an (hconst_an hζ_exp) ψ hf q hq
  hasseInv := T.hasseInv
  qexp_hasseInv := T.qexp_hasseInv
  const_hasseInv := fun O _ _ _ _ _ B _ _ _ _ f g ↦ by rw [cechConst_levelOne_map_any O _ _ _ (T.evConst_levelOne (p - 1) O) f T.hasseInv g, T.const_hasseInv g]
/-- **Master `AlgHMFData` producer:** `RMGeometricTowerInput p F P → AlgHMFData p F P`. -/
def toAlgHMFData (T' : RMGeometricTowerInput p F P) : AlgHMFData p F P := algHMFData_of_modelData (toModelData T')
theorem nonempty_algHMFData (T' : RMGeometricTowerInput p F P) : Nonempty (AlgHMFData p F P) := ⟨toAlgHMFData T'⟩
end RMGeometricTowerInput
end GeometricSchemeModel
end Lib.HilbertModularForms.Geometry.Engine
