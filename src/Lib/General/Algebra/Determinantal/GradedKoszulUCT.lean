module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# Graded Koszul complexes and Universal Coefficient Theorem over `ℤ`

This file provides the homological bridge used in `BS2_selfcontained_lead.md` §7.6 (Prop 7.13
Steps 1–2) and `dksw_audit_lead.md` §2.3:
* `koszulComplexSeq x`: TauCeti's Koszul complex `K(x)` of a finite sequence `x : Fin r → R`;
* `tensorZModComplex C p`: tensoring a `ℤ`-chain complex with `ℤ / pℤ`;
* **Finite-rank free `ℤ`-complex UCT** (`exactAt_of_forall_prime_tensorZMod`): if a chain complex
  of finitely generated free `ℤ`-modules is exact in positive degrees after tensoring with `ℤ / pℤ`
  for every prime `p`, then it is exact in positive degrees over `ℤ`;
* **Graded Koszul UCT** (`koszulComplex_exactAt_of_forall_prime_zmod`): for a positively graded
  `ℤ`-algebra `S` with finite-rank free graded pieces and uniform-degree homogeneous elements
  `x : Fin r → S`, acyclicity of `K(x ⊗ 1; S ⊗_ℤ ℤ/pℤ)` for all primes `p` implies acyclicity
  of `K(x; S)` over `ℤ` (and weak regularity of `x` in `S`);
* **Local-to-global graded Koszul vanishing** (`koszulComplex_exactAt_of_localized_irrelevant`):
  over a positively graded Noetherian `F`-algebra with `S₀ = F` and irrelevant maximal ideal `𝔪`,
  regularity of homogeneous elements `x : Fin r → S` in `S_𝔪` implies global acyclicity of `K(x; S)`.

## References

* `BS2_selfcontained_lead.md`, §7.6 (Proposition 7.13).
* `dksw_audit_lead.md`, §2.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section KoszulSeq

variable {R : Type u} [CommRing R]

/-- The Koszul chain complex `K(x)` of a finite sequence `x : Fin r → R`, reusing
`TauCeti.koszulComplex`. -/
noncomputable abbrev koszulComplexSeq {r : ℕ} (x : Fin r → R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  TauCeti.koszulComplex (Fintype.linearCombination R x)

/-- Base change of `koszulComplexSeq x` along a ring homomorphism `f : R →+* S`. -/
noncomputable abbrev koszulComplexBaseChange {S : Type u} [CommRing S] (f : R →+* S)
    {r : ℕ} (x : Fin r → R) : ChainComplex (ModuleCat.{u} S) ℕ :=
  koszulComplexSeq (f ∘ x)

end KoszulSeq

section IntUCT

/-- Tensoring a `ℤ`-chain complex on the right with `ZMod p`. -/
noncomputable def tensorZModComplex (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (p : ℕ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((tensorRight (ModuleCat.of ℤ (ZMod p))).mapHomologicalComplex (ComplexShape.down ℕ)).obj C

private theorem exists_nsmul_of_tmul_one_eq_zero {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] (p : ℕ) (v : M) (hv : (v ⊗ₜ[ℤ] (1 : ZMod p) : M ⊗[ℤ] ZMod p) = 0) : ∃ y : M, v = p • y := by
  let b := Module.Free.chooseBasis ℤ M; have hdvd : ∀ i, (p : ℤ) ∣ b.repr v i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (b.repr v i) p).mp (by simpa [TensorProduct.lift.tmul] using congrArg (TensorProduct.lift ((LinearMap.lsmul ℤ (ZMod p)).comp (b.coord i))) hv)
  choose c hc using hdvd; let g := Finsupp.onFinset (b.repr v).support (fun i => if b.repr v i = 0 then 0 else c i) fun i hi => by by_contra hm; simp [Finsupp.notMem_support_iff.mp hm] at hi
  refine ⟨Finsupp.linearCombination ℤ b g, ?_⟩; rw [← map_nsmul, ← b.linearCombination_repr v]; congr 1; ext i; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, g, Finsupp.onFinset_apply]; split_ifs with h0 <;> [simp [h0]; exact hc i]

/-- **Universal Coefficient vanishing criterion for finite-rank free `ℤ`-chain complexes:**
Let `C` be an `ℕ`-indexed chain complex of finitely generated free `ℤ`-modules. If for every prime
`p`, `C ⊗_ℤ ℤ/pℤ` is exact at degree `q + 1`, then `C` is exact at degree `q + 1` over `ℤ`. -/
theorem exactAt_of_forall_prime_tensorZMod (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (hfree : ∀ n, Module.Free ℤ (C.X n)) (hfin : ∀ n, Module.Finite ℤ (C.X n))
    (q : ℕ) (hp : ∀ (p : ℕ), Nat.Prime p → (tensorZModComplex C p).ExactAt (q + 1)) : C.ExactAt (q + 1) := by
  have := hfin (q + 1); have : Module.Finite ℤ (C.cycles (q + 1)) := .of_injective (C.iCycles (q + 1)).hom (C.moduleCat_iCycles_injective (q + 1))
  have : Module.Finite ℤ (C.homology (q + 1)) := .of_surjective (C.homologyπ (q + 1)).hom (C.moduleCat_homologyπ_surjective (q + 1))
  have hdiv : ∀ (p : ℕ), Nat.Prime p → ∀ x : C.homology (q + 1), ∃ y : C.homology (q + 1), x = p • y := fun p hprime x => by
    obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective (q + 1) x; set z' : C.X (q + 1) := (C.iCycles (q + 1)).hom z; have hz' : (C.d (q + 1) q).hom z' = 0 := C.iCycles_d_apply (q + 1) q z
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((HomologicalComplex.exactAt_iff' (tensorZModComplex C p) (q + 2) (q + 1) q (by simp) (by simp)).1 (hp p hprime))
    have hcyc : ((tensorZModComplex C p).d (q + 1) q).hom (z' ⊗ₜ[ℤ] (1 : ZMod p)) = 0 := by change (C.d (q + 1) q ▷ ModuleCat.of ℤ (ZMod p)).hom (z' ⊗ₜ[ℤ] 1) = 0; rw [ModuleCat.MonoidalCategory.whiskerRight_apply, hz', TensorProduct.zero_tmul]
    obtain ⟨w, hw⟩ := (hex (z' ⊗ₜ[ℤ] 1)).1 hcyc
    have htmul : ∀ w : C.X (q + 2) ⊗[ℤ] ZMod p, ∃ u : C.X (q + 2), u ⊗ₜ[ℤ] (1 : ZMod p) = w := fun w => by
      have : NeZero p := ⟨hprime.ne_zero⟩; have hns (k : ℕ) (m : C.X (q + 2)) : (k • m) ⊗ₜ[ℤ] (1 : ZMod p) = m ⊗ₜ[ℤ] (k • (1 : ZMod p)) := by induction k with | zero => simp | succ k ih => simp [succ_nsmul, TensorProduct.add_tmul, TensorProduct.tmul_add, ih]
      induction w using TensorProduct.inductionOn with | tmul m r => exact ⟨r.val • m, by rw [hns, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]⟩ | add _ _ hx1 hy1 => obtain ⟨u₁, rfl⟩ := hx1; obtain ⟨u₂, rfl⟩ := hy1; exact ⟨u₁ + u₂, TensorProduct.add_tmul _ _ _⟩
    obtain ⟨u, rfl⟩ := htmul w; have hu : ((C.d (q + 2) (q + 1)).hom u) ⊗ₜ[ℤ] (1 : ZMod p) = z' ⊗ₜ[ℤ] 1 := (ModuleCat.MonoidalCategory.whiskerRight_apply (C.d (q + 2) (q + 1)) (ModuleCat.of ℤ (ZMod p)) u 1).symm.trans hw
    have := hfree (q + 1); obtain ⟨y', hy'⟩ := exists_nsmul_of_tmul_one_eq_zero p (z' - (C.d (q + 2) (q + 1)).hom u) (by rw [TensorProduct.sub_tmul, hu, sub_self])
    have hdy'0 : p • (C.d (q + 1) q).hom y' = 0 := by rw [← map_nsmul, ← hy', map_sub, hz', zero_sub, neg_eq_zero]; exact C.d_comp_d_apply (q + 2) (q + 1) q u
    have := hfree q; let bq := Module.Free.chooseBasis ℤ (C.X q); have hdy' : (C.d (q + 1) q).hom y' = 0 := bq.repr.injective (by rw [map_zero]; exact Finsupp.ext fun i => (mul_eq_zero.mp (by simpa [map_nsmul, nsmul_eq_mul] using congrArg (fun v => bq.repr v i) hdy'0 : (p : ℤ) * bq.repr ((C.d (q + 1) q).hom y') i = 0)).resolve_left (Int.natCast_ne_zero.mpr hprime.ne_zero))
    let y : C.cycles (q + 1) := C.moduleCatCyclesMk y' q (by simp) hdy'; refine ⟨(C.homologyπ (q + 1)).hom y, ?_⟩
    have hpi := congrArg (C.homologyπ (q + 1)).hom (C.moduleCat_iCycles_injective (q + 1) (by rw [map_sub, map_nsmul, C.moduleCat_iCycles_toCycles_apply, C.iCycles_moduleCatCyclesMk]; exact hy') : z - (C.toCycles (q + 2) (q + 1)).hom u = p • y)
    have h0 : (C.homologyπ (q + 1)).hom ((C.toCycles (q + 2) (q + 1)).hom u) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_comp_homologyπ (q + 2) (q + 1))) u
    rw [map_sub, map_nsmul, h0, sub_zero] at hpi; exact hpi
  have hsub : Subsingleton (C.homology (q + 1)) := by
    by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
    have hann_ne : Module.annihilator ℤ (C.homology (q + 1)) ≠ ⊤ := by rw [ne_eq, Ideal.eq_top_iff_one, Module.mem_annihilator]; intro h1; obtain ⟨a, b, hab⟩ := exists_pair_ne (C.homology (q + 1)); exact hab ((by simpa using h1 a : a = 0).trans (by simpa using h1 b : b = 0).symm)
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hann_ne; have : 𝔪.IsPrime := h𝔪_max.isPrime; let a : ℤ := Submodule.IsPrincipal.generator 𝔪; have hgen : 𝔪 = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator 𝔪).symm
    have ha_ne : a ≠ 0 := fun ha0 => by have h2 := h𝔪_max.eq_of_le (Ideal.span_singleton_ne_top (by decide : ¬IsUnit (2 : ℤ))) (by rw [hgen, ha0, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le); have hmem2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl; rw [← h2, hgen, ha0, Ideal.span_singleton_eq_bot.mpr rfl] at hmem2; simp at hmem2
    have ha_prime : Prime a := by rw [← Ideal.span_singleton_prime ha_ne, ← hgen]; exact ‹𝔪.IsPrime›
    have hsmul : (⊤ : Submodule ℤ (C.homology (q + 1))) ≤ 𝔪 • ⊤ := fun x _ => by
      obtain ⟨y, rfl⟩ := hdiv a.natAbs (Int.prime_iff_natAbs_prime.mp ha_prime) x; have ham : (a.natAbs : ℤ) ∈ 𝔪 := by rw [hgen, Ideal.mem_span_singleton]; exact Int.dvd_natAbs.mpr dvd_rfl
      rw [← (by rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] : LinearMap.lsmul ℤ (C.homology (q + 1)) (a.natAbs : ℤ) y = a.natAbs • y), Submodule.smul_eq_map₂]; exact Submodule.apply_mem_map₂ _ ham Submodule.mem_top
    obtain ⟨r, hr1, hrann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top hsmul
    exact h𝔪_max.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using 𝔪.sub_mem (hle (Module.mem_annihilator.mpr fun x => hrann x Submodule.mem_top)) hr1))
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (ModuleCat.isZero_of_subsingleton _)

end IntUCT

section GradedKoszul

private noncomputable def extBasis (R : Type*) [CommRing R] (r k : ℕ) : Module.Basis (Set.powersetCard (Fin r) k) R (⋀[R]^k (Fin r → R)) := (Pi.basisFun R (Fin r)).exteriorPower k
private noncomputable def extBaseChange {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (r k : ℕ) : ⋀[R]^k (Fin r → R) →+ ⋀[T]^k (Fin r → T) :=
  { toFun := fun z => ∑ s, f ((extBasis R r k).repr z s) • extBasis T r k s, map_zero' := by simp, map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib] }
private lemma extBaseChange_smul {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (r k : ℕ) (c : R) (z : ⋀[R]^k (Fin r → R)) : extBaseChange f r k (c • z) = f c • extBaseChange f r k z := by simp [extBaseChange, Finset.smul_sum, smul_smul]
private lemma extBasis_repr_extBaseChange {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (r k : ℕ) (z : ⋀[R]^k (Fin r → R)) (t : Set.powersetCard (Fin r) k) : (extBasis T r k).repr (extBaseChange f r k z) t = f ((extBasis R r k).repr z t) := by
  rw [extBaseChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← (extBasis T r k).coord_apply t, map_sum]; simp [Module.Basis.coord_apply, Finsupp.single_apply]
private lemma extBaseChange_extBasis {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (r k : ℕ) (s : Set.powersetCard (Fin r) k) : extBaseChange f r k (extBasis R r k s) = extBasis T r k s := by
  apply (extBasis T r k).repr.injective; ext t; rw [extBasis_repr_extBaseChange, Module.Basis.repr_self, Module.Basis.repr_self]; simp [Finsupp.single_apply]
private lemma extBaseChange_ιMulti {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (r k : ℕ) (u : Fin k → Fin r) : extBaseChange f r k (exteriorPower.ιMulti R k (fun j => Pi.single (u j) 1)) = exteriorPower.ιMulti T k (fun j => Pi.single (u j) 1) := by
  apply (extBasis T r k).repr.injective; ext t; rw [extBasis_repr_extBaseChange, extBasis, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, extBasis, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, RingHom.map_det]
  congr 1; ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Pi.single_apply]
private lemma extBasis_eq_ιMulti (R : Type*) [CommRing R] {r k : ℕ} (s : Set.powersetCard (Fin r) (k + 1)) :
    extBasis R r (k + 1) s = exteriorPower.ιMulti R (k + 1) (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s j) 1) := by
  simp [extBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def, Pi.basisFun_apply]
private lemma extBaseChange_koszulDifferential {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {r : ℕ} (x : Fin r → R) (k : ℕ) (z : ⋀[R]^(k + 1) (Fin r → R)) :
    extBaseChange f r k (TauCeti.koszulDifferential (Fintype.linearCombination R x) k z) = TauCeti.koszulDifferential (Fintype.linearCombination T (f ∘ x)) k (extBaseChange f r (k + 1) z) := by
  rw [← (extBasis R r (k + 1)).sum_repr z]; simp only [map_sum, map_smul, extBaseChange_smul, extBaseChange_extBasis]; refine Finset.sum_congr rfl fun s _ => congrArg _ ?_; let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
  rw [extBasis_eq_ιMulti R s, extBasis_eq_ιMulti T s, TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti]
  simp only [map_sum, extBaseChange_smul, Fintype.linearCombination_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_; have hrmR : (i.removeNth fun j => (Pi.single (v j) 1 : Fin r → R)) = fun j => Pi.single (i.removeNth v j) 1 := by ext j; rfl
  have hrmT : (i.removeNth fun j => (Pi.single (v j) 1 : Fin r → T)) = fun j => Pi.single (i.removeNth v j) 1 := by ext j; rfl
  rw [map_mul, map_pow, map_neg, map_one, hrmR, hrmT, extBaseChange_ιMulti]
private lemma extBasis_repr_koszulDifferential_extBasis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] {r d : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ A d) (k : ℕ) (s : Set.powersetCard (Fin r) (k + 1)) (t : Set.powersetCard (Fin r) k) :
    (extBasis S r k).repr (TauCeti.koszulDifferential (Fintype.linearCombination S x) k (extBasis S r (k + 1) s)) t ∈ A d := by
  let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s); rw [extBasis_eq_ιMulti S s, TauCeti.koszulDifferential_ιMulti, ← (extBasis S r k).coord_apply t, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_; rw [Module.Basis.coord_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Fintype.linearCombination_apply]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ((-1 : S) ^ (i : ℕ) * x (v i)) ∈ A d := by rcases neg_one_pow_eq_or S (i : ℕ) with h1 | h1 <;> rw [h1] <;> [simpa using hx _; simpa using (A d).neg_mem (hx _)]
  have hbc := congrArg (fun w => (extBasis S r k).repr w t) (extBaseChange_ιMulti (Int.castRingHom S) r k (i.removeNth v)); rw [extBasis_repr_extBaseChange] at hbc
  have hrmS : (i.removeNth fun j => (Pi.single (v j) 1 : Fin r → S)) = fun j => Pi.single (i.removeNth v j) 1 := by ext j; rfl
  rw [hrmS, ← hbc, eq_intCast, mul_comm, ← zsmul_eq_mul]; exact zsmul_mem hterm _
private noncomputable def koszulDegProj {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k n : ℕ) : ⋀[S]^k (Fin r → S) →ₗ[R] ⋀[S]^k (Fin r → S) where
  toFun z := if k * d ≤ n then ∑ s, GradedAlgebra.proj A (n - k * d) ((extBasis S r k).repr z s) • extBasis S r k s else 0
  map_add' _ _ := by split_ifs <;> simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by split_ifs <;> simp only [RingHom.id_apply, smul_zero]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; rw [← algebraMap_smul S c, map_smul, Finsupp.coe_smul, Pi.smul_apply, algebraMap_smul, map_smul, ← smul_assoc]
private lemma koszulDegProj_repr {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k n : ℕ) (z : ⋀[S]^k (Fin r → S)) (s : Set.powersetCard (Fin r) k) :
    (extBasis S r k).repr (koszulDegProj A d r k n z) s = if k * d ≤ n then GradedAlgebra.proj A (n - k * d) ((extBasis S r k).repr z s) else 0 := by
  simp only [koszulDegProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> [(rw [← (extBasis S r k).coord_apply s, map_sum]; simp [Module.Basis.coord_apply, Finsupp.single_apply]); simp]
private lemma exists_range_sum_koszulDegProj {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k : ℕ) (z : ⋀[S]^k (Fin r → S)) : ∃ N : ℕ, ∑ n ∈ Finset.range N, koszulDegProj A d r k n z = z := by
  classical
  let M := Finset.univ.sup fun s : Set.powersetCard (Fin r) k => (DirectSum.decompose A ((extBasis S r k).repr z s)).support.sup id
  refine ⟨k * d + M + 1, ?_⟩; apply (extBasis S r k).repr.injective; ext s; rw [← (extBasis S r k).coord_apply s, map_sum]; simp_rw [Module.Basis.coord_apply, koszulDegProj_repr]
  have hsum : (∑ n ∈ Finset.range (k * d + M + 1), if k * d ≤ n then GradedAlgebra.proj A (n - k * d) ((extBasis S r k).repr z s) else 0) = ∑ m ∈ Finset.range (M + 1), GradedAlgebra.proj A m ((extBasis S r k).repr z s) := by
    rw [← Finset.sum_filter]; exact Finset.sum_bij (fun n _ => n - k * d) (fun n hn => by simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega) (fun n₁ hn₁ n₂ hn₂ heq => by simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂; omega)
      (fun m hm => ⟨k * d + m, by simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega, by omega⟩) (fun _ _ => rfl)
  rw [hsum]; have hsupp : (DirectSum.decompose A ((extBasis S r k).repr z s)).support ⊆ Finset.range (M + 1) := fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hm) (Finset.le_sup (f := fun t => (DirectSum.decompose A ((extBasis S r k).repr z t)).support.sup id) (Finset.mem_univ s))))
  exact (Eq.trans (Finset.sum_subset hsupp fun m _ hm => by simp [DFinsupp.notMem_support_iff.mp hm]).symm (DirectSum.sum_support_decompose A _))
private lemma koszulDegProj_smul_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k n m : ℕ) {a : S} (ha : a ∈ A m) (z : ⋀[S]^k (Fin r → S)) :
    koszulDegProj A d r k n (a • z) = if m ≤ n then a • koszulDegProj A d r k (n - m) z else 0 := by
  apply (extBasis S r k).repr.injective; ext s; by_cases hmn : m ≤ n <;> by_cases hkd : k * d ≤ n
  · simp only [hmn, ↓reduceIte, koszulDegProj_repr, hkd, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_of_left_mem A (n - k * d) ha]
    by_cases hm2 : m ≤ n - k * d <;> simp only [hm2, ↓reduceIte]
    · simp only [show k * d ≤ n - m by omega, ↓reduceIte]; rw [Nat.sub_right_comm]
    · simp [show ¬k * d ≤ n - m by omega]
  · simp [hmn, koszulDegProj_repr, hkd, show ¬k * d ≤ n - m by omega]
  · simp only [hmn, ↓reduceIte, koszulDegProj_repr, hkd, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_of_left_mem A (n - k * d) ha, map_zero, Finsupp.zero_apply]; simp [show ¬m ≤ n - k * d by omega]
  · simp [hmn, koszulDegProj_repr, hkd]
private lemma koszulDegProj_koszulDifferential {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] {r d : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ A d) (k n : ℕ) (z : ⋀[S]^(k + 1) (Fin r → S)) :
    koszulDegProj A d r k n (TauCeti.koszulDifferential (Fintype.linearCombination S x) k z) = TauCeti.koszulDifferential (Fintype.linearCombination S x) k (koszulDegProj A d r (k + 1) n z) := by
  classical
  rw [← (extBasis S r (k + 1)).sum_repr z]; simp only [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_; set c := (extBasis S r (k + 1)).repr z s; rw [← DirectSum.sum_support_decompose A c]; simp_rw [Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; have ha : (DirectSum.decompose A c m : S) ∈ A m := SetLike.coe_mem _; have hkd : (k + 1) * d = k * d + d := Nat.succ_mul k d
  rw [LinearMap.map_smul (TauCeti.koszulDifferential (Fintype.linearCombination S x) k), koszulDegProj_smul_mem A d r k n m ha, koszulDegProj_smul_mem A d r (k + 1) n m ha]
  split_ifs with hmn
  · rw [map_smul]; refine congrArg (HSMul.hSMul (DirectSum.decompose A c m : S)) ?_
    have hlhs : koszulDegProj A d r k (n - m) (TauCeti.koszulDifferential (Fintype.linearCombination S x) k (extBasis S r (k + 1) s)) = if (k + 1) * d = n - m then TauCeti.koszulDifferential (Fintype.linearCombination S x) k (extBasis S r (k + 1) s) else 0 := by
      apply (extBasis S r k).repr.injective; ext t; rw [koszulDegProj_repr]; have hmem := extBasis_repr_koszulDifferential_extBasis A x hx k s t
      by_cases h1 : k * d ≤ n - m <;> by_cases h2 : (k + 1) * d = n - m
      · simp only [h1, h2, ↓reduceIte]; exact DirectSum.decompose_of_mem_same A (by rw [show n - m - k * d = d by omega]; exact hmem)
      · have hne : d ≠ n - m - k * d := (by omega)
        simp only [h1, h2, ↓reduceIte, map_zero, Finsupp.zero_apply, GradedAlgebra.proj_apply]; rw [DirectSum.decompose_of_mem_ne A hmem hne]
      · omega
      · simp [h1, h2]
    have hrhs : koszulDegProj A d r (k + 1) (n - m) (extBasis S r (k + 1) s) = if (k + 1) * d = n - m then extBasis S r (k + 1) s else 0 := by
      apply (extBasis S r (k + 1)).repr.injective; ext t; rw [koszulDegProj_repr]
      by_cases h1 : (k + 1) * d ≤ n - m <;> by_cases h2 : (k + 1) * d = n - m
      · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply, GradedAlgebra.proj_apply]; split_ifs <;> [(rw [Nat.sub_self, DirectSum.decompose_one]; rfl); simp [DirectSum.decompose_zero]]
      · have hne : 0 ≠ n - m - (k + 1) * d := (by omega)
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply, GradedAlgebra.proj_apply]; split_ifs <;> [(simp only [DirectSum.decompose_of_mem_ne A SetLike.GradedOne.one_mem hne]; simp); simp [DirectSum.decompose_zero]]
      · omega
      · simp [h1, h2]
    rw [hlhs, hrhs]; split_ifs <;> simp
  · simp
private noncomputable abbrev koszulDegSubmod {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k n : ℕ) : Submodule R (⋀[S]^k (Fin r → S)) := LinearMap.range (koszulDegProj A d r k n)
private lemma mem_koszulDegSubmod_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] (d r k n : ℕ) (z : ⋀[S]^k (Fin r → S)) : z ∈ koszulDegSubmod A d r k n ↔ koszulDegProj A d r k n z = z := by
  refine ⟨fun ⟨w, hw⟩ => hw ▸ ?_, fun h => ⟨z, h⟩⟩; apply (extBasis S r k).repr.injective; ext s; rw [koszulDegProj_repr, koszulDegProj_repr]; split_ifs <;> simp [GradedAlgebra.proj_apply]
private lemma koszulComplex_exactAt_of_homog {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (A : ℕ → Submodule R S) [GradedAlgebra A] {r d : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ A d) (q : ℕ)
    (hdeg : ∀ n (z₀ : ⋀[S]^(q + 1) (Fin r → S)), z₀ ∈ koszulDegSubmod A d r (q + 1) n → TauCeti.koszulDifferential (Fintype.linearCombination S x) q z₀ = 0 → z₀ ∈ LinearMap.range (TauCeti.koszulDifferential (Fintype.linearCombination S x) (q + 1))) : (koszulComplexSeq x).ExactAt (q + 1) := by
  rw [TauCeti.koszulComplex.exactAt_succ_iff]; refine LinearMap.exact_of_comp_of_mem_range (TauCeti.koszulDifferential_comp_koszulDifferential _ q) fun z hz => ?_
  obtain ⟨N, hN⟩ := exists_range_sum_koszulDegProj A d r (q + 1) z; choose ws hws using fun n => hdeg n _ ⟨z, rfl⟩ (by rw [← koszulDegProj_koszulDifferential A x hx q n z, hz, map_zero])
  exact ⟨∑ n ∈ Finset.range N, ws n, by rw [map_sum]; simpa [hws] using hN⟩
private noncomputable def koszulDegDiff {S : Type} [CommRing S] (A : ℕ → Submodule ℤ S) [GradedAlgebra A] {r d : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ A d) (k n : ℕ) : koszulDegSubmod A d r (k + 1) n →ₗ[ℤ] koszulDegSubmod A d r k n :=
  ((TauCeti.koszulDifferential (Fintype.linearCombination S x) k).restrictScalars ℤ |>.comp (koszulDegSubmod A d r (k + 1) n).subtype).codRestrict (koszulDegSubmod A d r k n) fun z => ⟨_, (koszulDegProj_koszulDifferential A x hx k n z.2.choose).trans (congrArg _ z.2.choose_spec)⟩
private noncomputable def koszulDegSubmodEquiv {S : Type} [CommRing S] (A : ℕ → Submodule ℤ S) [GradedAlgebra A] (d r k n : ℕ) : koszulDegSubmod A d r k n ≃ₗ[ℤ] (Set.powersetCard (Fin r) k → ↥(if k * d ≤ n then A (n - k * d) else ⊥)) :=
  { toFun := fun z s => ⟨(extBasis S r k).repr z.1 s, by rw [← (mem_koszulDegSubmod_iff A d r k n z.1).mp z.2, koszulDegProj_repr]; split_ifs <;> [exact SetLike.coe_mem _; exact rfl]⟩
    invFun := fun f => ⟨∑ s, (f s : S) • extBasis S r k s, (mem_koszulDegSubmod_iff A d r k n _).mpr (by
      apply (extBasis S r k).repr.injective; ext t; rw [koszulDegProj_repr, ← (extBasis S r k).coord_apply t, map_sum]
      simp only [Module.Basis.coord_apply, map_smul, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hf := (f t).2; split_ifs with h <;> simp only [h, ↓reduceIte, Submodule.mem_bot] at hf <;> [exact DirectSum.decompose_of_mem_same A hf; simp [hf]])⟩
    map_add' := fun _ _ => by ext s; simp, map_smul' := fun _ _ => by ext s; simp, left_inv := fun z => Subtype.ext ((extBasis S r k).sum_repr z.1)
    right_inv := fun f => by ext s; dsimp; rw [← (extBasis S r k).coord_apply s, map_sum]; simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] }
private noncomputable def coordToDegSubmod {S : Type} [CommRing S] (A : ℕ → Submodule ℤ S) [GradedAlgebra A] (d r k n : ℕ) (s : Set.powersetCard (Fin r) k) : S →ₗ[ℤ] koszulDegSubmod A d r k n where
  toFun c := ⟨if k * d ≤ n then GradedAlgebra.proj A (n - k * d) c • extBasis S r k s else 0, (mem_koszulDegSubmod_iff A d r k n _).mpr (by
    apply (extBasis S r k).repr.injective; ext t; rw [koszulDegProj_repr]; split_ifs <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
    · split_ifs <;> simp)⟩
  map_add' _ _ := by ext1; split_ifs <;> simp [add_smul]
  map_smul' _ _ := by ext1; simp only [SetLike.val_smul, RingHom.id_apply]; by_cases h : k * d ≤ n <;> [(simp only [h, ↓reduceIte]; rw [LinearMap.map_smul (GradedAlgebra.proj A (n - k * d)), smul_assoc]); simp [h]]

/-- **Graded Koszul Universal Coefficient Theorem (BS2 Prop 7.13 Step 2):**
Let `S` be an `ℕ`-graded commutative ring (`GradedAlgebra A` over `ℤ`) whose homogeneous pieces
`A n` are finitely generated free `ℤ`-modules, and let `x : Fin r → S` be homogeneous elements of
uniform positive degree `d ≥ 1`. If for every prime `p`, the Koszul complex of `x ⊗ 1` over
`S ⊗_ℤ ℤ/pℤ` is exact in all positive degrees, then `K(x; S)` is exact in all positive degrees
over `ℤ`. -/
theorem koszulComplex_exactAt_of_forall_prime_zmod
    {S : Type} [CommRing S] (A : ℕ → Submodule ℤ S) [GradedAlgebra A] (hfree : ∀ n, Module.Free ℤ (A n)) (hfin : ∀ n, Module.Finite ℤ (A n))
    {r d : ℕ} (hd : 1 ≤ d) (x : Fin r → S) (hx : ∀ i, x i ∈ A d)
    (hp : ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), (koszulComplexSeq (fun i : Fin r => (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ] S ⊗[ℤ] ZMod p) (x i))).ExactAt (q + 1)) (q : ℕ) : (koszulComplexSeq x).ExactAt (q + 1) := by
  let _ := hd; refine koszulComplex_exactAt_of_homog A x hx q fun n => ?_
  let C : ChainComplex (ModuleCat.{0} ℤ) ℕ := ChainComplex.of (fun k => ModuleCat.of ℤ (koszulDegSubmod A d r k n)) (fun k => ModuleCat.ofHom (koszulDegDiff A x hx k n))
    (fun k => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (TauCeti.koszulDifferential_koszulDifferential (Fintype.linearCombination S x) k z.1)))
  have hd_hom (k : ℕ) : (C.d (k + 1) k).hom = koszulDegDiff A x hx k n := by simp [C]
  have hCfree (k : ℕ) : Module.Free ℤ (C.X k) := have : Module.Free ℤ ↥(if k * d ≤ n then A (n - k * d) else ⊥) := (by by_cases h : k * d ≤ n <;> [exact ((by simp [h] : A (n - k * d) = if k * d ≤ n then A (n - k * d) else ⊥) ▸ hfree _); exact ((by simp [h] : (⊥ : Submodule ℤ S) = if k * d ≤ n then A (n - k * d) else ⊥) ▸ Module.Free.of_subsingleton ℤ _)]); Module.Free.of_equiv (koszulDegSubmodEquiv A d r k n).symm
  have hCfin (k : ℕ) : Module.Finite ℤ (C.X k) := have : Module.Finite ℤ ↥(if k * d ≤ n then A (n - k * d) else ⊥) := (by by_cases h : k * d ≤ n <;> [exact ((by simp [h] : A (n - k * d) = if k * d ≤ n then A (n - k * d) else ⊥) ▸ hfin _); exact ((by simp [h] : (⊥ : Submodule ℤ S) = if k * d ≤ n then A (n - k * d) else ⊥) ▸ inferInstance)]); Module.Finite.equiv (koszulDegSubmodEquiv A d r k n).symm
  have hCex := exactAt_of_forall_prime_tensorZMod C hCfree hCfin q fun p hprime => by
    have : Fact p.Prime := ⟨hprime⟩; let Rp := S ⊗[ℤ] ZMod p; let inc : S →+* Rp := (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ] Rp).toRingHom; let xp := fun i => inc (x i)
    let ι (k : ℕ) : koszulDegSubmod A d r k n ⊗[ℤ] ZMod p →ₗ[ℤ] ⋀[Rp]^k (Fin r → Rp) :=
      TensorProduct.lift (LinearMap.mk₂ ℤ (fun z t => ((1 : S) ⊗ₜ[ℤ] t : Rp) • extBaseChange inc r k z.1) (fun _ _ _ => by simp [smul_add])
        (fun _ _ _ => by rw [SetLike.val_smul, map_zsmul, smul_comm]) (fun _ _ _ => by rw [TensorProduct.tmul_add, add_smul])
        (fun m _ t => by
          have hcast : ((m : S) ⊗ₜ[ℤ] (1 : ZMod p) : Rp) = (m : Rp) := (Algebra.TensorProduct.includeLeft_apply (R := ℤ) (A := S) (B := ZMod p) (m : S)).symm.trans (map_intCast (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ] Rp) m)
          rw [zsmul_eq_mul, show ((1 : S) ⊗ₜ[ℤ] ((m : ZMod p) * t) : Rp) = (m : Rp) * ((1 : S) ⊗ₜ[ℤ] t : Rp) from by rw [← hcast, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← mul_one (m : S), ← zsmul_eq_mul (1 : S) m, TensorProduct.smul_tmul, zsmul_eq_mul, one_mul], mul_smul, Int.cast_smul_eq_zsmul]))
    let π (k : ℕ) : ⋀[Rp]^k (Fin r → Rp) →ₗ[ℤ] koszulDegSubmod A d r k n ⊗[ℤ] ZMod p :=
      { toFun := fun v => ∑ s : Set.powersetCard (Fin r) k, (coordToDegSubmod A d r k n s).rTensor (ZMod p) (((extBasis Rp r k).repr v) s), map_add' := fun u v => by simp only [map_add, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib], map_smul' := fun c u => by simp only [RingHom.id_apply, map_zsmul, Finsupp.smul_apply, Finset.smul_sum] }
    have hι_apply (k : ℕ) (z : koszulDegSubmod A d r k n) (t : ZMod p) : ι k (z ⊗ₜ[ℤ] t) = ((1 : S) ⊗ₜ[ℤ] t : Rp) • extBaseChange inc r k z.1 := by dsimp only [ι]; erw [TensorProduct.lift.tmul]; rfl
    have hπ_apply (k : ℕ) (v : ⋀[Rp]^k (Fin r → Rp)) : π k v = ∑ s : Set.powersetCard (Fin r) k, (coordToDegSubmod A d r k n s).rTensor (ZMod p) (((extBasis Rp r k).repr v) s) := rfl
    have hπι (k : ℕ) (w : koszulDegSubmod A d r k n ⊗[ℤ] ZMod p) : π k (ι k w) = w := by
      induction w using TensorProduct.inductionOn with
      | tmul z t =>
        have hsum : ∑ s, coordToDegSubmod A d r k n s ((extBasis S r k).repr z.1 s) = z := by
          ext1; rw [Submodule.coe_sum]; by_cases hkd : k * d ≤ n
          · (conv_rhs => rw [← (mem_koszulDegSubmod_iff A d r k n z.1).mp z.2]); simp [coordToDegSubmod, koszulDegProj, hkd]
          · have hz0 : z.1 = 0 := by rw [← (mem_koszulDegSubmod_iff A d r k n z.1).mp z.2]; simp [koszulDegProj, hkd]
            simp [coordToDegSubmod, hkd, hz0]
        rw [hι_apply, hπ_apply]; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, extBasis_repr_extBaseChange, inc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, hsum]
      | add x y hx1 hx2 => rw [map_add, map_add, hx1, hx2]
    have hdι (k : ℕ) (w : koszulDegSubmod A d r (k + 1) n ⊗[ℤ] ZMod p) : TauCeti.koszulDifferential (Fintype.linearCombination Rp xp) k (ι (k + 1) w) = ι k ((koszulDegDiff A x hx k n).rTensor (ZMod p) w) := by
      induction w using TensorProduct.inductionOn with | tmul z t => rw [hι_apply, LinearMap.rTensor_tmul, hι_apply, map_smul]; congr 1; exact (extBaseChange_koszulDifferential inc x k z.1).symm | add x y hx1 hx2 => rw [map_add, map_add, map_add, map_add, hx1, hx2]
    have hπd (k : ℕ) (u : ⋀[Rp]^(k + 1) (Fin r → Rp)) : π k (TauCeti.koszulDifferential (Fintype.linearCombination Rp xp) k u) = (koszulDegDiff A x hx k n).rTensor (ZMod p) (π (k + 1) u) := by
      rw [← (extBasis Rp r (k + 1)).sum_repr u]; simp only [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_; set c := (extBasis Rp r (k + 1)).repr u s
      induction c using TensorProduct.inductionOn with
      | tmul a t =>
        classical
        rw [← DirectSum.sum_support_decompose A a, TensorProduct.sum_tmul, Finset.sum_smul]; simp only [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_; set a₀ : S := (DirectSum.decompose A a m : S); have ha₀ : a₀ ∈ A m := SetLike.coe_mem _
        by_cases hcond : (k + 1) * d ≤ n ∧ m = n - (k + 1) * d
        · let z : koszulDegSubmod A d r (k + 1) n := ⟨a₀ • extBasis S r (k + 1) s, (mem_koszulDegSubmod_iff A d r (k + 1) n _).mpr (by rw [koszulDegProj_smul_mem A d r (k + 1) n m ha₀]; simp only [show m ≤ n by omega, ↓reduceIte]; apply (extBasis S r (k + 1)).repr.injective; ext t'; simp only [map_smul, koszulDegProj_repr, show (k + 1) * d ≤ n - m by omega, ↓reduceIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, GradedAlgebra.proj_apply]; split_ifs <;> [(rw [show n - m - (k + 1) * d = 0 by omega, DirectSum.decompose_of_mem_same A SetLike.GradedOne.one_mem, mul_one]); simp [DirectSum.decompose_zero]])⟩
          have hu_eq : (a₀ ⊗ₜ[ℤ] t : Rp) • extBasis Rp r (k + 1) s = ι (k + 1) (z ⊗ₜ t) := by rw [hι_apply, extBaseChange_smul, extBaseChange_extBasis, smul_smul]; simp [inc, Algebra.TensorProduct.includeLeft_apply]
          rw [hu_eq, hdι, hπι, hπι]
        · have hkd : (k + 1) * d = k * d + d := Nat.succ_mul k d
          have hzero {k' m' : ℕ} (t' : Set.powersetCard (Fin r) k') {b : S} (hb : b ∈ A m') (hne : k' * d ≤ n → m' ≠ n - k' * d) : coordToDegSubmod A d r k' n t' b = 0 := by ext1; simp only [coordToDegSubmod, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]; split_ifs with hkd <;> [simp [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne A hb (hne hkd)]; rfl]
          have hrhs : π (k + 1) ((a₀ ⊗ₜ[ℤ] t : Rp) • extBasis Rp r (k + 1) s) = 0 := by rw [hπ_apply]; refine Finset.sum_eq_zero fun t' _ => ?_; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]; split_ifs <;> simp [hzero t' ha₀ (by omega)]
          have hlhs : π k (TauCeti.koszulDifferential (Fintype.linearCombination Rp xp) k ((a₀ ⊗ₜ[ℤ] t : Rp) • extBasis Rp r (k + 1) s)) = 0 := by
            rw [map_smul, ← extBaseChange_extBasis inc r (k + 1) s, show xp = inc ∘ x from rfl, ← extBaseChange_koszulDifferential inc x k, hπ_apply]; refine Finset.sum_eq_zero fun t' _ => ?_
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, extBasis_repr_extBaseChange, inc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul]; simp [hzero t' (SetLike.GradedMul.mul_mem ha₀ (extBasis_repr_koszulDifferential_extBasis A x hx k s t')) (by omega)]
          rw [hlhs, hrhs, map_zero]
      | add x y hc1 hc2 => rw [add_smul, map_add, map_add, map_add, map_add, hc1, hc2]
    have hd_rTensor (k : ℕ) : ((tensorZModComplex C p).d (k + 1) k).hom = (koszulDegDiff A x hx k n).rTensor (ZMod p) := by refine TensorProduct.ext' fun a b => ?_; change ((C.d (k + 1) k ▷ ModuleCat.of ℤ (ZMod p)).hom (a ⊗ₜ[ℤ] b)) = _; rw [ModuleCat.MonoidalCategory.whiskerRight_apply]; change ((C.d (k + 1) k).hom a) ⊗ₜ[ℤ] b = _; rw [hd_hom]; rfl
    rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((tensorZModComplex C p).d (q + 2) (q + 1)).hom ((tensorZModComplex C p).d (q + 1) q).hom; rw [hd_rTensor q, hd_rTensor (q + 1)]
    have hcomp0 : ((koszulDegDiff A x hx q n).rTensor (ZMod p)).comp ((koszulDegDiff A x hx (q + 1) n).rTensor (ZMod p)) = 0 := by refine TensorProduct.ext' fun a b => ?_; change (koszulDegDiff A x hx q n) ((koszulDegDiff A x hx (q + 1) n) a) ⊗ₜ[ℤ] b = 0; rw [show (koszulDegDiff A x hx q n) ((koszulDegDiff A x hx (q + 1) n) a) = 0 from Subtype.ext (TauCeti.koszulDifferential_koszulDifferential (Fintype.linearCombination S x) q a.1), TensorProduct.zero_tmul]
    intro w; refine ⟨fun hw => ?_, fun ⟨a, ha⟩ => ha ▸ LinearMap.congr_fun hcomp0 a⟩; let w' : koszulDegSubmod A d r (q + 1) n ⊗[ℤ] ZMod p := w
    have hcyc : TauCeti.koszulDifferential (Fintype.linearCombination Rp xp) q (ι (q + 1) w') = 0 := by rw [hdι]; exact (congrArg (ι q) hw).trans (map_zero _)
    obtain ⟨u, hu⟩ := ((TauCeti.koszulComplex.exactAt_succ_iff _ q).mp (hp p q) (ι (q + 1) w')).1 hcyc; have hu' : TauCeti.koszulDifferential (Fintype.linearCombination Rp xp) (q + 1) u = ι (q + 1) w' := hu
    exact ⟨π (q + 1 + 1) u, by change (koszulDegDiff A x hx (q + 1) n).rTensor (ZMod p) (π (q + 1 + 1) u) = w'; rw [← hπd (q + 1) u, hu', hπι]⟩
  have hexn := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((HomologicalComplex.exactAt_iff' C (q + 2) (q + 1) q (by simp) (by simp)).1 hCex)
  change Function.Exact (C.d (q + 2) (q + 1)).hom (C.d (q + 1) q).hom at hexn; intro z hz hdz
  obtain ⟨w, hw⟩ := (hexn ⟨z, hz⟩).1 (by rw [hd_hom]; exact Subtype.ext hdz); rw [hd_hom] at hw; exact ⟨w.1, congrArg Subtype.val hw⟩

/-- For homogeneous elements `x : Fin r → S` of uniform positive degree in a positively graded
`ℤ`-algebra `S` with finite-rank free graded pieces, positive-degree exactness of `K(x; S)`
implies that `x` is a weakly regular sequence in `S`. -/
theorem isWeaklyRegular_of_koszulComplex_exactAt_graded
    {S : Type} [CommRing S] (A : ℕ → Submodule ℤ S) [GradedAlgebra A] (hfree : ∀ n, Module.Free ℤ (A n)) (hfin : ∀ n, Module.Finite ℤ (A n))
    {r d : ℕ} (hd : 1 ≤ d) (x : Fin r → S) (hx : ∀ i, x i ∈ A d) (hex : ∀ q : ℕ, (koszulComplexSeq x).ExactAt (q + 1)) : RingTheory.Sequence.IsWeaklyRegular S (List.ofFn x) := by
  let _ := hfree; let _ := hfin; induction r with
  | zero => simp [RingTheory.Sequence.IsWeaklyRegular.nil]
  | succ m ih =>
    let x' : Fin m → S := fun i => x i.castSucc; let y : S := x (Fin.last m); let φ' := Fintype.linearCombination S x'
    let g : (Fin m → S) × S →ₗ[S] (Fin (m + 1) → S) := LinearMap.pi fun i => Fin.lastCases (LinearMap.snd S _ S) (fun j => LinearMap.proj j ∘ₗ LinearMap.fst S _ S) i; let h : (Fin (m + 1) → S) →ₗ[S] (Fin m → S) × S := (LinearMap.pi fun i : Fin m => LinearMap.proj i.castSucc).prod (LinearMap.proj (Fin.last m))
    have hhg : h ∘ₗ g = LinearMap.id := by ext v i <;> simp [h, g]
    have hφh : (φ'.coprod (LinearMap.toSpanSingleton S S y)) ∘ₗ h = Fintype.linearCombination S x := by ext v; simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, φ', x', y, h]
    have hcoprod (q : ℕ) := TauCeti.exact_koszulDifferential_of_retract g h hhg hφh q ((TauCeti.koszulComplex.exactAt_succ_iff _ q).mp (hex q))
    have hex' (q : ℕ) : (koszulComplexSeq x').ExactAt (q + 1) := by
      refine koszulComplex_exactAt_of_homog A x' (fun i => hx i.castSucc) q fun n => ?_
      induction n using Nat.strong_induction_on with | ind n ihn =>
        intro z₀ hz₀ hdz₀; have hu : TauCeti.koszulDifferential (φ'.coprod (LinearMap.toSpanSingleton S S y)) q (exteriorPower.map (q + 1) (LinearMap.inl S (Fin m → S) S) z₀) = 0 := by rw [TauCeti.koszulDifferential_map, LinearMap.coprod_inl, hdz₀, map_zero]
        obtain ⟨v, hv⟩ := (hcoprod q _).1 hu; set a := exteriorPower.map (q + 2) (LinearMap.fst S (Fin m → S) S) v; set b := exteriorPower.map (q + 1) (LinearMap.fst S (Fin m → S) S) (TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) (q + 1) v)
        have hzab : z₀ = TauCeti.koszulDifferential φ' (q + 1) a + y • b := by have := congrArg (exteriorPower.map (q + 1) (LinearMap.fst S (Fin m → S) S)) hv.symm; rwa [TauCeti.map_fst_koszulDifferential_coprod, ← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearMap.fst_comp_inl, exteriorPower.map_id, LinearMap.id_apply] at this
        have hdb : TauCeti.koszulDifferential φ' q b = 0 := by
          apply Subtype.ext; have h0 := congrArg (exteriorPower.map q (LinearMap.fst S _ S) ∘ₗ TauCeti.koszulDifferential (LinearMap.snd S _ S) q) hv
          have hz0 : (exteriorPower.map q (LinearMap.fst S _ S) ∘ₗ TauCeti.koszulDifferential (LinearMap.snd S _ S) q) (exteriorPower.map (q + 1) (LinearMap.inl S _ S) z₀) = 0 := LinearMap.congr_fun (TauCeti.map_fst_koszulDifferential_snd_comp_map_inl q) z₀
          rw [LinearMap.comp_apply, hz0] at h0; have h1 := congrArg Subtype.val h0; simp only [TauCeti.coe_koszulDifferential_apply, exteriorPower.coe_map, ZeroMemClass.coe_zero] at h1
          have hneg := ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ' y v.1; rw [h1, neg_zero] at hneg; dsimp only [b]; simp only [TauCeti.coe_koszulDifferential_apply, exteriorPower.coe_map]; exact hneg
        have hproj := congrArg (koszulDegProj A d m (q + 1) n) hzab
        rw [(mem_koszulDegSubmod_iff A d m (q + 1) n z₀).mp hz₀, map_add, koszulDegProj_koszulDifferential A x' (fun i => hx i.castSucc) (q + 1) n a, koszulDegProj_smul_mem A d m (q + 1) n d (hx (Fin.last m)) b] at hproj
        split_ifs at hproj with hdn
        · obtain ⟨c, hc⟩ := ihn (n - d) (by omega) _ ⟨b, rfl⟩ (by rw [← koszulDegProj_koszulDifferential A x' (fun i => hx i.castSucc) q (n - d) b, hdb, map_zero])
          exact ⟨koszulDegProj A d m (q + 2) n a + y • c, by rw [map_add, map_smul, hc, ← hproj]⟩
        · exact ⟨koszulDegProj A d m (q + 2) n a, by simpa using hproj.symm⟩
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]; refine ⟨ih x' (fun i => hx i.castSucc) hex', ?_⟩
    rw [show (Ideal.ofList (List.ofFn x') • ⊤ : Submodule S S) = LinearMap.range φ' from by rw [smul_eq_mul, Ideal.mul_top, Fintype.range_linearCombination]; exact congrArg Ideal.span (Set.ext fun _ => List.mem_ofFn' x' _)]
    intro p q hpq; induction p using Submodule.Quotient.induction_on with | _ s₁; induction q using Submodule.Quotient.induction_on with | _ s₂
    dsimp only at hpq; rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← smul_sub, smul_eq_mul] at hpq
    obtain ⟨a', ha'⟩ := hpq; rw [Submodule.Quotient.eq]; set b₀ := (exteriorPower.zeroEquiv S (Fin m → S)).symm (s₁ - s₂); set u := (exteriorPower.oneEquiv S ((Fin m → S) × S)).symm (-a', s₁ - s₂)
    have hu0 : TauCeti.koszulDifferential (φ'.coprod (LinearMap.toSpanSingleton S S y)) 0 u = 0 := by apply (exteriorPower.zeroEquiv S _).injective; rw [TauCeti.zeroEquiv_koszulDifferential_zero, map_zero, LinearEquiv.apply_symm_apply]; simp [LinearMap.coprod_apply, ha', y]; ring
    obtain ⟨v, hv⟩ := (hcoprod 0 u).1 hu0; have hfst := congrArg (exteriorPower.map 0 (LinearMap.fst S (Fin m → S) S) ∘ₗ TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) 0) hv
    have hlhs : (exteriorPower.map 0 (LinearMap.fst S (Fin m → S) S) ∘ₗ TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) 0) (TauCeti.koszulDifferential (φ'.coprod (LinearMap.toSpanSingleton S S y)) 1 v) =
        TauCeti.koszulDifferential φ' 0 (-exteriorPower.map 1 (LinearMap.fst S (Fin m → S) S) (TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) 1 v)) := by apply Subtype.ext; simp only [LinearMap.comp_apply, TauCeti.coe_koszulDifferential_apply, exteriorPower.coe_map, NegMemClass.coe_neg, map_neg]; have hneg := ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ' y v.1; rw [hneg, neg_neg]
    have hsnd : TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) 0 u = (exteriorPower.zeroEquiv S _).symm (s₁ - s₂) := (exteriorPower.zeroEquiv S _).injective (by rw [TauCeti.zeroEquiv_koszulDifferential_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl)
    have hnat := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality (LinearMap.fst S (Fin m → S) S)) ((exteriorPower.zeroEquiv S ((Fin m → S) × S)).symm (s₁ - s₂)); simp only [LinearMap.comp_apply] at hnat
    have hrhs : (exteriorPower.map 0 (LinearMap.fst S (Fin m → S) S) ∘ₗ TauCeti.koszulDifferential (LinearMap.snd S (Fin m → S) S) 0) u = b₀ := (exteriorPower.zeroEquiv S _).injective (by rw [LinearMap.comp_apply, hsnd]; simpa [b₀] using hnat)
    rw [hlhs, hrhs] at hfst; simpa [b₀] using (show exteriorPower.zeroEquiv S (Fin m → S) b₀ ∈ LinearMap.range φ' from by rw [← TauCeti.map_zeroEquiv_range_koszulDifferential_zero]; exact ⟨_, ⟨_, hfst⟩, rfl⟩)

/-- **Local-to-global graded Koszul vanishing (BS2 Prop 7.13 Step 2, L810):**
Let `S` be a Noetherian positively graded `F`-algebra (`GradedAlgebra A` over a field `F`) with
irrelevant maximal ideal `𝔪` (`𝔪.IsPrime`) containing all positive-degree homogeneous elements.
If homogeneous elements `x : Fin r → S` of uniform positive degree `d ≥ 1` map to a regular
sequence in `Localization.AtPrime 𝔪`, then `K(x; S)` is exact globally in every positive degree. -/
theorem koszulComplex_exactAt_of_localized_irrelevant
    {F S : Type u} [Field F] [CommRing S] [Algebra F S] [IsNoetherianRing S] (A : ℕ → Submodule F S) [GradedAlgebra A] (𝔪 : Ideal S) [𝔪.IsPrime]
    (h𝔪 : ∀ n, 1 ≤ n → ∀ a ∈ A n, a ∈ 𝔪) (hA0 : ∀ a ∈ A 0, a ≠ 0 → IsUnit a) {r d : ℕ} (hd : 1 ≤ d) (x : Fin r → S) (hx : ∀ i, x i ∈ A d)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) (List.ofFn fun i => algebraMap S (Localization.AtPrime 𝔪) (x i))) (q : ℕ) : (koszulComplexSeq x).ExactAt (q + 1) := by
  let _ := hd; let Sm := Localization.AtPrime 𝔪; have hexm := (TauCeti.koszulComplex.exactAt_succ_iff _ q).mp (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular (fun i => algebraMap S Sm (x i)) hreg.toIsWeaklyRegular q)
  refine koszulComplex_exactAt_of_homog A x hx q fun n z₀ hz₀ hdz₀ => ?_; by_contra hnot
  let I : Ideal S := { carrier := {s : S | s • z₀ ∈ LinearMap.range (TauCeti.koszulDifferential (Fintype.linearCombination S x) (q + 1))}, zero_mem' := ⟨0, by simp⟩, add_mem' := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨w₁ + w₂, by rw [add_smul, map_add, hw₁, hw₂]⟩, smul_mem' := fun r s ⟨w, hw⟩ => ⟨r • w, by rw [smul_eq_mul, mul_smul, map_smul, hw]⟩ }
  have h1_not : (1 : S) ∉ I := by simpa [I] using hnot
  have hI_le : I ≤ 𝔪 := by
    classical
    intro s hs; rw [← DirectSum.sum_support_decompose A s]; refine 𝔪.sum_mem fun m _ => ?_; set sm : S := (DirectSum.decompose A s m : S)
    have hsm_I : sm ∈ I := by
      obtain ⟨w, hw⟩ := hs; have hproj := congrArg (koszulDegProj A d r (q + 1) (n + m)) hw; rw [koszulDegProj_koszulDifferential A x hx (q + 1) (n + m) w] at hproj
      have hlhs : koszulDegProj A d r (q + 1) (n + m) (s • z₀) = sm • z₀ := by
        conv_lhs => rw [← DirectSum.sum_support_decompose A s, Finset.sum_smul]
        rw [map_sum, Finset.sum_eq_single m]
        · rw [koszulDegProj_smul_mem A d r (q + 1) (n + m) m (SetLike.coe_mem _)]; simp only [show m ≤ n + m by omega, ↓reduceIte, Nat.add_sub_cancel, (mem_koszulDegSubmod_iff A d r (q + 1) n z₀).mp hz₀]; rfl
        · intro j _ hjm; rw [koszulDegProj_smul_mem A d r (q + 1) (n + m) j (SetLike.coe_mem _)]; split_ifs with hj
          · rw [← (mem_koszulDegSubmod_iff A d r (q + 1) n z₀).mp hz₀]
            have h0 : koszulDegProj A d r (q + 1) (n + m - j) (koszulDegProj A d r (q + 1) n z₀) = 0 := by
              apply (extBasis S r (q + 1)).repr.injective; ext t; simp only [koszulDegProj_repr, map_zero, Finsupp.zero_apply]; split_ifs with h1 h2
              · rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]; exact DirectSum.decompose_of_mem_ne A (SetLike.coe_mem _) (show n - (q + 1) * d ≠ n + m - j - (q + 1) * d by omega)
              all_goals simp [GradedAlgebra.proj_apply]
            rw [h0, smul_zero]
          · rfl
        · intro hm_not; simp [DFinsupp.notMem_support_iff.mp hm_not]
      exact ⟨koszulDegProj A d r (q + 1 + 1) (n + m) w, hproj.trans hlhs⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · by_cases h0 : sm = 0 <;> [simp [h0]; exact False.elim (h1_not (I.eq_top_of_isUnit_mem hsm_I (hA0 _ (SetLike.coe_mem _) h0) ▸ trivial))]
    · exact h𝔪 m (Nat.pos_of_ne_zero hm0) sm (SetLike.coe_mem _)
  have hzm : TauCeti.koszulDifferential (Fintype.linearCombination Sm fun i => algebraMap S Sm (x i)) q (extBaseChange (algebraMap S Sm) r (q + 1) z₀) = 0 := by have h0 := extBaseChange_koszulDifferential (algebraMap S Sm) x q z₀; rw [hdz₀, map_zero] at h0; exact h0.symm
  obtain ⟨wm, hwm⟩ := (hexm _).1 hzm; choose p_t hpt using fun t : Set.powersetCard (Fin r) (q + 2) => IsLocalization.mk'_surjective 𝔪.primeCompl ((extBasis Sm r (q + 2)).repr wm t)
  let c : 𝔪.primeCompl := ∏ t, (p_t t).2; let w : ⋀[S]^(q + 2) (Fin r → S) := ∑ t, ((p_t t).1 * ∏ t' ∈ Finset.univ.erase t, ((p_t t').2 : S)) • extBasis S r (q + 2) t
  have hw_bc : extBaseChange (algebraMap S Sm) r (q + 2) w = algebraMap S Sm (c : S) • wm := by
    apply (extBasis Sm r (q + 2)).repr.injective; ext t; rw [extBasis_repr_extBaseChange, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hpt t, IsLocalization.mul_mk'_eq_mk'_of_mul, ← (extBasis S r (q + 2)).coord_apply t, map_sum]; simp only [Module.Basis.coord_apply, map_smul, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, IsLocalization.eq_mk'_iff_mul_eq]
    rw [show (c : S) = ∏ t', ((p_t t').2 : S) from map_prod (Submonoid.subtype 𝔪.primeCompl) (fun t' => (p_t t').2) _, ← map_mul, ← Finset.mul_prod_erase Finset.univ (fun t' => ((p_t t').2 : S)) (Finset.mem_univ t)]; congr 1; ring
  have hdiff_eq : extBaseChange (algebraMap S Sm) r (q + 1) (TauCeti.koszulDifferential (Fintype.linearCombination S x) (q + 1) w) = extBaseChange (algebraMap S Sm) r (q + 1) ((c : S) • z₀) := by rw [extBaseChange_koszulDifferential, hw_bc, map_smul]; change algebraMap S Sm (c : S) • TauCeti.koszulDifferential (Fintype.linearCombination Sm (fun i => algebraMap S Sm (x i))) (q + 1) wm = _; rw [hwm, extBaseChange_smul]
  have hcoord (s : Set.powersetCard (Fin r) (q + 1)) : algebraMap S Sm ((extBasis S r (q + 1)).repr (TauCeti.koszulDifferential (Fintype.linearCombination S x) (q + 1) w) s) = algebraMap S Sm ((extBasis S r (q + 1)).repr ((c : S) • z₀) s) := by have hs := congrArg (fun v => (extBasis Sm r (q + 1)).repr v s) hdiff_eq; rwa [extBasis_repr_extBaseChange, extBasis_repr_extBaseChange] at hs
  choose u_s hus using fun s => (IsLocalization.eq_iff_exists 𝔪.primeCompl Sm).mp (hcoord s); let u : 𝔪.primeCompl := ∏ s, u_s s
  have huc_eq : ((u * c : 𝔪.primeCompl) : S) • z₀ = TauCeti.koszulDifferential (Fintype.linearCombination S x) (q + 1) ((u : S) • w) := by
    rw [map_smul]; apply (extBasis S r (q + 1)).repr.injective; ext s; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Submonoid.coe_mul]
    rw [show (u : S) = ∏ s', (u_s s' : S) from map_prod (Submonoid.subtype 𝔪.primeCompl) u_s _, ← Finset.mul_prod_erase Finset.univ (fun s' => (u_s s' : S)) (Finset.mem_univ s)]
    have h_s := hus s; simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h_s; linear_combination -(∏ s' ∈ Finset.univ.erase s, (u_s s' : S)) * h_s
  exact (u * c).2 (hI_le ⟨(u : S) • w, huc_eq.symm⟩)

end GradedKoszul

end Lib.General.Algebra.Determinantal
