module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Sheared Cone Noether Normalization and Cusp-Escape Avoidance (`AugCuspEscape`)

Proves:
1. `exists_noetherNorm_eval_ne_zero`: any nonzero complex vector on the cone of `g` cannot be
   annihilated by all forms of a cone Noether normalization `Λ`.
2. `isNoetherNormalization_shear`: unimodular shear `Λ' 0 = Λ 0 + ∑ c_k Λ_{k+1}` preserves
   `IsNoetherNormalization`.
3. `cuspLimit_liesOnCone`: every cusp limit `L` of `slash w0 δ (θ ·)` lies on the cone of `θ`.
4. `exists_sheared_noetherNorm_cusp_escape`: constructs a sheared cone Noether normalization `Λ'`
   and nonzero `B_cusp` discharging BOTH `hno_common` and `hcusp` for `ComplexSheetSurjectivity`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Module MvPolynomial NumberField NumberField.InfinitePlace Polynomial
  TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section ShearedNoetherNorm

private lemma aeval_comp_algHom {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : ι → A) (P : MvPolynomial ι R) :
    MvPolynomial.aeval (f ∘ x) P = f (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

omit [NumberField.IsTotallyReal F] in
private lemma aeval_eq_zero_of_frac {ι : Type} (θ : ι → HolomorphicHalfSpaceRing F)
    (P : MvPolynomial ι ℂ)
    (h : MvPolynomial.aeval (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)) P = 0) :
    MvPolynomial.aeval θ P = 0 := by
  apply IsFractionRing.injective (HolomorphicHalfSpaceRing F)
    (FractionRing (HolomorphicHalfSpaceRing F))
  rw [map_zero, ← h]
  exact (aeval_comp_algHom (IsScalarTower.toAlgHom ℂ (HolomorphicHalfSpaceRing F)
    (FractionRing (HolomorphicHalfSpaceRing F))) θ P).symm

/-- Any nonzero complex vector `v : ι → ℂ` lying on the cone of `g` cannot be annihilated by ALL
forms `Λ j` of a cone Noether normalization `IsNoetherNormalization ℂ Λ g`. -/
theorem exists_noetherNorm_eval_ne_zero {d : ℕ} {ι L : Type} [Fintype ι] [Field L] [Algebra ℂ L]
    {Λ : Fin (d + 1) → ι → ℂ} {g : ι → L} (hNN : TauCeti.IsNoetherNormalization.{0} ℂ Λ g)
    {v : ι → ℂ} (hv_ne : ∃ i, v i ≠ 0) (hv_cone : TauCeti.LiesOnCone ℂ g v) :
    ∃ j : Fin (d + 1), ∑ i : ι, Λ j i * v i ≠ 0 := by
  by_contra hall; push Not at hall
  let K := FractionRing (Polynomial ℂ)
  let xK : K := algebraMap (Polynomial ℂ) K Polynomial.X
  have hxK_ne : xK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
  let v' : ι → K := fun i ↦ xK * algebraMap ℂ K (v i)
  have hv'_cone : TauCeti.LiesOnCone ℂ g v' := by
    have h1 : TauCeti.LiesOnCone ℂ g (fun i ↦ algebraMap ℂ K (v i)) :=
      TauCeti.liesOnCone_iff.mpr fun P n hP hPg ↦ by
        have h0 : MvPolynomial.aeval v P = 0 := (TauCeti.liesOnCone_iff.mp hv_cone) P n hP hPg
        have hmap : MvPolynomial.aeval (fun i ↦ algebraMap ℂ K (v i)) P =
            algebraMap ℂ K (MvPolynomial.aeval v P) :=
          aeval_comp_algHom (Algebra.ofId ℂ K) v P
        rw [hmap, h0, map_zero]
    exact (TauCeti.liesOnCone_smul_right_iff hxK_ne.isUnit).mpr h1
  have hS (j : Fin (d + 1)) : ∑ i : ι, Λ j i • v' i ∈ (⊥ : Subalgebra ℂ K) := by
    have hsum0 : ∑ i : ι, Λ j i • v' i = 0 := by
      have hrew : ∑ i : ι, Λ j i • v' i = xK * algebraMap ℂ K (∑ i : ι, Λ j i * v i) := by
        simp only [v', Algebra.smul_def, map_sum, map_mul, Finset.mul_sum]; congr 1; ext i; ring
      rw [hrew, hall j, map_zero, mul_zero]
    rw [hsum0]; exact zero_mem _
  obtain ⟨i₀, hi₀⟩ := hv_ne
  have hint : IsIntegral (⊥ : Subalgebra ℂ K) (v' i₀) :=
    (TauCeti.isNoetherNormalization_iff.mp hNN).2 K v' hv'_cone ⊥ hS i₀
  have hx_int : IsIntegral ℂ xK := by
    obtain ⟨q, hq_monic, hq_eval⟩ := hint
    let eBot : (⊥ : Subalgebra ℂ K) ≃ₐ[ℂ] ℂ := Algebra.botEquiv ℂ K
    have hv_int : IsIntegral ℂ (v' i₀) := ⟨q.map eBot.toRingHom, hq_monic.map _, by
      have hev : Polynomial.eval₂ (algebraMap ℂ K) (v' i₀) (q.map eBot.toRingHom) =
          Polynomial.eval₂ (algebraMap (⊥ : Subalgebra ℂ K) K) (v' i₀) q := by
        rw [Polynomial.eval₂_map]
        congr 1; ext a; simp [eBot, Algebra.botEquiv]
      exact hev.trans hq_eval⟩
    have hEq : (v i₀)⁻¹ • v' i₀ = xK := by
      simp only [v', Algebra.smul_def]; rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hi₀, map_one, mul_one]
    exact hEq ▸ hv_int.smul (v i₀)⁻¹
  obtain ⟨p, hp_monic, hp_eval⟩ := hx_int
  have hp_zero : p = 0 := by
    apply IsFractionRing.injective (Polynomial ℂ) K
    have hcomp : Polynomial.aeval xK p = algebraMap (Polynomial ℂ) K p := by
      rw [show xK = algebraMap (Polynomial ℂ) K Polynomial.X from rfl,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
    rw [← hcomp, Polynomial.aeval_def, hp_eval, map_zero]
  exact hp_monic.ne_zero hp_zero

/-- Unimodular shear `Λ' 0 = Λ 0 + ∑ k, c k • Λ k.succ`, `Λ' k.succ = Λ k.succ` preserves
`IsNoetherNormalization`. -/
theorem isNoetherNormalization_shear {d : ℕ} {ι L : Type} [Fintype ι] [Field L] [Algebra ℂ L]
    {Λ : Fin (d + 1) → ι → ℂ} {g : ι → L} (hNN : TauCeti.IsNoetherNormalization.{0} ℂ Λ g)
    (c : Fin d → ℂ) :
    let Λ' : Fin (d + 1) → ι → ℂ := Fin.cases (fun i ↦ Λ 0 i + ∑ k : Fin d, c k * Λ k.succ i) (fun k ↦ Λ k.succ)
    TauCeti.IsNoetherNormalization.{0} ℂ Λ' g := by
  intro Λ'
  rw [TauCeti.isNoetherNormalization_iff]
  refine ⟨fun P n hP hP0 ↦ ?_, fun K _ _ v hv S hS i ↦ ?_⟩
  · let fwd : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
      MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0 + ∑ k : Fin d, MvPolynomial.C (c k) * MvPolynomial.X k.succ)
        (fun k ↦ MvPolynomial.X k.succ))
    let bwd : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
      MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0 - ∑ k : Fin d, MvPolynomial.C (c k) * MvPolynomial.X k.succ)
        (fun k ↦ MvPolynomial.X k.succ))
    have hhom : (fwd P).IsHomogeneous n := by
      rw [P.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
      have hdeg : (Finsupp.weight 1) m = n := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hlin (j : Fin (d + 1)) : (fwd (MvPolynomial.X j)).IsHomogeneous 1 := by
        cases j using Fin.cases with
        | zero =>
          simp only [fwd, MvPolynomial.aeval_X, Fin.cases_zero]
          exact (MvPolynomial.isHomogeneous_X ℂ 0).add (MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ by
            simpa using (MvPolynomial.isHomogeneous_C (Fin (d + 1)) (c k)).mul (MvPolynomial.isHomogeneous_X ℂ k.succ))
        | succ k => simp [fwd, MvPolynomial.isHomogeneous_X]
      have hprod : (∏ j : Fin (d + 1), (fwd (MvPolynomial.X j)) ^ m j).IsHomogeneous n := by
        rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ (fwd (MvPolynomial.X j)) ^ m j)
          (fun j ↦ m j) fun j _ ↦ by simpa using (hlin j).pow (m j)
      simpa [fwd, Algebra.smul_def] using (MvPolynomial.isHomogeneous_C (Fin (d + 1)) (P.coeff m)).mul hprod
    have hcomp : MvPolynomial.aeval (fun j ↦ ∑ i, Λ j i • g i) (fwd P) =
        MvPolynomial.aeval (fun j ↦ ∑ i, Λ' j i • g i) P := by
      rw [← aeval_comp_algHom]
      congr 1; ext j; cases j using Fin.cases with
      | zero =>
        simp only [Function.comp_def, Λ', Fin.cases_zero, MvPolynomial.aeval_X, map_add, map_sum,
          map_mul, MvPolynomial.aeval_C, Algebra.smul_def, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      | succ k => simp [Λ']
    have hfwd0 : fwd P = 0 := (TauCeti.isNoetherNormalization_iff.mp hNN).1 (fwd P) n hhom (hcomp.trans hP0)
    have hinv : bwd (fwd P) = P := by
      have hcomp_id : bwd.comp fwd = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun j ↦ by
        cases j using Fin.cases with
        | zero => simp [fwd, bwd]
        | succ k => simp [fwd, bwd]
      exact congrFun (congrArg DFunLike.coe hcomp_id) P
    rw [← hinv, hfwd0, map_zero]
  · refine (TauCeti.isNoetherNormalization_iff.mp hNN).2 K v hv S (fun j ↦ ?_) i
    cases j using Fin.cases with
    | zero =>
      have h0 := hS 0
      have hrew : ∑ l, Λ 0 l • v l = (∑ l, Λ' 0 l • v l) - ∑ k : Fin d, c k • (∑ l, Λ' k.succ l • v l) := by
        simp only [Λ', Fin.cases_zero, Fin.cases_succ, add_smul, Finset.sum_add_distrib, Finset.sum_smul,
          mul_smul, Finset.smul_sum]; rw [Finset.sum_comm]; simp
      rw [hrew]; exact S.sub_mem h0 (S.sum_mem fun k _ ↦ S.smul_mem (hS k.succ) (c k))
    | succ k => simpa [Λ'] using hS k.succ

/-- Every cusp limit `L` of `slash w0 δ (θ ·)` along `atImInfty` lies on the cone of `θ`. -/
theorem cuspLimit_liesOnCone {ι : Type} [Fintype ι] {w0 : ℤ}
    (θ : ι → HolomorphicHalfSpaceRing F) {δ : GL (Fin 2) F} {L : ι → ℂ}
    (hL : ∀ i, Tendsto (slash w0 δ (θ i).1) (atImInfty (F := F)) (𝓝 (L i))) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    TauCeti.LiesOnCone ℂ
      (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)) L := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  have htend (Q : MvPolynomial ι ℂ) : Tendsto (fun τ ↦ MvPolynomial.aeval (fun i ↦ slash w0 δ (θ i).1 τ) Q)
      atImInfty (𝓝 (MvPolynomial.aeval L Q)) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact tendsto_const_nhds
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hL i)
  refine TauCeti.liesOnCone_iff.mpr fun P n hP hPg ↦ ?_
  have hP0 : MvPolynomial.aeval θ P = 0 := aeval_eq_zero_of_frac θ P hPg
  have h_eval_zero (τ : HilbertHalfSpace F) : MvPolynomial.aeval (fun i ↦ slash w0 δ (θ i).1 τ) P = 0 := by
    have hsmul : (fun i ↦ slash w0 δ (θ i).1 τ) = automorphyFactor w0 δ τ • fun i ↦ (θ i).1 (δ • τ) := rfl
    rw [hsmul, hP.aeval_smul_of_algebra, smul_eq_mul]
    let evτ : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 (δ • τ), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have h2 : MvPolynomial.aeval (fun i ↦ (θ i).1 (δ • τ)) P = evτ (MvPolynomial.aeval θ P) :=
      aeval_comp_algHom evτ θ P
    rw [h2, hP0, map_zero, mul_zero]
  have htend0 : Tendsto (fun τ ↦ MvPolynomial.aeval (fun i ↦ slash w0 δ (θ i).1 τ) P) atImInfty (𝓝 0) := by
    simp_rw [h_eval_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (htend P) htend0

omit [NumberField.IsTotallyReal F] in
/-- **Sheared cone Noether normalization avoiding all finitely many cusp limit hyperplanes:**
given a cone Noether normalization `Λ` of `θ : ι → HolomorphicHalfSpaceRing F` (with `θ` having no
common zero on `ℍ^F` and cusp limits falling into finitely many nonzero rays `L_ν`), produces a
unimodular shear `Λ'` (`IsNoetherNormalization ℂ Λ' θ`) such that:
1. `(f₀, f_basis)` from `Λ'` has NO common zero on `ℍ^F` (`hno_common`);
2. `Λ' 0 · L_ν ≠ 0` for EVERY cusp ray `ν : Fin M`;
3. for `1 ≤ d`, there exists `B_cusp ≠ 0` in `MvPolynomial (Fin d) ℂ` vanishing at EVERY cusp limit
   ratio `x_ν k = (Λ' k.succ · L_ν) / (Λ' 0 · L_ν)` (discharging `hcusp`). -/
theorem exists_sheared_noetherNorm_cusp_escape {d M : ℕ} (hd : 1 ≤ d) {ι : Type} [Fintype ι]
    {θ : ι → HolomorphicHalfSpaceRing F} (hθ_nocommon : ∀ τ : HilbertHalfSpace F, ∃ i, (θ i).1 τ ≠ 0)
    {Λ : Fin (d + 1) → ι → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)))
    (hΛ0 : ∑ i : ι, Λ 0 i • θ i ≠ 0)
    {L_cusp : Fin M → ι → ℂ} (hL_ne : ∀ ν, ∃ i, L_cusp ν i ≠ 0)
    (hL_cone : ∀ ν,
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.LiesOnCone ℂ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (θ i))
        (L_cusp ν)) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ (Λ' : Fin (d + 1) → ι → ℂ) (B_cusp : MvPolynomial (Fin d) ℂ),
      TauCeti.IsNoetherNormalization.{0} ℂ Λ'
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)) ∧
      (∑ i : ι, Λ' 0 i • θ i) ≠ 0 ∧
      (∀ τ : HilbertHalfSpace F, (∑ i : ι, Λ' 0 i • θ i).1 τ ≠ 0 ∨
        ∃ k : Fin d, (∑ i : ι, Λ' k.succ i • θ i).1 τ ≠ 0) ∧
      (∀ ν : Fin M, ∑ i : ι, Λ' 0 i * L_cusp ν i ≠ 0) ∧
      B_cusp ≠ 0 ∧
      ∀ ν : Fin M, MvPolynomial.eval
        (fun k : Fin d ↦ (∑ i : ι, Λ' k.succ i * L_cusp ν i) / (∑ i : ι, Λ' 0 i * L_cusp ν i)) B_cusp = 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let FracH := FractionRing (HolomorphicHalfSpaceRing F)
  let g : ι → FracH := fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) FracH (θ i)
  have hL_nz (ν : Fin M) : ∃ j : Fin (d + 1), ∑ i : ι, Λ j i * L_cusp ν i ≠ 0 :=
    exists_noetherNorm_eval_ne_zero hNN (hL_ne ν) (hL_cone ν)
  let p_cusp (ν : Fin M) : ℂ[X] :=
    ∑ j : Fin (d + 1), Polynomial.C (∑ i : ι, Λ j i * L_cusp ν i) * Polynomial.X ^ (j : ℕ)
  have hp_ne (ν : Fin M) : p_cusp ν ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hL_nz ν
    intro h0; apply hj₀
    have hc : (Polynomial.lcoeff ℂ (j₀ : ℕ)) (p_cusp ν) = 0 := by simp [h0]
    rw [← hc]; dsimp only [p_cusp]; rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ (hj (Fin.ext heq.symm)).elim)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hτ₀ : ∃ τ₀ : HilbertHalfSpace F, (∑ i : ι, Λ 0 i • θ i).1 τ₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΛ0 (Subtype.ext (funext hall))
  obtain ⟨τ₀, hτ₀_ne⟩ := hτ₀
  let p_base : ℂ[X] :=
    ∑ j : Fin (d + 1), Polynomial.C ((∑ i : ι, Λ j i • θ i).1 τ₀) * Polynomial.X ^ (j : ℕ)
  have hp_base_ne : p_base ≠ 0 := by
    intro h0; apply hτ₀_ne
    have hc : (Polynomial.lcoeff ℂ 0) p_base = 0 := by simp [h0]
    rw [← hc]; dsimp only [p_base]; rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (0 : Fin (d + 1)) (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ (hj (Fin.ext heq.symm)).elim)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  let P_all : ℂ[X] := p_base * ∏ ν : Fin M, p_cusp ν
  have hP_all_ne : P_all ≠ 0 := mul_ne_zero hp_base_ne (Finset.prod_ne_zero_iff.mpr fun ν _ ↦ hp_ne ν)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P_all.roots.toFinset
  have hP_eval : P_all.eval t ≠ 0 := fun h0 ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_all_ne).mpr h0))
  let c : Fin d → ℂ := fun k ↦ t ^ (k.1 + 1)
  let Λ' : Fin (d + 1) → ι → ℂ := Fin.cases (fun i ↦ Λ 0 i + ∑ k : Fin d, c k * Λ k.succ i) (fun k ↦ Λ k.succ)
  have hNN' : TauCeti.IsNoetherNormalization.{0} ℂ Λ' g := isNoetherNormalization_shear hNN c
  have heval_sum (w : ι → ℂ) :
      ∑ i : ι, Λ' 0 i * w i = (∑ j : Fin (d + 1), Polynomial.C (∑ i : ι, Λ j i * w i) * Polynomial.X ^ (j : ℕ)).eval t := by
    rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ]
    simp only [Λ', Fin.cases_zero, c, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Fin.val_zero,
      pow_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_one, Fin.val_succ]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hval_sum (A : ι → ℂ) (τ : HilbertHalfSpace F) : (∑ i : ι, A i • θ i).1 τ = ∑ i : ι, A i * (θ i).1 τ := by
    let evτ : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    change evτ (∑ i : ι, A i • θ i) = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  have hbase_t : (∑ i : ι, Λ' 0 i • θ i).1 τ₀ ≠ 0 := by
    have hpb : p_base.eval t ≠ 0 := fun h0 ↦ hP_eval (by simp [P_all, h0])
    have heq : (∑ i : ι, Λ' 0 i • θ i).1 τ₀ = p_base.eval t := by
      rw [hval_sum, heval_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hval_sum]
    rwa [heq]
  have hΛ'0 : (∑ i : ι, Λ' 0 i • θ i) ≠ 0 := fun h0 ↦ hbase_t (by rw [h0]; rfl)
  have hcusp_ne (ν : Fin M) : ∑ i : ι, Λ' 0 i * L_cusp ν i ≠ 0 := by
    rw [heval_sum]; intro h0; apply hP_eval
    simp only [P_all, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ ν) h0, mul_zero]
  have hno_common (τ : HilbertHalfSpace F) :
      (∑ i : ι, Λ' 0 i • θ i).1 τ ≠ 0 ∨ ∃ k : Fin d, (∑ i : ι, Λ' k.succ i • θ i).1 τ ≠ 0 := by
    have hv_cone : TauCeti.LiesOnCone ℂ g (fun i ↦ (θ i).1 τ) := TauCeti.liesOnCone_iff.mpr fun P n _ hPg ↦ by
      have h1 : MvPolynomial.aeval θ P = 0 := aeval_eq_zero_of_frac θ P hPg
      let evτ : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
        { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have h2 : MvPolynomial.aeval (fun i ↦ (θ i).1 τ) P = evτ (MvPolynomial.aeval θ P) := aeval_comp_algHom evτ θ P
      rw [h2, h1, map_zero]
    obtain ⟨j, hj⟩ := exists_noetherNorm_eval_ne_zero hNN' (hθ_nocommon τ) hv_cone
    have hj' : (∑ i : ι, Λ' j i • θ i).1 τ ≠ 0 := by rwa [hval_sum]
    cases j using Fin.cases with
    | zero => exact Or.inl hj'
    | succ k => exact Or.inr ⟨k, hj'⟩
  let k0 : Fin d := ⟨0, hd⟩
  let B_cusp : MvPolynomial (Fin d) ℂ :=
    ∏ ν : Fin M, (MvPolynomial.X k0 -
      MvPolynomial.C ((∑ i : ι, Λ' k0.succ i * L_cusp ν i) / (∑ i : ι, Λ' 0 i * L_cusp ν i)))
  have hB_ne : B_cusp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ h0 ↦ by
    have hc := congrArg (fun q : MvPolynomial (Fin d) ℂ ↦ q.coeff (Finsupp.single k0 1)) h0
    have hne : (0 : Fin d →₀ ℕ) ≠ Finsupp.single k0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hc
  refine ⟨Λ', B_cusp, hNN', hΛ'0, hno_common, hcusp_ne, hB_ne, fun ν ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)

end ShearedNoetherNorm

end Lib.HilbertModularForms.Silliman.Rationality
