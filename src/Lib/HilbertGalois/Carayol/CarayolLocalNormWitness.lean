module

public import Lib.Adelic.Adeles.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.NormTheorems
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Local Quaternion Norm Surjectivity, Cayley Twisting & Square-Class Balls

Provides the local ingredients at finite places `v : New.FinPlace F` for `1`-dimensional
`carayolStar`-Hermitian Landherr equivalence without uncached `QuadraticForm` imports:
1. `exists_quat_nonscalar_of_norm_eq`: over any characteristic-zero field `K`, Cayley-transform
   twisting upgrades any `y₀ : ℍ[K, qa, 0, qb]` of norm `c ≠ 0` to a non-scalar `y` of norm `c`
   with `c - y.re² ≠ 0`.
2. `exists_local_square_ball`: over `K = New.LocField v`, elements sufficiently `v`-adically close
   to `d₀ ≠ 0` lie in `d₀ · (Kˣ)²`.
3. `exists_local_quat_norm_eq_nonscalar`: for global `qa qb : Fˣ` and local `c : (LocField v)ˣ`,
   `ℍ[LocField v, qa, 0, qb]` represents `c` by a non-scalar `y` with `c - y.re² ≠ 0`, proved via
   `New.exists_localNorm_of_abelianLift_artinAt`, `New.isHomeomorph_adeleCombination`, and the
   clopen norm kernel in `LocField v`.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology Algebra
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section LocalNormWitness

variable {F : Type} [Field F] [NumberField F]

/-- Over any characteristic-zero field `K`, Cayley-transform twisting turns any
`y₀ : ℍ[K, qa, 0, qb]` of reduced norm `c ≠ 0` into a non-scalar `y` of reduced norm `c` with
`c - y.re² ≠ 0`. -/
theorem exists_quat_nonscalar_of_norm_eq {K : Type*} [Field K] [CharZero K]
    (qa qb c : K) (hqa : qa ≠ 0) (hc : c ≠ 0) (y₀ : ℍ[K, qa, 0, qb])
    (hy₀ : QuaternionAlgebra.normForm qa 0 qb y₀ = c) :
    ∃ y : ℍ[K, qa, 0, qb],
      QuaternionAlgebra.normForm qa 0 qb y = c ∧
      (y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) ∧
      c - y.re ^ 2 ≠ 0 := by
  classical
  by_cases hre₀ : c - y₀.re ^ 2 ≠ 0
  · refine ⟨y₀, hy₀, ?_, hre₀⟩
    by_contra h0; push Not at h0
    have hnorm : QuaternionAlgebra.normForm qa 0 qb y₀ = y₀.re ^ 2 := by
      simp [QuaternionAlgebra.normForm_apply_coordinates, h0.1, h0.2.1, h0.2.2]
    exact hre₀ (sub_eq_zero.mpr (hy₀.symm.trans hnorm))
  · have hy₀_re2 : y₀.re ^ 2 = c := (sub_eq_zero.mp (not_not.mp hre₀)).symm
    have hy₀_re_ne : y₀.re ≠ 0 := fun h ↦ hc (by simpa [h] using hy₀_re2.symm)
    let P : Polynomial K :=
      (Polynomial.C y₀.re + Polynomial.C (2 * qa * y₀.imI) * Polynomial.X +
        Polynomial.C (qa * y₀.re) * Polynomial.X ^ 2) ^ 2 -
      Polynomial.C c * (1 - Polynomial.C qa * Polynomial.X ^ 2) ^ 2
    let Qden : Polynomial K := 1 - Polynomial.C qa * Polynomial.X ^ 2
    have hP_exp : P = Polynomial.C (4 * qa * y₀.re * y₀.imI) * Polynomial.X +
        Polynomial.C (4 * qa * y₀.re ^ 2 + 4 * qa ^ 2 * y₀.imI ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (4 * qa ^ 2 * y₀.re * y₀.imI) * Polynomial.X ^ 3 := by
      dsimp [P]; rw [← hy₀_re2]; simp only [map_mul, map_pow, map_add, map_ofNat]; ring
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hP0
      rw [hP_exp] at h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h1
      have h1' : 4 * qa * y₀.re * y₀.imI = 0 := by simpa using h1
      have himI0 : y₀.imI = 0 := (mul_eq_zero.mp h1').resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hqa) hy₀_re_ne)
      have h2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hP0
      rw [hP_exp, himI0] at h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at h2
      have h2' : 4 * qa * y₀.re ^ 2 = 0 := by simpa using h2
      exact mul_ne_zero (mul_ne_zero (by norm_num) hqa) (pow_ne_zero 2 hy₀_re_ne) h2'
    have hQden_ne : Qden ≠ 0 := fun h ↦ by simpa [Qden] using congrArg (fun p : Polynomial K ↦ p.coeff 0) h
    have hsub : (Finset.image (Nat.cast (R := K)) (Finset.range 7)).card > (P.roots.toFinset ∪ Qden.roots.toFinset).card := by
      have h1 : P.roots.toFinset.card ≤ 4 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (by rw [hP_exp]; compute_degree!))
      have h2 : Qden.roots.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Qden).trans (by dsimp [Qden]; compute_degree!))
      have := Finset.card_union_le P.roots.toFinset Qden.roots.toFinset; rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega
    obtain ⟨tK, _, htK_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    have hPt : P.eval tK ≠ 0 := fun h0 ↦ htK_not (Finset.mem_union.mpr (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))))
    have hden_ne : 1 - qa * tK ^ 2 ≠ 0 := by
      simpa [Qden] using fun h0 ↦ htK_not (Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQden_ne).mpr h0))))
    let u : ℍ[K, qa, 0, qb] := ⟨(1 + qa * tK ^ 2) / (1 - qa * tK ^ 2), (2 * tK) / (1 - qa * tK ^ 2), 0, 0⟩
    let y : ℍ[K, qa, 0, qb] := u * y₀
    have hy_norm : QuaternionAlgebra.normForm qa 0 qb y = c := by
      rw [QuaternionAlgebra.normForm_mul, show QuaternionAlgebra.normForm qa 0 qb u = 1 by
        simp only [QuaternionAlgebra.normForm_apply_coordinates, u]; field_simp; ring, one_mul, hy₀]
    have hy_re2 : c - y.re ^ 2 ≠ 0 := fun h0 ↦ hPt <| by
      have hy_re : y.re = ((1 + qa * tK ^ 2) * y₀.re + 2 * tK * qa * y₀.imI) / (1 - qa * tK ^ 2) := by
        simp [y, u, QuaternionAlgebra.re_mul]; ring
      rw [hy_re, div_pow, sub_eq_zero, eq_comm, div_eq_iff (pow_ne_zero 2 hden_ne)] at h0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      linear_combination h0
    refine ⟨y, hy_norm, ?_, hy_re2⟩
    by_contra h0; push Not at h0
    have hnorm : QuaternionAlgebra.normForm qa 0 qb y = y.re ^ 2 := by
      simp [QuaternionAlgebra.normForm_apply_coordinates, h0.1, h0.2.1, h0.2.2]
    exact hy_re2 (sub_eq_zero.mpr (hy_norm.symm.trans hnorm))

private lemma finPlace_quot_finite (v : New.FinPlace F) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot v.ne_bot]; exact v.q_ne_zero)

/-- Over `K = New.LocField v`, elements sufficiently close to `d₀ : Kˣ` lie in `d₀ · (Kˣ)²`. -/
theorem exists_local_square_ball (v : New.FinPlace F) (d₀ : (New.LocField v)ˣ) :
    ∃ δ : WithZero (Multiplicative ℤ), 0 < δ ∧
      ∀ u : New.LocField v, Valued.v (u - d₀) < δ → ∃ s : (New.LocField v)ˣ, (s : New.LocField v) ^ 2 = u / d₀ := by
  let K := New.LocField v; have : Finite (𝓞 F ⧸ v.asIdeal) := finPlace_quot_finite v
  have : IsNonarchimedeanLocalField K := v.isNonarchimedeanLocalField_adicCompletion
  have hsq_open : IsOpen ((powMonoidHom 2 : Kˣ →* Kˣ).range : Set Kˣ) := TauCeti.isOpen_range_powMonoidHom (by norm_num : (2 : K) ≠ 0)
  have hpre : {u : K | ∃ s : Kˣ, (s : K) ^ 2 = u / d₀} ∈ nhds (d₀ : K) := by
    have hun_nhds : {u : K | ∃ (hu : u ≠ 0), Units.mk0 u hu / d₀ ∈ (powMonoidHom 2 : Kˣ →* Kˣ).range} ∈ nhds (d₀ : K) := by
      have hinv_cont : ContinuousAt (fun u : K ↦ u / (d₀ : K)) d₀ := (continuous_id.div_const (d₀ : K)).continuousAt
      have hU_open : IsOpen ((fun w : Kˣ ↦ (w : K)) '' ((powMonoidHom 2 : Kˣ →* Kˣ).range : Set Kˣ)) := Units.isOpenMap_val _ hsq_open
      filter_upwards [hinv_cont.preimage_mem_nhds (hU_open.mem_nhds ⟨1, ⟨1, by simp⟩, by simp⟩)] with u ⟨w, hw, hwu⟩
      have hu_ne : u ≠ 0 := fun h ↦ by dsimp only at hwu; rw [h, zero_div] at hwu; exact w.ne_zero hwu
      exact ⟨hu_ne, by rw [show Units.mk0 u hu_ne / d₀ = w from Units.ext (by simpa using hwu.symm)]; exact hw⟩
    filter_upwards [hun_nhds] with u ⟨_, ⟨s, hs⟩⟩; exact ⟨s, by simpa [powMonoidHom_apply] using congrArg Units.val hs⟩
  have hpre0 : {z : K | ∃ s : Kˣ, (s : K) ^ 2 = ((d₀ : K) + z) / d₀} ∈ nhds (0 : K) :=
    (continuous_const_add (d₀ : K)).continuousAt.preimage_mem_nhds (by change {z : K | ∃ s : Kˣ, (s : K) ^ 2 = z / d₀} ∈ nhds ((d₀ : K) + 0); rwa [add_zero])
  obtain ⟨γ, _, hγ_sub⟩ := (Valued.hasBasis_nhds_zero K (WithZero (Multiplicative ℤ))).mem_iff.mp hpre0
  let v_K : Valuation K (WithZero (Multiplicative ℤ)) := Valued.v
  let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := (v_K : K →*₀ WithZero (Multiplicative ℤ)))
  let g_u : (WithZero (Multiplicative ℤ))ˣ := Units.map emb.toMonoidHom γ
  refine ⟨(g_u : WithZero (Multiplicative ℤ)), pos_iff_ne_zero.mpr g_u.ne_zero, fun u hu ↦ ?_⟩
  have hu' : v_K.restrict (u - d₀) < γ :=
    (Valuation.restrict_lt_iff_lt_embedding (v := v_K)).mpr (by simpa [g_u, emb] using hu)
  obtain ⟨s, hs⟩ := hγ_sub (by simpa [add_sub_cancel] using hu')
  exact ⟨s, by linear_combination hs⟩

private lemma mul_qz_eq_of_sq_eq_one {a b : Multiplicative New.QZ}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  have half_eq {x : Multiplicative New.QZ} (hx : x ^ 2 = 1) (hx1 : x ≠ 1) :
      x = Multiplicative.ofAdd (QuotientAddGroup.mk (1 / 2 : ℚ) : New.QZ) := by
    have hx' : Multiplicative.toAdd x + Multiplicative.toAdd x = 0 := by
      simpa [sq] using congrArg Multiplicative.toAdd hx
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    have h2q : (QuotientAddGroup.mk (q + q) : New.QZ) = QuotientAddGroup.mk 0 := by
      rw [QuotientAddGroup.mk_add, hq]; exact hx'
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp h2q
    have hk_eq : (k : ℚ) = -(q + q) := by simpa [zsmul_eq_mul] using hk
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hx1
      rw [show x = Multiplicative.ofAdd (QuotientAddGroup.mk q : New.QZ) from hq ▸ rfl]
      exact congrArg Multiplicative.ofAdd (QuotientAddGroup.eq.mpr ⟨m, by
        simp only [zsmul_eq_mul]; push_cast at hk_eq ⊢; linarith⟩)
    · rw [show x = Multiplicative.ofAdd (QuotientAddGroup.mk q : New.QZ) from hq ▸ rfl]
      exact congrArg Multiplicative.ofAdd (QuotientAddGroup.eq.mpr ⟨m + 1, by
        simp only [zsmul_eq_mul]; push_cast at hk_eq ⊢; linarith⟩)
  exact (half_eq ha ha1).trans (half_eq hb hb1).symm

private lemma exists_local_quat_norm_of_not_isSquare (v : New.FinPlace F)
    {qa : Fˣ} (qb : Fˣ) (hnsq : ¬ IsSquare (algebraMap F (New.LocField v) qa))
    (c : (New.LocField v)ˣ) :
    ∃ y₀ : ℍ[New.LocField v, algebraMap F (New.LocField v) qa, 0, algebraMap F (New.LocField v) qb],
      QuaternionAlgebra.normForm (algebraMap F (New.LocField v) qa) 0
        (algebraMap F (New.LocField v) qb) y₀ = c := by
  classical
  have hF_nsq : ∀ r : F, r ^ 2 ≠ (qa : F) + 0 * r := fun r hr ↦
    hnsq ⟨algebraMap F (New.LocField v) r, by
      have h := congrArg (algebraMap F (New.LocField v)) hr.symm
      simpa [sq, map_mul] using h⟩
  have : Fact (∀ r : F, r ^ 2 ≠ (qa : F) + 0 * r) := ⟨hF_nsq⟩
  let L := QuadraticAlgebra F (qa : F) 0
  have : NumberField L := .of_module_finite F _
  have : IsQuadraticExtension F L := .mk (QuadraticAlgebra.finrank_eq_two (qa : F) 0)
  algebraize [New.Ω.fieldEmb L, (New.Ω.fieldEmb L).comp (algebraMap F L)]
  obtain ⟨χ, hχ⟩ := New.exists_isProGalois_ker_of_isCyclic (K := F) (L := L) inferInstance
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F L) v
  subst hw
  let K := New.LocField (w.below F)
  let qbK : Kˣ := Units.map (algebraMap F K : F →* K) qb
  let ε : Kˣ →* Multiplicative New.QZ :=
    (New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω/F) (w.below F))
  have hχ_sq (g : Gal(New.Ω/F)) : (New.QZChar.toHom χ g) ^ 2 = 1 := by
    have hidx : (New.QZChar.ker χ).index = 2 := by
      rw [New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/F)) (L := L).right,
        QuadraticAlgebra.finrank_eq_two]
    have hker : g ^ 2 ∈ New.QZChar.ker χ := by
      have : Finite (Gal(New.Ω/F) ⧸ New.QZChar.ker χ) :=
        Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hidx]; norm_num)
      let _ := Fintype.ofFinite (Gal(New.Ω/F) ⧸ New.QZChar.ker χ)
      have hcard : Fintype.card (Gal(New.Ω/F) ⧸ New.QZChar.ker χ) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx
      have hpow : (QuotientGroup.mk g : Gal(New.Ω/F) ⧸ New.QZChar.ker χ) ^ 2 = 1 :=
        hcard ▸ pow_card_eq_one
      change QuotientGroup.mk (g ^ 2) = QuotientGroup.mk 1 at hpow
      exact inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp hpow)
    simpa [map_pow] using hker
  have hε_sq (u : Kˣ) : ε u ^ 2 = 1 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinAt Gal(New.Ω/F) (w.below F) u)
    change New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω/F) (w.below F) u) ^ 2 = 1
    rw [← hg, New.QZChar.abelianLift_mk, ← New.QZChar.toHom_apply]
    exact hχ_sq g
  let bL : Module.Basis (Fin 2) F L := QuadraticAlgebra.basis (qa : F) 0
  have hnorm_bL (f : Fin 2 → F) :
      Algebra.norm F (∑ i : Fin 2, f i • bL i) = f 0 ^ 2 - (qa : F) * f 1 ^ 2 := by
    have hval : ∑ i : Fin 2, f i • bL i = (⟨f 0, f 1⟩ : L) := by
      rw [Fin.sum_univ_two, show bL 0 = 1 from QuadraticAlgebra.basis_apply_zero (qa : F) 0,
        show bL 1 = QuadraticAlgebra.omega from QuadraticAlgebra.basis_apply_one]
      simpa using QuadraticAlgebra.re_smul_add_im_smul (⟨f 0, f 1⟩ : L)
    rw [hval, Algebra.norm_apply]
    have hlm : Algebra.lmul F L ⟨f 0, f 1⟩ =
        (DistribSMul.toLinearMap F L (⟨f 0, f 1⟩ : L)) := LinearMap.ext fun _ ↦ rfl
    rw [hlm, QuadraticAlgebra.det_toLinearMap_eq_norm]
    simp [QuadraticAlgebra.norm]; ring
  have hnorm_adele (u : Fin 2 → New.𝔸f F) :
      New.adeleNorm F L (New.adeleCombination bL u) =
        u 0 ^ 2 - algebraMap F (New.𝔸f F) (qa : F) * u 1 ^ 2 := by
    have hdense : DenseRange (fun f : Fin 2 → F ↦ fun i : Fin 2 ↦ algebraMap F (New.𝔸f F) (f i)) :=
      DenseRange.piMap fun _ ↦ New.denseRange_algebraMap_finAdele
    refine hdense.eq (fun f ↦ ?_)
      ((New.continuous_adeleNorm F L).comp (New.isHomeomorph_adeleCombination bL).continuous)
      (((continuous_apply (0 : Fin 2)).pow 2).sub (continuous_const.mul ((continuous_apply (1 : Fin 2)).pow 2))) u
    have hcomb : New.adeleCombination bL (fun i ↦ algebraMap F (New.𝔸f F) (f i)) =
        algebraMap L (New.𝔸f L) (∑ i : Fin 2, f i • bL i) := by
      rw [← New.adeleCombination_repr bL (∑ i : Fin 2, f i • bL i)]; congr 1; ext i; fin_cases i <;> simp
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    rw [hcomb, New.adeleNorm_algebraMap, hnorm_bL]
    simp only [map_sub, map_mul, map_pow]
  have hnorm_of_ker (x : Kˣ) (hx : ε x = 1) :
      ∃ r s : K, (x : K) = r ^ 2 - algebraMap F K qa * s ^ 2 := by
    obtain ⟨y, hy⟩ := New.exists_localNorm_of_abelianLift_artinAt hx
    obtain ⟨u, hu⟩ := (New.isHomeomorph_adeleCombination bL).bijective.surjective (New.locIdele w y).val
    refine ⟨u 0 (w.below F), u 1 (w.below F), ?_⟩
    have hy' : (New.localNorm F w y : K) = (x : K) := congrArg Units.val hy
    have hval := congrArg (New.evalAt (w.below F)) (hnorm_adele u)
    rw [hu] at hval
    have hloc : (New.localNorm F w y : K) =
        New.evalAt (w.below F) (New.adeleNorm F L (New.locIdele w y).val) := rfl
    have hev_qa : New.evalAt (w.below F) (algebraMap F (New.𝔸f F) (qa : F)) = algebraMap F K qa := rfl
    rw [← hy', hloc, hval]; simp only [map_sub, map_mul, New.evalAt_apply, hev_qa, sq]
  by_cases hc1 : ε c = 1
  · obtain ⟨r, s, hrs⟩ := hnorm_of_ker c hc1
    exact ⟨⟨r, s, 0, 0⟩, by simp [QuaternionAlgebra.normForm_apply_coordinates]; exact hrs.symm⟩
  · by_cases hqb1 : ε qbK = 1
    · obtain ⟨r, s, hrs⟩ := hnorm_of_ker qbK hqb1
      rw [show (qbK : K) = algebraMap F K qb from rfl] at hrs
      let t0 : K := (-2 * algebraMap F K qb)⁻¹
      let lam : K := (c : K) + algebraMap F K qb * t0 ^ 2
      have ht0_mul : algebraMap F K qb * (2 * t0) = -1 := by dsimp [t0]; field_simp [qbK.ne_zero]
      refine ⟨⟨lam * r, lam * s, lam + t0, 0⟩, ?_⟩
      simp only [QuaternionAlgebra.normForm_apply_coordinates, mul_zero, zero_mul, sub_zero,
        add_zero, zero_pow two_ne_zero]
      rw [show (lam * r) ^ 2 - algebraMap F K qa * (lam * s) ^ 2 - algebraMap F K qb * (lam + t0) ^ 2 =
          lam ^ 2 * (r ^ 2 - algebraMap F K qa * s ^ 2 - algebraMap F K qb) -
            lam * (algebraMap F K qb * (2 * t0)) - algebraMap F K qb * t0 ^ 2 by ring,
        sub_eq_zero.mpr hrs.symm, mul_zero, zero_sub, ht0_mul, mul_neg_one, neg_neg]
      dsimp [lam]; ring
    · by_cases hneg1 : ε (-1) = 1
      · have hdiv1 : ε (-c / qbK) = 1 := by
          rw [show (-c / qbK : Kˣ) = (-1) * c / qbK by ext; simp, map_div, map_mul, hneg1, one_mul]
          exact div_eq_one.mpr (mul_qz_eq_of_sq_eq_one (hε_sq c) (hε_sq qbK) hc1 hqb1)
        obtain ⟨r, s, hrs⟩ := hnorm_of_ker (-c / qbK) hdiv1
        refine ⟨⟨r, s, 0, 0⟩ * ⟨0, 0, 1, 0⟩, ?_⟩
        rw [QuaternionAlgebra.normForm_mul,
          show QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) ⟨r, s, 0, 0⟩ =
            -(c : K) / algebraMap F K qb by
              simp [QuaternionAlgebra.normForm_apply_coordinates]
              have hqb_eq : (qbK : K) = algebraMap F K qb := rfl
              simpa [hqb_eq] using hrs.symm,
          show QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) ⟨0, 0, 1, 0⟩ =
            -algebraMap F K qb by simp [QuaternionAlgebra.normForm_apply_coordinates]]
        field_simp [qbK.ne_zero]
      · have hneg_qb : ε (-qbK) = 1 := by
          rw [show (-qbK : Kˣ) = (-1) * qbK by ext; simp, map_mul,
            mul_qz_eq_of_sq_eq_one (hε_sq (-1)) (hε_sq qbK) hneg1 hqb1, ← sq]
          exact hε_sq qbK
        have hε_cont : Continuous ε :=
          (New.QZChar.continuous_abelianLift χ).comp (New.continuous_hom_locField_units _)
        have hH_open : IsOpen (ε.ker : Set Kˣ) :=
          (isOpen_discrete ({1} : Set (Multiplicative New.QZ))).preimage hε_cont
        have h_not_closed_add : ∃ a b : Kˣ, a ∈ ε.ker ∧ b ∈ ε.ker ∧
            ∃ (hab : (a : K) + (b : K) ≠ 0), Units.mk0 ((a : K) + (b : K)) hab ∉ ε.ker := by
          by_contra hclosed; push Not at hclosed
          have hnat : ∀ n : ℕ, 0 < n → ∃ (hn : ((n : K) ≠ 0)), Units.mk0 (n : K) hn ∈ ε.ker := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => exact ⟨by norm_num, by simp⟩
            | succ n hn ih =>
              obtain ⟨hn0, hmem⟩ := ih
              have hne : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
              have hab : ((Units.mk0 (n : K) hn0 : K) + ((1 : Kˣ) : K)) ≠ 0 := by
                simpa [Units.val_mk0, Units.val_one] using hne
              refine ⟨hne, ?_⟩
              convert hclosed (Units.mk0 (n : K) hn0) 1 hmem ε.ker.one_mem hab
              ext; simp [Units.val_mk0]
          have : Finite (𝓞 F ⧸ (w.below F).asIdeal) := finPlace_quot_finite (w.below F)
          let _ : Fintype (𝓞 F ⧸ (w.below F).asIdeal) := Fintype.ofFinite _
          have hq_mem : ((w.below F).q : 𝓞 F) ∈ (w.below F).asIdeal := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
            have hqc : (w.below F).q = Nat.card (𝓞 F ⧸ (w.below F).asIdeal) := by
              rw [New.FinPlace.q, Ideal.absNorm_of_ne_bot (w.below F).ne_bot, Submodule.cardQuot_apply]
            rw [hqc, Nat.card_eq_fintype_card, ← nsmul_one]; exact card_nsmul_eq_zero
          have hq_lt : Valued.v (algebraMap F K ((w.below F).q : F)) < 1 := by
            change Valued.v (algebraMap F K (((w.below F).q : 𝓞 F) : F)) < 1
            rw [New.v_algebraMap_eq_intValuation]
            exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem (w.below F) _).mpr hq_mem
          let seq : ℕ → Kˣ := fun n ↦ Units.mk0 (((w.below F).q ^ (n + 1) - 1 : ℕ) : K)
            (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (one_lt_pow₀ (New.FinPlace.one_lt_q (w.below F)) (Nat.succ_ne_zero n))))
          have hseq_mem (n : ℕ) : seq n ∈ ε.ker :=
            (hnat _ (Nat.sub_pos_of_lt (one_lt_pow₀ (New.FinPlace.one_lt_q (w.below F)) (Nat.succ_ne_zero n)))).2
          have hval_tend : Tendsto (fun n : ℕ ↦ (seq n : K)) atTop (nhds (-1 : K)) := by
            have hpow : Tendsto (fun n : ℕ ↦ ((w.below F).q : K) ^ (n + 1)) atTop (nhds 0) :=
              (Valued.tendsto_zero_pow_of_v_lt_one (by simpa using hq_lt)).comp (tendsto_add_atTop_nat 1)
            have hseq_eq (n : ℕ) : (seq n : K) = ((w.below F).q : K) ^ (n + 1) - 1 := by
              simp [seq, Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (w.below F).q_ne_zero))]
            simpa [hseq_eq] using hpow.sub_const 1
          have hcos_open : IsOpen ((fun x : K ↦ -x) ⁻¹' ((fun w' : Kˣ ↦ (w' : K)) '' (ε.ker : Set Kˣ))) :=
            (Units.isOpenMap_val _ hH_open).preimage continuous_neg
          obtain ⟨n, w', hw', hweq⟩ :=
            (hval_tend.eventually (hcos_open.mem_nhds ⟨1, ε.ker.one_mem, by simp⟩)).exists
          exact hneg1 (by
            have h1 : ε (seq n) = 1 := hseq_mem n
            have hseq_neg : seq n = -w' := Units.ext (by dsimp only at hweq; change (seq n : K) = -(w' : K); rw [hweq, neg_neg])
            rw [hseq_neg, show (-w' : Kˣ) = (-1) * w' by ext; simp, map_mul, hw', mul_one] at h1
            exact h1)
        obtain ⟨a, b, ha, hb, hab, hg⟩ := h_not_closed_add
        let g : Kˣ := Units.mk0 ((a : K) + (b : K)) hab
        let h : Kˣ := c / g
        have hh : ε h = 1 := by
          rw [map_div]; exact div_eq_one.mpr (mul_qz_eq_of_sq_eq_one (hε_sq c) (hε_sq g) hc1 hg)
        obtain ⟨r₁, s₁, hrs₁⟩ := hnorm_of_ker (h * a) (by rw [map_mul, hh, ha, mul_one])
        obtain ⟨r₂, s₂, hrs₂⟩ := hnorm_of_ker (-(h * b) / qbK) (by
          rw [show (-(h * b) / qbK : Kˣ) = (h * b) / (-qbK) by ext; simp [div_neg, neg_div],
            map_div, map_mul, hh, hb, hneg_qb, one_mul, div_one])
        let z₁ : ℍ[K, algebraMap F K qa, 0, algebraMap F K qb] := ⟨r₁, s₁, 0, 0⟩
        let z₂ : ℍ[K, algebraMap F K qa, 0, algebraMap F K qb] := ⟨r₂, s₂, 0, 0⟩
        refine ⟨z₁ + z₂ * ⟨0, 0, 1, 0⟩, ?_⟩
        have horth : QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb)
              (z₁ + z₂ * ⟨0, 0, 1, 0⟩) =
            QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) z₁ +
              QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) (z₂ * ⟨0, 0, 1, 0⟩) := by
          have hmul : z₂ * (⟨0, 0, 1, 0⟩ : ℍ[K, algebraMap F K qa, 0, algebraMap F K qb]) =
              ⟨0, 0, z₂.re, z₂.imI⟩ := by simp [z₂]
          rw [hmul]; simp [z₁, QuaternionAlgebra.normForm_apply_coordinates]; ring
        rw [horth, QuaternionAlgebra.normForm_mul,
          show QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) z₁ = (h : K) * (a : K) by
            simp [z₁, QuaternionAlgebra.normForm_apply_coordinates]; exact hrs₁.symm,
          show QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) z₂ =
              -((h : K) * (b : K)) / algebraMap F K qb by
            simp [z₂, QuaternionAlgebra.normForm_apply_coordinates]
            have hqb_eq : (qbK : K) = algebraMap F K qb := rfl
            simpa [hqb_eq] using hrs₂.symm,
          show QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) ⟨0, 0, 1, 0⟩ =
            -algebraMap F K qb by simp [QuaternionAlgebra.normForm_apply_coordinates]]
        have hqb_ne : algebraMap F K qb ≠ 0 := qbK.ne_zero
        have hsum : (h : K) * ((a : K) + (b : K)) = (c : K) := by
          dsimp [h, g]; rw [Units.val_div_eq_div_val, Units.val_mk0, div_mul_cancel₀ _ hab]
        rw [show (h : K) * (a : K) + (-((h : K) * (b : K)) / algebraMap F K qb) * (-algebraMap F K qb) =
            (h : K) * ((a : K) + (b : K)) by field_simp [hqb_ne], hsum]

/-- Over `K = New.LocField v`, for any global `qa qb : Fˣ` and local `c : Kˣ`, `ℍ[K, qa, 0, qb]`
represents `c` by a non-scalar quaternion `y` with `(c : K) - y.re² ≠ 0`. -/
theorem exists_local_quat_norm_eq_nonscalar (v : New.FinPlace F) (qa qb : Fˣ) (c : (New.LocField v)ˣ) :
    ∃ y : ℍ[New.LocField v, algebraMap F (New.LocField v) qa, 0, algebraMap F (New.LocField v) qb],
      QuaternionAlgebra.normForm (algebraMap F (New.LocField v) qa) 0
        (algebraMap F (New.LocField v) qb) y = c ∧
      (y.imI ≠ 0 ∨ y.imJ ≠ 0 ∨ y.imK ≠ 0) ∧
      (c : New.LocField v) - y.re ^ 2 ≠ 0 := by
  let K := New.LocField v
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℍ[K, algebraMap F K qa, 0, algebraMap F K qb],
      QuaternionAlgebra.normForm (algebraMap F K qa) 0 (algebraMap F K qb) y₀ = c := by
    by_cases hsq : IsSquare (algebraMap F K qa)
    · obtain ⟨s, hs⟩ := hsq
      have hqa0 : algebraMap F K qa ≠ 0 := (map_ne_zero _).mpr qa.ne_zero
      have hs0 : s ≠ 0 := fun h ↦ hqa0 (by simp [h] at hs)
      refine ⟨⟨((c : K) + 1) / 2, ((c : K) - 1) / (2 * s), 0, 0⟩, ?_⟩
      simp only [QuaternionAlgebra.normForm_apply_coordinates]
      rw [hs]; field_simp [hs0]; ring
    · exact exists_local_quat_norm_of_not_isSquare v qb hsq c
  exact exists_quat_nonscalar_of_norm_eq (algebraMap F K qa) (algebraMap F K qb) c
    ((map_ne_zero _).mpr qa.ne_zero) c.ne_zero y₀ hy₀

end LocalNormWitness

end Lib.HilbertGalois.Carayol
