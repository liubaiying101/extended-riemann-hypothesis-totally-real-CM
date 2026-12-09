module

public import Lib.HilbertGalois.Quaternion.IndefCompactQuot
public import Lib.HilbertGalois.Quaternion.IndefQuatHecke
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Nebentypus character projection on indefinite Shimura-curve quaternionic forms

Proves `trace_indefQuatFormsChar_eq_trace_indefQuatForms_charProj` and
`indefQuatFormsChar_subsingleton_of_not_hZ`, the indefinite-algebra counterparts of
`DefiniteCharProj`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
/-- `D.K1Quat e 𝔫` is open in `D.QuatAdelic`. -/
lemma isOpen_K1Quat' (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) :=
  (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage
    e.isHomeomorph.continuous

omit [IsTotallyReal F] in
/-- `D.K1Quat e 𝔫` is compact in `D.QuatAdelic`. -/
lemma isCompact_K1Quat' (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsCompact ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) := by
  obtain ⟨_, g, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph
  have hpre : ((D.K1Quat e 𝔫 : Subgroup D.QuatAdelic) : Set D.QuatAdelic) = g '' (K1 𝔫 : Set _) := by
    ext x
    exact ⟨fun hx ↦ ⟨e.toMulEquiv x, hx, hg₁ x⟩,
      fun ⟨y, hy, hx⟩ ↦ by rw [← hx]; change e.toMulEquiv (g y) ∈ K1 𝔫; rwa [hg₂ y]⟩
  rw [hpre]; exact (isCompact_level1 F 𝔫.1).image hg_cont

private lemma trace_proj_restrict {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (W : Submodule ℂ V) (T P : V →ₗ[ℂ] V) (hT : ∀ x ∈ W, T x ∈ W) (hP_mem : ∀ x, P x ∈ W) (hP_fix : ∀ x ∈ W, P x = x) :
    LinearMap.trace ℂ W (T.restrict hT) = LinearMap.trace ℂ V (P.comp T) := by
  have h1 : ((P.codRestrict W hP_mem).comp T).comp W.subtype = T.restrict hT := LinearMap.ext fun x ↦ Subtype.ext (hP_fix (T x.1) (hT x.1 x.2))
  rw [← h1, LinearMap.trace_comp_comm']; exact congrArg (LinearMap.trace ℂ V) (LinearMap.ext fun _ ↦ rfl)

private lemma indefConvOp_pullback_gl2Conv (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) (hφ₂ : IsGL2TestFn (K1 𝔫) φ₂) {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k (gl2Conv (K1 𝔫) φ₁ φ₂)) f =
      indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₁)
        (indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₂) f) := by
  classical
  let K := K1 𝔫; let KD := D.K1Quat e 𝔫
  let ψ₁ := pullbackQuatTestFn D e k φ₁; let ψ₂ := pullbackQuatTestFn D e k φ₂
  have hψ₁ := isQuatTestFn_pullback D e k 𝔫 hφ₁; have hψ₂ := isQuatTestFn_pullback D e k 𝔫 hφ₂
  let eQuot : D.QuatAdelic ⧸ KD ≃ GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K :=
    { toFun q := Quotient.liftOn' q (fun x ↦ QuotientGroup.mk (e.toMulEquiv x)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [KD, QuatAlg.K1Quat] using QuotientGroup.leftRel_apply.mp h)
      invFun r := Quotient.liftOn' r (fun y ↦ QuotientGroup.mk (e.toMulEquiv.symm y)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [KD, QuatAlg.K1Quat] using QuotientGroup.leftRel_apply.mp h)
      left_inv q := by induction q using Quotient.inductionOn' with | h _ => simp
      right_inv r := by induction r using Quotient.inductionOn' with | h _ => simp }
  let S₁ := hψ₁.2.2.toFinset; let S₂ := hψ₂.2.2.toFinset
  let S_all : Finset (D.QuatAdelic ⧸ KD) := S₁.biUnion fun q ↦ S₂.image fun s : D.QuatAdelic ⧸ KD ↦ q.out • s
  have hψ1_zero (q : D.QuatAdelic ⧸ KD) (hq : q ∉ S₁) : ψ₁ q.out = 0 := by by_contra h0; exact hq (hψ₁.2.2.mem_toFinset.mpr h0)
  have hψ2_zero (q s : D.QuatAdelic ⧸ KD) (hnot : q.out⁻¹ • s ∉ S₂) : ψ₂ (q.out⁻¹ * s.out) = 0 := by
    have hmk : QuotientGroup.mk (s := KD) (q.out⁻¹ * s.out) = q.out⁻¹ • s := by change q.out⁻¹ • QuotientGroup.mk (s := KD) s.out = q.out⁻¹ • s; rw [QuotientGroup.out_eq']
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD (q.out⁻¹ * s.out)
    have h' : ψ₂ (q.out⁻¹ • s).out = 0 := by by_contra h0; exact hnot (hψ₂.2.2.mem_toFinset.mpr h0)
    dsimp [ψ₂] at h' ⊢; rwa [← hmk, hu, hψ₂.2.1 u u.2] at h'
  have hpull (g : D.QuatAdelic) : pullbackQuatTestFn D e k (gl2Conv K φ₁ φ₂) g = ∑ q ∈ S₁, ψ₁ q.out * ψ₂ (q.out⁻¹ * g) := by
    have htsum : gl2Conv K φ₁ φ₂ (e.toMulEquiv g) = ∑' q : D.QuatAdelic ⧸ KD, φ₁ (e.toMulEquiv q.out) * φ₂ ((e.toMulEquiv q.out)⁻¹ * e.toMulEquiv g) := by
      rw [gl2Conv, ← Equiv.tsum_eq eQuot]; refine tsum_congr fun q ↦ ?_
      have hmk : eQuot q = QuotientGroup.mk (e.toMulEquiv q.out) := by nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (e.toMulEquiv q.out)
      rw [show (eQuot q).out = e.toMulEquiv q.out * (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) from hmk ▸ hu, hφ₁.2.1 u u.2, mul_inv_rev, mul_assoc, ← Subgroup.coe_inv, hφ₂.1 (u⁻¹ : K) (K.inv_mem u.2)]
    have hφ1_zero (q : D.QuatAdelic ⧸ KD) (hq : q ∉ S₁) : φ₁ (e.toMulEquiv q.out) = 0 := by
      have h0 := hψ1_zero q hq; simp only [ψ₁, pullbackQuatTestFn, mul_eq_zero, Complex.ofReal_eq_zero] at h0
      exact h0.resolve_left (Real.rpow_pos_of_pos (finIdeleNorm_pos _) _).ne'
    rw [pullbackQuatTestFn, htsum, tsum_eq_sum (s := S₁) fun q hq ↦ by rw [hφ1_zero q hq, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hnrd : ((finIdeleNorm (D.adelicNrd g) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((finIdeleNorm (D.adelicNrd q.out) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * ((finIdeleNorm (D.adelicNrd (q.out⁻¹ * g)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.mul_rpow (finIdeleNorm_pos _).le (finIdeleNorm_pos _).le, ← finIdeleNorm_mul, ← map_mul, mul_inv_cancel_left]
    simp only [ψ₁, ψ₂, pullbackQuatTestFn]; rw [hnrd, map_mul, map_inv, ← e.toMulEquiv.map_inv, ← e.toMulEquiv.map_mul]; ring
  ext z g idx; simp only [indefConvOp]; simp_rw [show K1 𝔫 = K from rfl, hpull]
  rw [tsum_eq_sum (s := S_all) fun s hs ↦ by rw [Finset.sum_eq_zero fun q hq ↦ by rw [hψ2_zero q s fun hm ↦ hs (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨q.out⁻¹ • s, hm, by simp⟩⟩), mul_zero], zero_smul]]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_apply, tsum_eq_sum (s := S₁) fun q hq ↦ by rw [show pullbackQuatTestFn D e k φ₁ q.out = 0 from hψ1_zero q hq, zero_smul], Finset.sum_apply]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [tsum_eq_sum (s := S₂) fun s' hs' ↦ by rw [show pullbackQuatTestFn D e k φ₂ s'.out = 0 from by_contra fun h0 ↦ hs' (hψ₂.2.2.mem_toFinset.mpr h0), zero_smul]]
  simp only [Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun q ↦ S₂.image fun s : D.QuatAdelic ⧸ KD ↦ q.out • s) hq)
      (fun s _ hs ↦ by rw [hψ2_zero q s fun hm ↦ hs (Finset.mem_image.mpr ⟨q.out⁻¹ • s, hm, by simp⟩), mul_zero, zero_smul]),
    Finset.sum_image (fun _ _ _ _ h ↦ MulAction.injective q.out h)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hmk : (q.out • s' : D.QuatAdelic ⧸ KD) = QuotientGroup.mk (q.out * s'.out) := by nth_rw 1 [← QuotientGroup.out_eq' s']; rfl
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD (q.out * s'.out)
  have hout : (q.out • s' : D.QuatAdelic ⧸ KD).out = q.out * s'.out * u := by simpa [hmk] using hu
  rw [show ψ₂ (q.out⁻¹ * (q.out • s' : D.QuatAdelic ⧸ KD).out) = ψ₂ s'.out from by dsimp [ψ₂]; rw [hout, show q.out⁻¹ * (q.out * s'.out * (u : D.QuatAdelic)) = s'.out * u by group, hψ₂.2.1 u u.2],
      show f z (g * (q.out • s' : D.QuatAdelic ⧸ KD).out) = f z ((g * q.out) * s'.out) from by rw [hout, show g * (q.out * s'.out * (u : D.QuatAdelic)) = ((g * q.out) * s'.out) * u by group, hf.2.1 u u.2 z], mul_smul]

private lemma indefConvOp_charProj_eq_sum (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫)) {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k (charProjTestFn 𝔫 ψ rep)) f =
      (Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹ • ∑' c : NarrowRayClassGroup 𝔫,
        ((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * ((ψ c)⁻¹ : ℂ)) •
          indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep c)))) f := by
  classical
  have : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  let KD := D.K1Quat e 𝔫; let zD : NarrowRayClassGroup 𝔫 → D.QuatAdelic := fun c ↦ e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep c)))
  let S : Finset (D.QuatAdelic ⧸ KD) := Finset.univ.image fun c ↦ QuotientGroup.mk (zD c)
  have hmem_iff (q : D.QuatAdelic ⧸ KD) (c : NarrowRayClassGroup 𝔫) :
      e.toMulEquiv q.out ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c)) * u) '' (K1 𝔫 : Set _) ↔ q = QuotientGroup.mk (zD c) := by
    refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun h ↦ ⟨e.toMulEquiv ((zD c)⁻¹ * q.out), ?_, by simp [zD]⟩⟩
    · have h' : (zD c)⁻¹ * q.out = e.toMulEquiv.symm u := by apply e.toMulEquiv.injective; simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, zD]; rw [← h]; group
      have hmem : q.out⁻¹ * zD c ∈ KD := by rw [← KD.inv_mem_iff, mul_inv_rev, inv_inv, h']; simpa [KD, QuatAlg.K1Quat] using hu
      rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr hmem
    · have hmem := QuotientGroup.eq.mp (show QuotientGroup.mk (s := KD) q.out = QuotientGroup.mk (zD c) by rwa [QuotientGroup.out_eq'])
      rw [← KD.inv_mem_iff, mul_inv_rev, inv_inv] at hmem; simpa [KD, QuatAlg.K1Quat] using hmem
  ext z g idx; simp only [indefConvOp, pullbackQuatTestFn, charProjTestFn, tsum_fintype]; simp_rw [hmem_iff]
  rw [tsum_eq_sum (s := S) fun q hq ↦ by have h0 : ∀ c, q ≠ QuotientGroup.mk (zD c) := fun c hc ↦ hq (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩); simp [h0]]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, indefRightTranslate, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (QuotientGroup.mk (zD c)) (fun q _ hq ↦ by simp [hq]) (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ c)) h)]
  simp only [↓reduceIte, mul_one]; obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD (zD c)
  have hnrd_u : finIdeleNorm (D.adelicNrd (u : D.QuatAdelic)) = 1 := by
    have hdet : D.adelicNrd (u : D.QuatAdelic) ∈ integralUnits (𝓞 F) F := by rw [← e.map_nrd, ← det_K1 𝔫]; exact Subgroup.mem_map_of_mem _ u.2
    rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hdet; simp [finIdeleNorm, hdet]
  have hnrd_z : finIdeleNorm (D.adelicNrd (zD c)) = finIdeleNorm (primeToIdele 𝔫 (rep c)) ^ 2 := by
    rw [← e.map_nrd]; dsimp [zD]; rw [MulEquiv.apply_symm_apply]
    have hdet : (scalarGL (primeToIdele 𝔫 (rep c))).det = primeToIdele 𝔫 (rep c) ^ 2 := Units.ext <| by
      change Matrix.det ((Matrix.GeneralLinearGroup.scalar (Fin 2) (primeToIdele 𝔫 (rep c)) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = _; simp [sq]
    rw [hdet, sq, finIdeleNorm_mul, sq]
  have hnrd_eq : finIdeleNorm (D.adelicNrd (QuotientGroup.mk (s := KD) (zD c)).out) ^ (((k : ℝ) - 2) / 2) = finIdeleNorm (primeToIdele 𝔫 (rep c)) ^ ((k : ℤ) - 2) := by
    rw [hu, map_mul, finIdeleNorm_mul, hnrd_u, mul_one, hnrd_z, ← Real.rpow_natCast (finIdeleNorm _) 2,
      ← Real.rpow_mul (finIdeleNorm_pos _).le, show ((2 : ℕ) : ℝ) * (((k : ℝ) - 2) / 2) = ((k : ℤ) - 2 : ℤ) by push_cast; ring, Real.rpow_intCast]
  rw [hnrd_eq, show f z (g * (QuotientGroup.mk (s := KD) (zD c)).out) = f z (g * zD c) by rw [hu, ← mul_assoc]; exact hf.2.1 u u.2 z (g * zD c)]; ring

private lemma symMatrix_diagonal {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (Matrix.diagonal fun _ : Fin 2 ↦ c) = c ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  have hmon : MvPolynomial.monomial (symExp n j) (1 : R) = MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have heval : symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.monomial (symExp n j) (1 : R)) = MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, map_mul, map_pow, map_pow, show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow, show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) * (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1) * c ^ j.1) * (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by simp only [map_mul, map_pow]; ring,
      ← pow_add, show n - j.1 + j.1 = n by omega, ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp only [symMatrix, heval, MvPolynomial.coeff_monomial, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : j = i
  · subst hij; simp
  · simp [show symExp n j ≠ symExp n i from fun h ↦ hij (Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)), Ne.symm hij]

omit [IsTotallyReal F] in
private lemma e_diagEmb_centerUnitsHom (D : QuatAlg F) (e : AdelicSplitIso D) (a : Fˣ) :
    e.toMulEquiv (D.diagEmb (D.centerUnitsHom a)) = scalarGL (New.principalIdele a) := by
  refine Units.ext (Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_)
  have hmap := congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) (e.map_evalAt v (D.diagEmb (D.centerUnitsHom a)))
  have hloc : (D.evalAt v (D.diagEmb (D.centerUnitsHom a)) : D.atFinPlace v) =
      algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap F (New.LocField v) (a : F)) :=
    QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F (a : F) v) rfl rfl rfl
  change (Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.diagEmb (D.centerUnitsHom a))) : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j =
    (Matrix.GeneralLinearGroup.map (New.evalAt v) (scalarGL (New.principalIdele a)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j
  rw [hmap]; change ((e.localSplit v) (D.evalAt v (D.diagEmb (D.centerUnitsHom a)) : D.atFinPlace v)) i j = _
  rw [hloc, (e.localSplit v).commutes]; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, scalarGL, New.principalIdele] <;> rfl

omit [IsTotallyReal F] in
private lemma diagEmb_centerUnitsHom_comm (D : QuatAlg F) (a : Fˣ) (g : D.QuatAdelic) :
    g * D.diagEmb (D.centerUnitsHom a) = D.diagEmb (D.centerUnitsHom a) * g := Units.ext <| by
  have hval : (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) := by
    ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  change (g : D.AdelicRing) * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) = (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * (g : D.AdelicRing)
  rw [hval, Algebra.commutes]

private lemma indefQuatForms_diagEmb_centerUnitsHom (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) {k : ℕ} (hk : 2 ≤ k) {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) K) (a : Fˣ) (z : UpperHalfPlane) (g : D.QuatAdelic) :
    f z (D.diagEmb (D.centerUnitsHom a) * g) = ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • f z g := by
  let γ := D.centerUnitsHom a
  have hnrd : D.nrd γ.val = (a : F) ^ 2 := by change ((⟨(a : F), 0, 0, 0⟩ : D.Carrier) * star ⟨(a : F), 0, 0, 0⟩).re = (a : F) ^ 2; simp [sq]
  have ha₀ : realEmb τ₀ (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hγ_plus : γ ∈ D.plusGroup τ₀ := by change 0 < realEmb τ₀ (D.nrd γ.val); rw [hnrd, map_pow]; exact sq_pos_of_ne_zero ha₀
  have hsc : D.toGL2Real τ₀ hsplit γ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (realEmb τ₀ (a : F)) ha₀) := by
    apply Units.ext; ext i j
    have h1 : quatMap (realEmb τ₀) γ.val = algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ (a : F)) := by apply QuaternionAlgebra.ext <;> simp [γ, QuatAlg.centerUnitsHom, quatMap]
    change (Classical.choice hsplit (quatMap (realEmb τ₀) γ.val)) i j = _
    rw [h1, (Classical.choice hsplit).commutes, Matrix.algebraMap_eq_diagonal, Matrix.GeneralLinearGroup.coe_scalar]; simp [Matrix.diagonal_apply]
  have hsl := hf.1 γ hγ_plus g z
  have hsmul : D.toGL2Real τ₀ hsplit γ • z = z := by rw [hsc, UpperHalfPlane.glScalar_smul]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z = (realEmb τ₀ (a : F) : ℂ) := by simp [UpperHalfPlane.denom, hsc, Matrix.GeneralLinearGroup.coe_scalar]
  have hsl_lhs : indefSlash D τ₀ hsplit (QuatWeight.parallel k) γ (fun u ↦ f u (D.diagEmb γ * g)) z = ((realEmb τ₀ (a : F) : ℂ) ^ (2 - (k : ℤ))) • f z (D.diagEmb γ * g) := by
    dsimp only [indefSlash]; rw [hsmul, hden, hnrd, map_pow, show (QuatWeight.parallel k).detPow τ₀ = 0 from rfl, show (QuatWeight.parallel k).k τ₀ = k from rfl, sub_zero, zpow_one, Complex.ofReal_pow, ← zpow_natCast _ 2, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr ha₀), show ((2 : ℕ) : ℤ) + -(k : ℤ) = 2 - (k : ℤ) by ring]
  have hgl (τ : InfinitePlace F) : (D.toGL2Complex τ γ).val = Matrix.diagonal fun _ : Fin 2 ↦ τ.embedding (a : F) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [QuatAlg.toGL2Complex, γ, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit]
  have hrep : D.indefWeightRep τ₀ (QuatWeight.parallel k) γ (f z g) = (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (a : F) : ℂ) ^ (k - 2)) • f z g := by
    ext idx; dsimp [QuatAlg.indefWeightRep, QuatAlg.weightRepOn]; erw [Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct, hgl, symMatrix_diagonal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single idx (fun idx' _ hne ↦ by obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne; rw [Finset.prod_eq_zero (f := fun x : {τ : InfinitePlace F // τ ≠ τ₀} ↦
      if idx x = idx' x then x.1.embedding (a : F) ^ ((QuatWeight.parallel k).k x.1 - 2) else 0) (Finset.mem_univ τ) (by simp [Ne.symm hτ]), mul_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ idx) h)]
    simp only [show ∀ τ, (QuatWeight.parallel k).k τ = k from fun _ ↦ rfl, show ∀ τ, (QuatWeight.parallel k).detPow τ = 0 from fun _ ↦ rfl, zpow_zero, Finset.prod_const_one, one_mul, ↓reduceIte]
    congr 1; exact Finset.prod_congr rfl fun τ _ ↦ congrArg (· ^ (k - 2)) (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ.1) (a : F)).symm
  rw [hsl_lhs, hrep] at hsl
  have hmul := congrArg (((realEmb τ₀ (a : F) : ℂ) ^ (k - 2)) • ·) hsl
  rw [smul_smul, show ((realEmb τ₀ (a : F) : ℂ) ^ (k - 2)) * ((realEmb τ₀ (a : F) : ℂ) ^ (2 - (k : ℤ))) = 1 from by
      rw [← zpow_natCast, show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr ha₀), show (k : ℤ) - 2 + (2 - (k : ℤ)) = 0 by ring, zpow_zero],
    one_smul, smul_smul] at hmul
  rw [hmul]; congr 1
  have hprod : (realEmb τ₀ (a : F) : ℂ) ^ (k - 2) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (a : F) : ℂ) ^ (k - 2) = ∏ τ : InfinitePlace F, (realEmb τ (a : F) : ℂ) ^ (k - 2) := by
    rw [mul_comm, ← Fintype.prod_subtype_mul_prod_subtype (fun τ ↦ τ ≠ τ₀) (fun τ ↦ (realEmb τ (a : F) : ℂ) ^ (k - 2))]; congr 1
    let : Unique {x : InfinitePlace F // ¬ x ≠ τ₀} := ⟨⟨⟨τ₀, not_not.mpr rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (not_ne_iff.mp hx)⟩
    exact (Fintype.prod_unique (fun τ : {x : InfinitePlace F // ¬ x ≠ τ₀} ↦ (realEmb τ.1 (a : F) : ℂ) ^ (k - 2))).symm
  rw [hprod, Finset.prod_pow, ← Complex.ofReal_prod, prod_realEmb_eq_norm', Complex.ofReal_ratCast]

private lemma diamondQuat_indef_mul_eq (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) (𝔞 𝔟 𝔠 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hray : rayClassMk (narrowRayModulus 𝔫) (𝔞 * 𝔟) = rayClassMk (narrowRayModulus 𝔫) 𝔠) :
    ((((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * (((finIdeleNorm (primeToIdele 𝔫 𝔟)) ^ ((k : ℤ) - 2) : ℝ) : ℂ)) •
      indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞)))
        (indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔟))) f) =
      (((finIdeleNorm (primeToIdele 𝔫 𝔠)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) •
        indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔠))) f := by
  obtain ⟨α, hα_cong, hα_id⟩ := mem_ray_iff.mp (show 𝔞 * 𝔟 * 𝔠⁻¹ ∈ ray (narrowRayModulus 𝔫) by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, hray, mul_inv_cancel])
  let x : 𝔸ᶠ[𝓞 F, F]ˣ := New.principalIdele α * primeToIdele 𝔫 𝔠; let y : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔟
  have hxy_frac : toFractionalIdeal x = toFractionalIdeal y := by
    dsimp only [x, y]; rw [map_mul, map_mul, show toFractionalIdeal (New.principalIdele α) = toPrincipalIdeal (𝓞 F) F α from toFractionalIdeal_unitEmbedding α,
      hα_id, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, ← Subgroup.coe_mul, inv_mul_cancel_right, Subgroup.coe_mul]
  have hu : y⁻¹ * x ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hxy_frac, inv_mul_cancel]
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]; obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have huv : ((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (New.LocField v) (α : F) := by
        dsimp only [y, x]; simp only [Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, primeToIdele_apply_eq_one 𝔫 𝔞 hv,
          primeToIdele_apply_eq_one 𝔫 𝔟 hv, primeToIdele_apply_eq_one 𝔫 𝔠 hv]; rw [mul_one, inv_one, one_mul, mul_one]; exact FiniteAdeleRing.algebraMap_apply (𝓞 F) F (α : F) v
      have hsub : (((⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v) =
          algebraMap F (New.LocField v) ((α : F) - 1) := by simp only [Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, huv, map_sub, map_one]
      have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) := by
        rw [valued_coe_units_inv_apply]; conv_lhs => rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero t v))]
        rw [← neg_neg (WithZero.log _), ← adicOrd_def, ← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0, Modulus.exponent_def,
          narrowRayModulus_finitePart, FractionalIdeal.count_coeIdeal _ _ h𝔫0, WithZero.exp_neg, inv_inv]
      have hval : Valued.v (algebraMap F (New.LocField v) ((α : F) - 1)) = v.valuation F ((α : F) - 1) := v.valuedAdicCompletion_eq_valuation' _
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hsub, htv, hval]
      exact le_trans (mul_le_mul_of_nonneg_left (hα_cong.valuation_sub_one_le hv) zero_le) (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔫0).mpr hv
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (by rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one])) (mem_integralAdeles.mp (Subtype.prop _) v)
  have hK1 : e.toMulEquiv.symm (scalarGL (y⁻¹ * x)) ∈ D.K1Quat e 𝔫 := by simpa [QuatAlg.K1Quat] using scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem
  have hnorm_mul : finIdeleNorm (primeToIdele 𝔫 𝔞) * finIdeleNorm (primeToIdele 𝔫 𝔟) = finIdeleNorm (New.principalIdele α) * finIdeleNorm (primeToIdele 𝔫 𝔠) := by
    rw [← finIdeleNorm_mul, ← finIdeleNorm_mul]; change finIdeleNorm y = finIdeleNorm x; simp only [finIdeleNorm, hxy_frac]
  have hwt_α : ((Algebra.norm ℚ (α : F) : ℂ) ^ (k - 2)) = (((finIdeleNorm (New.principalIdele α)) ^ (2 - (k : ℤ)) : ℝ) : ℂ) := by
    have hpos : ∀ τ : InfinitePlace F, 0 < realEmb τ (α : F) := fun τ ↦ by simpa [realEmb] using (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hα_cong).2 ⟨τ, NumberField.IsTotallyReal.isReal τ⟩ (mem_narrowModulus_infinitePart _)
    have hnorm_pos : 0 < (Algebra.norm ℚ (α : F) : ℝ) := by rw [← prod_realEmb_eq_norm']; exact Finset.prod_pos fun τ _ ↦ hpos τ
    have hpf : (Algebra.norm ℚ (α : F) : ℝ) = (finIdeleNorm (New.principalIdele α))⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [abs_of_pos hnorm_pos] using finIdeleNorm_principal_mul_norm α)
    rw [show (Algebra.norm ℚ (α : F) : ℂ) = ((Algebra.norm ℚ (α : F) : ℝ) : ℂ) by norm_cast, hpf, ← Complex.ofReal_pow, inv_pow,
      ← zpow_natCast, show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega, ← zpow_neg, show -((k : ℤ) - 2) = 2 - (k : ℤ) by ring]
  have hy_eq : e.toMulEquiv.symm (scalarGL y) = D.diagEmb (D.centerUnitsHom α) * e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔠)) * (e.toMulEquiv.symm (scalarGL (y⁻¹ * x)))⁻¹ := by
    have hyx : scalarGL y = scalarGL x * (scalarGL (y⁻¹ * x))⁻¹ := by rw [← map_inv, ← map_mul]; congr 1; group
    apply e.toMulEquiv.injective; rw [hyx]; simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, e_diagEmb_centerUnitsHom]; dsimp only [x]; simp only [map_mul]
  have hquat_eq : indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞)))
      (indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔟))) f) =
      (((finIdeleNorm (New.principalIdele α)) ^ (2 - (k : ℤ)) : ℝ) : ℂ) • indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔠))) f := by
    ext z g idx; change f z ((g * e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞))) * e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔟))) idx = _
    rw [mul_assoc, ← map_mul, ← map_mul]; change f z (g * e.toMulEquiv.symm (scalarGL y)) idx = _
    rw [hy_eq, ← mul_assoc, hf.2.1 _ ((D.K1Quat e 𝔫).inv_mem hK1) z, show g * (D.diagEmb (D.centerUnitsHom α) * e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔠))) =
        D.diagEmb (D.centerUnitsHom α) * (g * e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔠))) by rw [← mul_assoc, diagEmb_centerUnitsHom_comm, mul_assoc],
      indefQuatForms_diagEmb_centerUnitsHom D τ₀ hsplit (D.K1Quat e 𝔫) hk hf α z, hwt_α]; rfl
  rw [hquat_eq, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_zpow, hnorm_mul, mul_zpow, mul_assoc,
    mul_comm (finIdeleNorm (primeToIdele 𝔫 𝔠) ^ ((k : ℤ) - 2)), ← mul_assoc, ← zpow_add₀ (finIdeleNorm_pos _).ne', show (k : ℤ) - 2 + (2 - (k : ℤ)) = 0 by ring, zpow_zero, one_mul]

/-- Trace of `φ_D` on `IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ` equals trace of `(e_ψ ⋆ φ)_D` on
`IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)` for `2 ≤ k` and `[F : ℚ] ≥ 2`. -/
theorem trace_indefQuatFormsChar_eq_trace_indefQuatForms_charProj
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (e : AdelicSplitIso D) {k : ℕ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    (hrep : ∀ c, rayClassMk (narrowRayModulus 𝔫) (rep c) = c)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (hconv : IsGL2TestFn (K1 𝔫) (gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep) φ)) :
    haveI : FiniteDimensional ℂ
        (IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :=
      finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg (QuatWeight.parallel k)
        (D.K1Quat e 𝔫) (isOpen_K1Quat' D e 𝔫) (isCompact_K1Quat' D e 𝔫)
    haveI : FiniteDimensional ℂ (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) :=
      FiniteDimensional.of_injective
        (Submodule.inclusion (inf_le_left :
          IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ ≤
            IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)))
        (Submodule.inclusion_injective _)
    LinearMap.trace ℂ (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ)
      ((indefConvLin D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
          (isQuatTestFn_pullback D e k 𝔫 hφ)).restrict
        (fun _ hf ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e hφ hf)) =
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫))
      ((indefConvLin D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
          (isQuatTestFn_pullback D e k 𝔫 hconv)).restrict
        (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit (QuatWeight.parallel k)
          (D.K1Quat e 𝔫) (isQuatTestFn_pullback D e k 𝔫 hconv) hf)) := by
  classical
  have : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  let KD := D.K1Quat e 𝔫; let V := IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) KD
  have : FiniteDimensional ℂ V := finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg (QuatWeight.parallel k) KD (isOpen_K1Quat' D e 𝔫) (isCompact_K1Quat' D e 𝔫)
  let W_sub := IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ; let W : Submodule ℂ V := W_sub.comap V.subtype
  let hproj_gl2 := isGL2TestFn_charProjTestFn 𝔫 ψ rep; let hproj_D := isQuatTestFn_pullback D e k 𝔫 hproj_gl2
  let P : V →ₗ[ℂ] V := (indefConvLin D τ₀ (QuatWeight.parallel k) KD hproj_D).restrict (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit _ _ hproj_D hf)
  let T : V →ₗ[ℂ] V := (indefConvLin D τ₀ (QuatWeight.parallel k) KD (isQuatTestFn_pullback D e k 𝔫 hφ)).restrict (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit _ _ (isQuatTestFn_pullback D e k 𝔫 hφ) hf)
  let T_conv : V →ₗ[ℂ] V := (indefConvLin D τ₀ (QuatWeight.parallel k) KD (isQuatTestFn_pullback D e k 𝔫 hconv)).restrict (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit _ _ (isQuatTestFn_pullback D e k 𝔫 hconv) hf)
  have hT_W : ∀ x ∈ W, T x ∈ W := fun x hx ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e hφ hx
  have hP_mem : ∀ x : V, P x ∈ W := fun x ↦ by
    refine ⟨(P x).2, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    change indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞)))
        (indefConvOp D τ₀ (QuatWeight.parallel k) KD (pullbackQuatTestFn D e k (charProjTestFn 𝔫 ψ rep)) x.1) = _
    rw [indefConvOp_charProj_eq_sum D τ₀ hsplit e k 𝔫 ψ rep x.2, tsum_fintype]
    let c₀ := rayClassMk (narrowRayModulus 𝔫) 𝔞
    apply smul_right_injective (IndefQuatFn D τ₀ (QuatWeight.parallel k)) (Complex.ofReal_ne_zero.mpr (zpow_pos (finIdeleNorm_pos (primeToIdele 𝔫 𝔞)) ((k : ℤ) - 2)).ne')
    dsimp only; rw [map_smul, map_sum, smul_comm (((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ ((k : ℤ) - 2) : ℝ) : ℂ), Finset.smul_sum]
    conv_rhs => rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (finIdeleNorm_pos _).ne', show (k : ℤ) - 2 + (2 - (k : ℤ)) = 0 by ring, zpow_zero, Complex.ofReal_one, one_mul]
    have hterm (c : NarrowRayClassGroup 𝔫) : (((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) •
        indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞)))
          (((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * ((ψ c)⁻¹ : ℂ)) •
            indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep c)))) x.1) =
        ((ψ c₀ : ℂ) * ((ψ (c₀ * c) : ℂ)⁻¹)) • ((((finIdeleNorm (primeToIdele 𝔫 (rep (c₀ * c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ)) •
          indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep (c₀ * c))))) x.1) := by
      have hψc : (ψ c₀ : ℂ) * ((ψ (c₀ * c) : ℂ)⁻¹) = ((ψ c)⁻¹ : ℂ) := by rw [map_mul, Units.val_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ψ c₀).ne_zero, one_mul]
      rw [LinearMap.map_smul, hψc, smul_smul, smul_smul, show ((((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) *
          ((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * ((ψ c)⁻¹ : ℂ))) = ((ψ c)⁻¹ : ℂ) *
          ((((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * (((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ)) by ring,
        ← smul_smul, diamondQuat_indef_mul_eq D τ₀ hsplit e hk x.2 𝔞 (rep c) (rep (c₀ * c)) (by rw [map_mul, hrep, hrep]), smul_smul]
    simp_rw [hterm]
    change (Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹ • ∑ c, ((ψ c₀ : ℂ) * (ψ (c₀ * c) : ℂ)⁻¹) • ((((finIdeleNorm (primeToIdele 𝔫 (rep (c₀ * c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ)) •
        indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep (c₀ * c))))) x.1) =
      (ψ c₀ : ℂ) • indefConvOp D τ₀ (QuatWeight.parallel k) KD (pullbackQuatTestFn D e k (charProjTestFn 𝔫 ψ rep)) x.1
    rw [indefConvOp_charProj_eq_sum D τ₀ hsplit e k 𝔫 ψ rep x.2, tsum_fintype, smul_comm (ψ c₀ : ℂ)]; congr 1; rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c ↦ ?_
    change ((ψ c₀ : ℂ) * (ψ (c₀ * c) : ℂ)⁻¹) • _ = (ψ c₀ : ℂ) • _; rw [smul_smul, smul_smul]; congr 1; simp only [Equiv.coe_mulLeft]; ring
  have hP_fix : ∀ x ∈ W, P x = x := fun x hx ↦ Subtype.ext <| by
    change indefConvOp D τ₀ (QuatWeight.parallel k) KD (pullbackQuatTestFn D e k (charProjTestFn 𝔫 ψ rep)) x.1 = x.1
    rw [indefConvOp_charProj_eq_sum D τ₀ hsplit e k 𝔫 ψ rep x.2, tsum_fintype]
    have hterm (c : NarrowRayClassGroup 𝔫) : ((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * ((ψ c)⁻¹ : ℂ)) •
        indefRightTranslate D τ₀ (QuatWeight.parallel k) (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 (rep c)))) x.1 = x.1 := by
      have hfa := (Submodule.mem_iInf _).1 hx.2 (rep c)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa; dsimp at hfa
      have hc : ((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ ((k : ℤ) - 2) : ℝ) : ℂ) * ((ψ c)⁻¹ : ℂ)) *
          ((((finIdeleNorm (primeToIdele 𝔫 (rep c))) ^ (2 - (k : ℤ)) : ℝ) : ℂ) * (ψ c : ℂ)) = 1 := by
        rw [mul_assoc, mul_comm ((ψ c)⁻¹ : ℂ), ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (finIdeleNorm_pos _).ne',
          show (k : ℤ) - 2 + (2 - (k : ℤ)) = 0 by ring, zpow_zero, Complex.ofReal_one, one_mul, mul_inv_cancel₀ (ψ c).ne_zero]
      rw [hfa, hrep c, smul_smul, hc, one_smul]
    have hcard : (Fintype.card (NarrowRayClassGroup 𝔫) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.card_eq_fintype_card, inv_mul_cancel₀ hcard, one_smul]
  have hTconv_eq : T_conv = P.comp T := by ext x z g idx; exact congrFun (congrFun (congrFun (indefConvOp_pullback_gl2Conv D τ₀ hsplit e k 𝔫 hproj_gl2 hφ x.2) z) g) idx
  let eW : W_sub ≃ₗ[ℂ] W := { toFun f := ⟨⟨f.1, f.2.1⟩, f.2⟩, invFun f := ⟨f.1.1, f.2⟩, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hconj : eW.conj ((indefConvLin D τ₀ (QuatWeight.parallel k) KD (isQuatTestFn_pullback D e k 𝔫 hφ)).restrict
      (fun _ hf ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e hφ hf)) = T.restrict hT_W := by ext x z g idx; rfl
  rw [← LinearMap.trace_conj' _ eW, hconj, trace_proj_restrict W T P hT_W hP_mem hP_fix, ← hTconv_eq]

/-- If there is a unit `ε ∈ (𝓞 F)ˣ` with `scalarGL ε ∈ K₁(𝔫)`, `N(ε) ≤ 0`, and `k` odd, then
`IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ` is subsingleton (zero). -/
theorem indefQuatFormsChar_subsingleton_of_not_hZ
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {ε : (𝓞 F)ˣ}
    (hεK : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫)
    (hneg : Algebra.norm ℚ ((ε : 𝓞 F) : F) ≤ 0) (hk_odd : Odd k) :
    Subsingleton (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) := by
  have hnorm_pm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 ∨ Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := by
    rw [show Algebra.norm ℚ ((ε : 𝓞 F) : F) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) by simpa using (Algebra.coe_norm_int (ε : 𝓞 F)).symm]
    rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  have hnorm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := hnorm_pm.resolve_left fun h1 ↦ by linarith
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  have hdiagK : D.diagEmb (D.centerUnitsHom εF) ∈ D.K1Quat e 𝔫 := by
    change e.toMulEquiv (D.diagEmb (D.centerUnitsHom εF)) ∈ K1 𝔫
    rw [e_diagEmb_centerUnitsHom, show New.principalIdele εF = Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε from
      Units.ext (IsScalarTower.algebraMap_apply (𝓞 F) F (New.𝔸f F) ε.val)]; exact hεK
  have hodd : Odd (k - 2) := by rcases hk_odd with ⟨m, rfl⟩; refine ⟨m - 1, by omega⟩
  refine ⟨fun f₁ f₂ ↦ Subtype.ext <| funext fun z ↦ funext fun g ↦ ?_⟩
  have hzero (f : IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) : f.1 z g = 0 := by
    have h1 := indefQuatForms_diagEmb_centerUnitsHom D τ₀ hsplit (D.K1Quat e 𝔫) (by omega) f.2.1 εF z g
    have h2 : f.1 z (D.diagEmb (D.centerUnitsHom εF) * g) = f.1 z g := by rw [← diagEmb_centerUnitsHom_comm]; exact f.2.1.2.1 _ hdiagK z g
    rw [h2, show (Algebra.norm ℚ (εF : F) : ℂ) ^ (k - 2) = -1 from by change (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℂ) ^ (k - 2) = -1; rw [hnorm]; norm_num [hodd.neg_one_pow]] at h1
    exact (smul_eq_zero.mp (show (2 : ℂ) • f.1 z g = 0 by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (by simpa using h1))).resolve_left two_ne_zero
  rw [hzero f₁, hzero f₂]

end Lib.HilbertGalois
