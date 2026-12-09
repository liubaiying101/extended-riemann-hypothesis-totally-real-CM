module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.IndefTraceMatch
public import Lib.HilbertGalois.Quaternion.ShimizuBergmanJLEven
import Lib.HilbertGalois.Quaternion.AlignedEichlerOrder
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.IndefCompactQuot
import Lib.HilbertGalois.Quaternion.Ramification
import Lib.HilbertGalois.Quaternion.TraceEigensystemTransfer
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd-degree Shimizu–Bergman Jacquet–Langlands transfer

Combines `trace_cuspFormsChar_eq_trace_indefQuatFormsChar`,
`exists_indefinite_quatAlg_of_odd_finrank`, `exists_aligned_eichlerOrder_exactK1`,
`no_neg_heckeU_eigenform_of_ordinary` (from `ShimizuBergmanJLEven`), and
`exists_joint_eigenvector_of_signed_trace_eq` to prove `QuaternionJLProp.shimizu_bergman_jl_odd`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

private lemma indefConvOp_pullback_gl2Conv_eq {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (e : AdelicSplitIso D) (k : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ₁ φ₂ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) (hφ₂ : IsGL2TestFn (K1 𝔫) φ₂)
    {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
        (pullbackQuatTestFn D e k (gl2Conv (K1 𝔫) φ₁ φ₂)) f =
      indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₁)
        (indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₂) f) := by
  classical
  let K := K1 𝔫; let KD := D.K1Quat e 𝔫
  let ψ₁ := pullbackQuatTestFn D e k φ₁; let ψ₂ := pullbackQuatTestFn D e k φ₂
  have hψ₁ := isQuatTestFn_pullback D e k 𝔫 hφ₁; have hψ₂ := isQuatTestFn_pullback D e k 𝔫 hφ₂
  let eQuot : D.QuatAdelic ⧸ KD ≃ GL (Fin 2) (New.𝔸f F) ⧸ K :=
    { toFun q := Quotient.liftOn' q (fun x ↦ QuotientGroup.mk (e.toMulEquiv x)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [KD, QuatAlg.K1Quat] using QuotientGroup.leftRel_apply.mp h)
      invFun r := Quotient.liftOn' r (fun y ↦ QuotientGroup.mk (e.toMulEquiv.symm y)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [KD, QuatAlg.K1Quat] using QuotientGroup.leftRel_apply.mp h)
      left_inv q := by induction q using Quotient.inductionOn' with | h _ => simp
      right_inv r := by induction r using Quotient.inductionOn' with | h _ => simp }
  let S₁ := hψ₁.2.2.toFinset; let S₂ := hψ₂.2.2.toFinset
  let S_all : Finset (D.QuatAdelic ⧸ KD) := S₁.biUnion fun q ↦ S₂.image fun s : D.QuatAdelic ⧸ KD ↦ q.out • s
  have hψ1_zero (q) (hq : q ∉ S₁) : ψ₁ q.out = 0 := by by_contra h0; exact hq (hψ₁.2.2.mem_toFinset.mpr h0)
  have hψ2_zero (q s : D.QuatAdelic ⧸ KD) (hnot : q.out⁻¹ • s ∉ S₂) : ψ₂ (q.out⁻¹ * s.out) = 0 := by
    have hmk : QuotientGroup.mk (s := KD) (q.out⁻¹ * s.out) = q.out⁻¹ • s := by
      change q.out⁻¹ • QuotientGroup.mk (s := KD) s.out = q.out⁻¹ • s; rw [QuotientGroup.out_eq']
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD (q.out⁻¹ * s.out)
    have h' : ψ₂ (q.out⁻¹ • s).out = 0 := by by_contra h0; exact hnot (hψ₂.2.2.mem_toFinset.mpr h0)
    dsimp [ψ₂] at h' ⊢; rwa [← hmk, hu, hψ₂.2.1 u u.2] at h'
  have hpull (g : D.QuatAdelic) : pullbackQuatTestFn D e k (gl2Conv K φ₁ φ₂) g = ∑ q ∈ S₁, ψ₁ q.out * ψ₂ (q.out⁻¹ * g) := by
    have htsum : gl2Conv K φ₁ φ₂ (e.toMulEquiv g) = ∑' q : D.QuatAdelic ⧸ KD, φ₁ (e.toMulEquiv q.out) * φ₂ ((e.toMulEquiv q.out)⁻¹ * e.toMulEquiv g) := by
      rw [gl2Conv, ← Equiv.tsum_eq eQuot]; refine tsum_congr fun q ↦ ?_
      have hmk : eQuot q = QuotientGroup.mk (e.toMulEquiv q.out) := by nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (e.toMulEquiv q.out)
      rw [show (eQuot q).out = e.toMulEquiv q.out * (u : GL (Fin 2) (New.𝔸f F)) from hmk ▸ hu, hφ₁.2.1 u u.2,
        mul_inv_rev, mul_assoc, ← Subgroup.coe_inv, hφ₂.1 (u⁻¹ : K) (K.inv_mem u.2)]
    have hφ1_zero (q) (hq : q ∉ S₁) : φ₁ (e.toMulEquiv q.out) = 0 := by
      have h0 := hψ1_zero q hq; simp only [ψ₁, pullbackQuatTestFn, mul_eq_zero, Complex.ofReal_eq_zero] at h0
      exact h0.resolve_left (Real.rpow_pos_of_pos (finIdeleNorm_pos _) _).ne'
    rw [pullbackQuatTestFn, htsum, tsum_eq_sum (s := S₁) fun q hq ↦ by rw [hφ1_zero q hq, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hnrd : ((finIdeleNorm (D.adelicNrd g) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((finIdeleNorm (D.adelicNrd q.out) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
          ((finIdeleNorm (D.adelicNrd (q.out⁻¹ * g)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.mul_rpow (finIdeleNorm_pos _).le (finIdeleNorm_pos _).le, ← finIdeleNorm_mul, ← map_mul, mul_inv_cancel_left]
    simp only [ψ₁, ψ₂, pullbackQuatTestFn]; rw [hnrd, map_mul, map_inv, ← e.toMulEquiv.map_inv, ← e.toMulEquiv.map_mul]; ring
  ext z g idx; simp only [indefConvOp]; simp_rw [show K1 𝔫 = K from rfl, hpull]
  rw [tsum_eq_sum (s := S_all) fun s hs ↦ by
    rw [Finset.sum_eq_zero fun q hq ↦ by rw [hψ2_zero q s fun hm ↦ hs (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨q.out⁻¹ • s, hm, by simp⟩⟩), mul_zero], zero_smul]]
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
  rw [show ψ₂ (q.out⁻¹ * (q.out • s' : D.QuatAdelic ⧸ KD).out) = ψ₂ s'.out from by
        dsimp [ψ₂]; rw [hout, show q.out⁻¹ * (q.out * s'.out * (u : D.QuatAdelic)) = s'.out * u by group, hψ₂.2.1 u u.2],
      show f z (g * (q.out • s' : D.QuatAdelic ⧸ KD).out) = f z ((g * q.out) * s'.out) from by
        rw [hout, show g * (q.out * s'.out * (u : D.QuatAdelic)) = ((g * q.out) * s'.out) * u by group, hf.2.1 u u.2 z],
      mul_smul]

/-- Exact discharge of Field 2 (`shimizu_bergman_jl_odd`) of frozen `QuaternionJLProp`. -/
theorem shimizu_bergman_jl_odd_impl
    (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF : 2 ≤ Module.finrank ℚ F)
    (hFodd : Odd (Module.finrank ℚ F))
    (τ₀ : InfinitePlace F) (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hα_unit : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ (D : QuatAlg F) (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder)
      (φ : ∀ v : New.FinPlace F,
        D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (K : Subgroup D.QuatAdelic)
      (f_D : IndefQuatFn D τ₀ (QuatWeight.parallel k)),
      D.IsIndefiniteCurveQuat τ₀ ∧
      D.IsEichlerOrder 𝔫 𝒪 ∧
      IsExactQuatLevelK1 D 𝒪 𝔫 φ K ∧
      IsOpen (K : Set D.QuatAdelic) ∧
      f_D ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) K ∧
      f_D ≠ 0 ∧
      (∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 →
        indefQuatHeckeT D v (φ v) K f_D = ι (a v) • f_D) ∧
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
        indefQuatHeckeU D v (φ v) K f_D = ι (α v) • f_D) ∧
      (∀ (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ),
        (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) →
        IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞 →
        (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1) →
        ∀ z : UpperHalfPlane,
          quatRightTranslate (D.scalarAdelic x) (f_D z) =
            (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f_D z) := by
  classical
  let _ := hk_odd
  obtain ⟨D, hcurve, hfin⟩ := exists_indefinite_quatAlg_of_odd_finrank (F := F) hFodd τ₀
  have hsplit : D.IsSplitAtInfPlace τ₀ := hcurve.1
  obtain ⟨e⟩ := exists_adelicSplitIso D hfin
  obtain ⟨𝒪, hEich, hK1_exact, hK1_open, hK1_cpt⟩ := exists_aligned_eichlerOrder_exactK1 D e 𝔫
  let K := D.K1Quat e 𝔫; let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map ι.toMonoidHom).comp ψ
  let V := CuspFormsChar (F := F) (k : ℤ) 𝔫 χ; let V' := IndefQuatFormsChar D τ₀ hsplit e k 𝔫 χ
  have : FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) K) :=
    finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hF (QuatWeight.parallel k) K hK1_open hK1_cpt
  have : FiniteDimensional ℂ V' := FiniteDimensional.of_injective
    (Submodule.inclusion (inf_le_left : V' ≤ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) K)) (Submodule.inclusion_injective _)
  have hℓ_not_top : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := fun htop ↦ by
    have hnu := (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
    rw [show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) ℓ by simp, Algebra.norm_algebraMap] at hnu
    have hgt := one_lt_pow₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt : (1 : ℤ) < ℓ) (Module.finrank_pos (R := ℤ) (M := 𝓞 F)).ne'
    rcases Int.isUnit_iff.mp hnu with h | h <;> omega
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 F)}) hℓ_not_top
  let v₀ : HeightOneSpectrum (𝓞 F) := ⟨M, hM_max.isPrime, fun hb ↦
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) (Ideal.mem_bot.mp (hb ▸ hM_le (Ideal.subset_span rfl)))⟩
  have hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal := hM_le (Ideal.subset_span rfl)
  let I : Type _ := {v : HeightOneSpectrum (𝓞 F) // ¬ v.asIdeal ∣ 𝔫.1 ∨ (ℓ : 𝓞 F) ∈ v.asIdeal}
  let φ_hk (v : HeightOneSpectrum (𝓞 F)) := heckeTestFn (F := F) (k : ℤ) 𝔫 (primeIdeal0 v)
  let T_op (v : HeightOneSpectrum (𝓞 F)) : Module.End ℂ V :=
    (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).restrict (fun _ hx ↦ heckeT_mem_CuspFormsChar hx)
  let T'_op (v : New.FinPlace F) : Module.End ℂ V' :=
    (indefConvLin D τ₀ (QuatWeight.parallel k) K (isQuatTestFn_pullback D e k 𝔫 (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v))).restrict
      (fun _ hx ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v) hx)
  have hT'_eq (v : New.FinPlace F) (x : V') : (T'_op v x).1 = indefQuatHeckeT D v (e.localSplit v) K x.1 :=
    indefConvOp_pullback_heckeTestFn_eq_indefQuatHeckeT D τ₀ hsplit e k 𝔫 v x.2.1
  have hT_comm : ∀ v₁ v₂ : HeightOneSpectrum (𝓞 F), Commute (T_op v₁) (T_op v₂) := fun v₁ v₂ ↦ by
    ext x z g; exact congrFun (congrFun (heckeT_comm_on_ModularFormsChar (k := (k : ℤ))
      (primeIdeal0_isPrime v₁) (primeIdeal0_isPrime v₂) x.2.1) z) g
  have hT'_comm : ∀ v₁ v₂ : New.FinPlace F, Commute (T'_op v₁) (T'_op v₂) := fun v₁ v₂ ↦ by
    by_cases h12 : v₁ = v₂; · subst h12; rfl
    · ext x z g idx; change (T'_op v₁ (T'_op v₂ x)).1 z g idx = (T'_op v₂ (T'_op v₁ x)).1 z g idx
      rw [hT'_eq v₁ _, hT'_eq v₂ x, hT'_eq v₂ _, hT'_eq v₁ x]
      exact congrFun (congrFun (congrFun (indefQuatHeckeT_comm D τ₀ h12 (e.localSplit v₁) (e.localSplit v₂) K
        hK1_open hK1_cpt (isLocalProductAt_K1Quat D e 𝔫 v₁) (isLocalProductAt_K1Quat D e 𝔫 v₂) x.2.1.2.1) z) g) idx
  let B : Module.End ℂ V := T_op v₀; let B' : Module.End ℂ V' := T'_op v₀; let i₀ : I := ⟨v₀, Or.inr hv₀⟩
  let A (i : I) : Module.End ℂ V := if i.1 = v₀ then B ^ 2 else T_op i.1
  let A' (i : I) : Module.End ℂ V' := if i.1 = v₀ then B' ^ 2 else T'_op i.1
  have hA : ∀ i j : I, Commute (A i) (A j) := fun i j ↦ by
    dsimp only [A]; split_ifs <;> [rfl; exact (hT_comm v₀ j.1).pow_left 2; exact (hT_comm i.1 v₀).pow_right 2; exact hT_comm i.1 j.1]
  have hA' : ∀ i j : I, Commute (A' i) (A' j) := fun i j ↦ by
    dsimp only [A']; split_ifs <;> [rfl; exact (hT'_comm v₀ j.1).pow_left 2; exact (hT'_comm i.1 v₀).pow_right 2; exact hT'_comm i.1 j.1]
  have hBA : ∀ i : I, Commute B (A i) := fun i ↦ by dsimp only [A]; split_ifs <;> [exact (Commute.refl B).pow_right 2; exact hT_comm v₀ i.1]
  have hBA' : ∀ i : I, Commute B' (A' i) := fun i ↦ by dsimp only [A']; split_ifs <;> [exact (Commute.refl B').pow_right 2; exact hT'_comm v₀ i.1]
  let μ : ℂ := ι (α v₀); have hμ : μ ≠ 0 := ((hα_unit v₀ hv₀).map ι).ne_zero
  let θ (i : I) : ℂ := if i.1 = v₀ then μ ^ 2 else if _ : ¬ i.1.asIdeal ∣ 𝔫.1 then ι (a i.1) else ι (α i.1)
  have h_tr : ∀ L : List I, LinearMap.trace ℂ V (B * (L.map A).prod) = LinearMap.trace ℂ V' (B' * (L.map A').prod) := by
    let φ_A (i : I) := if i.1 = v₀ then gl2Conv (K1 𝔫) (φ_hk v₀) (φ_hk v₀) else φ_hk i.1
    have hφ_A_test (i : I) : IsGL2TestFn (K1 𝔫) (φ_A i) := by
      dsimp only [φ_A]; split_ifs <;> [exact isGL2TestFn_gl2Conv (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _); exact isGL2TestFn_heckeTestFn _ _ _]
    have hφ_A_even (i : I) : SupportedOnEvenDet v₀ (φ_A i) := by
      dsimp only [φ_A]; split_ifs with hi
      · intro g hg; by_contra hnone; apply hg
        have hzero (q : GL (Fin 2) (New.𝔸f F) ⧸ K1 𝔫) : φ_hk v₀ q.out * φ_hk v₀ (q.out⁻¹ * g) = 0 := by
          by_contra hq; simp only [mul_eq_zero, not_or] at hq
          have hadd : HasEvenDetOrd v₀ (q.out * (q.out⁻¹ * g)) := by
            rw [HasEvenDetOrd, detOrdAt_mul]
            exact (supportedOnOddDet_heckeTestFn_self (k : ℤ) 𝔫 (primeIdeal0 v₀) v₀.isPrime _ hq.1).add_odd
              (supportedOnOddDet_heckeTestFn_self (k : ℤ) 𝔫 (primeIdeal0 v₀) v₀.isPrime _ hq.2)
          exact hnone (by simpa only [mul_inv_cancel_left] using hadd)
        simp [gl2Conv, hzero]
      · exact supportedOnEvenDet_heckeTestFn_ne (k : ℤ) 𝔫 (primeIdeal0 v₀) (primeIdeal0 i.1)
          v₀.isPrime i.1.isPrime (fun heq ↦ hi (HeightOneSpectrum.ext (congrArg Subtype.val heq)))
    let opV {φ₁} (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) : Module.End ℂ V :=
      (gl2ConvLin (K1 𝔫) hφ₁).restrict (fun _ hx ↦ gl2ConvOp_mem_cuspFormsChar hφ₁ hx)
    let opV' {φ₁} (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) : Module.End ℂ V' :=
      (indefConvLin D τ₀ (QuatWeight.parallel k) K (isQuatTestFn_pullback D e k 𝔫 hφ₁)).restrict
        (fun _ hx ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e hφ₁ hx)
    have hstep : ∀ (L : List I) (φ₀ : GL (Fin 2) (New.𝔸f F) → ℂ) (hφ₀ : IsGL2TestFn (K1 𝔫) φ₀),
        SupportedOnOddDet v₀ φ₀ → ∃ (φ₁ : GL (Fin 2) (New.𝔸f F) → ℂ) (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁),
          SupportedOnOddDet v₀ φ₁ ∧ opV hφ₁ = opV hφ₀ * (L.map A).prod ∧ opV' hφ₁ = opV' hφ₀ * (L.map A').prod := by
      intro L; induction L with
      | nil => intro φ₀ hφ₀ hodd₀; exact ⟨φ₀, hφ₀, hodd₀, by simp, by simp⟩
      | cons i L ih =>
        intro φ₀ hφ₀ hodd₀; let ψ₀ := gl2Conv (K1 𝔫) φ₀ (φ_A i); have hψ₀ := isGL2TestFn_gl2Conv hφ₀ (hφ_A_test i)
        have hop_V : opV hψ₀ = opV hφ₀ * A i := by
          ext x z g; change gl2ConvOp (K1 𝔫) ψ₀ x.1 z g = gl2ConvOp (K1 𝔫) φ₀ (A i x).1 z g
          rw [gl2ConvOp_gl2Conv_eq hφ₀ (hφ_A_test i) (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2]; congr 2; dsimp only [φ_A, A]; split_ifs
          · rw [pow_two, mul_apply_eq_comp,
              gl2ConvOp_gl2Conv_eq (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _) (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2,
              gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2,
              gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ (heckeT_mem_CuspFormsChar x.2)).1.1.1.2]; rfl
          · exact gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2
        have hop_V' : opV' hψ₀ = opV' hφ₀ * A' i := by
          ext x z g idx; change indefConvOp D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k ψ₀) x.1 z g idx =
            indefConvOp D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ₀) (A' i x).1 z g idx
          rw [indefConvOp_pullback_gl2Conv_eq D τ₀ hsplit e k 𝔫 hφ₀ (hφ_A_test i) x.2.1]; congr 3; dsimp only [φ_A, A']; split_ifs
          · rw [pow_two, mul_apply_eq_comp, indefConvOp_pullback_gl2Conv_eq D τ₀ hsplit e k 𝔫
              (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _) x.2.1]; rfl
          · rfl
        obtain ⟨φ₁, hφ₁, hodd₁, h1, h2⟩ := ih ψ₀ hψ₀ (supportedOnOddDet_gl2Conv_odd_even v₀ (K1 𝔫) hodd₀ (hφ_A_even i))
        exact ⟨φ₁, hφ₁, hodd₁, by rw [h1, hop_V, List.map_cons, List.prod_cons, mul_assoc],
          by rw [h2, hop_V', List.map_cons, List.prod_cons, mul_assoc]⟩
    intro L; obtain ⟨φ₁, hφ₁, hodd₁, hV_eq, hV'_eq⟩ := hstep L (φ_hk v₀) (isGL2TestFn_heckeTestFn _ _ _)
      (supportedOnOddDet_heckeTestFn_self _ _ _ v₀.isPrime)
    have hB_eq : opV (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v₀) = B := by
      ext x z g; exact congrFun (congrFun (gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2) z) g
    rw [← hB_eq, ← hV_eq, show B' = opV' (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v₀) from rfl, ← hV'_eq]
    exact trace_cuspFormsChar_eq_trace_indefQuatFormsChar D τ₀ hsplit hcurve hF e hk3 𝔫 χ v₀ hφ₁ hodd₁
  have h_pos : ∃ v : V, v ≠ 0 ∧ B v = μ • v ∧ ∀ i : I, A i v = θ i • v := by
    refine ⟨⟨f, hf⟩, fun h0 ↦ hf0 (congrArg Subtype.val h0), Subtype.ext (hα v₀ hv₀), fun i ↦ Subtype.ext ?_⟩
    dsimp only [A, θ]; by_cases hi : i.1 = v₀
    · simp only [hi, ↓reduceIte, pow_two, mul_apply_eq_comp]
      change heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) (heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) f) = _
      rw [hα v₀ hv₀, map_smul, hα v₀ hv₀, smul_smul, ← sq]; rfl
    · by_cases hnd : ¬ i.1.asIdeal ∣ 𝔫.1
      · simp only [hi, hnd, ↓reduceIte]; exact ha i.1 hnd
      · simp only [hi, hnd, ↓reduceIte]; exact hα i.1 (i.2.resolve_left hnd)
  have h_no_neg : ∀ v : V, (∀ i : I, A i v = θ i • v) → B v = (-μ) • v → v = 0 := fun v hvA hvB ↦ Subtype.ext <|
    no_neg_heckeU_eigenform_of_ordinary ℓ F k hk3 𝔫 hℓ O' ι hι ψ f hf hf0 a α ha v₀ hv₀ (hα v₀ hv₀) (hα_unit v₀ hv₀)
      v.1 v.2 (fun w hnd ↦ by
        simpa [A, θ, T_op, show w ≠ v₀ from fun heq ↦ hnd (heq ▸ hℓ v₀ hv₀), hnd] using congrArg Subtype.val (hvA ⟨w, Or.inl hnd⟩))
      (congrArg Subtype.val hvB)
  obtain ⟨f_D, hfD_ne, hfD_B, hfD_A⟩ := exists_joint_eigenvector_of_signed_trace_eq hA hA' hBA hBA' θ μ hμ i₀
    (by simp [A, i₀]) (by simp [A', i₀]) (by simp [θ, i₀]) h_tr h_pos h_no_neg
  refine ⟨D, hsplit, 𝒪, e.localSplit, K, f_D.1, hcurve, hEich, hK1_exact, hK1_open, f_D.2.1,
    fun h0 ↦ hfD_ne (Subtype.ext h0), fun v hnd ↦ ?_, fun v hv ↦ ?_, fun 𝔞 x hcop hfrac hone z ↦ ?_⟩
  · have hne : v ≠ v₀ := fun heq ↦ hnd (heq ▸ hℓ v₀ hv₀)
    have h1 := congrArg Subtype.val (hfD_A ⟨v, Or.inl hnd⟩); dsimp only [A', θ] at h1; simp [hne, hnd] at h1; rw [← hT'_eq v f_D, h1]
  · by_cases heq : v = v₀
    · subst heq; rw [← hT'_eq v₀ f_D]; exact congrArg Subtype.val hfD_B
    · have h1 := congrArg Subtype.val (hfD_A ⟨v, Or.inr hv⟩); dsimp only [A', θ] at h1; simp [heq, hℓ v hv] at h1; rw [← hT'_eq v f_D, h1]
  · rw [indefQuatFormsChar_centralChar D τ₀ hsplit e (by omega : 2 ≤ k) f_D.2 𝔞 x hcop hfrac hone z, charOnIdeal_map]

end Lib.HilbertGalois
