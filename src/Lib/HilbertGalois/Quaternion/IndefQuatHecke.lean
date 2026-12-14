module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Hecke & convolution operators on indefinite Shimura-curve quaternionic forms

Proves preservation of `IndefQuatForms` and `IndefQuatFormsChar`
under `indefConvOp`, matches `pullbackQuatTestFn (heckeTestFn ...)` with `indefQuatHeckeT`, proves
commutativity of `indefQuatHeckeT`, and extracts the central-character scaling formula.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields DoubleCoset
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Convolution with any `K`-bi-invariant test function preserves `IndefQuatForms D τ₀ hsplit w K`. -/
theorem indefConvOp_mem_indefQuatForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
    indefConvOp D τ₀ w K φ f ∈ IndefQuatForms D τ₀ hsplit w K := by
  have hfin (z : UpperHalfPlane) (g : D.QuatAdelic) :
      indefConvOp D τ₀ w K φ f z g = ∑ q ∈ hφ.2.2.toFinset, φ q.out • f z (g * q.out) :=
    tsum_eq_sum fun q hq ↦ by
      simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
  refine ⟨fun γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g i ↦ ?_⟩
  · simp only [indefSlash, hfin, Finset.smul_sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_comm]
    congr 1
    simpa [indefSlash, mul_assoc] using hf.1 γ hγ (g * q.out) z
  · simp only [indefConvOp]
    refine (tsum_congr fun q : D.QuatAdelic ⧸ K ↦ ?_).trans
      (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K))
        (fun q : D.QuatAdelic ⧸ K ↦ φ q.out • f z (g * q.out)))
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (u * q.out)
    have hmk : (QuotientGroup.mk (s := K) (u * q.out) : D.QuatAdelic ⧸ K) =
        (⟨u, hu⟩ : K) • q := by
      change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := K) q.out : D.QuatAdelic ⧸ K) = _
      rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K) q).out : D.QuatAdelic) = u * q.out * k₀ := by
      simpa [MulAction.toPerm_apply, hmk] using hk₀
    rw [hout, hφ.2.1 k₀ k₀.2, hφ.1 u hu,
      show g * (u * q.out * k₀) = (g * u * q.out) * k₀ by group, hf.2.1 k₀ k₀.2]
  · have heq : (fun z : ℂ ↦ indefConvOp D τ₀ w K φ f (UpperHalfPlane.ofComplex z) g i) =
        fun z : ℂ ↦ ∑ q ∈ hφ.2.2.toFinset, φ q.out * f (UpperHalfPlane.ofComplex z) (g * q.out) i := by
      ext z; simp [hfin, Finset.sum_apply]
    rw [heq]
    exact DifferentiableOn.fun_sum fun q _ ↦ (hf.2.2 (g * q.out) i).const_smul (φ q.out)

/-- Pullback convolution preserves the `ψ`-isotypic subspace `IndefQuatFormsChar`. -/
theorem indefConvOp_pullback_mem_indefQuatFormsChar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (e : AdelicSplitIso D)
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) :
    indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ) f ∈
      IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ := by
  have htest := isQuatTestFn_pullback D e k 𝔫 hφ
  refine ⟨indefConvOp_mem_indefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫) htest hf.1,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have hfa := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfa ⊢
  let z := e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞))
  have hz_comm (q : D.QuatAdelic) : q * z = z * q := e.toMulEquiv.injective <| by
    simp only [map_mul, MulEquiv.apply_symm_apply, z]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, mul_comm]
  have hcomm : indefRightTranslate D τ₀ (QuatWeight.parallel k) z
        (indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ) f) =
      indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ)
        (indefRightTranslate D τ₀ (QuatWeight.parallel k) z f) := by
    ext u g idx
    simp only [indefRightTranslate, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
      indefConvOp]
    simp_rw [fun q : D.QuatAdelic ⧸ D.K1Quat e 𝔫 ↦ show (g * z) * q.out = (g * q.out) * z by
      rw [mul_assoc, ← hz_comm, ← mul_assoc]]
  change indefRightTranslate D τ₀ (QuatWeight.parallel k) z _ = _
  rw [hcomm, hfa]
  exact (indefConvLin D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) htest).map_smul _ f

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_eq {D : QuatAlg F} (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) v = _; simp)

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_of_ne {D : QuatAlg F} {v w : New.FinPlace F} (h : w ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) w = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] in
private lemma finIdeleNorm_adelicNrd_K1Quat {D : QuatAlg F} {e : AdelicSplitIso D}
    {𝔫 : (Ideal (𝓞 F))⁰} {u : D.QuatAdelic} (hu : u ∈ D.K1Quat e 𝔫) :
    finIdeleNorm (D.adelicNrd u) = 1 := by
  have hdet : D.adelicNrd u ∈ integralUnits (𝓞 F) F := by
    rw [← e.map_nrd, ← det_K1 𝔫]
    exact Subgroup.mem_map_of_mem _ hu
  rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hdet
  simp [finIdeleNorm, hdet]

/-- On `IndefQuatForms`, convolution by the pullback of `heckeTestFn` equals `indefQuatHeckeT`. -/
theorem indefConvOp_pullback_heckeTestFn_eq_indefQuatHeckeT (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (v : New.FinPlace F) {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    indefConvOp D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
        (pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v))) f =
      indefQuatHeckeT D v (e.localSplit v) (D.K1Quat e 𝔫) f := by
  classical
  let KD := D.K1Quat e 𝔫
  let g₀ := D.diagAtPlace v (e.localSplit v) (New.uniformizer v) 1
  let y := e.toMulEquiv g₀
  let ϖ₁ := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 v))
  let g₁ := diagGL ϖ₁ 1
  have hy_eq_v : Matrix.GeneralLinearGroup.map (New.evalAt v) y =
      TauCeti.diagGL ![New.uniformizer v, 1] := by
    have hev : D.evalAt v g₀ =
        Units.map (e.localSplit v).symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v, 1]) := by
      simpa [g₀, QuatAlg.diagAtPlace] using evalAt_singleQuatUnit_eq v _
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    have hij := congrArg (fun M : GL (Fin 2) (New.LocField v) ↦
      (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) (e.map_evalAt v g₀)
    rw [hev] at hij
    simpa [y, Matrix.diagonal_apply] using hij
  have hy_ne_v {w : New.FinPlace F} (hw : w ≠ v) :
      Matrix.GeneralLinearGroup.map (New.evalAt w) y = 1 := by
    have hev : D.evalAt w g₀ = 1 := by
      simpa [g₀, QuatAlg.diagAtPlace] using evalAt_singleQuatUnit_of_ne hw _
    have h := e.map_evalAt w g₀
    rwa [hev, map_one] at h
  have hdet_w (w : New.FinPlace F) : (y.det : 𝔸ᶠ[𝓞 F, F]) w =
      ((Matrix.GeneralLinearGroup.map (New.evalAt w) y).det : New.LocField w) := by
    change New.evalAt w (Matrix.det (y : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) = _; rw [RingHom.map_det]; rfl
  have hdet_v : (y.det : 𝔸ᶠ[𝓞 F, F]) v = (New.uniformizer v : New.LocField v) := by
    rw [hdet_w, hy_eq_v]; simp
  have hdet_ne {w : New.FinPlace F} (hw : w ≠ v) : (y.det : 𝔸ᶠ[𝓞 F, F]) w = 1 := by
    rw [hdet_w, hy_ne_v hw, map_one, Units.val_one]
  have hy_diag : y = diagGL y.det 1 := by
    refine Units.ext (Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun w ↦ ?_)
    change ((Matrix.GeneralLinearGroup.map (New.evalAt w) y : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j) =
      ((Matrix.GeneralLinearGroup.map (New.evalAt w) (diagGL y.det 1) :
        Matrix (Fin 2) (Fin 2) (New.LocField w)) i j)
    by_cases hw : w = v
    · subst hw; rw [hy_eq_v]; fin_cases i <;> fin_cases j <;> simp [diagGL]
      exact (New.evalAt_apply w (y.det : 𝔸ᶠ[𝓞 F, F]) ▸ hdet_v).symm
    · rw [hy_ne_v hw]; fin_cases i <;> fin_cases j <;> simp [diagGL]
      exact (New.evalAt_apply w (y.det : 𝔸ᶠ[𝓞 F, F]) ▸ hdet_ne hw).symm
  have hy_frac : toFractionalIdeal y.det = FractionalIdeal.mk0 F (primeIdeal0 v) := by
    have hord (w : HeightOneSpectrum (𝓞 F)) : adicOrd y.det w = adicOrd ϖ₁ w := by
      rw [← count_coe_toFractionalIdeal ϖ₁ w, toFractionalIdeal_idealIdele, FractionalIdeal.coe_mk0,
        adicOrd_def]
      by_cases hw : w = v
      · subst hw; rw [hdet_v, New.v_uniformizer, WithZero.log_exp, neg_neg, primeIdeal0_val,
          FractionalIdeal.count_self]
      · rw [hdet_ne hw, map_one, WithZero.log_one, neg_zero]
        exact ((FractionalIdeal.count_coeIdeal_eq_zero_iff
          (nonZeroDivisors.ne_zero (primeIdeal0 v).2)).mpr fun hdvd ↦ hw <|
          HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm).symm
    rw [toFractionalIdeal_apply]; simp_rw [hord]; rw [← toFractionalIdeal_apply, toFractionalIdeal_idealIdele]
  have hu0 : y.det⁻¹ * ϖ₁ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_frac,
      toFractionalIdeal_idealIdele, inv_mul_cancel]
  have hg1_eq : g₁ = y * diagGL (y.det⁻¹ * ϖ₁) 1 := by
    have hmul (a b : (New.𝔸f F)ˣ) : diagGL a 1 * diagGL b 1 = diagGL (a * b) 1 := by
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
    calc g₁ = diagGL (y.det * (y.det⁻¹ * ϖ₁)) 1 := by simp [g₁, mul_inv_cancel_left]
      _ = diagGL y.det 1 * diagGL (y.det⁻¹ * ϖ₁) 1 := (hmul y.det (y.det⁻¹ * ϖ₁)).symm
      _ = y * diagGL (y.det⁻¹ * ϖ₁) 1 := by rw [← hy_diag]
  have hdc_eq : doubleCoset g₁ (K1 𝔫 : Set _) (K1 𝔫) = doubleCoset y (K1 𝔫 : Set _) (K1 𝔫) :=
    doubleCoset_eq_of_mem <| mem_doubleCoset.mpr
      ⟨1, (K1 𝔫).one_mem, diagGL (y.det⁻¹ * ϖ₁) 1,
        diagGL_mem_K1_of_mem_integralUnits 𝔫 hu0, by simp [hg1_eq]⟩
  have hpull_eq (x : D.QuatAdelic) :
      pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)) x =
        if x ∈ doubleCoset g₀ (KD : Set D.QuatAdelic) KD then 1 else 0 := by
    have hmem_iff : e.toMulEquiv x ∈ doubleCoset g₁ (K1 𝔫 : Set _) (K1 𝔫) ↔
        x ∈ doubleCoset g₀ (KD : Set D.QuatAdelic) KD := by
      rw [hdc_eq]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨u₁, hu₁, u₂, hu₂, h⟩ := mem_doubleCoset.mp hx
        refine mem_doubleCoset.mpr ⟨e.toMulEquiv.symm u₁, by simpa [KD, QuatAlg.K1Quat] using hu₁,
          e.toMulEquiv.symm u₂, by simpa [KD, QuatAlg.K1Quat] using hu₂,
          e.toMulEquiv.injective (by simpa [y] using h)⟩
      · obtain ⟨u₁, hu₁, u₂, hu₂, h⟩ := mem_doubleCoset.mp hx
        exact mem_doubleCoset.mpr ⟨e.toMulEquiv u₁, hu₁, e.toMulEquiv u₂, hu₂, by
          simp only [← map_mul, y]; exact congrArg e.toMulEquiv h⟩
    dsimp only [pullbackQuatTestFn, heckeTestFn]; rw [hmem_iff]
    split_ifs with hx
    · obtain ⟨u₁, hu₁, u₂, hu₂, h⟩ := mem_doubleCoset.mp hx
      have hnrd_x : finIdeleNorm (D.adelicNrd x) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
        rw [h, map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul,
          finIdeleNorm_adelicNrd_K1Quat hu₁, finIdeleNorm_adelicNrd_K1Quat hu₂,
          one_mul, mul_one, ← e.map_nrd, finIdeleNorm, show e.toMulEquiv g₀ = y from rfl,
          hy_frac, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]; rfl
      have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
      rw [hnrd_x, heckeNormFactor, primeIdeal0_val, ← Complex.ofReal_mul, Real.inv_rpow hpos.le,
        ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
      have hexp : -(((k : ℝ) - 2) / 2) + (((k : ℤ) : ℝ) / 2 - 1) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero, Complex.ofReal_one]
    · simp
  have : ∀ w : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ w.asIdeal) := fun w ↦
    Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have hopen : IsOpen (KD : Set D.QuatAdelic) :=
    (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage
      e.isHomeomorph.continuous
  have hcpt : IsCompact (KD : Set D.QuatAdelic) :=
    e.isHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_level1 F 𝔫.1)
  have : Finite (DecompQuotient KD KD g₀) := finite_decompQuotient_quat hopen hcpt g₀
  let : Fintype (DecompQuotient KD KD g₀) := Fintype.ofFinite _
  let ι : DecompQuotient KD KD g₀ → D.QuatAdelic ⧸ KD := fun w ↦
    QuotientGroup.mk ((w.out : D.QuatAdelic) * g₀)
  let S : Finset (D.QuatAdelic ⧸ KD) := Finset.univ.image ι
  have hι_mem (w : DecompQuotient KD KD g₀) :
      (ι w).out ∈ doubleCoset g₀ (KD : Set D.QuatAdelic) KD := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD ((w.out : D.QuatAdelic) * g₀)
    exact mem_doubleCoset.mpr ⟨w.out, w.out.2, u, u.2, hu⟩
  have hS_zero (q : D.QuatAdelic ⧸ KD) (hq : q ∉ S) :
      q.out ∉ doubleCoset g₀ (KD : Set D.QuatAdelic) KD := by
    intro hmem
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := mem_doubleCoset.mp hmem
    let w : DecompQuotient KD KD g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • KD).subgroupOf KD) ⟨k₁, hk₁⟩
    have hn' : g₀⁻¹ * (n : D.QuatAdelic) * g₀ ∈ KD := conj_mem_of_stabilizer g₀ n
    have hout : (w.out : D.QuatAdelic) = k₁ * n := by
      simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq_eq : ι w = q := by
      rw [← QuotientGroup.out_eq' q]; refine QuotientGroup.eq.mpr ?_
      rw [hout, heq, show (k₁ * (n : D.QuatAdelic) * g₀)⁻¹ * (k₁ * g₀ * k₂) =
        (g₀⁻¹ * (n : D.QuatAdelic) * g₀)⁻¹ * k₂ by group]
      exact KD.mul_mem (KD.inv_mem hn') hk₂
    exact hq (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hq_eq⟩)
  ext z g idx
  change (∑' q : D.QuatAdelic ⧸ KD,
      pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)) q.out • f z (g * q.out)) idx =
    ((∑ᶠ w : DecompQuotient KD KD g₀, quatRightTranslate ((w.out : D.QuatAdelic) * g₀)) (f z)) g idx
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp_rw [hpull_eq]
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [hS_zero q hq], Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_image fun _ _ _ _ h ↦ mk_out_mul_injective KD KD g₀ h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_mem : Quotient.out (QuotientGroup.mk (s := KD) ((w.out : D.QuatAdelic) * g₀)) ∈
      doubleCoset g₀ (KD : Set D.QuatAdelic) KD := hι_mem w
  simp only [hw_mem, ↓reduceIte, one_mul]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD ((w.out : D.QuatAdelic) * g₀)
  have hu' : (ι w).out = (w.out : D.QuatAdelic) * g₀ * u := hu
  rw [hu', ← mul_assoc, hf.2.1 u u.2 z]; rfl

/-- `indefQuatHeckeT` operators at distinct finite places commute on `K`-invariant forms. -/
theorem indefQuatHeckeT_comm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {v₁ v₂ : New.FinPlace F} (hne : v₁ ≠ v₂)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (φ₂ : D.atFinPlace v₂ ≃ₐ[New.LocField v₂] Matrix (Fin 2) (Fin 2) (New.LocField v₂))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hp₁ : IsLocalProductAt D K v₁) (hp₂ : IsLocalProductAt D K v₂)
    {w : QuatWeight F} {f : IndefQuatFn D τ₀ w}
    (hf : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f z (g * u) = f z g) :
    indefQuatHeckeT D v₁ φ₁ K (indefQuatHeckeT D v₂ φ₂ K f) =
      indefQuatHeckeT D v₂ φ₂ K (indefQuatHeckeT D v₁ φ₁ K f) := by
  let _ := ‹NumberField.IsTotallyReal F›
  ext z g idx
  exact congrFun (congrFun (quatHeckeT_comm D hne φ₁ φ₂ K hopen hcpt hp₁ hp₂
    (fun u hu x ↦ hf u hu z x)) g) idx

/-- Exact central-character transformation formula for `f ∈ IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ`:
the indefinite (Shimura-curve) analogue, pointwise in `z : ℍ`, of the central-character clause of
`QuaternionJLProp.shimizu_bergman_jl_even`. -/
theorem indefQuatFormsChar_centralChar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : IndefQuatFn D τ₀ (QuatWeight.parallel k)}
    (hf : f ∈ IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ)
    (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ)
    (hcop : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1)
    (hfrac : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞)
    (hone : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1)
    (z : UpperHalfPlane) :
    quatRightTranslate (D.scalarAdelic x) (f z) =
      (charOnIdeal ψ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f z := by
  have ha_mem : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    Modulus.mem_integralIdealsPrimeTo.mpr <| Modulus.isCoprimeTo_iff.mpr
      ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2,
       fun v hv ↦ hcop v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp hv)⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support ⟨𝔞.1, ha_mem⟩
  have h𝔞'_coe : (𝔞' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = FractionalIdeal.mk0 F 𝔞 := Units.ext <| by
    simp [𝔞']
  let y := primeToIdele 𝔫 𝔞'
  have hy_frac : toFractionalIdeal y = FractionalIdeal.mk0 F 𝔞 :=
    (toFractionalIdeal_primeToIdele 𝔫 𝔞').trans h𝔞'_coe
  have hu : y⁻¹ * x ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_frac, hfrac, inv_mul_cancel]
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v
    rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Units.val_mul, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.mul_apply, coe_units_inv_apply, FiniteAdeleRing.one_apply]
      rw [primeToIdele_apply_eq_one 𝔫 𝔞' hv, hone v hv, inv_one, one_mul, sub_self, mul_zero]
      exact zero_mem _
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
        rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
        (mem_integralAdeles.mp (Subtype.prop _) v)
  have hK1 : e.toMulEquiv.symm (scalarGL (y⁻¹ * x)) ∈ D.K1Quat e 𝔫 := by
    simpa [QuatAlg.K1Quat] using scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem
  have he_scalar : e.toMulEquiv (D.scalarAdelic x) = scalarGL x := by
    refine Units.ext (Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_)
    have hmap := congrArg (fun M : GL (Fin 2) (New.LocField v) ↦
      (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) (e.map_evalAt v (D.scalarAdelic x))
    have hloc : (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v) =
        algebraMap (New.LocField v) (D.atFinPlace v) (New.evalAt v (x : New.𝔸f F)) :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    change (Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.scalarAdelic x)) :
        Matrix (Fin 2) (Fin 2) (New.LocField v)) i j =
      (Matrix.GeneralLinearGroup.map (New.evalAt v) (scalarGL x) :
        Matrix (Fin 2) (Fin 2) (New.LocField v)) i j
    rw [hmap]
    change ((e.localSplit v) (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v)) i j = _
    rw [hloc, (e.localSplit v).commutes]
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, scalarGL]
  have hmul_eq : D.scalarAdelic x =
      e.toMulEquiv.symm (scalarGL y) * e.toMulEquiv.symm (scalarGL (y⁻¹ * x)) := by
    apply e.toMulEquiv.injective
    simp only [map_mul, MulEquiv.apply_symm_apply, he_scalar, map_inv, mul_inv_cancel_left]
  have hfa := (Submodule.mem_iInf _).1 hf.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfa
  have hfaz := congrFun hfa z
  change quatRightTranslate (e.toMulEquiv.symm (scalarGL y)) (f z) =
    ((((finIdeleNorm y) ^ (2 - (k : ℤ)) : ℝ) : ℂ) *
      (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞') : ℂ)) • f z at hfaz
  have hnorm_y : finIdeleNorm y = (Ideal.absNorm 𝔞.1 : ℝ)⁻¹ := by
    simp [finIdeleNorm, hy_frac, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  have hpow_y : (((finIdeleNorm y) ^ (2 - (k : ℤ)) : ℝ) : ℂ) = (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2) := by
    rw [hnorm_y, show (2 : ℤ) - (k : ℤ) = -((k - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      inv_pow, inv_inv]
    push_cast; rfl
  have hchar : (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞') : ℂ) = charOnIdeal ψ 𝔞.1 := by
    simp only [charOnIdeal, ha_mem, ↓reduceDIte]
    rw [idealClass_apply]
  have htrans : quatRightTranslate (D.scalarAdelic x) (f z) =
      quatRightTranslate (e.toMulEquiv.symm (scalarGL y)) (f z) := by
    ext g
    dsimp [quatRightTranslate]
    rw [hmul_eq, ← mul_assoc, hf.1.2.1 _ hK1 z]
  rw [htrans, hfaz, hpow_y, hchar, mul_comm]

end Lib.HilbertGalois
