module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.AdelicSplitting
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Hecke test-function convolution correspondence between `GL₂` and definite `Dˣ`

Proves that `heckeTestFn` is a `K₁(𝔫)`-bi-invariant test function acting on `GL₂` as `heckeT`/`heckeU`
and (via `pullbackQuatTestFn`) on definite quaternionic forms as `quatHeckeT`/`quatHeckeU`, records
multiplicativity of convolution actions, and extracts the central-character formula for
`DefiniteQuatFormsChar`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma K1_open_compact (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) ∧ IsCompact (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) := fun v ↦
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact ⟨isOpen_level1 F h𝔫0, isCompact_level1 F 𝔫.1⟩

private lemma mem_dc_mul_left {G : Type*} [Group G] {K : Subgroup G} {x u g : G} (hu : u ∈ K) :
    u * g ∈ DoubleCoset.doubleCoset x (K : Set G) K ↔ g ∈ DoubleCoset.doubleCoset x (K : Set G) K :=
  ⟨fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp h
    DoubleCoset.mem_doubleCoset.mpr ⟨u⁻¹ * k₁, K.mul_mem (K.inv_mem hu) hk₁, k₂, hk₂, by
      calc g = u⁻¹ * (u * g) := by group
        _ = u⁻¹ * k₁ * x * k₂ := by rw [he]; group⟩,
   fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp h
    DoubleCoset.mem_doubleCoset.mpr ⟨u * k₁, K.mul_mem hu hk₁, k₂, hk₂, by rw [he]; group⟩⟩

private lemma mem_dc_mul_right {G : Type*} [Group G] {K : Subgroup G} {x u g : G} (hu : u ∈ K) :
    g * u ∈ DoubleCoset.doubleCoset x (K : Set G) K ↔ g ∈ DoubleCoset.doubleCoset x (K : Set G) K :=
  ⟨fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp h
    DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * u⁻¹, K.mul_mem hk₂ (K.inv_mem hu), by
      calc g = (g * u) * u⁻¹ := by group
        _ = k₁ * x * (k₂ * u⁻¹) := by rw [he]; group⟩,
   fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp h
    DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * u, K.mul_mem hk₂ hu, by rw [he]; group⟩⟩

open scoped Pointwise in
private lemma exists_decomp_of_mem_dc {G : Type*} [Group G] (K : Subgroup G) {g₀ x : G}
    (hx : x ∈ DoubleCoset.doubleCoset g₀ (K : Set G) K) :
    ∃ w : DoubleCoset.DecompQuotient K K g₀,
      (QuotientGroup.mk ((w.out : G) * g₀) : G ⧸ K) = QuotientGroup.mk x := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  let w : DoubleCoset.DecompQuotient K K g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • K).subgroupOf K) ⟨k₁, hk₁⟩
  have hn' : g₀⁻¹ * (n : G) * g₀ ∈ K := DoubleCoset.conj_mem_of_stabilizer g₀ n
  have hout : (w.out : G) = k₁ * n := by simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn
  refine ⟨w, QuotientGroup.eq.mpr ?_⟩
  rw [hout, show (k₁ * (n : G) * g₀)⁻¹ * (k₁ * g₀ * k₂) = (g₀⁻¹ * (n : G) * g₀)⁻¹ * k₂ by group]
  exact K.mul_mem (K.inv_mem hn') hk₂

/-- `heckeTestFn k 𝔫 (primeIdeal0 v)` is a `K₁(𝔫)`-bi-invariant test function. -/
theorem isGL2TestFn_heckeTestFn (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    IsGL2TestFn (K1 𝔫) (heckeTestFn k 𝔫 (primeIdeal0 v)) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let g₀ := diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 v))) 1
  refine ⟨fun u hu g ↦ by simp only [heckeTestFn]; rw [mem_dc_mul_left hu],
    fun u hu g ↦ by simp only [heckeTestFn]; rw [mem_dc_mul_right hu], ?_⟩
  obtain ⟨hopen, hcpt⟩ := K1_open_compact 𝔫
  have : DiscreteTopology (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) := QuotientGroup.discreteTopology hopen
  have hdc : IsCompact (DoubleCoset.doubleCoset g₀ (K1 𝔫 : Set _) (K1 𝔫)) :=
    (hcpt.mul isCompact_singleton).mul hcpt
  refine ((hdc.image QuotientGroup.continuous_mk).finite_of_discrete).subset fun q hq ↦ ?_
  exact ⟨q.out, by_contra fun hnot ↦ hq (by simp [heckeTestFn, g₀, hnot]), QuotientGroup.out_eq' q⟩

/-- On `K₁(𝔫)`-invariant functions, convolution by `heckeTestFn k 𝔫 (primeIdeal0 v)` equals
`heckeT k 𝔫 (primeIdeal0 v)` (and hence `heckeU` when `v ∣ 𝔫`). -/
theorem gl2ConvOp_heckeTestFn_eq_heckeT (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (v : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    gl2ConvOp (K1 𝔫) (heckeTestFn k 𝔫 (primeIdeal0 v)) f =
      heckeT k 𝔫 (primeIdeal0 v) f := by
  classical
  let K := K1 𝔫; let g₀ := diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 v))) 1
  have := finite_decompQuotient_K1 𝔫 g₀
  let _ : Fintype (DoubleCoset.DecompQuotient K K g₀) := Fintype.ofFinite _
  let ι : DoubleCoset.DecompQuotient K K g₀ → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K :=
    fun w ↦ QuotientGroup.mk ((w.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀)
  ext z g
  rw [gl2ConvOp, tsum_eq_sum (s := Finset.univ.image ι) fun q hq ↦ ?_]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ DoubleCoset.mk_out_mul_injective K K g₀ h)]
    change _ = (heckeNormFactor k (primeIdeal0 v) • heckeOperator g₀ K f) z g
    simp only [Pi.smul_apply, smul_eq_mul, heckeOperator, finsum_eq_sum_of_fintype,
      LinearMap.sum_apply, Finset.sum_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K ((w.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀)
    have hmem : (ι w).out ∈ DoubleCoset.doubleCoset g₀ (K : Set _) K := by
      change (QuotientGroup.mk ((w.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K).out ∈ _
      rw [hu]; exact DoubleCoset.mem_doubleCoset.mpr ⟨w.out, w.out.2, u, u.2, by group⟩
    have hteq : heckeTestFn k 𝔫 (primeIdeal0 v) (ι w).out = heckeNormFactor k (primeIdeal0 v) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    have hf_eq : f z (g * (ι w).out) = f z (g * ((w.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀)) := by
      change f z (g * (QuotientGroup.mk ((w.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K).out) = _
      rw [hu, ← mul_assoc, mem_invariantSubmodule_iff.mp hf u u.2]
    dsimp only [ι] at hteq hf_eq; rw [hteq, hf_eq]
  · have hnot : q.out ∉ DoubleCoset.doubleCoset g₀ (K : Set _) K := fun hmem ↦ by
      obtain ⟨w, hw⟩ := exists_decomp_of_mem_dc K hmem
      exact hq (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw.trans (QuotientGroup.out_eq' q)⟩)
    rw [show heckeTestFn k 𝔫 (primeIdeal0 v) q.out = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

/-- On `DefiniteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫)`, convolution by the
algebraic-normalized pullback of `heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)` equals `quatHeckeT`
(and hence `quatHeckeU` when `v ∣ ℓ`). -/
theorem quatConvOp_pullback_heckeTestFn_eq_quatHeckeT (D : QuatAlg F) (e : AdelicSplitIso D)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F)
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫)
        (pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v))) f =
      quatHeckeT D v (e.localSplit v) (D.K1Quat e 𝔫) f := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let K := K1 𝔫; let KD := D.K1Quat e 𝔫
  let gD := D.diagAtPlace v (e.localSplit v) (New.uniformizer v) 1
  let g₀ := diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 v))) 1
  let ϖ_val : New.𝔸f F := 1 + New.singleAdele v ((New.uniformizer v : New.LocField v) - 1)
  let ϖ_inv : New.𝔸f F := 1 + New.singleAdele v (((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val - 1)
  have hϖ_mul1 : ϖ_val * ϖ_inv = 1 := FiniteAdeleRing.ext F fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [ϖ_val, ϖ_inv]
    · simp [ϖ_val, ϖ_inv, hw]
  let ϖ : (New.𝔸f F)ˣ := ⟨ϖ_val, ϖ_inv, hϖ_mul1, mul_comm ϖ_val ϖ_inv ▸ hϖ_mul1⟩
  have hϖ_frac : toFractionalIdeal ϖ = FractionalIdeal.mk0 F (primeIdeal0 v) := by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (primeIdeal0 v))
    have ht_ord (w : HeightOneSpectrum (𝓞 F)) : adicOrd t w = adicOrd ϖ w := by
      rw [← count_coe_toFractionalIdeal t w, ht, FractionalIdeal.coe_mk0]
      by_cases hw : w = v
      · subst hw; rw [show (primeIdeal0 w : Ideal (𝓞 F)) = w.asIdeal from rfl, FractionalIdeal.count_self, adicOrd_def]
        rw [show Valued.v ((ϖ : New.𝔸f F) w) = WithZero.exp (-1) by simp [ϖ, ϖ_val], WithZero.log_exp, neg_neg]
      · have hc : FractionalIdeal.count F w ((primeIdeal0 v).1 : FractionalIdeal (𝓞 F)⁰ F) = 0 :=
          (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero (primeIdeal0 v).2)).mpr
            fun hdvd ↦ hw (HeightOneSpectrum.ext ((v.isPrime.isMaximal (nonZeroDivisors.ne_zero (primeIdeal0 v).2)).eq_of_le
              w.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm)
        rw [hc, adicOrd_def, show (ϖ : New.𝔸f F) w = 1 by simp [ϖ, ϖ_val, hw], map_one, WithZero.log_one, neg_zero]
    rw [toFractionalIdeal_apply]; simp_rw [← ht_ord]; rwa [← toFractionalIdeal_apply]
  have he_gD : e.toMulEquiv gD = diagGL ϖ 1 := Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun w ↦ by
    have hmap := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ (M : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j) (e.map_evalAt w gD)
    change (Matrix.GeneralLinearGroup.map (New.evalAt w) (e.toMulEquiv gD) : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j =
      ((diagGL ϖ 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j w
    rw [hmap]
    by_cases hw : w = v
    · subst hw
      have hev : D.evalAt w gD = Units.map (e.localSplit w).symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer w, 1]) :=
        Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele w (_ - 1)) w = _; simp)
          (by change New.singleAdele w _ w = _; simp) (by change New.singleAdele w _ w = _; simp) (by change New.singleAdele w _ w = _; simp)
      rw [hev, show Units.map (e.localSplit w).toMonoidHom (Units.map (e.localSplit w).symm.toMonoidHom
          (TauCeti.diagGL ![New.uniformizer w, 1])) = TauCeti.diagGL ![New.uniformizer w, 1] from Units.ext (by simp)]
      fin_cases i <;> fin_cases j <;> simp [diagGL, ϖ, ϖ_val]
    · have hev : D.evalAt w gD = 1 := Units.ext <| QuaternionAlgebra.ext
        (by change (1 + New.singleAdele v _) w = 1; simp [New.singleAdele_of_ne hw]) (by change New.singleAdele v _ w = 0; simp [New.singleAdele_of_ne hw])
        (by change New.singleAdele v _ w = 0; simp [New.singleAdele_of_ne hw]) (by change New.singleAdele v _ w = 0; simp [New.singleAdele_of_ne hw])
      rw [hev, map_one]; fin_cases i <;> fin_cases j <;> simp [diagGL, ϖ, ϖ_val, hw]
  have hdc_eq : DoubleCoset.doubleCoset (e.toMulEquiv gD) (K : Set _) K =
      DoubleCoset.doubleCoset g₀ (K : Set _) K := by
    refine DoubleCoset.doubleCoset_eq_of_mem ?_
    let u := (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 v)))⁻¹ * ϖ
    have hu : u ∈ integralUnits (𝓞 F) F := by
      rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_idealIdele, hϖ_frac, inv_mul_cancel]
    refine DoubleCoset.mem_doubleCoset.mpr ⟨1, K.one_mem, diagGL u 1, diagGL_mem_K1_of_mem_integralUnits 𝔫 hu, ?_⟩
    rw [he_gD]; ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, diagGL, u]
  have hmem_iff (x : D.QuatAdelic) :
      e.toMulEquiv x ∈ DoubleCoset.doubleCoset g₀ (K : Set _) K ↔ x ∈ DoubleCoset.doubleCoset gD (KD : Set _) KD := by
    rw [← hdc_eq]
    refine ⟨fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨e.toMulEquiv.symm k₁, by simpa [KD, QuatAlg.K1Quat] using hk₁,
        e.toMulEquiv.symm k₂, by simpa [KD, QuatAlg.K1Quat] using hk₂, e.toMulEquiv.injective (by simpa using h)⟩,
      fun h ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
      DoubleCoset.mem_doubleCoset.mpr ⟨e.toMulEquiv k₁, hk₁, e.toMulEquiv k₂, hk₂, by rw [h]; simp⟩⟩
  have hnrd_K {u : D.QuatAdelic} (hu : u ∈ KD) : finIdeleNorm (D.adelicNrd u) = 1 := by
    have hdet : D.adelicNrd u ∈ integralUnits (𝓞 F) F := by rw [← e.map_nrd, ← det_K1 𝔫]; exact Subgroup.mem_map_of_mem _ hu
    rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hdet; simp [finIdeleNorm, hdet]
  have hnrd_gD : finIdeleNorm (D.adelicNrd gD) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [← e.map_nrd, he_gD, show (diagGL ϖ 1).det = ϖ from Units.ext (by simp [diagGL]),
      finIdeleNorm, hϖ_frac, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]; rfl
  have hpull (x : D.QuatAdelic) : pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)) x =
      if x ∈ DoubleCoset.doubleCoset gD (KD : Set _) KD then 1 else 0 := by
    rw [pullbackQuatTestFn, heckeTestFn, hmem_iff]
    split_ifs with hx
    · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      rw [map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul, hnrd_K hk₁, hnrd_K hk₂, one_mul, mul_one, hnrd_gD]
      have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := Nat.cast_pos.mpr v.q_pos
      simp only [heckeNormFactor, primeIdeal0_val]
      rw [← Complex.ofReal_mul, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos,
        show -(((k : ℝ) - 2) / 2) + (((k : ℤ) : ℝ) / 2 - 1) = 0 by push_cast; ring, Real.rpow_zero, Complex.ofReal_one]
    · simp
  obtain ⟨hopen, hcpt⟩ := K1_open_compact 𝔫
  have hcptD : IsCompact (KD : Set D.QuatAdelic) := by
    obtain ⟨_, g, hg₁, hg₂, hg_cont⟩ := isHomeomorph_iff_exists_inverse.mp e.isHomeomorph
    rw [show (KD : Set D.QuatAdelic) = g '' (K : Set _) from Set.ext fun x ↦ ⟨fun hx ↦ ⟨e.toMulEquiv x, hx, hg₁ x⟩,
      fun ⟨y, hy, hx⟩ ↦ by rw [← hx]; change e.toMulEquiv (g y) ∈ K; rwa [hg₂ y]⟩]
    exact hcpt.image hg_cont
  have : Finite (DoubleCoset.DecompQuotient KD KD gD) := finite_decompQuotient_quat (hopen.preimage e.isHomeomorph.continuous) hcptD gD
  let _ : Fintype (DoubleCoset.DecompQuotient KD KD gD) := Fintype.ofFinite _
  let ι : DoubleCoset.DecompQuotient KD KD gD → D.QuatAdelic ⧸ KD := fun w ↦ QuotientGroup.mk ((w.out : D.QuatAdelic) * gD)
  ext g idx; simp only [quatConvOp]
  rw [tsum_eq_sum (s := Finset.univ.image ι) fun q hq ↦ ?_]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ DoubleCoset.mk_out_mul_injective KD KD gD h)]
    simp only [quatHeckeT, quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul KD ((w.out : D.QuatAdelic) * gD)
    have hmem : (ι w).out ∈ DoubleCoset.doubleCoset gD (KD : Set _) KD := by
      change (QuotientGroup.mk ((w.out : D.QuatAdelic) * gD) : D.QuatAdelic ⧸ KD).out ∈ _
      rw [hu]; exact DoubleCoset.mem_doubleCoset.mpr ⟨w.out, w.out.2, u, u.2, by group⟩
    have hpeq : pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)) (ι w).out = 1 := by
      rw [hpull]; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    have hf_eq : f (g * (ι w).out) = f (g * ((w.out : D.QuatAdelic) * gD)) := by
      change f (g * (QuotientGroup.mk ((w.out : D.QuatAdelic) * gD) : D.QuatAdelic ⧸ KD).out) = _; rw [hu, ← mul_assoc, hf.2.2 u u.2]
    dsimp only [ι] at hpeq hf_eq; rw [hpeq, one_smul, hf_eq]
  · have hnot : q.out ∉ DoubleCoset.doubleCoset gD (KD : Set _) KD := fun hmem ↦ by
      obtain ⟨w, hw⟩ := exists_decomp_of_mem_dc KD hmem; exact hq (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw.trans (QuotientGroup.out_eq' q)⟩)
    rw [show pullbackQuatTestFn D e k (heckeTestFn (k : ℤ) 𝔫 (primeIdeal0 v)) q.out = 0 by rw [hpull]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_smul]

/-- Convolution on `GL₂(𝔸_F^f)` acts associatively on `K`-invariant functions. -/
theorem gl2ConvOp_gl2Conv_eq {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ₁ : IsGL2TestFn K φ₁) (hφ₂ : IsGL2TestFn K φ₂)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule K) :
    gl2ConvOp K (gl2Conv K φ₁ φ₂) f = gl2ConvOp K φ₁ (gl2ConvOp K φ₂ f) := by
  classical
  let S₁ := hφ₁.2.2.toFinset; let S₂ := hφ₂.2.2.toFinset
  let U := S₁.biUnion fun p ↦ S₂.image fun r ↦ QuotientGroup.mk (s := K) (p.out * r.out)
  have hinj (p : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) :
      Function.Injective (fun r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ QuotientGroup.mk (s := K) (p.out * r.out)) := fun r₁ r₂ h ↦ by
    simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp h) :
      (QuotientGroup.mk r₁.out : _ ⧸ K) = QuotientGroup.mk r₂.out)
  have hφ1_zero {p} (hp : p ∉ S₁) : φ₁ p.out = 0 := not_not.mp fun h0 ↦ hp ((Set.Finite.mem_toFinset _).mpr h0)
  have hφ2_r0 {r} (hr : r ∉ S₂) : φ₂ r.out = 0 := not_not.mp fun h0 ↦ hr ((Set.Finite.mem_toFinset _).mpr h0)
  have hφ2_zero {p q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K} (hq : QuotientGroup.mk (s := K) (p.out⁻¹ * q.out) ∉ S₂) :
      φ₂ (p.out⁻¹ * q.out) = 0 := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * q.out)
    have h0 := hφ2_r0 hq; rwa [hk, hφ₂.2.1 k k.2] at h0
  have hq_mem {p q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K} (hm : QuotientGroup.mk (s := K) (p.out⁻¹ * q.out) ∈ S₂) :
      q ∈ S₂.image (fun r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ QuotientGroup.mk (s := K) (p.out * r.out)) := by
    refine Finset.mem_image.mpr ⟨QuotientGroup.mk (p.out⁻¹ * q.out), hm, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * q.out)
    have hmk : QuotientGroup.mk (s := K) (p.out * (p.out⁻¹ * q.out * k)) = QuotientGroup.mk q.out :=
      QuotientGroup.eq.mpr (by rw [show (p.out * (p.out⁻¹ * q.out * k))⁻¹ * q.out = (k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ by group]; exact K.inv_mem k.2)
    simpa [hk, QuotientGroup.out_eq'] using hmk
  have hconv_sum (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) : gl2Conv K φ₁ φ₂ q.out = ∑ p ∈ S₁, φ₁ p.out * φ₂ (p.out⁻¹ * q.out) := by
    rw [gl2Conv, tsum_eq_sum (s := S₁) fun p hp ↦ by simp [hφ1_zero hp]]
  ext z g
  rw [gl2ConvOp, tsum_eq_sum (s := U) (fun q hq ↦ by simp [show gl2Conv K φ₁ φ₂ q.out = 0 by
        rw [hconv_sum]; exact Finset.sum_eq_zero fun p hp ↦ by simp [hφ2_zero fun hm ↦ hq (Finset.mem_biUnion.mpr ⟨p, hp, hq_mem hm⟩)]]),
      gl2ConvOp, tsum_eq_sum (s := S₁) (fun p hp ↦ by simp [hφ1_zero hp])]
  simp_rw [hconv_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hp) (fun q _ hq ↦ by simp [hφ2_zero fun hm ↦ hq (hq_mem hm)]),
      Finset.sum_image (fun x _ y _ h ↦ hinj p h), gl2ConvOp, tsum_eq_sum (s := S₂) (fun r hr ↦ by rw [hφ2_r0 hr, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out * r.out)
  rw [hk, show p.out⁻¹ * (p.out * r.out * k) = r.out * k by group, hφ₂.2.1 k k.2,
    show g * (p.out * r.out * k) = (g * p.out * r.out) * k by group, mem_invariantSubmodule_iff.mp hf k k.2, mul_assoc]

/-- Pullback of a `GL₂` convolution acts as the composition of pulled-back quaternionic
convolutions on `DefiniteQuatForms`. -/
theorem quatConvOp_pullback_gl2Conv_eq (D : QuatAlg F) (e : AdelicSplitIso D) (k : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) (hφ₂ : IsGL2TestFn (K1 𝔫) φ₂)
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :
    quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫)
        (pullbackQuatTestFn D e k (gl2Conv (K1 𝔫) φ₁ φ₂)) f =
      quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₁)
        (quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ₂) f) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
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
  have hψ1_zero (q) (hq : q ∉ S₁) : ψ₁ q.out = 0 := by by_contra h0; exact hq (hψ₁.2.2.mem_toFinset.mpr h0)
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
    have hφ1_zero (q) (hq : q ∉ S₁) : φ₁ (e.toMulEquiv q.out) = 0 := by
      have h0 := hψ1_zero q hq; simp only [ψ₁, pullbackQuatTestFn, mul_eq_zero, Complex.ofReal_eq_zero] at h0
      exact h0.resolve_left (Real.rpow_pos_of_pos (finIdeleNorm_pos _) _).ne'
    rw [pullbackQuatTestFn, htsum, tsum_eq_sum (s := S₁) fun q hq ↦ by rw [hφ1_zero q hq, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hnrd : ((finIdeleNorm (D.adelicNrd g) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) = ((finIdeleNorm (D.adelicNrd q.out) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * ((finIdeleNorm (D.adelicNrd (q.out⁻¹ * g)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.mul_rpow (finIdeleNorm_pos _).le (finIdeleNorm_pos _).le, ← finIdeleNorm_mul, ← map_mul, mul_inv_cancel_left]
    simp only [ψ₁, ψ₂, pullbackQuatTestFn]; rw [hnrd, map_mul, map_inv, ← e.toMulEquiv.map_inv, ← e.toMulEquiv.map_mul]; ring
  ext g idx; simp only [quatConvOp]; simp_rw [show K1 𝔫 = K from rfl, hpull]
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
    show f (g * (q.out • s' : D.QuatAdelic ⧸ KD).out) = f ((g * q.out) * s'.out) from by rw [hout, show g * (q.out * s'.out * (u : D.QuatAdelic)) = ((g * q.out) * s'.out) * u by group, hf.2.2 u u.2], mul_smul]

/-- Exact central-character transformation formula for `f ∈ DefiniteQuatFormsChar D e k 𝔫 ψ`
matching the conclusion of `QuaternionJLProp.shimizu_bergman_jl_even`. -/
theorem definiteQuatFormsChar_centralChar (D : QuatAlg F) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : DefiniteQuatFn D (QuatWeight.parallel k)} (hf : f ∈ DefiniteQuatFormsChar D e k 𝔫 ψ)
    (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ)
    (hcop : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1)
    (hfrac : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞)
    (hone : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1) :
    quatRightTranslate (D.scalarAdelic x) f =
      (charOnIdeal ψ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  have hmem_int : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    Modulus.mem_integralIdealsPrimeTo.mpr <| Modulus.isCoprimeTo_iff.mpr
      ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2,
       fun v hv ↦ hcop v ((Modulus.mem_support_iff _ v).mp hv)⟩
  let 𝔞_int : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨𝔞.1, hmem_int⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support 𝔞_int
  have hchar_eq : charOnIdeal ψ 𝔞.1 = (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞') : ℂ) := by
    simp [charOnIdeal, hmem_int, idealClass_apply, 𝔞', 𝔞_int]
  let y : (New.𝔸f F)ˣ := primeToIdele 𝔫 𝔞'
  have hy_frac : toFractionalIdeal y = FractionalIdeal.mk0 F 𝔞 :=
    (toFractionalIdeal_primeToIdele 𝔫 𝔞').trans (Units.ext (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ 𝔞_int))
  have hu : y⁻¹ * x ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_frac, hfrac, inv_mul_cancel]
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Units.val_mul, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.mul_apply, coe_units_inv_apply, FiniteAdeleRing.one_apply]
      rw [primeToIdele_apply_eq_one 𝔫 𝔞' hv, hone v hv, inv_one, one_mul, sub_self, mul_zero]; exact zero_mem _
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
        (by rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one])) (mem_integralAdeles.mp (Subtype.prop _) v)
  have hK1 : e.toMulEquiv.symm (scalarGL (y⁻¹ * x)) ∈ D.K1Quat e 𝔫 := by
    simpa [QuatAlg.K1Quat] using scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem
  have he_scal : e.toMulEquiv (D.scalarAdelic x) = scalarGL x := Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    have hmap := congrArg (fun M : GL (Fin 2) (New.LocField v) ↦ (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j) (e.map_evalAt v (D.scalarAdelic x))
    have hloc : (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v) = algebraMap (New.LocField v) (D.atFinPlace v) (New.evalAt v (x : New.𝔸f F)) :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    change (Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.scalarAdelic x)) : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j =
      (Matrix.GeneralLinearGroup.map (New.evalAt v) (scalarGL x) : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j
    rw [hmap]; change ((e.localSplit v) (D.evalAt v (D.scalarAdelic x) : D.atFinPlace v)) i j = _
    rw [hloc, (e.localSplit v).commutes]; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, scalarGL]
  have hx_eq : D.scalarAdelic x = e.toMulEquiv.symm (scalarGL y) * e.toMulEquiv.symm (scalarGL (y⁻¹ * x)) :=
    e.toMulEquiv.injective (by rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, he_scal, ← map_mul]; congr 1; group)
  have hrt : quatRightTranslate (D.scalarAdelic x) f = quatRightTranslate (e.toMulEquiv.symm (scalarGL y)) f := by
    ext g idx; change f (g * D.scalarAdelic x) idx = f (g * e.toMulEquiv.symm (scalarGL y)) idx; rw [hx_eq, ← mul_assoc, hf.1.2.2 _ hK1]
  have hfa := (Submodule.mem_iInf _).1 hf.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa
  rw [hrt, hfa, hchar_eq]
  have hnorm : ((finIdeleNorm y ^ (2 - (k : ℤ)) : ℝ) : ℂ) = (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2) := by
    rw [finIdeleNorm, hy_frac, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
      inv_zpow, ← zpow_neg, show -(2 - (k : ℤ)) = ((k - 2 : ℕ) : ℤ) by omega, zpow_natCast]; norm_cast
  rw [hnorm, mul_comm ((Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2))]

end Lib.HilbertGalois
