module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bruhat, valuation, residue-lift, and ball-averaging helpers for `LocalPrincipalSeries`

Provides `wMat`, `liftRes`, `ballF`, `avgStep`, right-translation invariance
`localPrincipalSeries_rightTranslate_mem`, Bruhat decomposition (`bruhat_c_zero`,
`bruhat_c_ne_zero`), compact-support/local-constancy (`toFunK_good`), and `avgStep` identities.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Right translation preserves `LocalPrincipalSeries 𝔭 μ₁ μ₂`. -/
theorem localPrincipalSeries_rightTranslate_mem (𝔭 : HeightOneSpectrum (𝓞 F))
    (μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ) (g : GL (Fin 2) (New.LocField 𝔭))
    {φ : GL (Fin 2) (New.LocField 𝔭) → ℂ} (hφ : φ ∈ LocalPrincipalSeries 𝔭 μ₁ μ₂) :
    (fun x ↦ φ (x * g)) ∈ LocalPrincipalSeries 𝔭 μ₁ μ₂ := by
  refine ⟨?_, fun a d b x ↦ by simpa [mul_assoc] using hφ.2 a d b (x * g)⟩
  rcases hφ.1 with ⟨U, hU, hinv⟩
  refine ⟨U.map (MulAut.conj g).toMonoidHom, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    convert (Homeomorph.mulRight g⁻¹).isOpenMap _ ((Homeomorph.mulLeft g).isOpenMap _ hU) using 1
    ext x; simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨g * y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
  · rintro _ ⟨u, hu, rfl⟩ x
    change φ (x * (g * u * g⁻¹) * g) = φ (x * g)
    rw [show x * (g * u * g⁻¹) * g = (x * g) * u by group]
    exact hinv u hu (x * g)

/-- The Weyl element `[[0, 1], [1, 0]] ∈ GL₂(K)`. -/
def wMat (K : Type*) [Field K] : GL (Fin 2) K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Chosen section `New.ResField 𝔭 → New.LocInt 𝔭` of the residue map sending `0` to `0`. -/
def liftRes (𝔭 : HeightOneSpectrum (𝓞 F)) (r : New.ResField 𝔭) : New.LocInt 𝔭 :=
  open Classical in
  if r = 0 then 0 else (IsLocalRing.residue_surjective (R := New.LocInt 𝔭) r).choose

/-- Indicator function of the closed ultrametric ball `Valued.v (x - x₀) ≤ exp (-k)`. -/
def ballF (𝔭 : HeightOneSpectrum (𝓞 F)) (x₀ : New.LocField 𝔭) (k : ℤ)
    (x : New.LocField 𝔭) : ℂ :=
  if Valued.v (x - x₀) ≤ WithZero.exp (-k) then 1 else 0

/-- Single-step residue-field translate sum `∑ r, f (x + ϖ^{k-1} · liftRes r)`. -/
def avgStep (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℤ) (f : New.LocField 𝔭 → ℂ)
    (x : New.LocField 𝔭) : ℂ :=
  letI := Fintype.ofFinite (New.ResField 𝔭)
  ∑ r : New.ResField 𝔭, f (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) * liftRes 𝔭 r)

lemma wMat_mul_diagGL_mul_inv {K : Type*} [Field K] (a d : Kˣ) :
    wMat K * TauCeti.diagGL ![a, d] * (wMat K)⁻¹ = TauCeti.diagGL ![d, a] := by
  have hw : (wMat K)⁻¹ = wMat K := inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hw]; ext i j
  fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

lemma locAbsVal_inv (𝔭 : HeightOneSpectrum (𝓞 F)) (x : (New.LocField 𝔭)ˣ) :
    locAbsVal 𝔭 x⁻¹ = (locAbsVal 𝔭 x)⁻¹ := by
  simp [locAbsVal, WithZero.log_inv, zpow_neg]

lemma v_uniformizer_zpow (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℤ) :
    Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ k) = WithZero.exp (-k) := by
  rw [map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]; simp

lemma v_zpow_mul_le_iff (𝔭 : HeightOneSpectrum (𝓞 F)) (a b : ℤ) (x : New.LocField 𝔭) :
    Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ a * x) ≤ WithZero.exp (-b) ↔
      Valued.v x ≤ WithZero.exp (-(b - a)) := by
  rw [map_mul, v_uniformizer_zpow]
  have ha : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-a) := WithZero.zero_lt_coe _
  rw [← le_inv_mul_iff₀ ha, WithZero.inv_exp, neg_neg, ← WithZero.exp_add]
  simp [sub_eq_add_neg]

lemma v_eq_one_of_v_sub_one_lt_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (h : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  simpa [add_sub_cancel] using Valued.v.map_one_add_of_lt h

lemma v_lt_one_iff_le_exp_neg_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭} :
    Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1) := by
  by_cases hx : Valued.v x = 0
  · simp [hx]
  · rw [← WithZero.exp_log hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

lemma unramified_eq_one_of_v_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ : (New.LocField 𝔭)ˣ →* ℂˣ} (hμ : IsUnramifiedLocChar 𝔭 μ)
    {x : (New.LocField 𝔭)ˣ} (hx : Valued.v (x : New.LocField 𝔭) = 1) : μ x = 1 := by
  have hxinv : Valued.v ((x⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) = 1 := by simp [hx]
  let u : (New.LocInt 𝔭)ˣ :=
    ⟨⟨x.1, New.mem_LocInt.mpr hx.le⟩, ⟨x⁻¹.1, New.mem_LocInt.mpr hxinv.le⟩,
      Subtype.ext x.3, Subtype.ext x.4⟩
  convert hμ u; ext; rfl

lemma continuous_locChar_eventually_one {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ : (New.LocField 𝔭)ˣ →* ℂˣ} (hμ : Continuous μ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x : (New.LocField 𝔭)ˣ,
      Valued.v ((x : New.LocField 𝔭) - 1) ≤ WithZero.exp (-(m : ℤ)) → μ x = 1 := by
  let U : Set (New.LocField 𝔭)ˣ := (fun z : (New.LocField 𝔭)ˣ ↦ ‖(μ z : ℂ) - 1‖) ⁻¹' Set.Iio (1 / 2)
  have hU : U ∈ nhds (1 : (New.LocField 𝔭)ˣ) :=
    (isOpen_Iio.preimage (by fun_prop)).mem_nhds (by simp)
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hU
  rcases hU with ⟨S, hS, hSU⟩
  simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one] at hS
  rw [mem_nhds_prod_iff'] at hS
  rcases hS with ⟨V, W, hV, h1V, hW, h1W, hVW⟩
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp
    ((hV.inter (hW.preimage MulOpposite.continuous_op)).mem_nhds ⟨h1V, h1W⟩)
  let n : ℤ := WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
  let m : ℕ := 1 + (1 - n).toNat
  have hne0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := fun h0 ↦
    Units.ne_zero γ (MonoidWithZeroHom.ValueGroup₀.embedding_injective (by simp at h0))
  have hlt : ∀ {y : New.LocField 𝔭}, Valued.v (y - 1) ≤ WithZero.exp (-(m : ℤ)) →
      y ∈ V ∧ MulOpposite.op y ∈ W := fun {y} hy ↦ hγ <|
    (Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr <|
      hy.trans_lt <| (WithZero.exp_lt_exp.mpr (by omega : -(m : ℤ) < n)).trans_eq
        (WithZero.exp_log hne0)
  refine ⟨m, Nat.le_add_right 1 _, fun x hx ↦ Units.ext ?_⟩
  have hx1 : Valued.v (x : New.LocField 𝔭) = 1 :=
    v_eq_one_of_v_sub_one_lt_one (hx.trans_lt (WithZero.exp_lt_exp.mpr (by omega : -(m : ℤ) < 0)))
  have hpows : ∀ k : ℕ, Valued.v ((x ^ k : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) = 1 ∧
      Valued.v (((x ^ k : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) - 1) ≤ WithZero.exp (-(m : ℤ)) := by
    intro k; refine ⟨by simp [hx1], ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Units.val_pow_eq_pow_val, pow_succ', show (x : New.LocField 𝔭) * (x : New.LocField 𝔭) ^ k - 1 =
        (x : New.LocField 𝔭) * ((x : New.LocField 𝔭) ^ k - 1) + ((x : New.LocField 𝔭) - 1) by ring]
      refine Valued.v.map_add_le ?_ hx
      rw [map_mul, hx1, one_mul]; simpa [Units.val_pow_eq_pow_val] using ih
  refine TauCeti.eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one fun k ↦ ?_
  have hxk_sub := (hpows k).2
  have hxk_inv : Valued.v ((((x ^ k)⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) - 1) ≤
      WithZero.exp (-(m : ℤ)) := by
    have heq : (((x ^ k)⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) - 1 =
        -(((x ^ k)⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) *
          (((x ^ k : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) - 1) := by
      rw [Units.val_inv_eq_inv_val]; field_simp [Units.ne_zero (x ^ k)]; ring
    rw [heq, map_mul, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, (hpows k).1,
      inv_one, one_mul]
    exact hxk_sub
  have hmem : x ^ k ∈ U := hSU (hVW ⟨(hlt hxk_sub).1, (hlt hxk_inv).2⟩)
  simpa [U, map_pow, Units.val_pow_eq_pow_val] using (hmem : ‖(μ (x ^ k) : ℂ) - 1‖ < 1 / 2).le

lemma bruhat_c_zero {K : Type*} [Field K] {g : GL (Fin 2) K} (hg : g 1 0 = 0) :
    ∃ a d : Kˣ, ∃ b : K, g = TauCeti.diagGL ![a, d] * Matrix.GeneralLinearGroup.upperRightHom b := by
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    have hd : g.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det g)
    simpa [Matrix.det_fin_two, hg] using hd
  refine ⟨Units.mk0 (g 0 0) (left_ne_zero_of_mul hdet),
    Units.mk0 (g 1 1) (right_ne_zero_of_mul hdet), (g 0 0)⁻¹ * g 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_inv_cancel_left₀ (left_ne_zero_of_mul hdet)]

lemma bruhat_c_ne_zero {K : Type*} [Field K] {g : GL (Fin 2) K} (hg : g 1 0 ≠ 0) :
    ∃ a d : Kˣ, ∃ b x : K,
      g = TauCeti.diagGL ![a, d] * Matrix.GeneralLinearGroup.upperRightHom b *
        (wMat K * Matrix.GeneralLinearGroup.upperRightHom x) := by
  set x : K := (g 1 0)⁻¹ * g 1 1
  set a0 : K := g 0 1 - g 0 0 * x
  have ha0 : a0 ≠ 0 := by
    have hd : g.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det g)
    have hmul : a0 * g 1 0 = -g.1.det := by
      simp only [a0, x, Matrix.det_fin_two]; field_simp [hg]; ring
    exact left_ne_zero_of_mul (hmul ▸ neg_ne_zero.mpr hd)
  refine ⟨Units.mk0 a0 ha0, Units.mk0 (g 1 0) hg, a0⁻¹ * g 0 0, x, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wMat, Matrix.mul_apply, Fin.sum_univ_two, x, a0, mul_inv_cancel_left₀ ha0,
      mul_inv_cancel_left₀ hg]

lemma eq_of_toFunK_eq {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {φ₁ φ₂ : LocalPrincipalSeries 𝔭 μ₁ μ₂} (h1 : φ₁.1 1 = 0) (h2 : φ₂.1 1 = 0)
    (hf : ∀ x : New.LocField 𝔭,
      φ₁.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) =
      φ₂.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x)) : φ₁ = φ₂ := by
  ext g
  by_cases hg : g 1 0 = 0
  · obtain ⟨a, d, b, rfl⟩ := bruhat_c_zero hg
    have h1g := φ₁.2.2 a d b 1; have h2g := φ₂.2.2 a d b 1
    simp only [mul_one, h1, h2, mul_zero] at h1g h2g; rw [h1g, h2g]
  · obtain ⟨a, d, b, x, rfl⟩ := bruhat_c_ne_zero hg
    rw [φ₁.2.2 a d b _, φ₂.2.2 a d b _, hf x]

lemma toFunK_good {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    (φ : LocalPrincipalSeries 𝔭 μ₁ μ₂) (h1 : φ.1 1 = 0) :
    ∃ M k : ℕ, (∀ x : New.LocField 𝔭, WithZero.exp (M : ℤ) < Valued.v x →
        φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) = 0) ∧
      (∀ x y : New.LocField 𝔭, Valued.v (x - y) ≤ WithZero.exp (-(k : ℤ)) →
        φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) =
        φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom y)) := by
  rcases φ.2.1 with ⟨U, hU, hinv⟩
  obtain ⟨k, _, hkU⟩ := exists_localPrincipalCong_subset_of_isOpen hU U.one_mem
  have hfix : ∀ u ∈ localPrincipalCong 𝔭 k, ∀ g, φ.1 (g * u) = φ.1 g :=
    fun u hu g ↦ hinv u (hkU hu) g
  have hnegk : (WithZero.exp (-(k : ℤ)) : WithZero (Multiplicative ℤ)) ≤ 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  refine ⟨k, k, fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hxinv : Valued.v x⁻¹ ≤ WithZero.exp (-(k : ℤ)) := by
      rw [map_inv₀, ← WithZero.inv_exp]
      exact (inv_lt_inv₀ (WithZero.zero_lt_coe _ |>.trans hx) (WithZero.zero_lt_coe _)).mpr hx |>.le
    have hle1 : Valued.v x⁻¹ ≤ 1 := hxinv.trans hnegk
    let u : GL (Fin 2) (New.LocField 𝔭) :=
      ⟨!![1, 0; x⁻¹, 1], !![1, 0; -x⁻¹, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hu : u ∈ localPrincipalCong 𝔭 k := mem_localPrincipalCong_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, New.mem_LocInt, -map_inv₀, hle1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, New.mem_LocInt, -map_inv₀, hle1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, -map_inv₀, hxinv]⟩
    have hfac : wMat _ * Matrix.GeneralLinearGroup.upperRightHom x =
        TauCeti.diagGL ![Units.mk0 (-x⁻¹) (neg_ne_zero.mpr (inv_ne_zero hx0)),
          Units.mk0 x hx0] * Matrix.GeneralLinearGroup.upperRightHom (-x) * u := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [wMat, u, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx0, inv_mul_cancel₀ hx0]
    rw [hfac, hfix u hu]
    simpa [mul_one, h1] using φ.2.2 _ _ (-x) 1
  · let u := Matrix.GeneralLinearGroup.upperRightHom (y - x)
    have hsub : Valued.v (y - x) ≤ WithZero.exp (-(k : ℤ)) := by
      simpa [Valuation.map_sub_swap] using hxy
    have hle1 : Valued.v (y - x) ≤ 1 := hsub.trans hnegk
    have hle1' : Valued.v (x - y) ≤ 1 := hxy.trans hnegk
    have hu : u ∈ localPrincipalCong 𝔭 k := mem_localPrincipalCong_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, New.mem_LocInt, hle1],
        fun i j ↦ by
          have hinv_u : (u⁻¹ : GL (Fin 2) (New.LocField 𝔭)) =
              Matrix.GeneralLinearGroup.upperRightHom (-(y - x)) :=
            (AddChar.map_neg_eq_inv _ _).symm
          fin_cases i <;> fin_cases j <;> simp [hinv_u, New.mem_LocInt, hle1'],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, hsub]⟩
    have hmul : wMat _ * Matrix.GeneralLinearGroup.upperRightHom y =
        (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) * u := by
      rw [mul_assoc, ← AddChar.map_add_eq_mul]; simp
    rw [hmul, hfix u hu]

lemma locInt_sub_lt_one_iff {𝔭 : HeightOneSpectrum (𝓞 F)} (a b : New.LocInt 𝔭) :
    Valued.v ((a : New.LocField 𝔭) - (b : New.LocField 𝔭)) < 1 ↔
      IsLocalRing.residue (New.LocInt 𝔭) a = IsLocalRing.residue (New.LocInt 𝔭) b :=
  New.residue_eq_iff_valuation_sub_lt_one.symm

lemma residue_liftRes_eq (𝔭 : HeightOneSpectrum (𝓞 F)) (r : New.ResField 𝔭) :
    IsLocalRing.residue (New.LocInt 𝔭) (liftRes 𝔭 r) = r := by
  classical
  by_cases hr : r = 0
  · simp [liftRes, hr]
  · simp only [liftRes, hr, ↓reduceIte]
    exact (IsLocalRing.residue_surjective (R := New.LocInt 𝔭) r).choose_spec

lemma v_liftRes_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)} {r : New.ResField 𝔭} (hr : r ≠ 0) :
    Valued.v (liftRes 𝔭 r : New.LocField 𝔭) = 1 := by
  refine eq_of_le_of_not_lt (New.mem_LocInt.mp (liftRes 𝔭 r).2) fun hlt ↦ hr ?_
  simpa [residue_liftRes_eq] using (locInt_sub_lt_one_iff (liftRes 𝔭 r) 0).mp (by simpa using hlt)

lemma exists_unique_liftRes {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : Valued.v x ≤ 1) :
    ∃! r : New.ResField 𝔭,
      Valued.v (x - (liftRes 𝔭 r : New.LocField 𝔭)) ≤ WithZero.exp (-1) := by
  let a : New.LocInt 𝔭 := ⟨x, hx⟩
  refine ⟨IsLocalRing.residue (New.LocInt 𝔭) a, ?_, fun r hr ↦ ?_⟩
  · dsimp only; rw [← v_lt_one_iff_le_exp_neg_one]
    exact (locInt_sub_lt_one_iff a (liftRes 𝔭 _)).mpr (residue_liftRes_eq 𝔭 _).symm
  · dsimp only at hr; rw [← v_lt_one_iff_le_exp_neg_one] at hr
    simpa [residue_liftRes_eq] using ((locInt_sub_lt_one_iff a (liftRes 𝔭 r)).mp hr).symm

lemma ballF_close {𝔭 : HeightOneSpectrum (𝓞 F)} (x₀ y₀ : New.LocField 𝔭) (k : ℤ)
    (hxy : Valued.v (x₀ - y₀) ≤ WithZero.exp (-k)) : ballF 𝔭 x₀ k = ballF 𝔭 y₀ k := by
  funext x; simp only [ballF]; congr 1
  refine propext ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · simpa [sub_add_sub_cancel] using Valued.v.map_add_le hx hxy
  · simpa [sub_sub_sub_cancel_right] using Valued.v.map_sub_le hy hxy

lemma avgStep_const_on {𝔭 : HeightOneSpectrum (𝓞 F)} {k : ℤ} {f : New.LocField 𝔭 → ℂ}
    (hf : ∀ x y : New.LocField 𝔭, Valued.v (x - y) ≤ WithZero.exp (-k) → f x = f y)
    {x y : New.LocField 𝔭} (hxy : Valued.v (x - y) ≤ WithZero.exp (-(k - 1))) :
    avgStep 𝔭 k f x = avgStep 𝔭 k f y := by
  let _ := Fintype.ofFinite (New.ResField 𝔭)
  let ϖ : New.LocField 𝔭 := New.uniformizer 𝔭
  let z : New.LocField 𝔭 := ϖ ^ (-(k - 1)) * (x - y)
  have hz : Valued.v z ≤ 1 := by
    have h := (v_zpow_mul_le_iff 𝔭 (-(k - 1)) 0 (x - y)).mpr (by simpa [neg_sub] using hxy)
    simpa [z, ϖ] using h
  let δ : New.ResField 𝔭 := IsLocalRing.residue (New.LocInt 𝔭) ⟨z, hz⟩
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun r ↦ hf _ _ ?_
  have hmul : ϖ ^ (k - 1) * ϖ ^ (-(k - 1)) = 1 := by
    rw [← zpow_add₀ (New.uniformizer 𝔭).ne_zero, add_neg_cancel, zpow_zero]
  have hdiff : (x + ϖ ^ (k - 1) * (liftRes 𝔭 r : New.LocField 𝔭)) -
      (y + ϖ ^ (k - 1) * (liftRes 𝔭 ((Equiv.addRight δ) r) : New.LocField 𝔭)) =
      ϖ ^ (k - 1) * (((⟨z, hz⟩ + liftRes 𝔭 r : New.LocInt 𝔭) : New.LocField 𝔭) -
        (liftRes 𝔭 (r + δ) : New.LocField 𝔭)) := by
    change x + ϖ ^ (k - 1) * _ - (y + ϖ ^ (k - 1) * liftRes 𝔭 (r + δ)) =
      ϖ ^ (k - 1) * ((z + liftRes 𝔭 r) - liftRes 𝔭 (r + δ))
    dsimp only [z]; rw [mul_sub, mul_add, ← mul_assoc, hmul, one_mul]; ring
  dsimp only [ϖ] at hdiff
  rw [hdiff, v_zpow_mul_le_iff, show -(k - (k - 1)) = -1 by ring, ← v_lt_one_iff_le_exp_neg_one,
    locInt_sub_lt_one_iff, map_add, residue_liftRes_eq, residue_liftRes_eq, add_comm]

lemma avgStep_ball {𝔭 : HeightOneSpectrum (𝓞 F)} (k : ℤ) (x₀ : New.LocField 𝔭) :
    avgStep 𝔭 k (ballF 𝔭 x₀ k) = ballF 𝔭 x₀ (k - 1) := by
  classical
  let _ := Fintype.ofFinite (New.ResField 𝔭)
  funext x; simp only [avgStep, ballF]
  by_cases hx : Valued.v (x - x₀) ≤ WithZero.exp (-(k - 1))
  · simp only [hx, ↓reduceIte]
    let y : New.LocField 𝔭 := (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-(k - 1)) * (x₀ - x)
    have hy : Valued.v y ≤ 1 := by
      have hxy : Valued.v (x₀ - x) ≤ WithZero.exp (-(k - 1)) := by
        simpa [Valuation.map_sub_swap] using hx
      have h := (v_zpow_mul_le_iff 𝔭 (-(k - 1)) 0 (x₀ - x)).mpr (by simpa using hxy)
      simpa [y] using h
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := exists_unique_liftRes hy
    have hterm : ∀ r : New.ResField 𝔭,
        (if Valued.v (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
            (liftRes 𝔭 r : New.LocField 𝔭) - x₀) ≤ WithZero.exp (-k) then (1 : ℂ) else 0) =
          if r = r₀ then 1 else 0 := fun r ↦ by
      have hmul : (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
          (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-(k - 1)) = 1 := by
        rw [← zpow_add₀ (New.uniformizer 𝔭).ne_zero, add_neg_cancel, zpow_zero]
      have heq : x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
          (liftRes 𝔭 r : New.LocField 𝔭) - x₀ =
          (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
            ((liftRes 𝔭 r : New.LocField 𝔭) - y) := by
        dsimp [y]; rw [mul_sub, ← mul_assoc, hmul, one_mul]; ring
      simp only [heq, v_zpow_mul_le_iff, Valuation.map_sub_swap]
      have hiff : Valued.v (y - (liftRes 𝔭 r : New.LocField 𝔭)) ≤ WithZero.exp (-1) ↔ r = r₀ :=
        ⟨fun hr ↦ hr₀_uniq r hr, fun hr ↦ hr ▸ hr₀⟩
      simp [hiff]
    simp [hterm]
  · simp only [hx, ↓reduceIte]
    have hgt : WithZero.exp (-(k - 1)) < Valued.v (x - x₀) := lt_of_not_ge hx
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hle ↦ False.elim ?_
    have hlt : Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
        (liftRes 𝔭 r : New.LocField 𝔭)) < Valued.v (x - x₀) := by
      rw [map_mul, v_uniformizer_zpow]
      exact (mul_le_of_le_one_right' (New.mem_LocInt.mp (liftRes 𝔭 r).2)).trans_lt hgt
    rw [show x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
        (liftRes 𝔭 r : New.LocField 𝔭) - x₀ = (x - x₀) + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
          (liftRes 𝔭 r : New.LocField 𝔭) by ring, Valued.v.map_add_eq_of_lt_left hlt] at hle
    exact not_lt_of_ge hle ((WithZero.exp_lt_exp.mpr (by omega : -k < -(k - 1))).trans hgt)

lemma avgStep_ball_le {𝔭 : HeightOneSpectrum (𝓞 F)} {j k : ℤ} (hjk : j ≤ k - 1)
    (x₀ : New.LocField 𝔭) :
    avgStep 𝔭 k (ballF 𝔭 x₀ j) = (New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 x₀ j := by
  let _ := Fintype.ofFinite (New.ResField 𝔭)
  funext x; simp only [avgStep, ballF, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ r : New.ResField 𝔭,
      Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
        (liftRes 𝔭 r : New.LocField 𝔭)) ≤ WithZero.exp (-j) := fun r ↦ by
    rw [map_mul, v_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (New.mem_LocInt.mp (liftRes 𝔭 r).2)).trans
      (WithZero.exp_le_exp.mpr (by omega))
  have hconst : ∀ r : New.ResField 𝔭,
      (if Valued.v (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
          (liftRes 𝔭 r : New.LocField 𝔭) - x₀) ≤ WithZero.exp (-j) then (1 : ℂ) else 0) =
        if Valued.v (x - x₀) ≤ WithZero.exp (-j) then 1 else 0 := fun r ↦ by
    have heq : x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
        (liftRes 𝔭 r : New.LocField 𝔭) - x₀ =
        (x - x₀) + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) *
          (liftRes 𝔭 r : New.LocField 𝔭) := by ring
    by_cases hx : Valued.v (x - x₀) ≤ WithZero.exp (-j)
    · simp only [hx, ↓reduceIte, ite_eq_left_iff, not_le]
      intro hlt; exact absurd (heq ▸ Valued.v.map_add_le hx (hstep r)) (not_le_of_gt hlt)
    · simp only [hx, ↓reduceIte, ite_eq_right_iff]
      intro hle; rw [heq, Valued.v.map_add_eq_of_lt_left ((hstep r).trans_lt (lt_of_not_ge hx))] at hle
      exact absurd hle hx
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, New.card_ResField]

end Lib.HilbertModularForms
