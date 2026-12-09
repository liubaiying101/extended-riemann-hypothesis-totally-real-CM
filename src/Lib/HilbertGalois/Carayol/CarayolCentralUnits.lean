module

public import Lib.HilbertGalois.Carayol.CarayolComplexCurve
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Central Unit Stabilizer and Reduced Norms of `gammaStab`

For `[F : ℚ] ≥ 2`, an indefinite division quaternion algebra `D / F` split at `τ₀`, and an open
level `K ≤ D.adelicOrderUnits 𝒪`:
1. `valued_quatNrd_eq_one_of_mem_adelicOrderUnits`: local `nrd` valuation is `1` on `adelicOrderUnits`.
2. `prod_realEmb_nrd_eq_one_of_gammaStab`: every `γ ∈ Γ_g` has `∏ τ, τ(nrd γ) = 1`.
3. `centralStab`: central units `Z_K = {z ∈ Fˣ | D.diagEmb (centralUnit D z) ∈ K}` have
   `Z_K²` of finite index in `(𝓞 F)ˣ`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

section AdelicOrderNrd

variable {F : Type} [Field F] [NumberField F]

/-- Every element of `D.adelicOrderUnits 𝒪` has `v`-adic valuation `1` on `nrd` at all finite places. -/
theorem valued_quatNrd_eq_one_of_mem_adelicOrderUnits {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {u : D.QuatAdelic} (hu : u ∈ D.adelicOrderUnits 𝒪) (v : New.FinPlace F) :
    Valued.v (quatNrd ((D.evalAt v u : (D.atFinPlace v)ˣ) : D.atFinPlace v)) = 1 := by
  obtain ⟨_, M₂, hM₂, hnrd_mem⟩ := exists_localOrder_bounds 𝒪
  let x : New.LocField v := quatNrd ((D.evalAt v u : (D.atFinPlace v)ˣ) : D.atFinPlace v)
  let xinv : New.LocField v := quatNrd ((D.evalAt v u⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v)
  have hxx : x * xinv = 1 := by
    change quatNrd (D.evalAt v u).val * quatNrd (D.evalAt v u⁻¹).val = 1
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  have hx_ne : x ≠ 0 := left_ne_zero_of_mul_eq_one hxx
  have hM₂_ne : (M₂ : New.LocField v) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  have hv_le (n : ℕ) : Valued.v (M₂ : New.LocField v) * Valued.v x ^ n ≤ 1 := by
    have hmem : (D.evalAt v (u ^ n)).val ∈ D.localOrder 𝒪 v := ((D.adelicOrderUnits 𝒪).pow_mem hu n v).1
    simpa [x, map_mul, map_pow] using New.mem_LocInt.mp (hnrd_mem v _ hmem)
  have hv_ge (n : ℕ) : Valued.v (M₂ : New.LocField v) * (Valued.v x)⁻¹ ^ n ≤ 1 := by
    have hmem : (D.evalAt v (u⁻¹ ^ n)).val ∈ D.localOrder 𝒪 v :=
      ((D.adelicOrderUnits 𝒪).pow_mem ((D.adelicOrderUnits 𝒪).inv_mem hu) n v).1
    have hxinv_eq : Valued.v xinv = (Valued.v x)⁻¹ := by
      have hm := congrArg Valued.v hxx
      rw [map_mul, map_one] at hm; exact eq_inv_of_mul_eq_one_right hm
    simpa [xinv, hxinv_eq, map_mul, map_pow] using New.mem_LocInt.mp (hnrd_mem v _ hmem)
  have hv_x_ne : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx_ne
  have hv_M_ne : Valued.v (M₂ : New.LocField v) ≠ 0 := (Valuation.ne_zero_iff _).mpr hM₂_ne
  let k : ℤ := (Valued.v x).log
  let m : ℤ := (Valued.v (M₂ : New.LocField v)).log
  have hlog_le (n : ℕ) : m + (n : ℤ) * k ≤ 0 := by
    have h := hv_le n
    rw [← WithZero.exp_log hv_M_ne, ← WithZero.exp_log hv_x_ne, ← WithZero.exp_nsmul,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    simpa [m, k] using h
  have hlog_ge (n : ℕ) : m + (n : ℤ) * (-k) ≤ 0 := by
    have h := hv_ge n
    rw [← WithZero.exp_log hv_M_ne, ← WithZero.exp_log hv_x_ne, ← WithZero.exp_neg,
      ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    simpa [m, k] using h
  have hk0 : k = 0 := by
    have h1 := hlog_le (m.natAbs + 1)
    have h2 := hlog_ge (m.natAbs + 1)
    have hneg := neg_abs_le m
    push_cast at h1 h2
    rcases lt_trichotomy k 0 with hk | hk0 | hk
    · have hk1 : 1 ≤ -k := by omega
      nlinarith [h2, hneg, abs_nonneg m]
    · exact hk0
    · have hk1 : 1 ≤ k := by omega
      nlinarith [h1, hneg, abs_nonneg m]
  rw [← WithZero.exp_log hv_x_ne, show (Valued.v x).log = 0 from hk0, WithZero.exp_zero]

/-- Every `γ ∈ gammaStab D τ₀ K g` (`K ≤ D.adelicOrderUnits 𝒪`) has `∏ τ, τ(nrd γ) = 1`. -/
theorem prod_realEmb_nrd_eq_one_of_gammaStab [NumberField.IsTotallyReal F]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) :
    ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.1.val) = 1 := by
  let nrdU : D.QuatAdelic →* (New.𝔸f F)ˣ :=
    Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom
  let u : D.QuatAdelic := g⁻¹ * D.diagEmb γ.1.1 * g
  have hu_id : nrdU u ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun v _ ↦
    valued_quatNrd_eq_one_of_mem_adelicOrderUnits (hK γ.2) v
  have hnrd_eq : nrdU u = New.principalIdele (Units.mk0 (D.nrd γ.1.1.val)
      (left_ne_zero_of_mul_eq_one (by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]))) := by
    have hmul : nrdU u = nrdU (D.diagEmb γ.1.1) := by
      simp only [u, map_mul, map_inv, mul_comm (nrdU g)⁻¹ _, mul_assoc, mul_inv_cancel, mul_one]
    rw [hmul]; apply Units.ext
    change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.1.val) =
      algebraMap F (New.𝔸f F) (D.nrd γ.1.1.val)
    simp [quatNrd, quatMap, QuatAlg.nrd]
  have h_abs : New.finIdeleAbs (nrdU u) = 1 := by
    simpa [New.finIdeleAbs] using New.ideleAbs_finIdeleIncl_eq_one hu_id
  rw [hnrd_eq, New.finIdeleAbs_principalIdele, Units.val_mk0] at h_abs
  have hnorm1 : |(Algebra.norm ℚ (D.nrd γ.1.1.val) : ℝ)| = 1 := by
    have hq : |(Algebra.norm ℚ (D.nrd γ.1.1.val))|⁻¹ = 1 := by exact_mod_cast h_abs
    exact_mod_cast inv_eq_one.mp hq
  rw [← prod_abs_realEmb_eq_abs_norm] at hnorm1
  have hpos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.1.val) := by
    by_cases hτ : τ = τ₀
    · subst hτ; exact γ.1.2
    · exact realEmb_nrd_pos_of_not_split (hindef.2 τ hτ) (Units.ne_zero _)
  simpa [fun τ ↦ abs_of_pos (hpos τ)] using hnorm1

end AdelicOrderNrd

section CentralUnits

variable {F : Type} [Field F] [NumberField F]

def centralUnit (D : QuatAlg F) : Fˣ →* D.Carrierˣ :=
  Units.map (algebraMap F D.Carrier).toMonoidHom

omit [NumberField F] in
lemma nrd_centralUnit (D : QuatAlg F) (z : Fˣ) : D.nrd (centralUnit D z).val = z.val ^ 2 := by
  change quatNrd (algebraMap F D.Carrier z.val) = z.val ^ 2; simp [quatNrd, sq]

omit [NumberField F] in
lemma centralUnit_mem_plusGroup [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (τ₀ : InfinitePlace F) (z : Fˣ) : centralUnit D z ∈ D.plusGroup τ₀ := by
  show 0 < realEmb τ₀ (D.nrd (centralUnit D z).val)
  rw [nrd_centralUnit, map_pow]; exact sq_pos_iff.mpr ((map_ne_zero (realEmb τ₀)).mpr z.ne_zero)

lemma centralUnit_comm (D : QuatAlg F) (z : Fˣ) (g : D.QuatAdelic) :
    g⁻¹ * D.diagEmb (centralUnit D z) * g = D.diagEmb (centralUnit D z) := by
  apply Units.ext
  have hc : (D.diagEmb (centralUnit D z)).val = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) z.val) := by
    ext <;> simp [QuatAlg.diagEmb, centralUnit, quatMap]
  have hcomm : g⁻¹.val * (D.diagEmb (centralUnit D z)).val = (D.diagEmb (centralUnit D z)).val * g⁻¹.val := by
    rw [hc]; exact (Algebra.commutes _ _).symm
  change g⁻¹.val * (D.diagEmb (centralUnit D z)).val * g.val = (D.diagEmb (centralUnit D z)).val
  rw [hcomm, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

omit [NumberField F] in
lemma toGL2Real_centralUnit [NumberField.IsTotallyReal F] (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (z : Fˣ) (w : UpperHalfPlane) :
    D.toGL2Real τ₀ hsplit (centralUnit D z) • w = w := by
  let φ := Classical.choice hsplit
  have hmat : (D.toGL2Real τ₀ hsplit (centralUnit D z) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.scalar (Fin 2) (realEmb τ₀ z.val) := by
    change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val)) = _
    rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val) =
        algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ z.val) by ext <;> simp [quatMap], φ.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  have hdet : 0 < ((D.toGL2Real τ₀ hsplit (centralUnit D z)).det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.scalar_apply, Matrix.det_diagonal]
    simpa [Fin.prod_univ_two, ← sq] using sq_pos_iff.mpr ((map_ne_zero (realEmb τ₀)).mpr z.ne_zero)
  apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmat, Matrix.scalar_apply, Matrix.diagonal]
  have hz : (realEmb τ₀ z.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb τ₀)).mpr z.ne_zero)
  simp only [↓reduceIte, Fin.isValue, Matrix.of_apply, zero_ne_one, one_ne_zero, Complex.ofReal_zero,
    zero_mul, add_zero, zero_add]
  field_simp [hz]

/-- Central unit stabilizer `Z_K = {z ∈ Fˣ | D.diagEmb (centralUnit D z) ∈ K}`. -/
def centralStab (D : QuatAlg F) (K : Subgroup D.QuatAdelic) : Subgroup Fˣ where
  carrier := {z | D.diagEmb (centralUnit D z) ∈ K}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simpa [map_mul] using K.mul_mem ha hb
  inv_mem' {a} ha := by simpa [map_inv] using K.inv_mem ha

/-- The squares `{z² | z ∈ centralStab D K}` have finite index in `(𝓞 F)ˣ`. -/
theorem exists_finset_ringOfIntegers_units_cosets_sq {D : QuatAlg F}
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic)) :
    ∃ T : Finset (𝓞 F)ˣ, ∀ u : (𝓞 F)ˣ, ∃ z ∈ centralStab D K, ∃ t ∈ T,
      Units.map (algebraMap (𝓞 F) F).toMonoidHom u = z ^ 2 * Units.map (algebraMap (𝓞 F) F).toMonoidHom t := by
  classical
  let φ_ring : New.𝔸f F →+* D.AdelicRing :=
    { toFun x := ⟨x, 0, 0, 0⟩, map_one' := by ext <;> simp, map_mul' _ _ := by ext <;> simp,
      map_zero' := by ext <;> simp, map_add' _ _ := by ext <;> simp }
  have hφ_cont : Continuous φ_ring := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [Function.comp_def, φ_ring, QuaternionAlgebra.equivTuple] <;>
      [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const])
  let φ : (New.𝔸f F)ˣ →* D.QuatAdelic := Units.map φ_ring.toMonoidHom
  have hφ_u_cont : Continuous φ := Units.isInducing_embedProduct.continuous_iff.mpr <|
    ((hφ_cont.comp (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
      (MulOpposite.continuous_op.comp (hφ_cont.comp (MulOpposite.continuous_unop.comp
        (continuous_snd.comp Units.isInducing_embedProduct.continuous)))))
  let U_K : Subgroup (New.𝔸f F)ˣ := K.comap φ
  have h_cont_inv (c : (New.𝔸f F)ˣ) : Continuous fun x : (New.𝔸f F)ˣ ↦ c⁻¹ * x :=
    Units.isInducing_embedProduct.continuous_iff.mpr <|
      ((continuous_const.mul (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
        (MulOpposite.continuous_op.comp ((MulOpposite.continuous_unop.comp
          (continuous_snd.comp Units.isInducing_embedProduct.continuous)).mul continuous_const)))
  obtain ⟨S_id, _, hS_fin, hS_cov⟩ := New.isCompact_idelesUnitOff_empty.elim_finite_subcover_image
    (fun c _ ↦ (hKo.preimage hφ_u_cont).preimage (h_cont_inv c)) fun c hc ↦
      Set.mem_biUnion hc (by change c⁻¹ * c ∈ U_K; rw [inv_mul_cancel]; exact U_K.one_mem)
  let inc : (𝓞 F)ˣ →* Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  let P_id (s : (New.𝔸f F)ˣ) : Prop := ∃ u : (𝓞 F)ˣ, s⁻¹ * New.principalIdele (inc u) ∈ U_K
  let pick_id (s : (New.𝔸f F)ˣ) : (𝓞 F)ˣ := if h : P_id s then h.choose else 1
  let T₀ : Finset (𝓞 F)ˣ := hS_fin.toFinset.image pick_id
  let Z_O : Subgroup (𝓞 F)ˣ :=
    { carrier := {u | inc u ∈ centralStab D K}, one_mem' := by simp [centralStab]
      mul_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_mul]; exact (centralStab D K).mul_mem ha hb
      inv_mem' := fun ha ↦ by simp only [Set.mem_ofPred_eq, map_inv]; exact (centralStab D K).inv_mem ha }
  have hT₀_cov (u : (𝓞 F)ˣ) : ∃ z ∈ Z_O, ∃ t ∈ T₀, u = z * t := by
    have hu_id : New.principalIdele (inc u) ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun v _ ↦ by
      change Valued.v (algebraMap F (New.LocField v) (u : F)) = 1
      rw [New.v_algebraMap_eq_intValuation]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr
        (fun hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit))
    obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.mp (hS_cov hu_id)
    have hPs : P_id s := ⟨u, hus⟩
    let u₀ := pick_id s
    have hu₀ : s⁻¹ * New.principalIdele (inc u₀) ∈ U_K := by
      dsimp only [u₀, pick_id]; split_ifs; exact hPs.choose_spec
    refine ⟨u * u₀⁻¹, ?_, u₀, Finset.mem_image_of_mem pick_id (hS_fin.mem_toFinset.mpr hs), by simp⟩
    have hmem_UK : New.principalIdele (inc (u * u₀⁻¹)) ∈ U_K := by
      have heq : New.principalIdele (inc (u * u₀⁻¹)) =
          (s⁻¹ * New.principalIdele (inc u)) * (s⁻¹ * New.principalIdele (inc u₀))⁻¹ := by
        simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
        rw [mul_comm _ s, mul_assoc s⁻¹ _, mul_left_comm _ s, ← mul_assoc s⁻¹ s, inv_mul_cancel, one_mul]
      rw [heq]; exact U_K.mul_mem hus (U_K.inv_mem hu₀)
    have hφ_eq : φ (New.principalIdele (inc (u * u₀⁻¹))) = D.diagEmb (centralUnit D (inc (u * u₀⁻¹))) := by
      apply Units.ext; ext <;> simp [φ, φ_ring, QuatAlg.diagEmb, centralUnit, quatMap]
    show D.diagEmb (centralUnit D (inc (u * u₀⁻¹))) ∈ K
    rw [← hφ_eq]; exact hmem_UK
  let Z_add : Submodule ℤ (Additive (𝓞 F)ˣ) := Z_O.toAddSubgroup.toIntSubmodule
  obtain ⟨S_Z, hSZ⟩ := isNoetherian_submodule.mp inferInstance Z_add (le_top)
  let gen_coset (b : S_Z → Fin 2) : (𝓞 F)ˣ := Additive.toMul (∑ a : S_Z, ((b a : ℕ) : ℤ) • (a : Additive (𝓞 F)ˣ))
  refine ⟨((Finset.univ : Finset (S_Z → Fin 2)) ×ˢ T₀).image (fun p ↦ gen_coset p.1 * p.2), fun u ↦ ?_⟩
  obtain ⟨z, hz, t, ht, rfl⟩ := hT₀_cov u
  obtain ⟨c, _, hc⟩ := (Submodule.mem_span_finset (R := ℤ)).mp (hSZ.symm ▸ hz : Additive.ofMul z ∈ Submodule.span ℤ (S_Z : Set _))
  let q : S_Z → ℤ := fun a ↦ c a / 2
  let r : S_Z → Fin 2 := fun a ↦ ⟨(c a % 2).toNat, by omega⟩
  have hr_eq (a : S_Z) : ((r a : ℕ) : ℤ) = c a % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hmem (a : S_Z) : (a : Additive (𝓞 F)ˣ) ∈ Z_add := hSZ ▸ Submodule.subset_span a.2
  let y_val : Additive (𝓞 F)ˣ := ∑ a : S_Z, q a • (a : Additive (𝓞 F)ˣ)
  have hy_mem : y_val ∈ Z_add := Z_add.sum_mem fun a _ ↦ Z_add.smul_mem _ (hmem a)
  let y : (𝓞 F)ˣ := Additive.toMul y_val
  have hz_eq : z = y ^ 2 * gen_coset r := by
    apply Additive.ofMul.injective
    have hc_val : ∑ a : S_Z, c a • (a : Additive (𝓞 F)ˣ) = Additive.ofMul z := by
      rw [Finset.sum_coe_sort S_Z (fun a ↦ c a • a)]; exact hc
    rw [ofMul_mul, ofMul_pow, ofMul_toMul]
    simp only [y_val, gen_coset, ofMul_toMul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib, ← hc_val]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ 2, smul_smul, ← add_smul, hr_eq a]; congr 1; dsimp only [q]; omega
  refine ⟨inc y, hy_mem, gen_coset r * t, Finset.mem_image.mpr ⟨(r, t), Finset.mem_product.mpr
    ⟨Finset.mem_univ r, ht⟩, rfl⟩, ?_⟩
  rw [hz_eq, mul_assoc, map_mul, map_mul, map_pow]

end CentralUnits

end Lib.HilbertGalois.Carayol
