module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Mathlib.Algebra.Order.Star.Rat

/-!
# Scale-Power Weights and Integral `c_{p₁}^2` Shift at `v₁`

Provides:
1. `carayolSimilScaleVal_mem_neat_eq_one`, `isHeckeRightBalancedG'_scale_pow`,
   `gPrimeHeckeWeight_scale_pow_eq`, and `isHeckeRightBalancedG'_pos`.
2. `carayolUtShift`: the central `p₁^2` shift `c_{p₁}^2 ∈ Z(G'(𝔸_f))` making
   `c_{p₁}^2 * g_Ut` integral in `adelicCarayolOrder 𝒪 d` unconditionally from `hK₀_v₁` + `hNeat₀`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ScalePowWeights

lemma carayolSimilScaleVal_mem_neat_eq_one {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {u : carayolSimilAdelic D d} (hu : u ∈ K) : carayolSimilScaleVal u = 1 :=
  hNeat.hK_scale u hu

lemma isHeckeRightBalancedG'_scale_pow {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    (hb : IsHeckeRightBalancedG' K I a h) (e : ℤ) :
    IsHeckeRightBalancedG' K I (fun i ↦ a i * ((carayolSimilScaleVal (h i) : ℚ) : ℂ) ^ e) h := by
  intro u hu
  obtain ⟨π, hπ⟩ := hb u hu
  refine ⟨π, fun i hi ↦ ?_⟩
  obtain ⟨hi', ha', k', hk', heq⟩ := hπ i hi
  have hsc : carayolSimilScaleVal (h (π i)) = carayolSimilScaleVal (h i) := by
    have h1 := congrArg carayolSimilScaleVal heq
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul,
      carayolSimilScaleVal_mem_neat_eq_one 𝒪 hNeat hu,
      carayolSimilScaleVal_mem_neat_eq_one 𝒪 hNeat hk', one_mul, mul_one] at h1
    exact h1.symm
  exact ⟨hi', by dsimp only; rw [ha', hsc], k', hk', heq⟩

open Classical in
lemma gPrimeHeckeWeight_scale_pow_eq {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (e : ℤ)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K I (fun i ↦ a i * ((carayolSimilScaleVal (h i) : ℚ) : ℂ) ^ e) h x =
      ((carayolSimilScaleVal x : ℚ) : ℂ) ^ (-e) * gPrimeHeckeWeight D K I a h x := by
  rw [gPrimeHeckeWeight, gPrimeHeckeWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hmem
  · have hxhi : carayolSimilScaleVal x * carayolSimilScaleVal (h i) = 1 :=
      (carayolSimilScaleVal_mul x (h i)).symm.trans (carayolSimilScaleVal_mem_neat_eq_one 𝒪 hNeat hmem)
    have hinv : carayolSimilScaleVal (h i) = (carayolSimilScaleVal x)⁻¹ :=
      eq_inv_of_mul_eq_one_right hxhi
    rw [hinv, Rat.cast_inv, _root_.inv_zpow, _root_.zpow_neg]; ring
  · rw [mul_zero]

open Classical in
lemma isHeckeRightBalancedG'_pos {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    (hb : IsHeckeRightBalancedG' K I a h) :
    IsHeckeRightBalancedG' K I (fun i ↦ if a i ≠ 0 then (1 : ℂ) else 0) h := by
  intro u hu
  obtain ⟨π, hπ⟩ := hb u hu
  exact ⟨π, fun i hi ↦ let ⟨hi', ha', k', hk', heq⟩ := hπ i hi; ⟨hi', by dsimp only; rw [ha'], k', hk', heq⟩⟩

end ScalePowWeights

section UtCentralShift

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolUtPrime_spec (v₁ : New.FinPlace F) :
    let p₁ := ringChar (New.ResField v₁)
    p₁.Prime ∧ (p₁ : 𝓞 F) ∈ v₁.asIdeal := by
  intro p₁
  have hp_or := CharP.char_is_prime_or_zero (New.ResField v₁) p₁
  have hp_ne : p₁ ≠ 0 := by
    intro h0
    have hinj : Function.Injective (Nat.cast : ℕ → New.ResField v₁) := fun a b hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hsub : ((b - a : ℕ) : New.ResField v₁) = 0 := by
          rw [Nat.cast_sub hlt.le, hab, sub_self]
        have hd := (CharP.cast_eq_zero_iff (New.ResField v₁) p₁ _).mp hsub
        rw [h0, zero_dvd_iff] at hd; omega
      · rfl
      · have hsub : ((a - b : ℕ) : New.ResField v₁) = 0 := by
          rw [Nat.cast_sub hgt.le, hab, sub_self]
        have hd := (CharP.cast_eq_zero_iff (New.ResField v₁) p₁ _).mp hsub
        rw [h0, zero_dvd_iff] at hd; omega
    exact absurd hinj (not_injective_infinite_finite _)
  have hp := hp_or.resolve_right hp_ne
  refine ⟨hp, New.algebraMap_ResField_eq_zero.mp ?_⟩
  rw [map_natCast]; exact CharP.cast_eq_zero (New.ResField v₁) p₁

/-- Central `F`-idele `p₁^2` everywhere (`p₁ = char(ResField v₁)`), making `c_{p₁}^2 * g_Ut` integral. -/
def carayolUtShiftIdeleF (v₁ : New.FinPlace F) : (New.𝔸f F)ˣ :=
  (New.isUnit_natCast_finAdele (E := F) (carayolUtPrime_spec v₁).1.ne_zero).unit ^ 2

/-- Embedded `E_d`-idele `p₁^2` everywhere. -/
def carayolUtShiftIdele (v₁ : New.FinPlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : (New.𝔸f (cmCompositum F d))ˣ :=
  Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom (carayolUtShiftIdeleF v₁)

/-- Central similitude element `carayolUtShift D v₁ d ∈ Z(G'(𝔸_f))` with scale `p₁^4`. -/
def carayolUtShift (D : QuatAlg F) (v₁ : New.FinPlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : carayolSimilAdelic D d :=
  let E := cmCompositum F d
  let p₁ := ringChar (New.ResField v₁)
  let e_Ut := carayolUtShiftIdele v₁ d
  let u : carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom e_Ut
  ⟨u, by
    refine ⟨((p₁ ^ 4 : ℕ) : ℚ), 1, Nat.cast_pos.mpr (pow_pos (carayolUtPrime_spec v₁).1.pos 4), ?_⟩
    have he_val : e_Ut.val = (p₁ : New.𝔸f E) ^ 2 := by
      dsimp only [e_Ut, carayolUtShiftIdele, carayolUtShiftIdeleF]
      rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]
      change (New.finAdeleIncl F E (p₁ : New.𝔸f F)) ^ 2 = _
      rw [map_natCast]
    have hst : carayolStarAdelic u.val = u.val := by
      refine QuaternionAlgebra.ext ?_ (by simp [u, carayolCMInclAdelic, carayolStarAdelic])
        (by simp [u, carayolCMInclAdelic, carayolStarAdelic])
        (by simp [u, carayolCMInclAdelic, carayolStarAdelic])
      change star e_Ut.val = e_Ut.val
      rw [he_val]; exact (New.star_eq_adeleMap _).symm.trans (by simp)
    change u.val * carayolStarAdelic u.val = _
    rw [hst]
    refine QuaternionAlgebra.ext ?_ (by simp [u, carayolCMInclAdelic])
      (by simp [u, carayolCMInclAdelic]) (by simp [u, carayolCMInclAdelic])
    rw [show (u.val * u.val).re = e_Ut.val * e_Ut.val by simp [u, carayolCMInclAdelic], he_val,
      ← pow_add, show 2 + 2 = 4 from rfl]
    change (p₁ : New.𝔸f E) ^ 4 =
      New.finAdeleIncl ℚ E ((((p₁ ^ 4 : ℕ) : ℚ) : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))
    rw [Units.val_one, OneMemClass.coe_one, mul_one, ← Nat.cast_pow]
    simp only [map_natCast, Nat.cast_pow, map_pow]⟩

lemma carayolUtShift_fac (D : QuatAlg F) (v₁ : New.FinPlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    (carayolUtShift D v₁ d).1 =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (carayolUtShiftIdele v₁ d) :=
  rfl

lemma carayolUtShift_central (D : QuatAlg F) (v₁ : New.FinPlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) :
    g * carayolUtShift D v₁ d = carayolUtShift D v₁ d * g :=
  carayolCMIncl_central (carayolUtShift_fac D v₁ d) g

lemma carayolUtShift_scale (D : QuatAlg F) (v₁ : New.FinPlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolSimilScaleVal (carayolUtShift D v₁ d) = ((ringChar (New.ResField v₁) ^ 4 : ℕ) : ℚ) := by
  let E := cmCompositum F d
  let p₁ := ringChar (New.ResField v₁)
  let c := carayolUtShift D v₁ d
  have h₁ := c.property.choose_spec.choose_spec.2
  have he_val : (carayolUtShiftIdele v₁ d).val = (p₁ : New.𝔸f E) ^ 2 := by
    dsimp only [carayolUtShiftIdele, carayolUtShiftIdeleF]
    rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]
    change (New.finAdeleIncl F E (p₁ : New.𝔸f F)) ^ 2 = _
    rw [map_natCast]
  have h₂ : c.val.val * carayolStarAdelic c.val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((((p₁ ^ 4 : ℕ) : ℚ) : New.𝔸f ℚ) * (1 : (New.Ô ℚ)ˣ).val.val)) := by
    have hst : carayolStarAdelic c.val.val = c.val.val := by
      refine QuaternionAlgebra.ext ?_ (by simp [c, carayolUtShift, carayolCMInclAdelic, carayolStarAdelic])
        (by simp [c, carayolUtShift, carayolCMInclAdelic, carayolStarAdelic])
        (by simp [c, carayolUtShift, carayolCMInclAdelic, carayolStarAdelic])
      change star (carayolUtShiftIdele v₁ d).val = (carayolUtShiftIdele v₁ d).val
      rw [he_val]; exact (New.star_eq_adeleMap _).symm.trans (by simp)
    rw [hst]
    refine QuaternionAlgebra.ext ?_ (by simp [c, carayolUtShift, carayolCMInclAdelic])
      (by simp [c, carayolUtShift, carayolCMInclAdelic]) (by simp [c, carayolUtShift, carayolCMInclAdelic])
    rw [show (c.val.val * c.val.val).re = (carayolUtShiftIdele v₁ d).val * (carayolUtShiftIdele v₁ d).val by
        simp [c, carayolUtShift, carayolCMInclAdelic],
      he_val, ← pow_add, show 2 + 2 = 4 from rfl]
    change (p₁ : New.𝔸f E) ^ 4 =
      New.finAdeleIncl ℚ E ((((p₁ ^ 4 : ℕ) : ℚ) : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))
    rw [Units.val_one, OneMemClass.coe_one, mul_one, ← Nat.cast_pow]
    simp only [map_natCast, Nat.cast_pow, map_pow]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos c)
    (Nat.cast_pos.mpr (pow_pos (carayolUtPrime_spec v₁).1.pos 4))
    (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))

lemma carayolUtShift_localMatrix {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    let s_u : (New.LocField w₁)ˣ :=
      Units.map (New.evalAt w₁).toMonoidHom (carayolUtShiftIdele (w₁.below F) d)
    (carayolSimilLocalMatrixAt w₁ φ₁ (carayolUtShift D (w₁.below F) d)).val =
      s_u.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
  dsimp only
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
    (carayolUtShift D (w₁.below F) d).1.val) = _
  rw [carayolUtShift_fac, show carayolEvalAtE D (cmCompositum F d) w₁
      (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
        (carayolUtShiftIdele (w₁.below F) d)).val =
      ⟨(carayolUtShiftIdele (w₁.below F) d).val w₁, 0, 0, 0⟩ from
    QuaternionAlgebra.ext rfl rfl rfl rfl, carayolLocalAlgHomAt_smul]
  rfl

end UtCentralShift

section MatPsiHelpers

lemma evalAtE_singleAtE_self {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (u : New.FinPlace (cmCompositum F d)) (x : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u (carayolSingleAtE D d u x).val = x.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele u (x.val.re - 1)) u = x.val.re; simp)
    (by change New.singleAdele u x.val.imI u = x.val.imI; simp)
    (by change New.singleAdele u x.val.imJ u = x.val.imJ; simp)
    (by change New.singleAdele u x.val.imK u = x.val.imK; simp)

lemma evalAtE_singleAtE_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {w' u : New.FinPlace (cmCompositum F d)} (hne : w' ≠ u)
    (x : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
    carayolEvalAtE D (cmCompositum F d) w' (carayolSingleAtE D d u x).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u _) w' = 1; simp [New.singleAdele_of_ne hne])
    (by change New.singleAdele u _ w' = 0; simp [New.singleAdele_of_ne hne])
    (by change New.singleAdele u _ w' = 0; simp [New.singleAdele_of_ne hne])
    (by change New.singleAdele u _ w' = 0; simp [New.singleAdele_of_ne hne])

lemma localCarayolOrder_of_subring_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (K₀ : Subgroup (carayolSimilAdelic D d))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀) {u : carayolSimilAdelic D d} (hu : u ∈ K₀)
    (w' : New.FinPlace (cmCompositum F d)) :
    carayolEvalAtE D (cmCompositum F d) w' u.val.val ∈ localCarayolOrder 𝒪 d w' :=
  hNeat₀.hK_order u hu w'

omit [IsTotallyReal F] in
lemma localCarayolOrder_incl_scalar {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] (w' : New.FinPlace (cmCompositum F d)) {v : New.FinPlace F}
    (hw' : w'.below F = v) {c : New.LocField v} (hc : c ∈ New.LocInt v) :
    algebraMap (New.LocField w') (carayolLocalAlg D (cmCompositum F d) w')
        (carayolLocFieldIncl d w' (carayolLocCast hw' c)) ∈ localCarayolOrder 𝒪 d w' := by
  subst hw'
  have hmem : carayolLocFieldIncl d w' c ∈ New.LocInt w' := New.mem_LocInt.mpr
    ((New.v_locMap_le_one_iff (algebraMap F (cmCompositum F d)) rfl).mpr (New.mem_LocInt.mp hc))
  exact Subring.subset_closure (Or.inl ⟨⟨carayolLocFieldIncl d w' c, hmem⟩, rfl⟩)

lemma evalAtE_quat_cast {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w' : New.FinPlace (cmCompositum F d)) {v : New.FinPlace F}
    (hw' : w'.below F = v) (q : D.QuatAdelic) :
    carayolEvalAtE D (cmCompositum F d) w' (carayolQuatInclAdelic D (cmCompositum F d) q).val =
      carayolLocalQuatIncl D d w' (hw'.symm ▸ (D.evalAt v q).val) := by
  subst hw'; exact carayolEvalAtE_quatInclAdelic D d w' q

def matPsi {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w' : New.FinPlace (cmCompositum F d)) {v : New.FinPlace F} (hw' : w'.below F = v)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    Matrix (Fin 2) (Fin 2) (New.LocField v) →+* carayolLocalAlg D (cmCompositum F d) w' :=
  let qCast : D.atFinPlace v →+* D.atFinPlace (w'.below F) :=
    { toFun x := hw'.symm ▸ x
      map_one' := by subst hw'; rfl
      map_mul' _ _ := by subst hw'; rfl
      map_zero' := by subst hw'; rfl
      map_add' _ _ := by subst hw'; rfl }
  (carayolLocalQuatIncl D d w').comp (qCast.comp φ.symm.toRingHom)

lemma matPsi_smul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w' : New.FinPlace (cmCompositum F d)) {v : New.FinPlace F} (hw' : w'.below F = v)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (c : New.LocField v) (A : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    matPsi w' hw' φ (c • A) =
      algebraMap (New.LocField w') (carayolLocalAlg D (cmCompositum F d) w')
          (carayolLocFieldIncl d w' (carayolLocCast hw' c)) *
        matPsi w' hw' φ A := by
  subst hw'
  change carayolLocalQuatIncl D d w' (φ.symm (c • A)) = _
  rw [_root_.map_smul, show c • φ.symm A =
      algebraMap (New.LocField (w'.below F)) (D.atFinPlace (w'.below F)) c * φ.symm A from
    Algebra.smul_def c (φ.symm A), map_mul]
  congr 1; exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)

lemma matPsi_basis_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    (w' : New.FinPlace (cmCompositum F d)) {v : New.FinPlace F} (hw' : w'.below F = v)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (r : New.LocField v)
    (h12 : matPsi w' hw' φ !![1, 1; 0, 1] ∈ localCarayolOrder 𝒪 d w')
    (h21 : matPsi w' hw' φ !![1, 0; r, 1] ∈ localCarayolOrder 𝒪 d w') :
    matPsi w' hw' φ (Matrix.single 0 1 1) ∈ localCarayolOrder 𝒪 d w' ∧
    matPsi w' hw' φ (r • Matrix.single 1 0 1) ∈ localCarayolOrder 𝒪 d w' ∧
    matPsi w' hw' φ (r • Matrix.single 0 0 1) ∈ localCarayolOrder 𝒪 d w' ∧
    matPsi w' hw' φ (r • Matrix.single 1 1 1) ∈ localCarayolOrder 𝒪 d w' := by
  have he12 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) = !![1, 1; 0, 1] - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hr21 : r • (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) = !![1, 0; r, 1] - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hr00 : r • (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
      Matrix.single 0 1 1 * (r • Matrix.single 1 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hr11 : r • (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
      (r • Matrix.single 1 0 1) * Matrix.single 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have m12 : matPsi w' hw' φ (Matrix.single 0 1 1) ∈ localCarayolOrder 𝒪 d w' := by
    rw [he12, map_sub, map_one]; exact (localCarayolOrder 𝒪 d w').sub_mem h12 (localCarayolOrder 𝒪 d w').one_mem
  have m21 : matPsi w' hw' φ (r • Matrix.single 1 0 1) ∈ localCarayolOrder 𝒪 d w' := by
    rw [hr21, map_sub, map_one]; exact (localCarayolOrder 𝒪 d w').sub_mem h21 (localCarayolOrder 𝒪 d w').one_mem
  exact ⟨m12, m21, by rw [hr00, map_mul]; exact (localCarayolOrder 𝒪 d w').mul_mem m12 m21,
    by rw [hr11, map_mul]; exact (localCarayolOrder 𝒪 d w').mul_mem m21 m12⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma local_inv_nrd_mul_eq_star_inv {D : QuatAlg F} {v : New.FinPlace F}
    (x : (D.atFinPlace v)ˣ) :
    (⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ : D.atFinPlace v) * x.val = star (x⁻¹ : (D.atFinPlace v)ˣ).val := by
  have hxn : x.val * star x.val = ⟨quatNrd x.val, 0, 0, 0⟩ :=
    (QuaternionAlgebra.mul_star_eq_coe x.val).trans rfl
  have hn_ne : quatNrd x.val ≠ 0 := (x.isUnit.map (quatNrd : _ →*₀ _)).ne_zero
  have hinv_eq : (x⁻¹ : (D.atFinPlace v)ˣ).val = star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
    have hmul : x.val * (star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩) = 1 := by
      rw [← mul_assoc, hxn]; ext <;> simp [hn_ne]
    calc (x⁻¹ : (D.atFinPlace v)ˣ).val
        = (x⁻¹ : (D.atFinPlace v)ˣ).val * (x.val * (star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩)) := by
          rw [hmul, mul_one]
      _ = star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hinv_eq, star_mul, star_star]
  have hst_c : star (⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ : D.atFinPlace v) = ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
    ext <;> simp
  rw [hst_c]

end MatPsiHelpers

end Lib.HilbertGalois.Carayol
