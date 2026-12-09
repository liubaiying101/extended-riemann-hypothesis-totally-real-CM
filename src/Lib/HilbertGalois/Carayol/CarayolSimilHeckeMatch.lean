module

public import Lib.HilbertGalois.Carayol.CarayolSimilCongr
public import Lib.HilbertGalois.Carayol.CarayolSimilFactor
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolSimilCongrFactor
import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# `Dˣ(𝔸_f) ↔ G'(𝔸_f)` eigenform correspondence and twisted Hecke matching

Connects indefinite quaternionic eigenforms `f_D` on `Dˣ(𝔸_f)` (with central character `ω_D`) to
`G'(𝔸_f)`-eigenforms `carayolSimilExtend f_D χ` for any `χ : (𝔸_{E_d}^f)ˣ →* ℂˣ` extending `ω_D`:
1. `carayolSimilExtend`, `carayolSimilExtend_apply`, `carayolSimilExtend_mul_cm_quat`:
   well-defined extension along `G'(𝔸_f) ⊆ ι_E((𝔸_{E_d}^f)ˣ) · ι_D(Dˣ(𝔸_F^f))`.
2. `carayolSimilExtend_heckeT_eq` & `carayolSimilExtend_heckeS_eq`: exact twisted eigenvalue
   formulas `a'_T w = λ_w * a_T v` and `a'_S w = λ_w ^ 2 * a_S v` with
   `λ_w = (χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹`.
3. `carayolSimilExtend_iwahoriU_eq`: exact untwisted `U_t` action (`carayolSimilIwahoriU`).
4. `carayolHeckePoly_twist_comp`: exact polynomial twist identity for `carayolHeckePoly`.
5. `exists_congruenceSimil_right_inv` & `carayolSimilExtend_ratPos_equiv`: `carayolCongruenceSimil`
   right-invariance and `G'(ℚ)⁺`-equivariance.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

section SimilExtension

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Scalar inclusion `(𝔸_F^f)ˣ →* Dˣ(𝔸_F^f)` sending `c` to `⟨c, 0, 0, 0⟩`. -/
def carayolQuatScalarUnit (D : QuatAlg F) : (New.𝔸f F)ˣ →* D.QuatAdelic :=
  Units.map
    ({ toFun := fun c ↦ ⟨c, 0, 0, 0⟩, map_one' := by ext <;> simp,
       map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp,
       map_add' := fun _ _ ↦ by ext <;> simp } : New.𝔸f F →+* D.AdelicRing).toMonoidHom

omit [IsTotallyReal F] in
private lemma cmIncl_comm_quat {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (e : (New.𝔸f (cmCompositum F d))ˣ) (q : carayolAdelicUnits D (cmCompositum F d)) :
    q * Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e * q := by
  apply Units.ext
  change q.val * ⟨e.val, 0, 0, 0⟩ = ⟨e.val, 0, 0, 0⟩ * q.val
  rcases q.val with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

/-- Canonical diagonal embedding `G'(ℚ)⁺ →* G'(𝔸_f)`. -/
def carayolSimilRatPosToAdelic {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] : carayolSimilRatPos D d →* carayolSimilAdelic D d where
  toFun γ := ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ.1, by
    obtain ⟨q, hq_pos, hq⟩ := γ.property
    refine ⟨q, 1, hq_pos, ?_⟩
    have hst : carayolStarAdelic (carayolDiagEmbE D (cmCompositum F d) γ.1.val) =
        carayolDiagEmbE D (cmCompositum F d) (carayolStar γ.1.val) := by
      rcases γ.1.val with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [carayolStarAdelic, carayolDiagEmbE, carayolStar, quatMap, New.star_algebraMap_finAdele]
    change carayolDiagEmbE D _ γ.1.val * carayolStarAdelic (carayolDiagEmbE D _ γ.1.val) = _
    rw [hst, ← map_mul, hq]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Extension of `f_D : UpperHalfPlane → Dˣ(𝔸_F^f) → V` to `G'(𝔸_f)` along `G'(𝔸_f) ⊆ ι_E · ι_D`
using a character `χ : (𝔸_{E_d}^f)ˣ →* ℂˣ`. -/
def carayolSimilExtend {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f_D : UpperHalfPlane → D.QuatAdelic → V)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (z : UpperHalfPlane)
    (g : carayolSimilAdelic D d) : V :=
  let h := carayolSimilAdelic_factor_quat_cm g
  (χ h.choose : ℂ) • f_D z h.choose_spec.choose

/-- **Well-definedness of `carayolSimilExtend`**: if `f_D` has central character `ω_D` and `χ`
extends `ω_D` along `New.finAdeleIncl F E_d`, then for EVERY factorization `g.val = ι_E e * ι_D q`,
`carayolSimilExtend f_D χ z g = (χ e : ℂ) • f_D z q`. -/
theorem carayolSimilExtend_apply {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V}
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d)
    {e : (New.𝔸f (cmCompositum F d))ˣ} {q : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
      carayolQuatInclAdelic D (cmCompositum F d) q) :
    carayolSimilExtend f_D χ z g = (χ e : ℂ) • f_D z q := by
  let E := cmCompositum F d
  let h := carayolSimilAdelic_factor_quat_cm g
  let e₁ := h.choose; let q₁ := h.choose_spec.choose
  have h1 : g.val = Units.map (carayolCMInclAdelic D E).toMonoidHom e₁ * carayolQuatInclAdelic D E q₁ :=
    h.choose_spec.choose_spec
  change (χ e₁ : ℂ) • f_D z q₁ = (χ e : ℂ) • f_D z q
  have hrel : carayolQuatInclAdelic D E (q⁻¹ * q₁) =
      Units.map (carayolCMInclAdelic D E).toMonoidHom (e₁⁻¹ * e) := by
    have heq : Units.map (carayolCMInclAdelic D E).toMonoidHom e₁ * carayolQuatInclAdelic D E q₁ =
        Units.map (carayolCMInclAdelic D E).toMonoidHom e * carayolQuatInclAdelic D E q :=
      h1.symm.trans hg
    calc carayolQuatInclAdelic D E (q⁻¹ * q₁)
        = (carayolQuatInclAdelic D E q)⁻¹ *
            ((Units.map (carayolCMInclAdelic D E).toMonoidHom e₁)⁻¹ *
              (Units.map (carayolCMInclAdelic D E).toMonoidHom e₁ * carayolQuatInclAdelic D E q₁)) := by
            simp [map_mul, map_inv]
      _ = (carayolQuatInclAdelic D E q)⁻¹ *
            ((Units.map (carayolCMInclAdelic D E).toMonoidHom e₁)⁻¹ *
              (Units.map (carayolCMInclAdelic D E).toMonoidHom e * carayolQuatInclAdelic D E q)) := by
            rw [heq]
      _ = (carayolQuatInclAdelic D E q)⁻¹ *
            (Units.map (carayolCMInclAdelic D E).toMonoidHom (e₁⁻¹ * e) * carayolQuatInclAdelic D E q) := by
            simp only [map_mul, map_inv, mul_assoc]
      _ = Units.map (carayolCMInclAdelic D E).toMonoidHom (e₁⁻¹ * e) := by
            rw [← cmIncl_comm_quat, ← mul_assoc, inv_mul_cancel, one_mul]
  let r : D.QuatAdelic := q⁻¹ * q₁
  have hre : New.finAdeleIncl F E r.val.re = (e₁⁻¹ * e).val := congrArg (fun x ↦ x.val.re) hrel
  have himI : r.val.imI = 0 := New.adeleMap_injective (algebraMap F E) <|
    (congrArg (fun x ↦ x.val.imI) hrel).trans (map_zero _).symm
  have himJ : r.val.imJ = 0 := New.adeleMap_injective (algebraMap F E) <|
    (congrArg (fun x ↦ x.val.imJ) hrel).trans (map_zero _).symm
  have himK : r.val.imK = 0 := New.adeleMap_injective (algebraMap F E) <|
    (congrArg (fun x ↦ x.val.imK) hrel).trans (map_zero _).symm
  have hrinv : r⁻¹.val.imI = 0 ∧ r⁻¹.val.imJ = 0 ∧ r⁻¹.val.imK = 0 := by
    have hrel' := congrArg (·⁻¹) hrel
    rw [← map_inv, ← map_inv] at hrel'
    exact ⟨New.adeleMap_injective (algebraMap F E) ((congrArg (fun x ↦ x.val.imI) hrel').trans (map_zero _).symm),
      New.adeleMap_injective (algebraMap F E) ((congrArg (fun x ↦ x.val.imJ) hrel').trans (map_zero _).symm),
      New.adeleMap_injective (algebraMap F E) ((congrArg (fun x ↦ x.val.imK) hrel').trans (map_zero _).symm)⟩
  let c : (New.𝔸f F)ˣ :=
    ⟨r.val.re, r⁻¹.val.re,
      by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (mul_inv_cancel r))
         simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
           himI, himJ, himK, hrinv.1, hrinv.2.1, hrinv.2.2, zero_mul, mul_zero, add_zero, sub_zero] at hmul
         exact hmul,
      by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (inv_mul_cancel r))
         simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
           himI, himJ, himK, hrinv.1, hrinv.2.1, hrinv.2.2, zero_mul, mul_zero, add_zero, sub_zero] at hmul
         exact hmul⟩
  have hr_eq : r = carayolQuatScalarUnit D c := Units.ext (QuaternionAlgebra.ext rfl himI himJ himK)
  have hc_incl : Units.map (New.finAdeleIncl F E).toMonoidHom c = e₁⁻¹ * e := Units.ext hre
  have hq1_eq : q₁ = q * carayolQuatScalarUnit D c := by rw [← hr_eq]; simp [r]
  have he1_eq : e₁ * Units.map (New.finAdeleIncl F E).toMonoidHom c = e := by rw [hc_incl, mul_inv_cancel_left]
  rw [hq1_eq, hω c z q, smul_smul, ← Units.val_mul, ← hχ c, ← map_mul, he1_eq]

/-- Right multiplication of `carayolSimilExtend` by `h` with `h.val = ι_E e_h * ι_D q_h`. -/
theorem carayolSimilExtend_mul_cm_quat {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (z : UpperHalfPlane) (g h : carayolSimilAdelic D d)
    {e_g e_h : (New.𝔸f (cmCompositum F d))ˣ} {q_g q_h : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g)
    (hh : h.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_h *
      carayolQuatInclAdelic D (cmCompositum F d) q_h) :
    carayolSimilExtend f_D χ z (g * h) = (χ e_h : ℂ) • ((χ e_g : ℂ) • f_D z (q_g * q_h)) := by
  have hgh : (g * h).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_g * e_h) *
        carayolQuatInclAdelic D (cmCompositum F d) (q_g * q_h) := by
    change g.val * h.val = _
    rw [hg, hh, map_mul, map_mul, mul_assoc, ← mul_assoc (carayolQuatInclAdelic D _ q_g),
      cmIncl_comm_quat, mul_assoc, ← mul_assoc]
  rw [carayolSimilExtend_apply hω hχ z (g * h) hgh, map_mul, Units.val_mul, mul_comm (χ e_g : ℂ), mul_smul]

/-- **Split-place `T_v` eigenvalue twist formula**: at a split place `w` (`star w ≠ w`) over `v`,
if `f_D` is a `T_v`-eigenform with eigenvalue `a_T v` and `χ` is unramified at `star w`, then
`carayolSimilExtend f_D χ` is a `G'`-Hecke eigenform with eigenvalue
`λ_w * a_T v` where `λ_w = (χ (locIdele (star w) ϖ_{star w}))⁻¹`. -/
theorem carayolSimilExtend_heckeT_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup D.QuatAdelic}
    {f_D : UpperHalfPlane → D.QuatAdelic → V}
    (hfK : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f_D z (g * u) = f_D z g)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax : IsMaximalCompactAt D K (w.below F) φ_v)
    [Fintype (CarayolDim1Subspace (w.below F))]
    (hunr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 → χ (New.locIdele (star w) u) = 1)
    {a_T : ℂ} (hT : indefQuatHeckeT D (w.below F) φ_v K f_D = a_T • f_D)
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    (∑ L : CarayolDim1Subspace (w.below F),
        carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L)) =
      ((((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ) * a_T) •
        carayolSimilExtend f_D χ z g := by
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  let lam : ℂ := (((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ)
  have hterm (L : CarayolDim1Subspace (w.below F)) :
      carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L) =
        lam • ((χ e_g : ℂ) • f_D z (q_g * carayolCosetElem D (w.below F) φ_v L.1)) := by
    have hbot : L.1 ≠ ⊥ := fun h ↦ by have h0 := L.2; rw [h, finrank_bot] at h0; exact absurd h0 (by decide)
    have htop : L.1 ≠ ⊤ := fun h ↦ by
      have h2 := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at h2; exact absurd h2 (by decide)
    have hcos : carayolCosetElem D (w.below F) φ_v L.1 = D.singleQuatUnit (w.below F)
        (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))) := by
      simp [carayolCosetElem, hbot, htop]
    rw [carayolSimilCosetElem,
      carayolSimilExtend_mul_cm_quat hω hχ z g _ hg (carayolSplitUnitElem_eq_cm_mul_quat w hstar _),
      carayolSplitCentralFactor_coset_val w hstar φ_v L hunr, ← hcos]
  simp_rw [hterm, ← Finset.smul_sum]
  have hsum : (∑ L : CarayolDim1Subspace (w.below F), f_D z (q_g * carayolCosetElem D (w.below F) φ_v L.1)) =
      a_T • f_D z q_g := by
    rw [← indefQuatHeckeT_eq_sum_carayolDim1Subspace D (w.below F) φ_v hmax f_D hfK z q_g, hT]; rfl
  rw [hsum, carayolSimilExtend_apply hω hχ z g hg, smul_comm (χ e_g : ℂ) a_T, smul_smul]

/-- **Split-place `S_v` eigenvalue twist formula**: `carayolSimilExtend f_D χ` has `carayolSimilS`
eigenvalue `λ_w ^ 2 * a_S v`. -/
theorem carayolSimilExtend_heckeS_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hunr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 → χ (New.locIdele (star w) u) = 1)
    {a_S : ℂ}
    (hS : ∀ (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))) =
        a_S • f_D z g)
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    carayolSimilExtend f_D χ z (g * carayolSimilS w hstar φ_v) =
      ((((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ) ^ 2 * a_S) •
        carayolSimilExtend f_D χ z g := by
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  rw [carayolSimilS, carayolSplitHeckeElem_eq_splitUnitElem,
    carayolSimilExtend_mul_cm_quat hω hχ z g _ hg (carayolSplitUnitElem_eq_cm_mul_quat w hstar _),
    carayolSplitCentralFactor_S_val w hstar φ_v hunr,
    show D.singleQuatUnit (w.below F) (Units.map φ_v.symm.toMonoidHom
      (TauCeti.diagGL ![New.uniformizer (w.below F), New.uniformizer (w.below F)])) =
      D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F)) from rfl,
    hS z q_g, carayolSimilExtend_apply hω hχ z g hg, Units.val_pow_eq_pow_val,
    smul_comm (χ e_g : ℂ) a_S, smul_smul]

/-- **Untwisted `U_t` action**: `carayolSimilIwahoriU` has ZERO `χ`-twist, acting directly via
`D.diagAtPlace (w.below F) φ_v ϖ ϖ⁻¹`. -/
theorem carayolSimilExtend_iwahoriU_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d)
    {e_g : (New.𝔸f (cmCompositum F d))ˣ} {q_g : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g) :
    carayolSimilExtend f_D χ z (g * carayolSimilIwahoriU w hstar φ_v) =
      (χ e_g : ℂ) • f_D z (q_g * D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F))
        (New.uniformizer (w.below F))⁻¹) := by
  obtain ⟨_, hU_eq⟩ := carayolSimilIwahoriU_eq_d1ToSimil w hstar φ_v
  have hU_fac : (carayolSimilIwahoriU w hstar φ_v).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom 1 *
        carayolQuatInclAdelic D (cmCompositum F d)
          (D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))⁻¹) := by
    rw [hU_eq, map_one, one_mul]; rfl
  rw [carayolSimilExtend_mul_cm_quat hω hχ z g _ hg hU_fac, map_one, Units.val_one, one_smul]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
/-- **Polynomial twist identity**: substituting `C c⁻¹ * X` into `carayolHeckePoly q a b` and
scaling by `C (c ^ 2)` recovers `carayolHeckePoly q (c * a) (c ^ 2 * b)`. -/
theorem carayolHeckePoly_twist_comp {R : Type*} [Field R] (q : ℕ) (a b : R) {c : R} (hc : c ≠ 0) :
    (carayolHeckePoly q a b).comp (C c⁻¹ * X) =
      C (c⁻¹ ^ 2) * carayolHeckePoly q (c * a) (c ^ 2 * b) := by
  unfold carayolHeckePoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, mul_pow, ← C_pow]
  rw [mul_add, mul_sub]; congr 1
  · congr 1; rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2; field_simp [hc]
  · rw [← C_mul]; congr 1; field_simp [hc]

/-- **Congruence-level right invariance**: for open `K ≤ Dˣ(𝔸_F^f)` and `χ` with open kernel,
there exists `M > 0` such that `carayolSimilExtend f_D χ` is right `carayolCongruenceSimil 𝒪 d M`-invariant. -/
theorem exists_congruenceSimil_right_inv {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic))
    {f_D : UpperHalfPlane → D.QuatAdelic → V}
    (hfK : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f_D z (g * u) = f_D z g)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} (hχ_open : IsOpen (χ.ker : Set (New.𝔸f (cmCompositum F d))ˣ))
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a) :
    ∃ M : ℕ, 0 < M ∧ ∀ k ∈ carayolCongruenceSimil 𝒪 d M, ∀ (z : UpperHalfPlane) (g : carayolSimilAdelic D d),
      carayolSimilExtend f_D χ z (g * k) = carayolSimilExtend f_D χ z g := by
  obtain ⟨M, hM, hfac⟩ := exists_congruenceSimil_factor_mem 𝒪 d hK hχ_open
  refine ⟨M, hM, fun k hk z g ↦ ?_⟩
  obtain ⟨e_k, q_k, he_k, hq_k, hk_eq⟩ := hfac k hk
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  rw [carayolSimilExtend_mul_cm_quat hω hχ z g k hg hk_eq, MonoidHom.mem_ker.mp he_k,
    Units.val_one, one_smul, hfK q_k hq_k, carayolSimilExtend_apply hω hχ z g hg]

/-- **`G'(ℚ)⁺`-equivariance**: any `γ ∈ carayolSimilRatPos D d` factors as `γ = e • ι(d₀)` with
`d₀ ∈ D.plusGroup τ₀`, and left translation by `carayolSimilRatPosToAdelic γ` pulls out `χ(principalIdele e)`
times left translation by `D.diagEmb d₀`. -/
theorem carayolSimilExtend_ratPos_equiv {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (γ : carayolSimilRatPos D d) :
    ∃ (d₀ : D.Carrierˣ) (e : (cmCompositum F d)ˣ),
      d₀ ∈ D.plusGroup τ₀ ∧
      γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val ∧
      ∀ (z : UpperHalfPlane) (g : carayolSimilAdelic D d)
        (e_g : (New.𝔸f (cmCompositum F d))ˣ) (q_g : D.QuatAdelic),
        g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
          carayolQuatInclAdelic D (cmCompositum F d) q_g →
        carayolSimilExtend f_D χ z (carayolSimilRatPosToAdelic γ * g) =
          (χ (New.principalIdele e) : ℂ) • ((χ e_g : ℂ) • f_D z (D.diagEmb d₀ * q_g)) := by
  obtain ⟨q_pos, hq_pos, hγ_star⟩ := γ.property
  have hmem_rat : γ.1 ∈ carayolSimilRat D d := ⟨Units.mk0 q_pos hq_pos.ne', hγ_star⟩
  obtain ⟨d₀, e, q_u, hγ_eq, hnorm⟩ := (mem_carayolSimilRat_iff γ.1).mp hmem_rat
  have hq_eq : (q_u : ℚ) = q_pos := by
    have h1 := congrArg QuaternionAlgebra.re hγ_star
    have hre1 : (γ.1.val * carayolStar γ.1.val).re =
        algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e.val * star e.val) := by
      rw [hγ_eq]
      have hst : carayolStar (e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val) =
          star e.val • quatMap (algebraMap F (cmCompositum F d)) (star d₀.val) := by
        rcases d₀.val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [carayolStar, quatMap, smul_eq_mul, cmCompositum_star_algebraMap]
      rw [hst, smul_mul_assoc, mul_smul_comm, ← map_mul]
      have hmn : d₀.val * star d₀.val = ⟨D.nrd d₀.val, 0, 0, 0⟩ := by
        rcases d₀.val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [QuatAlg.nrd, quatNrd] <;> ring
      rw [hmn, smul_smul]; simp [quatMap, smul_eq_mul, mul_comm]
    have h2 : (γ.1.val * carayolStar γ.1.val).re = (q_u : cmCompositum F d) := hre1.trans hnorm
    exact Rat.cast_injective (h2.symm.trans h1)
  have hd₀_pos : d₀ ∈ D.plusGroup τ₀ := by
    show 0 < HilbertModularForms.realEmb τ₀ (D.nrd d₀.val)
    have h_emb := congrArg (cmEmbAt F d τ₀) hnorm
    rw [map_mul, map_mul, (cmEmbAt_spec d τ₀).1, (cmEmbAt_spec d τ₀).2.2, map_ratCast, hq_eq] at h_emb
    have hnsq : cmEmbAt F d τ₀ e.val * star (cmEmbAt F d τ₀ e.val) = (Complex.normSq (cmEmbAt F d τ₀ e.val) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hnsq] at h_emb
    have hre : HilbertModularForms.realEmb τ₀ (D.nrd d₀.val) * Complex.normSq (cmEmbAt F d τ₀ e.val) = (q_pos : ℝ) := by
      exact_mod_cast h_emb
    exact pos_of_mul_pos_left (hre.symm ▸ (Rat.cast_pos.mpr hq_pos)) (Complex.normSq_nonneg _)
  refine ⟨d₀, e, hd₀_pos, hγ_eq, fun z g e_g q_g hg ↦ ?_⟩
  have hdiag : (carayolSimilRatPosToAdelic γ).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (New.principalIdele e) *
        carayolQuatInclAdelic D (cmCompositum F d) (D.diagEmb d₀) := by
    apply Units.ext
    change quatMap (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))) γ.1.val =
      (⟨algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) e.val, 0, 0, 0⟩ :
          carayolAdelicAlg D (cmCompositum F d)) *
        carayolQuatInclRing D (cmCompositum F d) (quatMap (algebraMap F (New.𝔸f F)) d₀.val)
    rw [hγ_eq]
    rcases d₀.val with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [quatMap, carayolQuatInclRing, New.adeleMap_algebraMap, smul_eq_mul]
  have hprod : (carayolSimilRatPosToAdelic γ * g).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (New.principalIdele e * e_g) *
        carayolQuatInclAdelic D (cmCompositum F d) (D.diagEmb d₀ * q_g) := by
    change (carayolSimilRatPosToAdelic γ).val * g.val = _
    rw [hdiag, hg, map_mul, map_mul, mul_assoc, ← mul_assoc (carayolQuatInclAdelic D (cmCompositum F d) _),
      cmIncl_comm_quat, mul_assoc, ← mul_assoc]
  rw [carayolSimilExtend_apply hω hχ z _ hprod, map_mul, Units.val_mul, mul_smul]

end SimilExtension

end Lib.HilbertGalois.Carayol
