module

public import Lib.HilbertGalois.BaseChange.LocalTameCosets
public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets

/-!
# The explicit `U_{u,x}` operator and its relations with `T_u`

For a uniformizer `x` of `F_u`, `tameExplicitU D u φ_u x = ∑_{b ∈ k_u} R(n(b̃) diag(x, 1))`:
* `quatHeckeT_eq_tameExplicitU_add`: `T_u = tameExplicitU + R(diag(1, x))` on functions invariant
  under a level maximal compact at `u` (for ANY uniformizer `x`, not only `New.uniformizer u`);
* `tameExplicitU_rightTranslate_diag`: `tameExplicitU (R(diag(1, x)) f) = (#k_u * ω(x)) • f`;
* `rightTranslate_diag_mem_formsChar`: `R(diag(1, x)) f` has level `K'` when `K'_u ≤ Γ₀(u)`;
* `quatHeckeOp_eq_tameExplicitU`: the Hecke operator of `diag(x, 1)` at level `K'` is
  `tameExplicitU` when `K'_u` satisfies the conjugation-stability hypothesis `hK'_conj`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameHeckeRel

variable {F : Type} [Field F] [NumberField F]

/-- The explicit operator `∑_{b ∈ k_u} R(n(b̃) diag(x, 1))` (`U_{u,x}` at Iwahori level). -/
def tameExplicitU (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (x : (New.LocField u)ˣ) {V : Type*} [AddCommGroup V] [Module ℂ V] :
    (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) :=
  ∑ᶠ b : New.ResField u, quatRightTranslate (quatLocEmb D u φ_u (tameUpperRep x b))

variable {D : QuatAlg F} {u : New.FinPlace F}
  {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma continuous_adelicRing_equiv (D : QuatAlg F) :
    Continuous (⇑(QuaternionAlgebra.equivTuple
      (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) :
      D.AdelicRing → Fin 4 → New.𝔸f F) :=
  continuous_induced_dom

@[fun_prop] private lemma continuous_adelicRing_re (D : QuatAlg F) :
    Continuous (fun x : D.AdelicRing ↦ x.re) :=
  (continuous_apply 0).comp (continuous_adelicRing_equiv D)

@[fun_prop] private lemma continuous_adelicRing_imI (D : QuatAlg F) :
    Continuous (fun x : D.AdelicRing ↦ x.imI) :=
  (continuous_apply 1).comp (continuous_adelicRing_equiv D)

@[fun_prop] private lemma continuous_adelicRing_imJ (D : QuatAlg F) :
    Continuous (fun x : D.AdelicRing ↦ x.imJ) :=
  (continuous_apply 2).comp (continuous_adelicRing_equiv D)

@[fun_prop] private lemma continuous_adelicRing_imK (D : QuatAlg F) :
    Continuous (fun x : D.AdelicRing ↦ x.imK) :=
  (continuous_apply 3).comp (continuous_adelicRing_equiv D)

private lemma continuousMul_adelicRing (D : QuatAlg F) : ContinuousMul D.AdelicRing := ⟨by
  have h : Continuous (⇑(QuaternionAlgebra.equivTuple
      (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) ∘
      fun p : D.AdelicRing × D.AdelicRing ↦ p.1 * p.2) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;>
      simp only [Function.comp_def, QuaternionAlgebra.equivTuple, Equiv.coe_fn_mk,
        Fin.isValue, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
      fun_prop
  exact continuous_induced_rng.mpr h⟩

/-- Pointwise formula for `tameExplicitU`. -/
theorem tameExplicitU_apply (x : (New.LocField u)ˣ) (f : D.QuatAdelic → V) (g : D.QuatAdelic) :
    tameExplicitU D u φ_u x f g =
      ∑ᶠ b : New.ResField u, f (g * quatLocEmb D u φ_u (tameUpperRep x b)) := by
  classical
  have : Fintype (New.ResField u) := Fintype.ofFinite _
  simp only [tameExplicitU, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- **`T_u` through an arbitrary uniformizer**: on right-`K`-invariant functions (`K` maximal
compact at `u`), `T_u = ∑_b R(n(b̃) diag(x, 1)) + R(diag(1, x))`. -/
theorem quatHeckeT_eq_tameExplicitU_add {K : Subgroup D.QuatAdelic}
    (hK_max : IsMaximalCompactAt D K u φ_u) {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {f : D.QuatAdelic → V}
    (hf : ∀ w ∈ K, ∀ g : D.QuatAdelic, f (g * w) = f g) :
    quatHeckeT D u φ_u K f =
      tameExplicitU D u φ_u x f + quatRightTranslate (D.diagAtPlace u φ_u 1 x) f := by
  classical
  have : Fintype (New.ResField u) := Fintype.ofFinite _
  obtain ⟨hmem, hcover, hinj⟩ := locMaxCompact_tame_coset_reps u hx
  have hT := quatHeckeOp_eq_sum_of_local_reps (isLocalLevelAt_of_isMaximalCompactAt hK_max)
    hmem hcover hinj hf
  change quatHeckeOp (D.diagAtPlace u φ_u (New.uniformizer u) 1) K f = _
  rw [← quatLocEmb_diagGL, hT, Fintype.sum_option, add_comm]
  congr 1
  simp only [tameExplicitU, finsum_eq_sum_of_fintype, LinearMap.sum_apply, tameSphRep,
    Option.elim_some]

/-- **`U ∘ R(diag(1, x))`**: for right-`K`-invariant `f` with central character `ω`,
`tameExplicitU (R(diag(1, x)) f) = (#k_u * ω(x)) • f` (as `n(b̃) diag(x, 1) diag(1, x)` is
`n(b̃)` times the scalar `x`). -/
theorem tameExplicitU_rightTranslate_diag {K : Subgroup D.QuatAdelic}
    (hK_max : IsMaximalCompactAt D K u φ_u) (x : (New.LocField u)ˣ) {f : D.QuatAdelic → V}
    (hf : ∀ w ∈ K, ∀ g : D.QuatAdelic, f (g * w) = f g) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω : ∀ (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic), f (g * D.scalarAdelic z) = (ω z : ℂ) • f g) :
    tameExplicitU D u φ_u x (quatRightTranslate (D.diagAtPlace u φ_u 1 x) f) =
      ((Nat.card (New.ResField u) : ℂ) * (ω (New.locIdele u x) : ℂ)) • f := by
  classical
  have : Fintype (New.ResField u) := Fintype.ofFinite _
  ext1 g
  rw [tameExplicitU_apply, finsum_eq_sum_of_fintype]
  have hterm : ∀ b : New.ResField u,
      (quatRightTranslate (D.diagAtPlace u φ_u 1 x) f)
        (g * quatLocEmb D u φ_u (tameUpperRep x b)) = (ω (New.locIdele u x) : ℂ) • f g := by
    intro b
    change f (g * quatLocEmb D u φ_u (tameUpperRep x b) * D.diagAtPlace u φ_u 1 x) = _
    have hdiag_eq : tameUpperRep x b * TauCeti.diagGL ![1, x] =
        Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) *
          Matrix.GeneralLinearGroup.scalar (Fin 2) x := by
      rw [tameUpperRep, mul_assoc]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hkb : quatLocEmb D u φ_u (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b)) ∈ K := by
      let bInt : New.LocInt u := ⟨tameResLift u b, New.mem_LocInt.mpr (val_tameResLift_le u b)⟩
      have hmap : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))
          (Matrix.GeneralLinearGroup.upperRightHom bInt) =
          Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [bInt]
      rw [← hmap]
      exact hK_max.1 _
    rw [← quatLocEmb_diagGL 1 x, mul_assoc g, ← map_mul, hdiag_eq, map_mul, quatLocEmb_scalar,
      ← mul_assoc g, hω, hf _ hkb g]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Pi.smul_apply, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]

/-- **Level of `R(diag(1, x)) f`**: if `f` has level `K` (maximal compact at `u`) and central
character `ω`, and `K' ≤ K` has `u`-component `K'_u ≤ Γ₀(u)`, then `R(diag(1, x)) f` has level
`K'` and central character `ω`. -/
theorem rightTranslate_diag_mem_formsChar [NumberField.IsTotallyReal F] {k : ℕ}
    {K K' : Subgroup D.QuatAdelic} (hK'_le : K' ≤ K) (hK_max : IsMaximalCompactAt D K u φ_u)
    {K'_u : Subgroup (GL (Fin 2) (New.LocField u))} (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1) {ω : (New.𝔸f F)ˣ →* ℂˣ} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar D k K ω) :
    quatRightTranslate (D.diagAtPlace u φ_u 1 x) f ∈ DefiniteQuatFormsChar D k K' ω := by
  let : ContinuousMul D.AdelicRing := continuousMul_adelicRing D
  let h := D.diagAtPlace u φ_u 1 x
  refine ⟨⟨hf.1.1.comp_continuous (continuous_mul_const h), ?_, ?_⟩, ?_⟩
  · intro γ g
    change f ((D.diagEmb γ * g) * h) = D.weightRep (QuatWeight.parallel k) γ (f (g * h))
    rw [mul_assoc, hf.1.2.1 γ (g * h)]
  · intro w hw g
    change f (g * w * h) = f (g * h)
    have hconj : h⁻¹ * w * h ∈ K := by
      change (quatLocEmb D u φ_u (TauCeti.diagGL ![1, x]))⁻¹ * w *
        quatLocEmb D u φ_u (TauCeti.diagGL ![1, x]) ∈ K
      refine quatLocEmb_conj_mem (hK'_le hw) (TauCeti.diagGL ![1, x]) ?_ ?_
      · exact (isLocalLevelAt_of_isMaximalCompactAt hK_max).1 _
          ((isLocalLevelAt_of_isMaximalCompactAt hK_max).2 w (hK'_le hw))
      · exact quatLocEmb_mem_of_isMaximalCompactAt hK_max
          (conj_diag_one_mem_locMaxCompact hx (hK'_gamma0 (hK'_lev.2 w hw)))
    rw [show g * w * h = (g * h) * (h⁻¹ * w * h) by group, hf.1.2.2 _ hconj (g * h)]
  · intro z g
    change f (g * D.scalarAdelic z * h) = (ω z : ℂ) • f (g * h)
    have hcomm : D.scalarAdelic z * h = h * D.scalarAdelic z := Units.ext <| by
      simpa [QuatAlg.scalarAdelic] using Algebra.commutes (z : New.𝔸f F) (h : D.AdelicRing)
    rw [mul_assoc g, hcomm, ← mul_assoc g, hf.2 z (g * h)]

/-- **`U_{u,x}` at level `K'`**: if `K'` has `u`-component `N(𝓞_u) ≤ K'_u ≤ Γ₀(u)` stable under
`g ↦ diag(x, 1)⁻¹ g diag(x, 1)` on its elements with `g 0 1 ∈ u 𝓞_u`, then on right-`K'`-invariant
functions the Hecke operator of `diag(x, 1)` is `tameExplicitU`. -/
theorem quatHeckeOp_eq_tameExplicitU {K' : Subgroup D.QuatAdelic}
    {K'_u : Subgroup (GL (Fin 2) (New.LocField u))} (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1)
    (hK'_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ K'_u)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (hK'_conj : ∀ g ∈ K'_u, Valued.v (g.val 0 1) ≤ WithZero.exp (-1) →
      (TauCeti.diagGL ![x, 1])⁻¹ * g * TauCeti.diagGL ![x, 1] ∈ K'_u)
    {h : D.QuatAdelic → V} (hh : ∀ w ∈ K', ∀ g : D.QuatAdelic, h (g * w) = h g) :
    quatHeckeOp (D.diagAtPlace u φ_u x 1) K' h = tameExplicitU D u φ_u x h := by
  classical
  have : Fintype (New.ResField u) := Fintype.ofFinite _
  obtain ⟨hmem, hcover, hinj⟩ := tameLevel_coset_reps hx hK'_gamma0 hK'_unip hK'_conj
  rw [← quatLocEmb_diagGL x 1, quatHeckeOp_eq_sum_of_local_reps hK'_lev hmem hcover hinj hh]
  simp only [tameExplicitU, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

end TameHeckeRel

end Lib.HilbertGalois.BaseChange
