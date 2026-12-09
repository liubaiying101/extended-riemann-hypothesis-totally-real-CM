module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchAway
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConjLoc
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinGL
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDef
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfIndef
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferCenter
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv2
import Mathlib.Tactic.Lemma

/-!
# Elliptic orbital matching helpers

Local linear compatibility `locEmb_lin_compat`, away double-coset bijection relation, and
termwise away/local subgroup identification for `orbital_indef_eq_neg_def`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma locEmb_lin_compat {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits)
    {δ' : D_v₀.Carrierˣ} (hnc' : δ' ∉ D_v₀.centerUnits)
    (htr : D_inf.trd δ.val = D_v₀.trd δ'.val) (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val)
    (hnc_γ : ¬ ∃ c : New.LocField v₀,
      (locEmbGL D_inf v₀ φ_v₀ δ).val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ' : (locEmbDiv D_v₀ v₀ δ').val.imI ≠ 0 ∨
      (locEmbDiv D_v₀ v₀ δ').val.imJ ≠ 0 ∨ (locEmbDiv D_v₀ v₀ δ').val.imK ≠ 0)
    (htr_loc : Matrix.trace (locEmbGL D_inf v₀ φ_v₀ δ).val = quatTrd (locEmbDiv D_v₀ v₀ δ').val)
    (hnrd_loc : ((locEmbGL D_inf v₀ φ_v₀ δ).det : New.LocField v₀) =
      quatNrd (locEmbDiv D_v₀ v₀ δ').val)
    (t : elemCentralizer δ) :
    localCentralizerIso hnc_γ hnc_δ' htr_loc hnrd_loc
        ⟨locEmbGL D_inf v₀ φ_v₀ t.1, Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
          rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t.1 = t.1 * δ from t.2.symm]⟩ =
      ⟨locEmbDiv D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd t).1,
        Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
          rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul,
            show δ' * (quatCentralizerIso hnc hnc' htr hnrd t).1 =
              (quatCentralizerIso hnc hnc' htr hnrd t).1 * δ' from
              (quatCentralizerIso hnc hnc' htr hnrd t).2.symm]⟩ := by
  obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb D_inf.ha D_inf.hb (quat_not_center_im_ne hnc)
    (congrArg Units.val t.2)
  have hab' := quatCentralizerIso_apply_lin hnc hnc' htr hnrd t hab
  have hqm {D : QuatAlg F} (x : D.Carrier) :
      quatMap (algebraMap F (New.LocField v₀)) (a • (1 : D.Carrier) + b • x) =
        algebraMap F (New.LocField v₀) a • 1 +
          algebraMap F (New.LocField v₀) b • quatMap (algebraMap F (New.LocField v₀)) x :=
    QuaternionAlgebra.ext
      (by change algebraMap F _ (a * 1 + b * x.re) = _; rw [map_add, map_mul, map_mul, map_one]; rfl)
      (by change algebraMap F _ (a * 0 + b * x.imI) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
      (by change algebraMap F _ (a * 0 + b * x.imJ) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
      (by change algebraMap F _ (a * 0 + b * x.imK) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
  have hgl_lin : (locEmbGL D_inf v₀ φ_v₀ t.1).val =
      algebraMap F (New.LocField v₀) a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) +
        algebraMap F (New.LocField v₀) b • (locEmbGL D_inf v₀ φ_v₀ δ).val := by
    change φ_v₀ (D_inf.evalAt v₀ (D_inf.diagEmb t.1)).1 =
      _ • 1 + _ • φ_v₀ (D_inf.evalAt v₀ (D_inf.diagEmb δ)).1
    rw [evalAt_diagEmb_sjl, evalAt_diagEmb_sjl, hab, hqm, map_add, map_smul, map_smul, map_one]
  have hdiv_lin : (locEmbDiv D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd t).1).val =
      algebraMap F (New.LocField v₀) a • (1 : D_v₀.atFinPlace v₀) +
        algebraMap F (New.LocField v₀) b • (locEmbDiv D_v₀ v₀ δ').val := by
    change (D_v₀.evalAt v₀ (D_v₀.diagEmb _)).1 =
      _ • 1 + _ • (D_v₀.evalAt v₀ (D_v₀.diagEmb δ')).1
    rw [evalAt_diagEmb_sjl, evalAt_diagEmb_sjl, hab', hqm]
  have hloc := localCentralizerIso_apply_lin hnc_γ hnc_δ' htr_loc hnrd_loc
    ⟨locEmbGL D_inf v₀ φ_v₀ t.1, Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
      rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t.1 = t.1 * δ from t.2.symm]⟩ hgl_lin
  exact Subtype.ext (Units.ext (hloc.trans hdiv_lin.symm))

omit [IsTotallyReal F] in
lemma elliptic_away_rel {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits)
    {δ' : D_v₀.Carrierˣ} (hnc' : δ' ∉ D_v₀.centerUnits)
    (htr : D_inf.trd δ.val = D_v₀.trd δ'.val) (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val)
    (h₀ : quatAwaySubgroup D_v₀ v₀)
    (hconj : ∀ t : elemCentralizer δ,
      h₀⁻¹ * awayEmb D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd t).1 * h₀ =
        iso.toMulEquiv (awayEmb D_inf v₀ t.1))
    (g₁ g₂ : quatAwaySubgroup D_inf v₀) :
    (sjlDoubleCoset (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ)).r g₁ g₂ ↔
      (sjlDoubleCoset (awayEmb D_v₀ v₀) (indefAwaySubgroup iso) (elemCentralizer δ')).r
        (h₀ * iso.toMulEquiv g₁) (h₀ * iso.toMulEquiv g₂) := by
  let ψ := quatCentralizerIso hnc hnc' htr hnrd
  constructor
  · rintro ⟨t, u, h⟩
    refine ⟨ψ t, ⟨iso.toMulEquiv u.1, u.1, u.2, rfl⟩, ?_⟩
    have ht' : awayEmb D_v₀ v₀ (ψ t).1 = h₀ * iso.toMulEquiv (awayEmb D_inf v₀ t.1) * h₀⁻¹ := by
      have hc := hconj t
      change h₀⁻¹ * awayEmb D_v₀ v₀ (ψ t).1 * h₀ = iso.toMulEquiv (awayEmb D_inf v₀ t.1) at hc
      rw [← hc]; group
    rw [h, map_mul, map_mul, ht']; simp only [mul_assoc, inv_mul_cancel_left]
  · rintro ⟨t', u', h⟩
    obtain ⟨u, hu, hu_eq⟩ := u'.2
    have hc := hconj (ψ.symm t')
    have ht' : awayEmb D_v₀ v₀ t'.1 = h₀ * iso.toMulEquiv (awayEmb D_inf v₀ (ψ.symm t').1) * h₀⁻¹ := by
      have hc' : h₀⁻¹ * awayEmb D_v₀ v₀ t'.1 * h₀ = iso.toMulEquiv (awayEmb D_inf v₀ (ψ.symm t').1) := by
        change h₀⁻¹ * awayEmb D_v₀ v₀ (ψ (ψ.symm t')).1 * h₀ = _ at hc
        rwa [ψ.apply_symm_apply] at hc
      rw [← hc', mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]
    have heq : h₀ * iso.toMulEquiv g₂ =
        h₀ * iso.toMulEquiv (awayEmb D_inf v₀ (ψ.symm t').1 * g₁ * u) := by
      have hu' : u'.1 = iso.toMulEquiv u := hu_eq.symm
      rw [h, ht', hu', map_mul, map_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
    exact ⟨ψ.symm t', ⟨u, hu⟩, iso.toMulEquiv.injective (mul_left_cancel heq)⟩

omit [IsTotallyReal F] in
lemma elliptic_away_term_data
    (D_inf D_v₀ : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits)
    {δ' : D_v₀.Carrierˣ} (hnc' : δ' ∉ D_v₀.centerUnits)
    (htr : D_inf.trd δ.val = D_v₀.trd δ'.val) (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val)
    (htr_loc : Matrix.trace (locEmbGL D_inf v₀ (φ_inf v₀) δ).val = quatTrd (locEmbDiv D_v₀ v₀ δ').val)
    (hnrd_loc : ((locEmbGL D_inf v₀ (φ_inf v₀) δ).det : New.LocField v₀) =
      quatNrd (locEmbDiv D_v₀ v₀ δ').val)
    (h₀ : quatAwaySubgroup D_v₀ v₀)
    (hconj : ∀ t : elemCentralizer δ,
      h₀⁻¹ * awayEmb D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd t).1 * h₀ =
        iso.toMulEquiv (awayEmb D_inf v₀ t.1))
    (p₁ : Quotient (sjlDoubleCoset (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ)))
    (p₁' : Quotient (sjlDoubleCoset (awayEmb D_v₀ v₀) (indefAwaySubgroup iso) (elemCentralizer δ')))
    (hmk : p₁' = Quotient.mk _ (h₀ * iso.toMulEquiv p₁.out)) :
    let e_loc := localCentralizerIso (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
      (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
    let K₁ := K_away_inf D_inf v₀ K₀
    let K₁' := indefAwaySubgroup iso
    let ι₁ := awayEmb D_inf v₀
    let ι₁' := awayEmb D_v₀ v₀
    (φ_away (iso.toMulEquiv.symm (p₁'.out⁻¹ * ι₁' δ' * p₁'.out)) = φ_away (p₁.out⁻¹ * ι₁ δ * p₁.out)) ∧
    (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ') (sjlStab ι₁' K₁' (elemCentralizer δ') p₁'.out) =
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out)).map e_loc.toMonoidHom) ∧
    (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ') (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) =
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀)).map e_loc.toMonoidHom) ∧
    (((Subgroup.center (D_v₀.atFinPlace v₀)ˣ).subgroupOf (divCent D_v₀ v₀ δ')).comap e_loc.toMonoidHom =
      (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ)) ∧
    ((Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ) ⊓
        sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1 =
      (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ) ⊓
        (sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1).comap e_loc.toMonoidHom) ∧
    (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ) (D_inf.centerUnitsIn K₀) ≤
      sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out)) ∧
    (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ) (D_inf.centerUnitsIn K₀) ≤
      sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1) ∧
    (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ) (D_inf.centerUnitsIn K₀) ≤
      (sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1).comap e_loc.toMonoidHom) := by
  intro e_loc K₁ K₁' ι₁ ι₁'
  let ψ := quatCentralizerIso hnc hnc' htr hnrd
  have hψ_δ : (ψ ⟨δ, rfl⟩).1 = δ' := by
    have h0 : (⟨δ, rfl⟩ : elemCentralizer δ).1.1 = (0 : F) • (1 : D_inf.Carrier) + (1 : F) • δ.1 := by simp
    exact Units.ext (by simpa using quatCentralizerIso_apply_lin hnc hnc' htr hnrd ⟨δ, rfl⟩ h0)
  obtain ⟨t', u', hu'⟩ := Quotient.exact (hmk.symm.trans (Quotient.out_eq p₁').symm)
  obtain ⟨u, hu_mem, hu_eq⟩ := u'.2
  have hδ_h0 : h₀⁻¹ * ι₁' δ' * h₀ = iso.toMulEquiv (ι₁ δ) := by
    have hc := hconj ⟨δ, rfl⟩; rw [hψ_δ] at hc; exact hc
  have hφ_eq : φ_away (iso.toMulEquiv.symm (p₁'.out⁻¹ * ι₁' δ' * p₁'.out)) =
      φ_away (p₁.out⁻¹ * ι₁ δ * p₁.out) := by
    rw [hu']
    have ht_comm : t'.1⁻¹ * δ' * t'.1 = δ' := by rw [mul_assoc, ← t'.2, inv_mul_cancel_left]
    have heq_in : (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1)⁻¹ * ι₁' δ' *
          (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1) =
        u'.1⁻¹ * iso.toMulEquiv (p₁.out⁻¹ * ι₁ δ * p₁.out) * u'.1 := by
      calc (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1)⁻¹ * ι₁' δ' *
            (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1)
          = u'.1⁻¹ * ((h₀ * iso.toMulEquiv p₁.out)⁻¹ * ι₁' (t'.1⁻¹ * δ' * t'.1) *
              (h₀ * iso.toMulEquiv p₁.out)) * u'.1 := by simp only [map_mul, map_inv]; group
        _ = u'.1⁻¹ * (iso.toMulEquiv p₁.out⁻¹ * (h₀⁻¹ * ι₁' δ' * h₀) *
              iso.toMulEquiv p₁.out) * u'.1 := by rw [ht_comm, map_inv]; group
        _ = u'.1⁻¹ * iso.toMulEquiv (p₁.out⁻¹ * ι₁ δ * p₁.out) * u'.1 := by
            rw [hδ_h0, ← map_mul, ← map_mul]
    have hu_eq' : u'.1 = iso.toMulEquiv u := hu_eq.symm
    rw [heq_in, hu_eq', map_mul, map_mul, map_inv, iso.toMulEquiv.symm_apply_apply,
      iso.toMulEquiv.symm_apply_apply, mul_assoc, haway_l _ (K₁.inv_mem hu_mem), haway_r _ hu_mem]
  have hL_eq : sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (sjlStab ι₁' K₁' (elemCentralizer δ') p₁'.out) =
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out)).map e_loc.toMonoidHom := by
    have hstab_iff (t : elemCentralizer δ) :
        t.1 ∈ sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out ↔
          (ψ t).1 ∈ sjlStab ι₁' K₁' (elemCentralizer δ') p₁'.out := by
      rw [mem_sjlStab_iff, mem_sjlStab_iff]
      refine and_congr (iff_of_true t.2 (ψ t).2) ?_
      have hconj_eq : p₁'.out⁻¹ * ι₁' (ψ t).1 * p₁'.out =
          u'.1⁻¹ * iso.toMulEquiv (p₁.out⁻¹ * ι₁ t.1 * p₁.out) * u'.1 := by
        rw [hu']
        have htc : t'.1⁻¹ * (ψ t).1 * t'.1 = (ψ t).1 := by
          have hcm' : (ψ t).1 * t'.1 = t'.1 * (ψ t).1 :=
            congrArg Subtype.val ((elemCentralizerCommGroup hnc').mul_comm (ψ t) t')
          rw [mul_assoc, hcm', inv_mul_cancel_left]
        calc (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1)⁻¹ * ι₁' (ψ t).1 *
              (ι₁' t'.1 * (h₀ * iso.toMulEquiv p₁.out) * u'.1)
            = u'.1⁻¹ * ((h₀ * iso.toMulEquiv p₁.out)⁻¹ * ι₁' (t'.1⁻¹ * (ψ t).1 * t'.1) *
                (h₀ * iso.toMulEquiv p₁.out)) * u'.1 := by simp only [map_mul, map_inv]; group
          _ = u'.1⁻¹ * (iso.toMulEquiv p₁.out⁻¹ * (h₀⁻¹ * ι₁' (ψ t).1 * h₀) *
                iso.toMulEquiv p₁.out) * u'.1 := by rw [htc, map_inv]; group
          _ = u'.1⁻¹ * iso.toMulEquiv (p₁.out⁻¹ * ι₁ t.1 * p₁.out) * u'.1 := by
              have hct : h₀⁻¹ * ι₁' (ψ t).1 * h₀ = iso.toMulEquiv (ι₁ t.1) := hconj t
              rw [hct, ← map_mul, ← map_mul]
      rw [hconj_eq]
      constructor
      · intro htK; exact K₁'.mul_mem (K₁'.mul_mem (K₁'.inv_mem u'.2) ⟨_, htK, rfl⟩) u'.2
      · intro hmem
        have hmem' : iso.toMulEquiv (p₁.out⁻¹ * ι₁ t.1 * p₁.out) ∈ K₁' := by
          simpa [mul_assoc] using K₁'.mul_mem (K₁'.mul_mem u'.2 hmem) (K₁'.inv_mem u'.2)
        obtain ⟨y, hy, hy_eq⟩ := hmem'
        exact iso.toMulEquiv.injective hy_eq ▸ hy
    ext y; constructor
    · rintro ⟨s', hs', hsy⟩
      let s : elemCentralizer δ := ψ.symm ⟨s', hs'.1⟩
      have hs_mem := (hstab_iff s).mpr (by simpa [s, ψ.apply_symm_apply] using hs')
      refine ⟨⟨locEmbGL D_inf v₀ (φ_inf v₀) s.1, Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
          rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * s.1 = s.1 * δ from s.2.symm]⟩,
        ⟨s.1, hs_mem, rfl⟩, ?_⟩
      have hlc := locEmb_lin_compat (φ_inf v₀) hnc hnc' htr hnrd
        (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc) (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc s
      apply Subtype.ext
      change (localCentralizerIso (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
          (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc ⟨locEmbGL D_inf v₀ (φ_inf v₀) s.1, _⟩).1 = y.1
      rw [congrArg Subtype.val hlc]
      have hss : (quatCentralizerIso hnc hnc' htr hnrd (ψ.symm ⟨s', hs'.1⟩)).1 = s' :=
        congrArg Subtype.val (ψ.apply_symm_apply ⟨s', hs'.1⟩)
      dsimp only [s]; rw [hss]; exact hsy
    · rintro ⟨x, ⟨t, ht, htx⟩, hxy⟩
      refine ⟨(ψ ⟨t, ht.1⟩).1, (hstab_iff ⟨t, ht.1⟩).mp ht, ?_⟩
      have hlc := locEmb_lin_compat (φ_inf v₀) hnc hnc' htr hnrd
        (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc) (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
        ⟨t, ht.1⟩
      have hx_eq : x = ⟨locEmbGL D_inf v₀ (φ_inf v₀) t, Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
          rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t = t * δ from ht.1.symm]⟩ :=
        Subtype.ext htx.symm
      rw [← hxy, hx_eq]; exact congrArg Subtype.val hlc.symm
  have hZ_eq_map : sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) =
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀)).map e_loc.toMonoidHom := by
    have hsc_ψ (a : Fˣ) : (ψ ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩).1 =
        D_v₀.centerUnitsHom a := by
      have h0 : (D_inf.centerUnitsHom a).1 = a.1 • (1 : D_inf.Carrier) + (0 : F) • δ.1 := by
        simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one]
      have hq := quatCentralizerIso_apply_lin hnc hnc' htr hnrd
        ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩ h0
      exact Units.ext <| by
        change (quatCentralizerIso hnc hnc' htr hnrd
          ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩).1.1 = _
        rw [hq]; simp [QuatAlg.centerUnitsHom, Algebra.algebraMap_eq_smul_one]
    ext y; constructor
    · rintro ⟨z', ⟨⟨a, rfl⟩, hzK⟩, hzy⟩
      have ha_inf := (centerUnitsIn_indefLevel_iff D_inf D_v₀ v₀ φ_inf φ_indef S K₀ K' hK₀_le hK'_away
        hK₀_char hmax_v₀ iso 𝒪₀ a).mpr ⟨⟨a, rfl⟩, hzK⟩
      refine ⟨⟨locEmbGL D_inf v₀ (φ_inf v₀) (D_inf.centerUnitsHom a),
          Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
            rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul,
              show δ * D_inf.centerUnitsHom a = D_inf.centerUnitsHom a * δ from
                quat_center_comm D_inf ⟨a, rfl⟩ δ]⟩,
        ⟨D_inf.centerUnitsHom a, ha_inf, rfl⟩, ?_⟩
      have hlc := locEmb_lin_compat (φ_inf v₀) hnc hnc' htr hnrd
        (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc) (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
        ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩
      apply Subtype.ext
      change (localCentralizerIso (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
          (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
          ⟨locEmbGL D_inf v₀ (φ_inf v₀) (D_inf.centerUnitsHom a), _⟩).1 = y.1
      rw [congrArg Subtype.val hlc]
      change locEmbDiv D_v₀ v₀ (ψ ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩).1 = y.1
      rw [hsc_ψ a, hzy]; rfl
    · rintro ⟨x, ⟨z, ⟨⟨a, rfl⟩, hzK⟩, hzx⟩, hxy⟩
      have ha_indef := (centerUnitsIn_indefLevel_iff D_inf D_v₀ v₀ φ_inf φ_indef S K₀ K' hK₀_le hK'_away
        hK₀_char hmax_v₀ iso 𝒪₀ a).mp ⟨⟨a, rfl⟩, hzK⟩
      refine ⟨D_v₀.centerUnitsHom a, ha_indef, ?_⟩
      have hlc := locEmb_lin_compat (φ_inf v₀) hnc hnc' htr hnrd
        (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc) (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
        ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩
      have hx_eq : x = ⟨locEmbGL D_inf v₀ (φ_inf v₀) (D_inf.centerUnitsHom a),
          Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
            rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul,
              show δ * D_inf.centerUnitsHom a = D_inf.centerUnitsHom a * δ from
                quat_center_comm D_inf ⟨a, rfl⟩ δ]⟩ := Subtype.ext hzx.symm
      rw [← hxy, hx_eq, ← hsc_ψ a]
      change locEmbDiv D_v₀ v₀ (quatCentralizerIso hnc hnc' htr hnrd
          ⟨D_inf.centerUnitsHom a, (quat_center_comm D_inf ⟨a, rfl⟩ δ).symm⟩).1 =
        (localCentralizerIso (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
          (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc
          ⟨locEmbGL D_inf v₀ (φ_inf v₀) (D_inf.centerUnitsHom a), _⟩).1
      exact congrArg Subtype.val hlc.symm
  have hZ_loc_eq : ((Subgroup.center (D_v₀.atFinPlace v₀)ˣ).subgroupOf (divCent D_v₀ v₀ δ')).comap
        e_loc.toMonoidHom =
      (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ) := by
    ext x; exact (localCentralizerIso_center_iff (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)
      (locEmbDiv_im_ne D_v₀ v₀ hnc') htr_loc hnrd_loc x).symm
  have hZloc_inf : (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ) ⊓
        sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1 =
      (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf (glCent D_inf v₀ (φ_inf v₀) δ) ⊓
        (sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1).comap e_loc.toMonoidHom := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, (localCentralizerIso_maps_Z_inf_U 𝒪₀ _ _ htr_loc hnrd_loc x hx.1).mp hx.2⟩,
      fun hx ↦ ⟨hx.1, (localCentralizerIso_maps_Z_inf_U 𝒪₀ _ _ htr_loc hnrd_loc x hx.1).mpr hx.2⟩⟩
  have hZL : sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀) ≤
      sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab ι₁ K₁ (elemCentralizer δ) p₁.out) := by
    rintro x ⟨z, hz, hzx⟩
    refine ⟨z, (mem_sjlStab_iff ι₁ K₁ (elemCentralizer δ) p₁.out z).mpr
      ⟨(quat_center_comm D_inf hz.1 δ).symm, ?_⟩, hzx⟩
    have hp_prod : (quatProductEquiv D_inf v₀ p₁.out.1).1 = p₁.out := by
      apply Subtype.ext
      change p₁.out.1 * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ p₁.out.1))⁻¹ = p₁.out.1
      rw [p₁.out.2, map_one, inv_one, mul_one]
    have hcm : p₁.out * ι₁ z = ι₁ z * p₁.out := by
      obtain ⟨a, rfl⟩ := hz.1
      simpa [ι₁, awayEmb, hp_prod] using
        congrArg (fun g ↦ (quatProductEquiv D_inf v₀ g).1)
          (quat_diagEmb_center_comm D_inf ⟨a, rfl⟩ p₁.out.1)
    rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ((mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ _).mp hz.2).1
  have hZU1 : sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀) ≤ sjlU (glCent D_inf v₀ (φ_inf v₀) δ) (New.localIntGL (Fin 2) v₀) 1 := by
    rintro x ⟨z, hz, hzx⟩
    have hv := ((mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ _).mp hz.2).2
    change x.1 ∈ (New.localIntGL (Fin 2) v₀).map (MulAut.conj (1 : GL (Fin 2) (New.LocField v₀))).toMonoidHom
    rw [show x.1 = locEmbGL D_inf v₀ (φ_inf v₀) z from hzx.symm]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one,
      exists_eq_right]
    exact (New.mem_localCongruence.mp hv).1
  have hZU2 : sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀) ≤
      (sjlU (divCent D_v₀ v₀ δ') (divOrderUnits D_v₀ 𝒪₀ v₀) 1).comap e_loc.toMonoidHom := by
    intro x hx
    have hx' : e_loc x ∈ sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
        (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) := by rw [hZ_eq_map]; exact ⟨x, hx, rfl⟩
    obtain ⟨z', hz', hzx⟩ := hx'
    change (e_loc x).1 ∈ (divOrderUnits D_v₀ 𝒪₀ v₀).map (MulAut.conj (1 : (D_v₀.atFinPlace v₀)ˣ)).toMonoidHom
    rw [show (e_loc x).1 = locEmbDiv D_v₀ v₀ z' from hzx.symm]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one,
      exists_eq_right]
    exact hz'.2.2.1
  exact ⟨hφ_eq, hL_eq, hZ_eq_map, hZ_loc_eq, hZloc_inf, hZL, hZU1, hZU2⟩

end Lib.HilbertGalois.SJL
