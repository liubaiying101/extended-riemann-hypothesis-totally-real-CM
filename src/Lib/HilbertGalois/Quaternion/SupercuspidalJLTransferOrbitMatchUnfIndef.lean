module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrb
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatStab
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchAbs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv2
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinIndefSupport
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinGL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Indefinite orbital unfolding (`orbital_indef_elliptic_unfold`)

Unfolds the indefinite elliptic orbital sum on `D_{v₀}` along `quatProductEquiv` into away
`κ`-weights times `localDivTreeOrbitalFn`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma locEmbDiv_injective (D_v₀ : QuatAlg F) (v₀ : New.FinPlace F) :
    Function.Injective (locEmbDiv D_v₀ v₀) := fun x y h ↦ by
  have h2 : (D_v₀.evalAt v₀ (D_v₀.diagEmb x)).1 = (D_v₀.evalAt v₀ (D_v₀.diagEmb y)).1 :=
    congrArg Units.val h
  rw [evalAt_diagEmb_sjl, evalAt_diagEmb_sjl] at h2
  have hinj := (algebraMap F (New.LocField v₀)).injective
  exact Units.ext (QuaternionAlgebra.ext
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.re h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imI h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imK h2)))

lemma indef_sjlStab_eq_centerUnitsIn
    (hF : 2 ≤ Module.finrank ℚ F) (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_inf D_v₀ : QuatAlg F) (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic)
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (𝒪₀ : D_v₀.QuatOrder)
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {m : ℕ} (hm : quatNeatDepth v₀ ≤ m)
    {δ' : D_v₀.Carrierˣ} (hδ' : IsIndefElliptic D_v₀ τ₀ δ')
    (g : quatAwaySubgroup D_v₀ v₀ × (D_v₀.atFinPlace v₀)ˣ) :
    sjlStab ((awayEmb D_v₀ v₀).prod (locEmbDiv D_v₀ v₀))
      ((indefAwaySubgroup iso).prod (divCongruence D_v₀ 𝒪₀ v₀ m)) (elemCentralizer δ') g =
      D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m) := by
  let e := quatProductEquiv D_v₀ v₀
  let K := indefLevelSubgroup iso 𝒪₀ m
  have hK_eq : K = ((indefAwaySubgroup iso).prod (divCongruence D_v₀ 𝒪₀ v₀ m)).comap e.toMonoidHom :=
    rfl
  have hP := quatProjCentralizer_indefLevel_eq_elemCentralizer iso 𝒪₀ hm δ'
  have hcard := quatEllStabCard_indefLevel_eq_one hF τ₀ v₀ D_inf D_v₀ hcurve φ_inf φ_indef S K₀
    hmax 𝒪₀ halign iso hm hδ' (e.symm g)
  obtain ⟨huniq⟩ := Nat.card_eq_one_iff_unique.mp hcard
  ext t; rw [mem_sjlStab_iff]
  constructor
  · rintro ⟨ht_c, hg⟩
    have hg' : (e.symm g)⁻¹ * D_v₀.diagEmb t * e.symm g ∈ K := by
      rw [hK_eq, Subgroup.mem_comap]
      change e ((e.symm g)⁻¹ * D_v₀.diagEmb t * e.symm g) ∈ _
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
      exact hg
    have htS : t ∈ quatProjCentralizer D_v₀ K δ' ⊓
        (K.map (MulAut.conj (e.symm g)).toMonoidHom).comap D_v₀.diagEmb := by
      refine ⟨hP ▸ ht_c, (e.symm g)⁻¹ * D_v₀.diagEmb t * e.symm g, hg', ?_⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    have hq1 : (QuotientGroup.mk (s := (D_v₀.centerUnitsIn K).subgroupOf _)
        ⟨t, htS⟩ : _ ⧸ (D_v₀.centerUnitsIn K).subgroupOf _) = 1 := @Subsingleton.elim _ huniq _ 1
    have h_inv := QuotientGroup.eq.mp hq1
    simp only [Subgroup.mem_subgroupOf, InvMemClass.coe_inv, mul_one] at h_inv
    exact (D_v₀.centerUnitsIn K).inv_mem_iff.mp h_inv
  · intro ht
    refine ⟨(quat_center_comm D_v₀ ht.1 δ').symm, ?_⟩
    have heq : g⁻¹ * ((awayEmb D_v₀ v₀).prod (locEmbDiv D_v₀ v₀)) t * g =
        e ((e.symm g)⁻¹ * D_v₀.diagEmb t * e.symm g) := by
      simp only [map_mul, map_inv, e.apply_symm_apply]; rfl
    rw [heq]
    have hcm := quat_diagEmb_center_comm D_v₀ ht.1 (e.symm g)
    have hmK : (e.symm g)⁻¹ * D_v₀.diagEmb t * e.symm g ∈ K := by
      rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]; exact ht.2
    exact hmK

/-- Indefinite elliptic orbital sum unfolded to an away `κ`-weighted sum times the division-algebra
tree orbital integral. -/
theorem orbital_indef_elliptic_unfold
    (hF : 2 ≤ Module.finrank ℚ F) (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_inf D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : D_v₀.ramFinPlaces = {v₀})
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (𝒪₀ : D_v₀.QuatOrder)
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (m : ℕ) (hm : quatNeatDepth v₀ ≤ m)
    (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (hf_supp : ∀ x, f_Div x ≠ 0 → x ∈ divOrderUnits D_v₀ 𝒪₀ v₀)
    (hf_biinv : ∀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m, ∀ x,
      f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x)
    (hf_conj : ∀ k ∈ divOrderUnits D_v₀ 𝒪₀ v₀, ∀ x, f_Div (k⁻¹ * x * k) = f_Div x)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {δ' : D_v₀.Carrierˣ} (hδ' : IsIndefElliptic D_v₀ τ₀ δ') :
    ∑' q : Quotient (quatEllDoubleCosetSetoid D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ'),
        ((quatEllStabCard D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ' q.out : ℂ)⁻¹) *
          indefTestFn iso φ_away f_Div (q.out⁻¹ * D_v₀.diagEmb δ' * q.out) =
      (Nat.card (divOrderUnits D_v₀ 𝒪₀ v₀ ⧸
          (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf (divOrderUnits D_v₀ 𝒪₀ v₀)) : ℂ) *
        (∑' p₁ : Quotient (sjlDoubleCoset (awayEmb D_v₀ v₀) (indefAwaySubgroup iso)
            (elemCentralizer δ')),
          φ_away (iso.toMulEquiv.symm (p₁.out⁻¹ * awayEmb D_v₀ v₀ δ' * p₁.out)) *
            sjlKappa (divCent D_v₀ v₀ δ')
              (Subgroup.center (D_v₀.atFinPlace v₀)ˣ) (divOrderUnits D_v₀ 𝒪₀ v₀)
              (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
                (sjlStab (awayEmb D_v₀ v₀) (indefAwaySubgroup iso) (elemCentralizer δ') p₁.out))
              (sjlLocImage (locEmbDiv D_v₀ v₀) (divCent D_v₀ v₀ δ')
                (D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)))) *
        localDivTreeOrbitalFn D_v₀ 𝒪₀ v₀ f_Div (locEmbDiv D_v₀ v₀ δ') := by
  let K := indefLevelSubgroup iso 𝒪₀ m
  let e := quatProductEquiv D_v₀ v₀
  let ι₁ := awayEmb D_v₀ v₀
  let ι₂ := locEmbDiv D_v₀ v₀
  let K₁ := indefAwaySubgroup iso
  let J₂ := divCongruence D_v₀ 𝒪₀ v₀ m
  let K₂ := divOrderUnits D_v₀ 𝒪₀ v₀
  have hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀ := by
    have hmem : v₀ ∈ D_v₀.ramFinPlaces := by rw [hram]; exact Set.mem_singleton v₀
    exact hmem
  have hnc : δ' ∉ D_v₀.centerUnits := by
    rintro ⟨a, rfl⟩; dsimp [IsIndefElliptic] at hδ'
    rw [show D_v₀.trd (D_v₀.centerUnitsHom a).val = 2 * (a : F) by
        simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
      show D_v₀.nrd (D_v₀.centerUnitsHom a).val = (a : F) ^ 2 by
        simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
      map_mul, map_ofNat, map_pow] at hδ'
    linarith [sq_nonneg (realEmb τ₀ (a : F))]
  obtain ⟨hK_open, hK_cpt⟩ := isOpen_and_isCompact_indefLevel hK₀_open hK₀_cpt iso 𝒪₀ m
  obtain ⟨_, _, hfin_Q₂⟩ := isOpen_and_isCompact_divCongruence D_v₀ 𝒪₀ v₀ m
  let _ : Finite (K₂ ⧸ J₂.subgroupOf K₂) := hfin_Q₂
  have hKai_open : IsOpen (K₁ : Set (quatAwaySubgroup D_v₀ v₀)) := by
    have hpre : (K₁ : Set (quatAwaySubgroup D_v₀ v₀)) = Subtype.val ⁻¹' (K : Set D_v₀.QuatAdelic) := by
      ext a; simp only [Set.mem_preimage, SetLike.mem_coe]
      have ha_fst : (quatProductEquiv D_v₀ v₀ a.1).1 = a := Subtype.ext <| by
        change a.1 * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ a.1))⁻¹ = a.1
        rw [a.2, map_one, inv_one, mul_one]
      change a ∈ K₁ ↔ a.1 ∈ K
      exact ⟨fun ha ↦ ⟨by change (quatProductEquiv D_v₀ v₀ a.1).1 ∈ K₁; rw [ha_fst]; exact ha,
        by change D_v₀.evalAt v₀ a.1 ∈ J₂; rw [a.2]; exact J₂.one_mem⟩,
        fun ha ↦ by have h1 : (quatProductEquiv D_v₀ v₀ a.1).1 ∈ K₁ := ha.1; rwa [ha_fst] at h1⟩
    rw [hpre]; exact hK_open.preimage continuous_subtypeVal
  have hK₂_le : J₂ ≤ K₂ := fun u hu ↦ hu.1
  have hφ := isQuatTestFn_indefTestFn iso 𝒪₀ m haway_l haway_r haway_fin hf_supp hf_biinv
  have hP := quatProjCentralizer_indefLevel_eq_elemCentralizer iso 𝒪₀ hm δ'
  have he_rel (g₁ g₂ : D_v₀.QuatAdelic) :
      (quatEllDoubleCosetSetoid D_v₀ K δ').r g₁ g₂ ↔
        (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ')).r (e g₁) (e g₂) := by
    constructor
    · intro hrel; obtain ⟨t, u, h⟩ := hrel
      refine ⟨⟨t.1, hP ▸ t.2⟩, ⟨e u.1, u.2⟩, ?_⟩
      rw [h]; simp only [map_mul]; rfl
    · intro hrel; obtain ⟨t, u, h⟩ := hrel
      have he_diag : (ι₁.prod ι₂) t.1 = e (D_v₀.diagEmb t.1) := rfl
      refine ⟨⟨t.1, hP.symm ▸ t.2⟩,
        ⟨e.symm u.1, ⟨by change (e (e.symm u.1)).1 ∈ K₁; rw [e.apply_symm_apply]; exact u.2.1,
          by change (e (e.symm u.1)).2 ∈ J₂; rw [e.apply_symm_apply]; exact u.2.2⟩⟩,
        e.injective ?_⟩
      simpa only [map_mul, e.apply_symm_apply, ← he_diag] using h
  let eQ : Quotient (quatEllDoubleCosetSetoid D_v₀ K δ') ≃
      Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ')) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (e g)) fun _ _ h ↦ Quotient.sound ((he_rel _ _).mp h)
      invFun := Quotient.lift (fun p ↦ Quotient.mk _ (e.symm p)) fun _ _ h ↦
        Quotient.sound ((he_rel _ _).mpr (by simpa using h))
      left_inv q := Quotient.inductionOn q fun g ↦ by dsimp; rw [e.symm_apply_apply]
      right_inv p := Quotient.inductionOn p fun x ↦ by dsimp; rw [e.apply_symm_apply] }
  let φ₁ : quatAwaySubgroup D_v₀ v₀ → ℂ := fun g₁ ↦ φ_away (iso.toMulEquiv.symm (g₁⁻¹ * ι₁ δ' * g₁))
  let φ₂ : (D_v₀.atFinPlace v₀)ˣ → ℂ := fun g₂ ↦ f_Div (g₂⁻¹ * ι₂ δ' * g₂)
  have hφ₁_T : ∀ t ∈ elemCentralizer δ', ∀ g, φ₁ (ι₁ t * g) = φ₁ g := fun t ht g ↦ by
    dsimp [φ₁]
    have hcm : t⁻¹ * δ' * t = δ' := by rw [mul_assoc, ht.symm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [_root_.mul_inv_rev, mul_assoc g⁻¹ (ι₁ t)⁻¹ (ι₁ δ'),
      mul_assoc g⁻¹ ((ι₁ t)⁻¹ * ι₁ δ') (ι₁ t * g), ← mul_assoc ((ι₁ t)⁻¹ * ι₁ δ') (ι₁ t) g,
      ← map_inv, ← map_mul, ← map_mul, hcm, ← mul_assoc g⁻¹ (ι₁ δ') g]
  have hφ₁_K : ∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g := fun u ⟨x, hx, hxu⟩ g ↦ by
    dsimp [φ₁]
    have h_inv_x : iso.toMulEquiv.symm u = x := by
      rw [← hxu]; exact iso.toMulEquiv.symm_apply_apply x
    rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₁ δ'), mul_assoc u⁻¹ (g⁻¹ * ι₁ δ') (g * u),
      map_mul, map_inv, h_inv_x, haway_l _ ((K_away_inf D_inf v₀ K₀).inv_mem hx),
      ← mul_assoc (g⁻¹ * ι₁ δ') g u, map_mul, h_inv_x, haway_r _ hx]
  have hφ₂_T : ∀ t ∈ divCent D_v₀ v₀ δ', ∀ g, φ₂ (t * g) = φ₂ g := fun t ht g ↦ by
    dsimp [φ₂]
    have hcm : t * ι₂ δ' = ι₂ δ' * t := (Subgroup.mem_centralizer_iff.mp ht _ rfl).symm
    have hinv : t⁻¹ * ι₂ δ' * t = ι₂ δ' := by rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [_root_.mul_inv_rev, mul_assoc g⁻¹ t⁻¹ (ι₂ δ'), mul_assoc g⁻¹ (t⁻¹ * ι₂ δ') (t * g),
      ← mul_assoc (t⁻¹ * ι₂ δ') t g, hinv, ← mul_assoc g⁻¹ (ι₂ δ') g]
  have hφ₂_K : ∀ u ∈ Subgroup.center (D_v₀.atFinPlace v₀)ˣ ⊔ K₂, ∀ g, φ₂ (g * u) = φ₂ g := by
    let H_good : Subgroup (D_v₀.atFinPlace v₀)ˣ :=
      { carrier := {u | ∀ g, φ₂ (g * u) = φ₂ g}
        mul_mem' := fun hx hy g ↦ by rw [← mul_assoc, hy, hx]
        one_mem' := fun g ↦ by rw [mul_one]
        inv_mem' := fun {x} hx g ↦ (hx (g * x⁻¹)).symm.trans (by rw [mul_assoc, inv_mul_cancel, mul_one]) }
    have hle : Subgroup.center (D_v₀.atFinPlace v₀)ˣ ⊔ K₂ ≤ H_good := by
      refine sup_le (fun u hu g ↦ ?_) (fun u hu g ↦ ?_)
      · dsimp [φ₂]
        have hcm : (g⁻¹ * ι₂ δ' * g) * u = u * (g⁻¹ * ι₂ δ' * g) :=
          Subgroup.mem_center_iff.mp hu (g⁻¹ * ι₂ δ' * g)
        rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₂ δ'), mul_assoc u⁻¹ (g⁻¹ * ι₂ δ') (g * u),
          ← mul_assoc (g⁻¹ * ι₂ δ') g u, ← mul_assoc u⁻¹ (g⁻¹ * ι₂ δ' * g) u,
          mul_assoc u⁻¹ (g⁻¹ * ι₂ δ' * g) u, hcm, ← mul_assoc u⁻¹ u (g⁻¹ * ι₂ δ' * g),
          inv_mul_cancel, one_mul]
      · dsimp [φ₂]
        rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₂ δ'), mul_assoc u⁻¹ (g⁻¹ * ι₂ δ') (g * u),
          ← mul_assoc (g⁻¹ * ι₂ δ') g u, ← mul_assoc u⁻¹ (g⁻¹ * ι₂ δ' * g) u]
        exact hf_conj u hu (g⁻¹ * ι₂ δ' * g)
    exact fun u hu ↦ hle hu
  have heQ_eq (q : Quotient (quatEllDoubleCosetSetoid D_v₀ K δ')) :
      indefTestFn iso φ_away f_Div (q.out⁻¹ * D_v₀.diagEmb δ' * q.out) =
        φ₁ (eQ q).out.1 * φ₂ (eQ q).out.2 := by
    have hmk : eQ q = Quotient.mk _ (e q.out) := by conv_lhs => rw [← Quotient.out_eq q]; dsimp [eQ]
    obtain ⟨t, u, hu⟩ := Quotient.exact (hmk.symm.trans (Quotient.out_eq (eQ q)).symm)
    have hprod_eq (x : D_v₀.QuatAdelic) :
        indefTestFn iso φ_away f_Div (x⁻¹ * D_v₀.diagEmb δ' * x) = φ₁ (e x).1 * φ₂ (e x).2 := by
      have hf1 : (quatProductEquiv D_v₀ v₀ (x⁻¹ * D_v₀.diagEmb δ' * x)).1 = (e x).1⁻¹ * ι₁ δ' * (e x).1 := by
        change (e (x⁻¹ * D_v₀.diagEmb δ' * x)).1 = _; rw [map_mul, map_mul, map_inv]; rfl
      have hf2 : D_v₀.evalAt v₀ (x⁻¹ * D_v₀.diagEmb δ' * x) = (e x).2⁻¹ * ι₂ δ' * (e x).2 := by
        change (e (x⁻¹ * D_v₀.diagEmb δ' * x)).2 = _; rw [map_mul, map_mul, map_inv]; rfl
      dsimp [indefTestFn, φ₁, φ₂]; rw [hf1]; congr 2
    rw [hprod_eq, hu]
    change φ₁ (e q.out).1 * φ₂ (e q.out).2 =
      φ₁ (ι₁ t.1 * (e q.out).1 * u.1.1) * φ₂ (ι₂ t.1 * (e q.out).2 * u.1.2)
    rw [hφ₁_K u.1.1 u.2.1, hφ₁_T t.1 t.2, hφ₂_K u.1.2 (Subgroup.mem_sup_right (hK₂_le u.2.2)),
      hφ₂_T (ι₂ t.1) (Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
        rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ' * t.1 = t.1 * δ' from t.2.symm])]
  have hsupp₀ := finite_indef_ell_support D_v₀ τ₀ hsplit₀ hcurve hF K hK_open hK_cpt hφ hδ'
  have hsupp : Set.Finite {p : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ')) |
      φ₁ p.out.1 * φ₂ p.out.2 ≠ 0} := by
    refine (hsupp₀.image eQ).subset fun p hp ↦ ⟨eQ.symm p, ?_, eQ.apply_symm_apply p⟩
    have hq := heQ_eq (eQ.symm p)
    rw [eQ.apply_symm_apply] at hq
    change indefTestFn iso φ_away f_Div ((eQ.symm p).out⁻¹ * D_v₀.diagEmb δ' * (eQ.symm p).out) ≠ 0
    rw [hq]; exact hp
  have hsum : ∑' q : Quotient (quatEllDoubleCosetSetoid D_v₀ K δ'),
        ((quatEllStabCard D_v₀ K δ' q.out : ℂ)⁻¹) *
          indefTestFn iso φ_away f_Div (q.out⁻¹ * D_v₀.diagEmb δ' * q.out) =
      ∑' p : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ')),
        φ₁ p.out.1 * φ₂ p.out.2 := by
    rw [← Equiv.tsum_eq eQ]
    refine tsum_congr fun q ↦ ?_
    rw [quatEllStabCard_indefLevel_eq_one hF τ₀ v₀ D_inf D_v₀ hcurve φ_inf φ_indef S K₀
        hmax 𝒪₀ halign iso hm hδ' q.out, Nat.cast_one, inv_one, one_mul, heQ_eq q]
  rw [hsum]
  exact unfold_global_to_tree ι₁ ι₂ K₁ J₂ K₂ hK₂_le (elemCentralizer δ') (D_v₀.centerUnitsIn K)
    (fun z hz ↦ (quat_center_comm D_v₀ hz.1 δ').symm)
    (fun a ha b hb ↦ congrArg Subtype.val ((elemCentralizerCommGroup hnc).mul_comm ⟨a, ha⟩ ⟨b, hb⟩))
    (indef_sjlStab_eq_centerUnitsIn hF τ₀ v₀ D_inf D_v₀ hcurve φ_inf φ_indef S K₀ hmax 𝒪₀ halign
      iso hm hδ')
    (divCent D_v₀ v₀ δ') (localQuatCentralizerCommGroup (locEmbDiv_im_ne D_v₀ v₀ hnc)).mul_comm
    (fun t ht ↦ Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
      rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ' * t = t * δ' from ht.symm])
    (fun t _ ht ↦ locEmbDiv_injective D_v₀ v₀ (ht.trans (map_one _).symm))
    (Subgroup.center _) le_rfl (Subgroup.center_le_centralizer _)
    φ₁ hφ₁_T hφ₁_K
    φ₂ hφ₂_T hφ₂_K hsupp
    (fun g₁ g ↦ finDiv_LU D_v₀ 𝒪₀ v₀ hram_v₀ K₁ hKai_open hnc g₁ g)
    (fun g ↦ finDiv_U1 D_v₀ 𝒪₀ v₀ _ g) (fun g ↦ finDiv_U2 D_v₀ 𝒪₀ v₀ _ g)
    (fun g ↦ finDiv_H D_v₀ 𝒪₀ v₀ hram_v₀ _ g)

end Lib.HilbertGalois.SJL
