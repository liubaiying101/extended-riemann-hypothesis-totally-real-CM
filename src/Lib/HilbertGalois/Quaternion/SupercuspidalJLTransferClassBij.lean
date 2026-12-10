module

public import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.OrbitalConjugacy
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferCenter
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Elliptic conjugacy bijection, neat centralizer on `D_∞`, and general-weight archimedean match

Provides:
- `exists_def_of_indef_elliptic`,
- `isIndefElliptic_conj_invariant`, `isEllipticAtPlace_conj_invariant`,
- `ellipticConjEquiv`: equivalence between `IsIndefElliptic` classes of `D_{v₀}ˣ ⧸ Z_{K_indef}`
  and `(¬center ∧ IsEllipticAtPlace v₀)` classes of `D_∞ˣ ⧸ Z_{K₀}`,
- `quatProjCentralizer_def_eq_elemCentralizer`,
- `archimedean_trace_match_general_weight`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_def_of_indef_elliptic (D_inf D_v₀ : QuatAlg F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : ¬ D_v₀.IsSplitAtFinPlace v₀)
    {δ' : D_v₀.Carrierˣ} (hδ' : IsIndefElliptic D_v₀ τ₀ δ') :
    ∃ δ : D_inf.Carrierˣ,
      D_inf.trd δ.val = D_v₀.trd δ'.val ∧ D_inf.nrd δ.val = D_v₀.nrd δ'.val ∧
      δ ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ δ := by
  have hnc' : δ' ∉ D_v₀.centerUnits := by
    rintro ⟨a, rfl⟩; dsimp [IsIndefElliptic] at hδ'
    rw [show D_v₀.trd (D_v₀.centerUnitsHom a).val = 2 * (a : F) by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
      show D_v₀.nrd (D_v₀.centerUnitsHom a).val = (a : F) ^ 2 by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
      map_mul, map_ofNat, map_pow] at hδ'
    linarith [sq_nonneg (realEmb τ₀ (a : F))]
  have hN : D_v₀.nrd δ'.val ≠ 0 := by
    have h1 := congrArg (fun u : D_v₀.Carrierˣ ↦ D_v₀.nrd u.val) (mul_inv_cancel δ')
    simp only [Units.val_mul, Units.val_one, map_mul, map_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' !![0, -D_v₀.nrd δ'.val; 1, D_v₀.trd δ'.val]
    (by simpa [Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hN)
  have hell : IsTotallyImaginaryElliptic γ := fun τ ↦ by
    rw [show Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D_v₀.trd δ'.val by simp [γ, Matrix.trace_fin_two],
      show (γ.det : F) = D_v₀.nrd δ'.val by simp [γ, Matrix.det_fin_two]]
    by_cases hτ : τ = τ₀
    · subst hτ; exact hδ'
    · let x : D_v₀.Carrier := ⟨0, δ'.val.imI, δ'.val.imJ, δ'.val.imK⟩
      have hdiff : 4 * realEmb τ (D_v₀.nrd δ'.val) - (realEmb τ (D_v₀.trd δ'.val)) ^ 2 =
          4 * realEmb τ (D_v₀.nrd x) := by simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
      obtain ⟨hnn, hz⟩ := realEmb_nrd_nonneg_of_ram (hcurve.2 τ hτ) x
      refine lt_of_sub_pos (lt_of_le_of_ne (by rw [hdiff]; positivity) (Ne.symm fun h0 ↦ hnc' ?_))
      have hx0 := hz (by rw [hdiff] at h0; linarith)
      have hxi : δ'.val.imI = 0 := congrArg QuaternionAlgebra.imI hx0
      have hxj : δ'.val.imJ = 0 := congrArg QuaternionAlgebra.imJ hx0
      have hxk : δ'.val.imK = 0 := congrArg QuaternionAlgebra.imK hx0
      exact ⟨Units.mk0 δ'.val.re fun hr ↦ δ'.ne_zero (QuaternionAlgebra.ext hr hxi hxj hxk),
        Units.ext (QuaternionAlgebra.ext rfl hxi.symm hxj.symm hxk.symm)⟩
  have hfin_inf : D_inf.ramFinPlaces = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    hv ⟨φ_inf v⟩
  obtain ⟨δ, htr, hnrd⟩ := exists_quat_embedding_of_totallyImaginaryElliptic D_inf hfin_inf hell
  have htr_eq : D_inf.trd δ.val = D_v₀.trd δ'.val := by simpa [γ, Matrix.trace_fin_two] using htr
  have hnrd_eq : D_inf.nrd δ.val = D_v₀.nrd δ'.val := by simpa [γ, Matrix.det_fin_two] using hnrd
  have hnc : δ ∉ D_inf.centerUnits := by
    rintro ⟨a, rfl⟩
    have h1 := hell τ₀
    rw [show Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D_inf.trd (D_inf.centerUnitsHom a).val by
        simpa [γ, Matrix.trace_fin_two] using htr.symm,
      show (γ.det : F) = D_inf.nrd (D_inf.centerUnitsHom a).val by
        simpa [γ, Matrix.det_fin_two] using hnrd.symm] at h1
    rw [show D_inf.trd (D_inf.centerUnitsHom a).val = 2 * (a : F) by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
      show D_inf.nrd (D_inf.centerUnitsHom a).val = (a : F) ^ 2 by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
      map_mul, map_ofNat, map_pow] at h1
    linarith [sq_nonneg (realEmb τ₀ (a : F))]
  have hell_v : IsEllipticAtPlace D_inf v₀ δ := by
    have h1 := isEllipticAtPlace_of_indef_noncentral D_v₀ v₀ hram hnc'
    intro r₁ r₂; rw [htr_eq, hnrd_eq]; exact h1 r₁ r₂
  exact ⟨δ, htr_eq, hnrd_eq, hnc, hell_v⟩

lemma conjClasses_quot_eq_iff_sjl {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal] {x₁ x₂ : G} :
    ConjClasses.mk (QuotientGroup.mk x₁ : G ⧸ Z) = ConjClasses.mk (QuotientGroup.mk x₂) ↔
      ∃ (g : G) (z : Z), g * x₁ * g⁻¹ = z.1 * x₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; constructor
  · rintro ⟨gq, hgq⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
    have hq : (g * x₁ * g⁻¹)⁻¹ * x₂ ∈ Z := QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq)
    have h1 := ‹Z.Normal›.conj_mem _ (Z.inv_mem hq) (g * x₁ * g⁻¹)
    rw [show (g * x₁ * g⁻¹) * ((g * x₁ * g⁻¹)⁻¹ * x₂)⁻¹ * (g * x₁ * g⁻¹)⁻¹ = (g * x₁ * g⁻¹) * x₂⁻¹ by group] at h1
    exact ⟨g, ⟨_, h1⟩, by group⟩
  · rintro ⟨g, z, h⟩
    exact ⟨QuotientGroup.mk g, by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h,
        QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr z.2, one_mul]⟩

lemma isIndefElliptic_of_conj_center (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {x₁ x₂ : D.Carrierˣ} {g : D.Carrierˣ} {a : Fˣ}
    (h : g * x₁ * g⁻¹ = D.centerUnitsHom a * x₂) (hx : IsIndefElliptic D τ₀ x₁) :
    IsIndefElliptic D τ₀ x₂ := by
  have htr : D.trd (g * x₁ * g⁻¹).val = D.trd x₁.val := by
    have htr_comm (u v : D.Carrier) : D.trd (u * v) = D.trd (v * u) := by simp [QuatAlg.trd, quatTrd]; ring
    change D.trd (g.1 * x₁.1 * g.inv) = _; rw [htr_comm (g.1 * x₁.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hnrd : D.nrd (g * x₁ * g⁻¹).val = D.nrd x₁.val := by
    change D.nrd (g.1 * x₁.1 * g.inv) = _
    rw [map_mul, map_mul, mul_comm (D.nrd g.1 * D.nrd x₁.1), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
  have htr₂ : D.trd (D.centerUnitsHom a * x₂).val = a.1 * D.trd x₂.val := by
    change D.trd (algebraMap F D.Carrier a.1 * x₂.1) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
  have hnrd₂ : D.nrd (D.centerUnitsHom a * x₂).val = a.1 ^ 2 * D.nrd x₂.val := by
    change D.nrd (algebraMap F D.Carrier a.1 * x₂.1) = _
    rw [map_mul, show D.nrd (algebraMap F D.Carrier a.1) = a.1 ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
  have h1 := hx
  dsimp [IsIndefElliptic] at h1 ⊢
  rw [← htr, ← hnrd, h, htr₂, hnrd₂, map_mul, map_mul, map_pow, mul_pow] at h1
  nlinarith [sq_pos_iff.mpr ((map_ne_zero (realEmb τ₀)).mpr a.ne_zero)]

omit [IsTotallyReal F] in
lemma isEllipticAtPlace_and_nc_of_conj_center (D : QuatAlg F) (v₀ : New.FinPlace F)
    {x₁ x₂ : D.Carrierˣ} {g : D.Carrierˣ} {a : Fˣ}
    (h : g * x₁ * g⁻¹ = D.centerUnitsHom a * x₂)
    (hnc : x₁ ∉ D.centerUnits) (hell : IsEllipticAtPlace D v₀ x₁) :
    x₂ ∉ D.centerUnits ∧ IsEllipticAtPlace D v₀ x₂ := by
  have htr : D.trd (g * x₁ * g⁻¹).val = D.trd x₁.val := by
    have htr_comm (u v : D.Carrier) : D.trd (u * v) = D.trd (v * u) := by simp [QuatAlg.trd, quatTrd]; ring
    change D.trd (g.1 * x₁.1 * g.inv) = _; rw [htr_comm (g.1 * x₁.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hnrd : D.nrd (g * x₁ * g⁻¹).val = D.nrd x₁.val := by
    change D.nrd (g.1 * x₁.1 * g.inv) = _
    rw [map_mul, map_mul, mul_comm (D.nrd g.1 * D.nrd x₁.1), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
  have htr₂ : D.trd (D.centerUnitsHom a * x₂).val = a.1 * D.trd x₂.val := by
    change D.trd (algebraMap F D.Carrier a.1 * x₂.1) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
  have hnrd₂ : D.nrd (D.centerUnitsHom a * x₂).val = a.1 ^ 2 * D.nrd x₂.val := by
    change D.nrd (algebraMap F D.Carrier a.1 * x₂.1) = _
    rw [map_mul, show D.nrd (algebraMap F D.Carrier a.1) = a.1 ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
  refine ⟨fun hx₂ ↦ hnc ?_, fun r₁ r₂ ⟨ht, hn⟩ ↦ ?_⟩
  · have hcent : D.centerUnitsHom a * x₂ ∈ D.centerUnits := D.centerUnits.mul_mem ⟨a, rfl⟩ hx₂
    rw [← h] at hcent
    have hg := D.instNormal_centerUnits.conj_mem _ hcent g⁻¹
    rwa [show g⁻¹ * (g * x₁ * g⁻¹) * g⁻¹⁻¹ = x₁ by group] at hg
  · let a_loc : New.LocField v₀ := algebraMap F (New.LocField v₀) a.1
    refine hell (a_loc * r₁) (a_loc * r₂) ⟨?_, ?_⟩
    · rw [← htr, h, htr₂, map_mul, ht]; ring
    · rw [← hnrd, h, hnrd₂, map_mul, map_pow, hn]; ring

def ellipticConjEquiv (D_inf D_v₀ : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram_eq : D_v₀.ramFinPlaces = {v₀})
    (hF : 2 ≤ Module.finrank ℚ F) (m : ℕ)
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (S : Finset (New.FinPlace F))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) :
    {c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) //
        IsIndefElliptic D_v₀ τ₀ c.out.out} ≃
      {c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀) //
        c.out.out ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ c.out.out} := by
  let K_indef := indefLevelSubgroup iso 𝒪₀ m
  have hram : ¬ D_v₀.IsSplitAtFinPlace v₀ := by
    have hmem : v₀ ∈ D_v₀.ramFinPlaces := by rw [hram_eq]; exact Set.mem_singleton v₀
    exact hmem
  have hZ_iff (a : Fˣ) : D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K₀ ↔
      D_v₀.centerUnitsHom a ∈ D_v₀.centerUnitsIn K_indef :=
    centerUnitsIn_indefLevel_iff D_inf D_v₀ v₀ φ_inf φ_indef S K₀ K' hK₀_le hK'_away hK₀_char hmax_v₀ iso 𝒪₀ a
  let toδ (c : {c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn K_indef) //
      IsIndefElliptic D_v₀ τ₀ c.out.out}) :=
    exists_def_of_indef_elliptic D_inf D_v₀ φ_inf τ₀ v₀ hcurve hram c.2
  let toδ' (c : {c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀) //
      c.out.out ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ c.out.out}) :=
    exists_indef_of_def_elliptic D_inf D_v₀ hdef τ₀ v₀ hram_eq c.2.1 c.2.2
  have hmk_out {G : Type} [Group G] (Z : Subgroup G) [Z.Normal] (c : ConjClasses (G ⧸ Z)) :
      ConjClasses.mk (QuotientGroup.mk c.out.out : G ⧸ Z) = c := by
    rw [QuotientGroup.out_eq']; exact Quotient.out_eq c
  have htrd_nrd_sc {D : QuatAlg F} {x₁ x₂ : D.Carrierˣ} {g : D.Carrierˣ} {a : Fˣ}
      (h : g * x₁ * g⁻¹ = D.centerUnitsHom a * x₂) :
      D.trd x₁.val = a.1 * D.trd x₂.val ∧ D.nrd x₁.val = a.1 ^ 2 * D.nrd x₂.val := by
    have htr_comm (u v : D.Carrier) : D.trd (u * v) = D.trd (v * u) := by simp [QuatAlg.trd, quatTrd]; ring
    have htr₁ : D.trd (g * x₁ * g⁻¹).val = D.trd x₁.val := by
      change D.trd (g.1 * x₁.1 * g.inv) = _; rw [htr_comm (g.1 * x₁.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
    have hnrd₁ : D.nrd (g * x₁ * g⁻¹).val = D.nrd x₁.val := by
      change D.nrd (g.1 * x₁.1 * g.inv) = _
      rw [map_mul, map_mul, mul_comm (D.nrd g.1 * D.nrd x₁.1), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
    have htr₂ : D.trd (D.centerUnitsHom a * x₂).val = a.1 * D.trd x₂.val := by
      change D.trd (algebraMap F D.Carrier a.1 * x₂.1) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    have hnrd₂ : D.nrd (D.centerUnitsHom a * x₂).val = a.1 ^ 2 * D.nrd x₂.val := by
      change D.nrd (algebraMap F D.Carrier a.1 * x₂.1) = _
      rw [map_mul, show D.nrd (algebraMap F D.Carrier a.1) = a.1 ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
    exact ⟨htr₁.symm.trans (by rw [h, htr₂]), hnrd₁.symm.trans (by rw [h, hnrd₂])⟩
  refine
    { toFun := fun c ↦
        ⟨ConjClasses.mk (QuotientGroup.mk (toδ c).choose),
          have h := (conjClasses_quot_eq_iff_sjl (D_inf.centerUnitsIn K₀)).mp
            (Eq.symm (hmk_out (D_inf.centerUnitsIn K₀)
              (ConjClasses.mk (QuotientGroup.mk (toδ c).choose :
                D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀))))
          let ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := h
          isEllipticAtPlace_and_nc_of_conj_center D_inf v₀ hg (toδ c).choose_spec.2.2.1 (toδ c).choose_spec.2.2.2⟩
      invFun := fun c ↦
        ⟨ConjClasses.mk (QuotientGroup.mk (toδ' c).choose),
          have h := (conjClasses_quot_eq_iff_sjl (D_v₀.centerUnitsIn K_indef)).mp
            (Eq.symm (hmk_out (D_v₀.centerUnitsIn K_indef)
              (ConjClasses.mk (QuotientGroup.mk (toδ' c).choose :
                D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn K_indef))))
          let ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := h
          isIndefElliptic_of_conj_center D_v₀ τ₀ hg (toδ' c).choose_spec.2.2⟩
      left_inv := fun c ↦ Subtype.ext ?_
      right_inv := fun c ↦ Subtype.ext ?_ }
  · let δ₁ := (toδ c).choose
    let c_mid : {c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀) //
        c.out.out ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ c.out.out} :=
      ⟨ConjClasses.mk (QuotientGroup.mk δ₁),
        have h := (conjClasses_quot_eq_iff_sjl (D_inf.centerUnitsIn K₀)).mp
          (hmk_out (D_inf.centerUnitsIn K₀) (ConjClasses.mk (QuotientGroup.mk δ₁))).symm
        let ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := h
        isEllipticAtPlace_and_nc_of_conj_center D_inf v₀ hg (toδ c).choose_spec.2.2.1 (toδ c).choose_spec.2.2.2⟩
    let δ₂' := (toδ' c_mid).choose
    obtain ⟨g, ⟨_, ⟨a, rfl⟩, ha⟩, hh⟩ := (conjClasses_quot_eq_iff_sjl (D_inf.centerUnitsIn K₀)).mp
      (hmk_out (D_inf.centerUnitsIn K₀) (ConjClasses.mk (QuotientGroup.mk δ₁))).symm
    have hh' : g * δ₁ * g⁻¹ = D_inf.centerUnitsHom a * c_mid.1.out.out := hh
    have hc2 : D_inf.centerUnitsHom a⁻¹ * g = g * D_inf.centerUnitsHom a⁻¹ :=
      Units.ext (Algebra.commutes ((a⁻¹ : Fˣ) : F) g.1)
    have hh_inv : g⁻¹ * c_mid.1.out.out * g = D_inf.centerUnitsHom a⁻¹ * δ₁ := by
      calc g⁻¹ * c_mid.1.out.out * g
          = g⁻¹ * (D_inf.centerUnitsHom a⁻¹ * (D_inf.centerUnitsHom a * c_mid.1.out.out)) * g := by
            rw [← mul_assoc (D_inf.centerUnitsHom a⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
        _ = g⁻¹ * (D_inf.centerUnitsHom a⁻¹ * (g * δ₁ * g⁻¹)) * g := by rw [← hh']
        _ = g⁻¹ * ((D_inf.centerUnitsHom a⁻¹ * g) * δ₁ * g⁻¹) * g := by simp only [mul_assoc]
        _ = g⁻¹ * ((g * D_inf.centerUnitsHom a⁻¹) * δ₁ * g⁻¹) * g := by rw [hc2]
        _ = D_inf.centerUnitsHom a⁻¹ * δ₁ := by group
    obtain ⟨htr_mid, hnrd_mid⟩ := htrd_nrd_sc hh_inv
    have htr_eq : D_v₀.trd δ₂'.val = D_v₀.trd (D_v₀.centerUnitsHom a⁻¹ * c.1.out.out).val := by
      rw [(toδ' c_mid).choose_spec.1, htr_mid, (toδ c).choose_spec.1]
      change _ = D_v₀.trd (algebraMap F D_v₀.Carrier (a⁻¹ : Fˣ).1 * c.1.out.out.1)
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    have hnrd_eq : D_v₀.nrd δ₂'.val = D_v₀.nrd (D_v₀.centerUnitsHom a⁻¹ * c.1.out.out).val := by
      rw [(toδ' c_mid).choose_spec.2.1, hnrd_mid, (toδ c).choose_spec.2.1]
      change _ = D_v₀.nrd (algebraMap F D_v₀.Carrier (a⁻¹ : Fˣ).1 * c.1.out.out.1)
      rw [map_mul, show D_v₀.nrd (algebraMap F D_v₀.Carrier (a⁻¹ : Fˣ).1) = (a⁻¹ : Fˣ).1 ^ 2 by
        simp [QuatAlg.nrd, quatNrd, sq]]
    have hδ₂'_nc : δ₂' ∉ D_v₀.centerUnits := by
      rintro ⟨b, hb⟩; have h1 : IsIndefElliptic D_v₀ τ₀ δ₂' := (toδ' c_mid).choose_spec.2.2
      dsimp [IsIndefElliptic] at h1
      rw [← hb, show D_v₀.trd (D_v₀.centerUnitsHom b).val = 2 * (b : F) by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
        show D_v₀.nrd (D_v₀.centerUnitsHom b).val = (b : F) ^ 2 by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
        map_mul, map_ofNat, map_pow] at h1
      linarith [sq_nonneg (realEmb τ₀ (b : F))]
    obtain ⟨h_el, hh_el⟩ := (indef_conj_iff_trd_nrd_eq D_v₀ τ₀ hcurve hF hδ₂'_nc).mpr ⟨htr_eq, hnrd_eq⟩
    have ha_inv : D_inf.centerUnitsHom a⁻¹ ∈ D_inf.centerUnitsIn K₀ :=
      (D_inf.centerUnitsIn K₀).inv_mem ⟨⟨a, rfl⟩, ha⟩
    exact ((conjClasses_quot_eq_iff_sjl (D_v₀.centerUnitsIn K_indef)).mpr
      ⟨h_el, ⟨_, (hZ_iff a⁻¹).mp ha_inv⟩, hh_el⟩).trans (hmk_out _ c.1)
  · let δ₁' := (toδ' c).choose
    let c_mid : {c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn K_indef) //
        IsIndefElliptic D_v₀ τ₀ c.out.out} :=
      ⟨ConjClasses.mk (QuotientGroup.mk δ₁'),
        have h := (conjClasses_quot_eq_iff_sjl (D_v₀.centerUnitsIn K_indef)).mp
          (Eq.symm (hmk_out (D_v₀.centerUnitsIn K_indef)
            (ConjClasses.mk (QuotientGroup.mk δ₁' :
              D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn K_indef))))
        let ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := h
        isIndefElliptic_of_conj_center D_v₀ τ₀ hg (toδ' c).choose_spec.2.2⟩
    let δ₂ := (toδ c_mid).choose
    obtain ⟨g, ⟨_, ⟨a, rfl⟩, ha⟩, hh⟩ := (conjClasses_quot_eq_iff_sjl (D_v₀.centerUnitsIn K_indef)).mp
      (Eq.symm (hmk_out (D_v₀.centerUnitsIn K_indef)
        (ConjClasses.mk (QuotientGroup.mk δ₁' :
          D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn K_indef))))
    have hh' : g * δ₁' * g⁻¹ = D_v₀.centerUnitsHom a * c_mid.1.out.out := hh
    have hc2 : D_v₀.centerUnitsHom a⁻¹ * g = g * D_v₀.centerUnitsHom a⁻¹ :=
      Units.ext (Algebra.commutes ((a⁻¹ : Fˣ) : F) g.1)
    have hh_inv : g⁻¹ * c_mid.1.out.out * g = D_v₀.centerUnitsHom a⁻¹ * δ₁' := by
      calc g⁻¹ * c_mid.1.out.out * g
          = g⁻¹ * (D_v₀.centerUnitsHom a⁻¹ * (D_v₀.centerUnitsHom a * c_mid.1.out.out)) * g := by
            rw [← mul_assoc (D_v₀.centerUnitsHom a⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
        _ = g⁻¹ * (D_v₀.centerUnitsHom a⁻¹ * (g * δ₁' * g⁻¹)) * g := by rw [← hh']
        _ = g⁻¹ * ((D_v₀.centerUnitsHom a⁻¹ * g) * δ₁' * g⁻¹) * g := by simp only [mul_assoc]
        _ = g⁻¹ * ((g * D_v₀.centerUnitsHom a⁻¹) * δ₁' * g⁻¹) * g := by rw [hc2]
        _ = D_v₀.centerUnitsHom a⁻¹ * δ₁' := by group
    obtain ⟨htr_mid, hnrd_mid⟩ := htrd_nrd_sc hh_inv
    have htr_eq : D_inf.trd δ₂.val = D_inf.trd (D_inf.centerUnitsHom a⁻¹ * c.1.out.out).val := by
      rw [(toδ c_mid).choose_spec.1, htr_mid, (toδ' c).choose_spec.1]
      change _ = D_inf.trd (algebraMap F D_inf.Carrier (a⁻¹ : Fˣ).1 * c.1.out.out.1)
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    have hnrd_eq : D_inf.nrd δ₂.val = D_inf.nrd (D_inf.centerUnitsHom a⁻¹ * c.1.out.out).val := by
      rw [(toδ c_mid).choose_spec.2.1, hnrd_mid, (toδ' c).choose_spec.2.1]
      change _ = D_inf.nrd (algebraMap F D_inf.Carrier (a⁻¹ : Fˣ).1 * c.1.out.out.1)
      rw [map_mul, show D_inf.nrd (algebraMap F D_inf.Carrier (a⁻¹ : Fˣ).1) = (a⁻¹ : Fˣ).1 ^ 2 by
        simp [QuatAlg.nrd, quatNrd, sq]]
    obtain ⟨h_el, hh_el⟩ := (quat_conj_iff_trd_nrd_eq D_inf hdef (toδ c_mid).choose_spec.2.2.1).mpr ⟨htr_eq, hnrd_eq⟩
    have ha_inv : D_v₀.centerUnitsHom a⁻¹ ∈ D_v₀.centerUnitsIn K_indef :=
      (D_v₀.centerUnitsIn K_indef).inv_mem ⟨⟨a, rfl⟩, ha⟩
    exact ((conjClasses_quot_eq_iff_sjl (D_inf.centerUnitsIn K₀)).mpr
      ⟨h_el, ⟨_, (hZ_iff a⁻¹).mpr ha_inv⟩, hh_el⟩).trans (hmk_out _ c.1)

omit [IsTotallyReal F] in
theorem quatProjCentralizer_def_eq_elemCentralizer
    (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    {m : ℕ} (hm : quatNeatDepth v₀ ≤ m) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_le : K₀ ≤ K')
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (δ : D_inf.Carrierˣ) :
    quatProjCentralizer D_inf K₀ δ = elemCentralizer δ := by
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ by
    show t * δ * t⁻¹ * δ⁻¹ ∈ D_inf.centerUnitsIn K₀; rw [show t * δ = δ * t from ht]; simp)
  obtain ⟨a, ha_eq⟩ := ht.1
  have hconj : t * δ * t⁻¹ = D_inf.centerUnitsHom a * δ := by rw [ha_eq]; group
  have hnrdL : D_inf.nrd (t.1 * δ.1 * t.inv) = D_inf.nrd δ.1 := by
    rw [map_mul, map_mul, mul_comm (D_inf.nrd t.1 * D_inf.nrd δ.1), ← mul_assoc, ← map_mul, t.inv_val, map_one, one_mul]
  have hnrdR : D_inf.nrd (D_inf.centerUnitsHom a * δ).1 = a.1 ^ 2 * D_inf.nrd δ.1 := by
    rw [Units.val_mul, map_mul, show D_inf.nrd (D_inf.centerUnitsHom a).1 = a.1 ^ 2 by
      simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]]
  have hδ0 : D_inf.nrd δ.1 ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := congrArg (fun u : D_inf.Carrierˣ ↦ D_inf.nrd u.1) (mul_inv_cancel δ)
    simp only [Units.val_mul, Units.val_one, map_mul, map_one, h0, zero_mul] at h1; exact h1.symm)
  have ha2 : a.1 ^ 2 = 1 := mul_right_cancel₀ hδ0 (by
    rw [one_mul, ← hnrdR, ← hnrdL]
    exact congrArg (fun u : D_inf.Carrierˣ ↦ D_inf.nrd u.1) hconj.symm)
  rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
  · have h1 : D_inf.centerUnitsHom a = 1 := Units.ext (by simp [QuatAlg.centerUnitsHom, ha1])
    rw [h1, one_mul] at hconj
    exact mul_right_cancel (b := t⁻¹) (by simpa [mul_assoc] using hconj)
  · exfalso
    have hmem : D_inf.diagEmb (D_inf.centerUnitsHom a) ∈ K₀ := by
      have h := ht.2; rwa [← ha_eq] at h
    have hcon := (hK₀_char _ (hK₀_le hmem)).mp hmem
    have hmat : Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
      rw [center_evalAt_scalar]; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Algebra.algebraMap_eq_smul_one, ha1]
    rw [hmat, New.mem_localCongruence] at hcon
    have h00 := hcon.2 0 0
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte, Units.val_neg, Units.val_one] at h00
    have h2v : Valued.v (2 : New.LocField v₀) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      simpa [show (-1 - 1 : New.LocField v₀) = -(2 : New.LocField v₀) by ring] using h00
    have h2_ge := v_two_ge_exp_neatDepth v₀ hm
    exact h2_ge.not_ge h2v

end Lib.HilbertGalois.SJL
