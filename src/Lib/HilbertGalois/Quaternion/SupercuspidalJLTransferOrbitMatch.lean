module

public import Lib.HilbertGalois.Quaternion.DefiniteProjNeatTrace
public import Lib.HilbertGalois.Quaternion.IndefTraceFormula
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchEll
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferArch
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferClassBij
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatStab
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDef
import Mathlib.Tactic.Lemma

/-!
# Supercuspidal trace identity `D_∞ ↔ D_{v₀}` (`trace_defTestFn_eq_trace_indefTestFn`)

Combines `trace_definiteQuatForms_projNeat_eq_orbitalSum`, `trace_indefConvOp_eq_ellipticSum`,
`ellipticConjEquiv`, `archimedean_trace_match_general_weight`, `orbital_indef_eq_neg_def`, and
`orbital_def_split_vanish` to prove the exact trace identity.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma iso_awayEmb_center {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (a : Fˣ) :
    iso.toMulEquiv (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)) =
      awayEmb D_v₀ v₀ (D_v₀.centerUnitsHom a) := by
  have hw_eq (w : New.FinPlace F) :
      D_v₀.evalAt w (iso.toMulEquiv (awayEmb D_inf v₀ (D_inf.centerUnitsHom a))).1 =
        D_v₀.evalAt w (awayEmb D_v₀ v₀ (D_v₀.centerUnitsHom a)).1 := by
    by_cases hw : w = v₀
    · rw [hw]; exact (iso.toMulEquiv _).2.trans (awayEmb D_v₀ v₀ (D_v₀.centerUnitsHom a)).2.symm
    · apply Units.map_injective (f := (φ_indef w hw).toMonoidHom) (φ_indef w hw).injective
      have heval {D : QuatAlg F} :
          (D.evalAt w (awayEmb D v₀ (D.centerUnitsHom a)).1).1 =
            algebraMap (New.LocField w) (D.atFinPlace w) (algebraMap F (New.LocField w) a.1) := by
        have h1 : D.evalAt w (awayEmb D v₀ (D.centerUnitsHom a)).1 =
            D.evalAt w (D.diagEmb (D.centerUnitsHom a)) := by
          change D.evalAt w (D.diagEmb (D.centerUnitsHom a) * (D.singleQuatUnit v₀ _)⁻¹) = _
          rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, mul_one]
        rw [h1, evalAt_diagEmb_sjl]
        have hca : (D.centerUnitsHom a : D.Carrierˣ).val = a.1 • (1 : D.Carrier) :=
          Algebra.algebraMap_eq_smul_one a.1
        ext <;> simp [quatMap, hca, Algebra.algebraMap_eq_smul_one]
      have hsc_inf : Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)).1) =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap F (New.LocField w)).toMonoidHom a) := Units.ext <| by
        change φ_inf w (D_inf.evalAt w _).1 = _
        rw [heval, (φ_inf w).commutes, Matrix.algebraMap_eq_diagonal]; rfl
      have hsc_indef : Units.map (φ_indef w hw).toMonoidHom
            (D_v₀.evalAt w (awayEmb D_v₀ v₀ (D_v₀.centerUnitsHom a)).1) =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap F (New.LocField w)).toMonoidHom a) := Units.ext <| by
        change φ_indef w hw (D_v₀.evalAt w _).1 = _
        rw [heval, (φ_indef w hw).commutes, Matrix.algebraMap_eq_diagonal]; rfl
      rw [hsc_indef]
      by_cases hwS : w ∈ S
      · rw [iso.map_evalAt_mem w hwS hw, hsc_inf]
        apply Units.ext
        have hmul : (iso.conjMat w hwS hw)⁻¹.1 *
            (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (algebraMap F (New.LocField w)).toMonoidHom a)).1 =
            (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (algebraMap F (New.LocField w)).toMonoidHom a)).1 *
            (iso.conjMat w hwS hw)⁻¹.1 := by
          ext r s
          fin_cases r <;> fin_cases s <;>
            simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.mul_apply,
              Fin.sum_univ_two, mul_comm]
        change (iso.conjMat w hwS hw)⁻¹.1 * _ * (iso.conjMat w hwS hw).1 = _
        rw [hmul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      · rw [iso.map_evalAt_notMem w hw hwS, hsc_inf]
  exact Subtype.ext <| Units.ext <| QuaternionAlgebra.ext
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.re (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imI (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imJ (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imK (congrArg Units.val (hw_eq w)))

omit [IsTotallyReal F] in
private lemma quatEllStabCard_eq_one_neat' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K g ≤ D.centerUnits) (δ : D.Carrierˣ)
    (g : D.QuatAdelic) : quatEllStabCard D K δ g = 1 := by
  dsimp [quatEllStabCard]
  have hle : quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb ≤
      D.centerUnitsIn K := fun t ⟨_, ht⟩ ↦ by
    have htc : t ∈ D.centerUnits := hneat g ht
    refine ⟨htc, ?_⟩
    obtain ⟨k, hk, hkg⟩ := ht
    have hcm := quat_diagEmb_center_comm D htc g
    have hk_eq : D.diagEmb t = k := by
      have h1 : g * k * g⁻¹ = D.diagEmb t := hkg
      calc D.diagEmb t = g⁻¹ * (g * k * g⁻¹) * g := by
            rw [h1, mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
        _ = k := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    change D.diagEmb t ∈ K
    rw [hk_eq]; exact hk
  let Q := ↥(quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸
    (D.centerUnitsIn K).subgroupOf _
  have hsub : Subsingleton Q :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientGroup.eq.mpr
      ((D.centerUnitsIn K).mul_mem ((D.centerUnitsIn K).inv_mem (hle x.2)) (hle y.2))⟩
  exact @Nat.card_unique Q ⟨(QuotientGroup.mk 1 : Q)⟩ hsub

omit [IsTotallyReal F] in
private lemma def_orbital_conj_center_invariant
    (D_inf : QuatAlg F) (w : QuatWeight F) (K₀ : Subgroup D_inf.QuatAdelic)
    (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hZ : ∀ γ ∈ D_inf.centerUnitsIn K₀, D_inf.weightRep w γ = 1)
    {φ : D_inf.QuatAdelic → ℂ} (hφ : IsQuatTestFn D_inf K₀ φ)
    {δ δ₀ g : D_inf.Carrierˣ} {z : D_inf.Carrierˣ} (hz : z ∈ D_inf.centerUnitsIn K₀)
    (hconj : g * δ₀ * g⁻¹ = z * δ) :
    LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ) *
        ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
          ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D_inf.diagEmb δ * q.out) =
      LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ₀) *
        ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ₀),
          ((quatEllStabCard D_inf K₀ δ₀ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D_inf.diagEmb δ₀ * q.out) := by
  have hwt_eq : LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ) =
      LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ₀) := by
    have hz1 : D_inf.weightRep w (z * δ) = D_inf.weightRep w δ := by rw [map_mul, hZ z hz, one_mul]
    have hwg : D_inf.weightRep w (g * δ₀ * g⁻¹) =
        (D_inf.weightRep w g) * (D_inf.weightRep w δ₀) * (D_inf.weightRep w g⁻¹) := by
      simp only [map_mul]
    rw [← hz1, ← hconj, hwg, mul_assoc, LinearMap.trace_mul_comm,
      mul_assoc ((D_inf.weightRep w) δ₀), ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hP_eq : quatProjCentralizer D_inf K₀ δ = quatProjCentralizer D_inf K₀ (z * δ) := by
    ext t; simp only [quatProjCentralizer]
    have heq : t * (z * δ) * t⁻¹ * (z * δ)⁻¹ = t * δ * t⁻¹ * δ⁻¹ := by
      have htz : t * z = z * t := quat_center_comm D_inf hz.1 t
      calc t * (z * δ) * t⁻¹ * (z * δ)⁻¹
          = (t * z) * δ * t⁻¹ * (δ⁻¹ * z⁻¹) := by simp [mul_assoc, _root_.mul_inv_rev]
        _ = (z * t) * δ * t⁻¹ * (δ⁻¹ * z⁻¹) := by rw [htz]
        _ = z * (t * δ * t⁻¹ * δ⁻¹) * z⁻¹ := by group
        _ = t * δ * t⁻¹ * δ⁻¹ := by
          rw [← quat_center_comm D_inf hz.1 (t * δ * t⁻¹ * δ⁻¹), mul_inv_cancel_right]
    change t * δ * t⁻¹ * δ⁻¹ ∈ D_inf.centerUnitsIn K₀ ↔
      t * (z * δ) * t⁻¹ * (z * δ)⁻¹ ∈ D_inf.centerUnitsIn K₀
    rw [heq]
  have hP_conj : ∀ t, t ∈ quatProjCentralizer D_inf K₀ δ₀ ↔ g * t * g⁻¹ ∈ quatProjCentralizer D_inf K₀ (z * δ) := by
    intro t
    change t * δ₀ * t⁻¹ * δ₀⁻¹ ∈ D_inf.centerUnitsIn K₀ ↔
      (g * t * g⁻¹) * (z * δ) * (g * t * g⁻¹)⁻¹ * (z * δ)⁻¹ ∈ D_inf.centerUnitsIn K₀
    rw [← hconj, show (g * t * g⁻¹) * (g * δ₀ * g⁻¹) * (g * t * g⁻¹)⁻¹ * (g * δ₀ * g⁻¹)⁻¹ =
      g * (t * δ₀ * t⁻¹ * δ₀⁻¹) * g⁻¹ by group]
    exact ⟨fun h ↦ (D_inf.instNormal_centerUnitsIn K₀).conj_mem _ h g, fun h ↦ by
      simpa [mul_assoc] using (D_inf.instNormal_centerUnitsIn K₀).conj_mem _ h g⁻¹⟩
  have he_rel (q₁ q₂ : D_inf.QuatAdelic) :
      (quatEllDoubleCosetSetoid D_inf K₀ δ₀).r q₁ q₂ ↔
        (quatEllDoubleCosetSetoid D_inf K₀ δ).r (D_inf.diagEmb g * q₁) (D_inf.diagEmb g * q₂) := by
    constructor
    · rintro ⟨t, u, h⟩
      refine ⟨⟨g * t.1 * g⁻¹, hP_eq ▸ (hP_conj t.1).mp t.2⟩, u, ?_⟩
      rw [h]; simp only [map_mul, map_inv]; group
    · rintro ⟨t', u, h⟩
      refine ⟨⟨g⁻¹ * t'.1 * g, (hP_conj (g⁻¹ * t'.1 * g)).mpr (by simpa [mul_assoc] using hP_eq ▸ t'.2)⟩, u, ?_⟩
      have heq := congrArg (fun x ↦ (D_inf.diagEmb g)⁻¹ * x) h
      simp only [← mul_assoc, inv_mul_cancel, one_mul, map_mul, map_inv] at heq ⊢
      exact heq
  let eQ : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ₀) ≃
      Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ) :=
    { toFun := Quotient.lift (fun q ↦ Quotient.mk _ (D_inf.diagEmb g * q)) fun _ _ h ↦
        Quotient.sound ((he_rel _ _).mp h)
      invFun := Quotient.lift (fun q ↦ Quotient.mk _ ((D_inf.diagEmb g)⁻¹ * q)) fun a b h ↦
        Quotient.sound ((he_rel _ _).mpr (by simpa [mul_assoc] using h))
      left_inv q := Quotient.inductionOn q fun _ ↦ by dsimp; simp
      right_inv q := Quotient.inductionOn q fun _ ↦ by dsimp; simp }
  have horb_eq :
      (∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
          ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D_inf.diagEmb δ * q.out)) =
        ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ₀),
          ((quatEllStabCard D_inf K₀ δ₀ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D_inf.diagEmb δ₀ * q.out) := by
    rw [← Equiv.tsum_eq eQ]
    refine tsum_congr fun q ↦ ?_
    rw [quatEllStabCard_eq_one_neat' D_inf K₀ hneat δ (eQ q).out,
      quatEllStabCard_eq_one_neat' D_inf K₀ hneat δ₀ q.out, Nat.cast_one, inv_one, one_mul, one_mul]
    have hmk : eQ q = Quotient.mk _ (D_inf.diagEmb g * q.out) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    obtain ⟨t, u, hu⟩ := Quotient.exact (hmk.symm.trans (Quotient.out_eq (eQ q)).symm)
    rw [hu]
    let z_t : D_inf.Carrierˣ := t.1⁻¹ * δ * t.1 * δ⁻¹
    have hz_t : z_t ∈ D_inf.centerUnitsIn K₀ := by
      have h1 := (D_inf.instNormal_centerUnitsIn K₀).conj_mem _ t.2 t.1⁻¹
      have h2 : (t.1⁻¹ * (t.1 * δ * t.1⁻¹ * δ⁻¹) * t.1⁻¹⁻¹)⁻¹ = z_t := by dsimp [z_t]; group
      exact h2 ▸ (D_inf.centerUnitsIn K₀).inv_mem h1
    have htz : t.1⁻¹ * δ * t.1 = δ * z_t := by
      rw [show t.1⁻¹ * δ * t.1 = z_t * δ from by dsimp [z_t]; group,
        quat_center_comm D_inf hz_t.1 δ]
    have hgδ : g⁻¹ * δ * g = δ₀ * z⁻¹ := by
      have hgz : g⁻¹ * z * g = z := by
        rw [mul_assoc, ← quat_center_comm D_inf hz.1 g, ← mul_assoc, inv_mul_cancel, one_mul]
      calc g⁻¹ * δ * g = g⁻¹ * (z⁻¹ * (z * δ)) * g := by simp
        _ = g⁻¹ * z⁻¹ * (g * δ₀ * g⁻¹) * g := by rw [← hconj]; group
        _ = (g⁻¹ * z * g)⁻¹ * δ₀ := by group
        _ = δ₀ * z⁻¹ := by
          rw [hgz, quat_center_comm D_inf ((D_inf.centerUnitsIn K₀).inv_mem hz).1 δ₀]
    have hzm₁ := quat_diagEmb_center_comm D_inf hz_t.1 (D_inf.diagEmb g * q.out)
    have hzm₂ := quat_diagEmb_center_comm D_inf ((D_inf.centerUnitsIn K₀).inv_mem hz).1 q.out
    calc φ ((D_inf.diagEmb t.1 * (D_inf.diagEmb g * q.out) * u.1)⁻¹ * D_inf.diagEmb δ *
          (D_inf.diagEmb t.1 * (D_inf.diagEmb g * q.out) * u.1))
        = φ (u.1⁻¹ * (((D_inf.diagEmb g * q.out)⁻¹ * D_inf.diagEmb (δ * z_t) *
            (D_inf.diagEmb g * q.out))) * u.1) := by
          congr 1; simp only [_root_.mul_inv_rev, ← htz, map_mul, map_inv]; group
      _ = φ (((D_inf.diagEmb g * q.out)⁻¹ * D_inf.diagEmb δ * (D_inf.diagEmb g * q.out)) *
            D_inf.diagEmb z_t) := by
          rw [mul_assoc, hφ.1 _ (K₀.inv_mem u.2), hφ.2.1 _ u.2]
          congr 1; rw [map_mul, mul_assoc ((D_inf.diagEmb g * q.out)⁻¹), mul_assoc (D_inf.diagEmb δ), ← hzm₁]
          group
      _ = φ (q.out⁻¹ * D_inf.diagEmb (δ₀ * z⁻¹) * q.out) := by
          rw [hφ.2.1 _ hz_t.2]
          congr 1; rw [← hgδ]; simp only [_root_.mul_inv_rev, map_mul, map_inv]; group
      _ = φ ((q.out⁻¹ * D_inf.diagEmb δ₀ * q.out) * D_inf.diagEmb z⁻¹) := by
          congr 1; rw [map_mul, mul_assoc q.out⁻¹, mul_assoc (D_inf.diagEmb δ₀), ← hzm₂]; group
      _ = φ (q.out⁻¹ * D_inf.diagEmb δ₀ * q.out) := hφ.2.1 _ ((D_inf.centerUnitsIn K₀).inv_mem hz).2 _
  rw [hwt_eq, horb_eq]

/-- **Supercuspidal trace identity** `D_∞ ↔ D_{v₀}`. -/
theorem trace_defTestFn_eq_trace_indefTestFn
    (hF : 2 ≤ Module.finrank ℚ F) (k : ℕ)
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀) (hram : D_v₀.ramFinPlaces = {v₀})
    (𝒪₀ : D_v₀.QuatOrder)
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (S : Finset (New.FinPlace F))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (hpair : IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div)
    (hm : quatNeatDepth v₀ ≤ m)
    (hω_triv : ∀ u_v : (New.LocInt v₀)ˣ,
      Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1)
    (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D_inf.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D_inf.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (hcent : ∀ a : Fˣ, D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K' →
      ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀)
    (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    (hφ_cent : ∀ a : Fˣ, φ_away (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)) = 0)
    (hφ : IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2)))
    (hφ' : IsQuatTestFn D_v₀ (indefLevelSubgroup iso 𝒪₀ m)
      (indefTestFn iso φ_away (sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp • f_Div)))
    (hopen' : IsOpen (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic))
    (hcpt' : IsCompact (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic)) :
    haveI : FiniteDimensional ℂ (DefiniteQuatForms D_inf w K₀) :=
      finiteDimensional_definiteQuatForms D_inf hdef w K₀ hK₀_open
    haveI : FiniteDimensional ℂ (IndefQuatForms D_v₀ τ₀ hsplit₀ w (indefLevelSubgroup iso 𝒪₀ m)) :=
      finiteDimensional_indefQuatForms D_v₀ τ₀ hsplit₀ hcurve hF w (indefLevelSubgroup iso 𝒪₀ m)
        hopen' hcpt'
    LinearMap.trace ℂ (DefiniteQuatForms D_inf w K₀)
        ((quatConvLin D_inf w K₀ hφ).restrict
          (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D_inf w K₀ hφ hf)) =
      LinearMap.trace ℂ (IndefQuatForms D_v₀ τ₀ hsplit₀ w (indefLevelSubgroup iso 𝒪₀ m))
        ((indefConvLin D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m) hφ').restrict
          (fun _ hf ↦ indefConvOp_mem_indefQuatForms D_v₀ τ₀ hsplit₀ w
            (indefLevelSubgroup iso 𝒪₀ m) hφ' hf)) := by
  have hZ : ∀ γ ∈ D_inf.centerUnitsIn K₀, D_inf.weightRep w γ = 1 := fun γ hγ ↦
    def_weightRep_center_eq_one D_inf v₀ φ_inf ω m hω_triv K' K₀ hK₀_le hK₀_char
      hcent k w hw hconst hγ
  have hZ' := indefCentralCompat_indefLevel D_inf D_v₀ τ₀ v₀ φ_inf φ_indef S ω m hω_triv K' K₀
    hK₀_le hK'_away hK₀_char hmax_v₀ hcent iso 𝒪₀ k w hw hconst
  have hnc_def : ∀ γ ∈ D_inf.centerUnits, ∀ g : D_inf.QuatAdelic,
      defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2) (g⁻¹ * D_inf.diagEmb γ * g) = 0 := by
    rintro γ ⟨a, rfl⟩ g
    have hcm := quat_diagEmb_center_comm D_inf ⟨a, rfl⟩ g
    rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    change φ_away (awayEmb D_inf v₀ (D_inf.centerUnitsHom a)) * _ = 0
    rw [hφ_cent a, zero_mul]
  have hnc_indef : ∀ γ ∈ D_v₀.centerUnits, ∀ g : D_v₀.QuatAdelic,
      indefTestFn iso φ_away (sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp • f_Div)
        (g⁻¹ * D_v₀.diagEmb γ * g) = 0 := by
    rintro γ ⟨a, rfl⟩ g
    have hcm := quat_diagEmb_center_comm D_v₀ ⟨a, rfl⟩ g
    rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    change φ_away (iso.toMulEquiv.symm (awayEmb D_v₀ v₀ (D_v₀.centerUnitsHom a))) * _ = 0
    rw [← iso_awayEmb_center iso a, iso.toMulEquiv.symm_apply_apply, hφ_cent a, zero_mul]
  have htr_def := trace_definiteQuatForms_projNeat_eq_orbitalSum D_inf hdef w K₀ hK₀_open hK₀_cpt
    hneat hZ hφ hnc_def
  obtain ⟨_, htr_indef⟩ := trace_indefConvOp_eq_ellipticSum D_v₀ τ₀ hsplit₀ hcurve hF w hw hw₀
    (k : ℤ) hconst (indefLevelSubgroup iso 𝒪₀ m) hopen' hcpt' hZ' hφ' hnc_indef
  rw [htr_def, htr_indef]
  have hdef_sub :
      (∑' c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀),
          LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w c.out.out) *
            ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ c.out.out),
              ((quatEllStabCard D_inf K₀ c.out.out q.out : ℂ)⁻¹) *
                defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2)
                  (q.out⁻¹ * D_inf.diagEmb c.out.out * q.out)) =
        ∑' c : {c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀) //
            c.out.out ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ c.out.out},
          LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w c.1.out.out) *
            ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ c.1.out.out),
              ((quatEllStabCard D_inf K₀ c.1.out.out q.out : ℂ)⁻¹) *
                defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2)
                  (q.out⁻¹ * D_inf.diagEmb c.1.out.out * q.out) := by
    refine (tsum_subtype_eq_of_support_subset (s := {c : ConjClasses (D_inf.Carrierˣ ⧸ D_inf.centerUnitsIn K₀) |
        c.out.out ∉ D_inf.centerUnits ∧ IsEllipticAtPlace D_inf v₀ c.out.out}) fun c hc ↦ ?_).symm
    by_contra hnot; apply hc
    by_cases hcent_c : c.out.out ∈ D_inf.centerUnits
    · simp only [hnc_def c.out.out hcent_c, mul_zero, tsum_zero]
    · have hnell : ¬ IsEllipticAtPlace D_inf v₀ c.out.out := fun hell ↦ hnot ⟨hcent_c, hell⟩
      rw [orbital_def_split_vanish D_inf hdef φ_inf v₀ D_v₀ 𝒪₀ ω m c_idemp f_GL2 f_Div hpair hm
        K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀
        φ_away haway_l haway_r haway_fin hcent_c hnell, mul_zero]
  have hindef_sub :
      (∑' c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)),
          indefOrbitalTerm D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
            (indefTestFn iso φ_away (sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp • f_Div)) c) =
        ∑' c : {c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) //
            IsIndefElliptic D_v₀ τ₀ c.out.out},
          indefOrbitalTerm D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
            (indefTestFn iso φ_away (sjlDivConst D_v₀ 𝒪₀ v₀ m c_idemp • f_Div)) c.1 := by
    refine (tsum_subtype_eq_of_support_subset
      (s := {c : ConjClasses (D_v₀.Carrierˣ ⧸ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m)) |
        IsIndefElliptic D_v₀ τ₀ c.out.out}) fun c hc ↦ ?_).symm
    by_contra hnot; apply hc
    dsimp only [indefOrbitalTerm]; split_ifs with h
    · exact absurd h hnot
    · rfl
  rw [hdef_sub, hindef_sub]
  let e_conj := ellipticConjEquiv D_inf D_v₀ hdef φ_inf τ₀ v₀ hcurve hram hF m K' K₀ hK₀_le
    hK'_away hK₀_char hmax_v₀ S φ_indef iso 𝒪₀
  conv_lhs => rw [← Equiv.tsum_eq e_conj]
  refine tsum_congr fun c ↦ ?_
  have hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀ := by
    have hmem : v₀ ∈ D_v₀.ramFinPlaces := by rw [hram]; exact Set.mem_singleton v₀
    exact hmem
  let toδ := exists_def_of_indef_elliptic D_inf D_v₀ φ_inf τ₀ v₀ hcurve hram_v₀ c.2
  let δ₀ := toδ.choose
  obtain ⟨htr₀, hnrd₀, hnc₀, hell₀⟩ := toδ.choose_spec
  have hec_eq : (e_conj c).1 = ConjClasses.mk (QuotientGroup.mk δ₀) := rfl
  have h_out : ConjClasses.mk (QuotientGroup.mk (e_conj c).1.out.out) = (e_conj c).1 := by
    rw [QuotientGroup.out_eq']; exact Quotient.out_eq (e_conj c).1
  obtain ⟨g, z, hz_eq⟩ := (conjClasses_quot_eq_iff_sjl (D_inf.centerUnitsIn K₀)).mp
    (hec_eq.symm.trans h_out.symm)
  have hinv := def_orbital_conj_center_invariant D_inf w K₀ hneat hZ hφ z.2 hz_eq
  dsimp only [indefOrbitalTerm, indefEllAngle]
  simp only [c.2, ↓reduceIte]
  have harch := archimedean_trace_match_general_weight D_inf D_v₀ hdef τ₀ w hw hw₀ hnc₀ htr₀ hnrd₀
  have horb := orbital_indef_eq_neg_def hF D_inf hdef φ_inf τ₀ v₀ D_v₀ hsplit₀ hcurve hram 𝒪₀
    φ_indef halign S ω m c_idemp f_GL2 f_Div hpair hm K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt
    hK₀_le hneat hK'_away hK₀_char hmax_v₀ hmax iso φ_away haway_l haway_r haway_fin
    hnc₀ hell₀ c.2 htr₀ hnrd₀
  rw [hinv, harch, horb, neg_mul_neg]

end Lib.HilbertGalois.SJL
