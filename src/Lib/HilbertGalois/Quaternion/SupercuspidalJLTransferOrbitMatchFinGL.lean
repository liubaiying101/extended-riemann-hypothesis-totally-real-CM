module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin2
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# `GL₂`-side local embedding & quotient finiteness lemmas

Provides `locEmbGL_trace_det`, `locEmbDiv_trd_nrd`, `locEmbGL_not_scalar`, `locEmbDiv_im_ne`,
`finGL_U1`, `finGL_U2`, `finGL_H`, and `finGL_LU`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma sjl_quat_split_trace_det' {K : Type*} [Field K] {a b : K}
    (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : ℍ[K, a, b]) :
    Matrix.trace (φ x) = quatTrd x ∧ Matrix.det (φ x) = quatNrd x := by
  by_cases hsc : ∃ c : K, φ x = c • (1 : Matrix (Fin 2) (Fin 2) K)
  · obtain ⟨c, hc⟩ := hsc
    have hx : x = algebraMap K ℍ[K, a, b] c := φ.injective <| by
      rw [hc, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.smul_one_eq_diagonal]; rfl
    rw [hc, hx]; exact ⟨by simp [quatTrd]; ring, by simp [quatNrd, sq]⟩
  · have hq : x * x - quatTrd x • x + quatNrd x • (1 : ℍ[K, a, b]) = 0 := by rw [quat_sq_eq]; abel
    have hφq : φ x * φ x - quatTrd x • φ x + quatNrd x • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      simpa [map_add, map_sub, map_mul, map_smul, map_one, map_zero] using congrArg φ hq
    have hch : φ x * φ x - Matrix.trace (φ x) • φ x + Matrix.det (φ x) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      rw [mat_sq_eq]; abel
    have hlin : (quatTrd x - Matrix.trace (φ x)) • φ x =
        (quatNrd x - Matrix.det (φ x)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; have h0 := congrFun (congrFun (hφq.trans hch.symm) i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h0 ⊢
      linear_combination -h0
    by_cases htr : quatTrd x - Matrix.trace (φ x) = 0
    · rw [htr, zero_smul] at hlin
      have h00 := congrFun (congrFun hlin 0) 0; simp at h00
      exact ⟨(sub_eq_zero.mp htr).symm, (sub_eq_zero.mp h00.symm).symm⟩
    · exfalso; refine hsc ⟨(quatNrd x - Matrix.det (φ x)) / (quatTrd x - Matrix.trace (φ x)), ?_⟩
      calc φ x = (quatTrd x - Matrix.trace (φ x))⁻¹ • ((quatTrd x - Matrix.trace (φ x)) • φ x) := by
            rw [smul_smul, inv_mul_cancel₀ htr, one_smul]
        _ = ((quatNrd x - Matrix.det (φ x)) / (quatTrd x - Matrix.trace (φ x))) • 1 := by
            rw [hlin, smul_smul, div_eq_inv_mul]

/-- Trace and determinant of the `v₀`-image of `δ` in `GL₂(F_{v₀})`. -/
theorem locEmbGL_trace_det (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (δ : D.Carrierˣ) :
    Matrix.trace (locEmbGL D v₀ φ_v₀ δ).val = algebraMap F (New.LocField v₀) (D.trd δ.val) ∧
      ((locEmbGL D v₀ φ_v₀ δ).det : New.LocField v₀) = algebraMap F (New.LocField v₀) (D.nrd δ.val) := by
  obtain ⟨htr, hdet⟩ := sjl_quat_split_trace_det' φ_v₀ (D.evalAt v₀ (D.diagEmb δ)).1
  change Matrix.trace (φ_v₀ (D.evalAt v₀ (D.diagEmb δ)).1) = _ ∧
      Matrix.det (φ_v₀ (D.evalAt v₀ (D.diagEmb δ)).1) = _
  rw [htr, hdet, evalAt_diagEmb_sjl]
  exact ⟨by simp [quatTrd, quatMap, QuatAlg.trd, map_ofNat], by simp [quatNrd, quatMap, QuatAlg.nrd]⟩

/-- Reduced trace and norm of the `v₀`-image of `δ` in `D_{v₀}ˣ`. -/
theorem locEmbDiv_trd_nrd (D : QuatAlg F) (v₀ : New.FinPlace F) (δ : D.Carrierˣ) :
    quatTrd (locEmbDiv D v₀ δ).val = algebraMap F (New.LocField v₀) (D.trd δ.val) ∧
      quatNrd (locEmbDiv D v₀ δ).val = algebraMap F (New.LocField v₀) (D.nrd δ.val) := by
  change quatTrd (D.evalAt v₀ (D.diagEmb δ)).1 = _ ∧ quatNrd (D.evalAt v₀ (D.diagEmb δ)).1 = _
  rw [evalAt_diagEmb_sjl]
  exact ⟨by simp [quatTrd, quatMap, QuatAlg.trd, map_ofNat], by simp [quatNrd, quatMap, QuatAlg.nrd]⟩

/-- A noncentral `δ` has non-scalar `v₀`-image in `GL₂(F_{v₀})`. -/
theorem locEmbGL_not_scalar (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) :
    ¬ ∃ c : New.LocField v₀, (locEmbGL D v₀ φ_v₀ δ).val =
      c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
  rintro ⟨c, hc⟩
  have h1 : (D.evalAt v₀ (D.diagEmb δ)).1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) c := by
    apply φ_v₀.injective
    change (locEmbGL D v₀ φ_v₀ δ).val = _
    rw [hc, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.smul_one_eq_diagonal]; rfl
  rw [evalAt_diagEmb_sjl] at h1
  have hinj : Function.Injective (algebraMap F (New.LocField v₀)) := RingHom.injective _
  have himI : δ.val.imI = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imI h1)
  have himJ : δ.val.imJ = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ h1)
  have himK : δ.val.imK = 0 := hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imK h1)
  exact hnc ⟨Units.mk0 δ.val.re fun hr ↦ δ.ne_zero (QuaternionAlgebra.ext hr himI himJ himK),
    Units.ext (QuaternionAlgebra.ext rfl himI.symm himJ.symm himK.symm)⟩

/-- A noncentral `δ` has noncentral `v₀`-image in `D_{v₀}ˣ`. -/
theorem locEmbDiv_im_ne (D : QuatAlg F) (v₀ : New.FinPlace F)
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) :
    (locEmbDiv D v₀ δ).val.imI ≠ 0 ∨ (locEmbDiv D v₀ δ).val.imJ ≠ 0 ∨ (locEmbDiv D v₀ δ).val.imK ≠ 0 := by
  change (D.evalAt v₀ (D.diagEmb δ)).1.imI ≠ 0 ∨
    (D.evalAt v₀ (D.diagEmb δ)).1.imJ ≠ 0 ∨ (D.evalAt v₀ (D.diagEmb δ)).1.imK ≠ 0
  rw [evalAt_diagEmb_sjl]
  have hinj := (algebraMap F (New.LocField v₀)).injective
  rcases quat_not_center_im_ne hnc with h | h | h
  · exact Or.inl (by simpa [quatMap] using hinj.ne h)
  · exact Or.inr (Or.inl (by simpa [quatMap] using hinj.ne h))
  · exact Or.inr (Or.inr (by simpa [quatMap] using hinj.ne h))

theorem sjlU_localIntGL_open_compact (v₀ : New.FinPlace F) (γ g : GL (Fin 2) (New.LocField v₀)) :
    IsOpen (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g :
        Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))) ∧
      IsCompact (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g :
        Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))) := by
  let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))
  let K_g := (New.localIntGL (Fin 2) v₀).map (MulAut.conj g).toMonoidHom
  have heq : (K_g : Set (GL (Fin 2) (New.LocField v₀))) =
      (fun x ↦ g⁻¹ * x * g) ⁻¹' (New.localIntGL (Fin 2) v₀ : Set _) := by
    ext x; simp only [K_g, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Set.mem_preimage]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ by rw [← hkx]; simpa [mul_assoc] using hk,
      fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩⟩
  have hKg_open : IsOpen (K_g : Set (GL (Fin 2) (New.LocField v₀))) :=
    heq ▸ (New.isOpen_localIntGL v₀).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have heq_img : (K_g : Set (GL (Fin 2) (New.LocField v₀))) =
      (fun x ↦ g * x * g⁻¹) '' (New.localIntGL (Fin 2) v₀ : Set _) := by
    ext x; simp [K_g, MulAut.conj_apply]
  have hKg_cpt : IsCompact (K_g : Set (GL (Fin 2) (New.LocField v₀))) :=
    heq_img ▸ (New.isCompact_localIntGL v₀).image ((continuous_const.mul continuous_id).mul continuous_const)
  have hT_closed : IsClosed (T_loc : Set (GL (Fin 2) (New.LocField v₀))) := by
    have : (T_loc : Set (GL (Fin 2) (New.LocField v₀))) = {x | x * γ = γ * x} := by
      ext x; simp [T_loc, Subgroup.mem_centralizer_iff, eq_comm]
    rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine ⟨hKg_open.preimage continuous_subtypeVal, ?_⟩
  exact hT_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hKg_cpt

theorem finGL_U1 (v₀ : New.FinPlace F) (γ g : GL (Fin 2) (New.LocField v₀)) :
    Finite (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⧸
      (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⊓
        sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g).subgroupOf
          (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1)) :=
  finite_quot_inf_of_compact_open _ _ (sjlU_localIntGL_open_compact v₀ γ 1).2
    (sjlU_localIntGL_open_compact v₀ γ g).1

theorem finGL_U2 (v₀ : New.FinPlace F) (γ g : GL (Fin 2) (New.LocField v₀)) :
    Finite (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g ⧸
      (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⊓
        sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g).subgroupOf
          (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) g)) := by
  rw [inf_comm]
  exact finite_quot_inf_of_compact_open _ _ (sjlU_localIntGL_open_compact v₀ γ g).2
    (sjlU_localIntGL_open_compact v₀ γ 1).1

theorem finGL_H (v₀ : New.FinPlace F) {γ : GL (Fin 2) (New.LocField v₀)}
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ (Matrix.trace γ.val = r₁ + r₂ ∧ (γ.det : New.LocField v₀) = r₁ * r₂))
    (g : GL (Fin 2) (New.LocField v₀)) :
    Finite (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ⧸
      sjlU (Subgroup.centralizer {γ})
        (Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀) g) := by
  let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))
  let Z_loc : Subgroup T_loc := (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf T_loc
  let U := sjlU T_loc (New.localIntGL (Fin 2) v₀) g
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ U)) :=
    finite_locCent_quot_tree_elliptic v₀ hell U (sjlU_localIntGL_open_compact v₀ γ g).1
  have hle : Z_loc ⊔ U ≤
      sjlU T_loc (Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀) g :=
    sup_le (fun z hz ↦ ⟨z.1, Subgroup.mem_sup_left hz, by
        have hzg : g * z.1 = z.1 * g := Subgroup.mem_center_iff.mp hz g
        change g * z.1 * g⁻¹ = z.1; rw [hzg, mul_inv_cancel_right]⟩)
      (fun u ⟨k, hk, hku⟩ ↦ ⟨k, Subgroup.mem_sup_right hk, hku⟩)
  exact Finite.of_surjective
    (Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ _))
      fun a b hab ↦ QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp hab)))
    fun q ↦ by induction q using Quotient.inductionOn' with | h y => exact ⟨QuotientGroup.mk y, rfl⟩

theorem finGL_LU (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K_away : Subgroup (quatAwaySubgroup D v₀))
    (hK_open : IsOpen (K_away : Set (quatAwaySubgroup D v₀)))
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) (hell : IsEllipticAtPlace D v₀ δ)
    (g₁ : quatAwaySubgroup D v₀) (g : GL (Fin 2) (New.LocField v₀)) :
    Finite (glCent D v₀ φ_v₀ δ ⧸
      (sjlLocImage (locEmbGL D v₀ φ_v₀) (glCent D v₀ φ_v₀ δ)
          (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁) ⊔
        sjlU (glCent D v₀ φ_v₀ δ) (New.localIntGL (Fin 2) v₀) g)) := by
  let γ : GL (Fin 2) (New.LocField v₀) := Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb δ))
  have hell_γ : ∀ r₁ r₂ : New.LocField v₀,
      ¬ (Matrix.trace γ.val = r₁ + r₂ ∧ (γ.det : New.LocField v₀) = r₁ * r₂) := by
    have htd := locEmbGL_trace_det D v₀ φ_v₀ δ
    intro r₁ r₂ ⟨ht, hd⟩
    refine hell r₁ r₂ ⟨?_, ?_⟩
    · rw [← htd.1]; exact ht
    · rw [← htd.2]; exact hd
  have hfin := finite_locCent_quot_L_sup_U_elliptic D v₀ φ_v₀ K_away hK_open g₁ hnc hell_γ
    (sjlU (glCent D v₀ φ_v₀ δ) (New.localIntGL (Fin 2) v₀) g)
    (sjlU_localIntGL_open_compact v₀ γ g).1
  have hL_eq : sjlLocImage (locEmbGL D v₀ φ_v₀) (glCent D v₀ φ_v₀ δ)
      (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁) =
      Subgroup.map
        { toFun := fun t ↦ ⟨Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb t.1)),
            Subgroup.mem_centralizer_iff.mpr fun h hh ↦ by
              rw [Set.mem_singleton_iff.mp hh]
              have hc := congrArg (Units.map φ_v₀.toMonoidHom)
                (congrArg (D.evalAt v₀) (congrArg D.diagEmb t.2.symm))
              change Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb δ)) *
                Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb t.1)) =
                Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb t.1)) *
                Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb δ))
              simpa only [map_mul] using hc⟩
          map_one' := Subtype.ext <|
            show Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb (1 : elemCentralizer δ).1)) = 1 by
              simp
          map_mul' := fun a b ↦ Subtype.ext <|
            show Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb (a * b).1)) =
                Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb a.1)) *
                Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (D.diagEmb b.1)) by
              simp [Subgroup.coe_mul] }
        ((sjlStab ((MonoidHom.fst _ _).comp ((quatProductEquiv D v₀).toMonoidHom.comp D.diagEmb))
            K_away (elemCentralizer δ) g₁).subgroupOf (elemCentralizer δ)) := by
    ext x
    simp only [sjlLocImage, Subgroup.mem_map, Subgroup.mem_subgroupOf, sjlStab, awayEmb, locEmbGL,
      Subgroup.mem_inf, Subgroup.mem_comap]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, hy3⟩
      exact ⟨⟨y, hy1⟩, ⟨hy1, hy2⟩, Subtype.ext hy3⟩
    · rintro ⟨⟨y, hy1⟩, hy2, hy3⟩
      exact ⟨y, hy2, congrArg Subtype.val hy3⟩
  rw [hL_eq]
  exact hfin

end Lib.HilbertGalois.SJL