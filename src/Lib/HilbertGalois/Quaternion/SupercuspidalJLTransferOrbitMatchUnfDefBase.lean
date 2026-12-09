module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Definite orbital unfolding base helpers

Product equivalence, local `GL₂` injectivity, stabilizer identification, and neat stabilizer
cardinality `1` for definite quaternion algebras.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [IsTotallyReal F] in
def defProdEquiv' (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀)) :
    D_inf.QuatAdelic ≃* quatAwaySubgroup D_inf v₀ × GL (Fin 2) (New.LocField v₀) :=
  (quatProductEquiv D_inf v₀).trans (MulEquiv.prodCongr (MulEquiv.refl _)
    { toEquiv := ⟨fun x ↦ Units.map φ_v₀.toMonoidHom x, fun y ↦ Units.map φ_v₀.symm.toMonoidHom y,
        fun x ↦ Units.ext (φ_v₀.symm_apply_apply x.1), fun y ↦ Units.ext (φ_v₀.apply_symm_apply y.1)⟩,
      map_mul' := map_mul (Units.map φ_v₀.toMonoidHom) })

omit [IsTotallyReal F] in
lemma locEmbGL_injective (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀)) :
    Function.Injective (locEmbGL D_inf v₀ φ_v₀) := fun x y h ↦ by
  have h1 : Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb x)) =
      Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb y)) := h
  have h2 : (D_inf.evalAt v₀ (D_inf.diagEmb x)).1 = (D_inf.evalAt v₀ (D_inf.diagEmb y)).1 :=
    congrArg Units.val (Units.map_injective (show Function.Injective φ_v₀.toMonoidHom from φ_v₀.injective) h1)
  rw [evalAt_diagEmb_sjl, evalAt_diagEmb_sjl] at h2
  have hinj := (algebraMap F (New.LocField v₀)).injective
  exact Units.ext (QuaternionAlgebra.ext
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.re h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imI h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ h2))
    (hinj (by simpa [quatMap] using congrArg QuaternionAlgebra.imK h2)))

omit [IsTotallyReal F] in
lemma def_sjlStab_eq_centerUnitsIn (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀) (δ : D_inf.Carrierˣ)
    (g : quatAwaySubgroup D_inf v₀ × GL (Fin 2) (New.LocField v₀)) :
    sjlStab ((awayEmb D_inf v₀).prod (locEmbGL D_inf v₀ φ_v₀))
      ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m)) (elemCentralizer δ) g =
      D_inf.centerUnitsIn K₀ := by
  let e := defProdEquiv' D_inf v₀ φ_v₀
  have hK₀ : K₀ = ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m)).comap e.toMonoidHom :=
    Subgroup.ext fun u ↦ (mem_K₀_iff_product D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ u).trans Iff.rfl
  ext t; rw [mem_sjlStab_iff]
  constructor
  · rintro ⟨_, hg⟩
    have hg' : (e.symm g)⁻¹ * D_inf.diagEmb t * e.symm g ∈ K₀ := by
      rw [hK₀, Subgroup.mem_comap]
      change e ((e.symm g)⁻¹ * D_inf.diagEmb t * e.symm g) ∈ _
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
      exact hg
    have ht_c : t ∈ D_inf.centerUnits := hneat (e.symm g) (quat_mem_cosetStab_iff.mpr hg')
    refine ⟨ht_c, ?_⟩
    have hcm := quat_diagEmb_center_comm D_inf ht_c (e.symm g)
    rwa [mul_assoc, ← hcm, inv_mul_cancel_left] at hg'
  · intro ht
    refine ⟨(quat_center_comm D_inf ht.1 δ).symm, ?_⟩
    have heq : g⁻¹ * ((awayEmb D_inf v₀).prod (locEmbGL D_inf v₀ φ_v₀)) t * g =
        e ((e.symm g)⁻¹ * D_inf.diagEmb t * e.symm g) := by
      simp only [map_mul, map_inv, e.apply_symm_apply]; rfl
    rw [heq]
    have hK : (e.symm g)⁻¹ * D_inf.diagEmb t * e.symm g ∈ K₀ := by
      have hcm := quat_diagEmb_center_comm D_inf ht.1 (e.symm g)
      rw [mul_assoc, ← hcm, inv_mul_cancel_left]; exact ht.2
    rwa [hK₀, Subgroup.mem_comap] at hK

omit [IsTotallyReal F] in
lemma quatEllStabCard_eq_one_of_neat (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K g ≤ D.centerUnits) (δ : D.Carrierˣ)
    (g : D.QuatAdelic) : quatEllStabCard D K δ g = 1 := by
  dsimp [quatEllStabCard]
  have hle : quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb ≤
      D.centerUnitsIn K := fun t ⟨_, ht⟩ ↦ by
    have htc : t ∈ D.centerUnits := hneat g ht
    refine ⟨htc, ?_⟩
    obtain ⟨k, hk, hkg⟩ := ht
    have hkg' : g * k * g⁻¹ = D.diagEmb t := hkg
    have hcm := quat_diagEmb_center_comm D htc g
    have hk_eq : k = D.diagEmb t := by
      calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
        _ = g⁻¹ * D.diagEmb t * g := by rw [hkg']
        _ = g⁻¹ * (g * D.diagEmb t) := by rw [mul_assoc, hcm]
        _ = D.diagEmb t := inv_mul_cancel_left _ _
    change D.diagEmb t ∈ K; exact hk_eq ▸ hk
  have hsub : Subsingleton (↥(quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸
      (D.centerUnitsIn K).subgroupOf _) :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientGroup.eq.mpr
      ((D.centerUnitsIn K).mul_mem ((D.centerUnitsIn K).inv_mem (hle x.2)) (hle y.2))⟩
  have hne : Nonempty (↥(quatProjCentralizer D K δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸
      (D.centerUnitsIn K).subgroupOf _) := ⟨QuotientGroup.mk 1⟩
  exact @Nat.card_unique _ hne hsub

end Lib.HilbertGalois.SJL
