module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClassRel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalWrap
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedLoc
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNorm
import Lib.HilbertGalois.Quaternion.QuadCentralUnitParity
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Twisted adelic torus isomorphism, finiteness, and constant `τ`-ratio -/

@[expose] public section
noncomputable section
open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois
/-- Global torus volume factor `τ_F(δ, 𝔫) = [T_A : L_A · M_A] / [L_A ∩ M_A : Z_A]` on `GL₂(𝔸_F^f)`. -/
def baseTorusVolumeFactor {F : Type} [Field F] [NumberField F] (δ : GL (Fin 2) F) (𝔫 : (Ideal (𝓞 F))⁰) : ℂ :=
  let T_A := adelicCent δ; let L := (elemCentralizer δ).map diagEmb; let M := adelicCentMax δ; let Z := (gl2CenterUnitsIn 𝔫).map diagEmb
  (Nat.card (T_A ⧸ (L.subgroupOf T_A ⊔ M.subgroupOf T_A)) : ℂ) / (Nat.card (↥(L.subgroupOf T_A ⊓ M.subgroupOf T_A) ⧸ (Z.subgroupOf T_A).subgroupOf _) : ℂ)
variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Twisted global adelic torus `{t ∈ GL₂(𝔸_{F₀}^f) | t · diagEmb γ · σ(t)⁻¹ = diagEmb γ}`. -/
def adelicTwistedCent (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Subgroup (GL (Fin 2) (New.𝔸f (quadExtField F d))) :=
  { carrier := {t | t * diagEmb γ * (quadSigmaGL2Adele F d t)⁻¹ = diagEmb γ}, one_mem' := (by simp), mul_mem' := nonSplitStab_mul, inv_mem' := nonSplitStab_inv }

/-- Adelic inclusion `GL₂(𝔸_F^f) →* GL₂(𝔸_{F₀}^f)` induced by `New.finAdeleIncl`. -/
def adelicInclGL (d : ℕ) : GL (Fin 2) (New.𝔸f F) →* GL (Fin 2) (New.𝔸f (quadExtField F d)) := Matrix.GeneralLinearGroup.map (New.finAdeleIncl F (quadExtField F d))
lemma adelicInclGL_injective (d : ℕ) : Function.Injective (adelicInclGL F d) := fun _ _ h ↦ Units.ext (Matrix.ext fun i j ↦ New.adeleMap_injective (algebraMap F (quadExtField F d)) (congrArg (fun M : GL (Fin 2) _ ↦ M.1 i j) h))
lemma adelicInclGL_diagEmb (d : ℕ) (g : GL (Fin 2) F) : adelicInclGL F d (diagEmb g) = diagEmb (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) g) :=
  Units.ext (Matrix.ext fun i j ↦ New.adeleMap_algebraMap (algebraMap F (quadExtField F d)) (g.1 i j))
/-- Maximal compact subgroup of `adelicTwistedCent F d γ`. -/
def adelicTwistedCentMax (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Subgroup (GL (Fin 2) (New.𝔸f (quadExtField F d))) where
  carrier := {t | t ∈ adelicTwistedCent F d γ ∧ ∀ v : New.FinPlace F,
    (∀ (w : New.FinPlace (quadExtField F d)) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w), w.below F = v → evalGL w t ∈ maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)))) ∧
    (∀ (w₁ w₂ : New.FinPlace (quadExtField F d)) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
      (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q) (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q),
      w₁ ≠ w₂ → New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ →
      ((splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ t), (splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ t)) ∈
        maxCompactSubgroup (splitTwistedZ F ((splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ (diagEmb γ))) ((splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ (diagEmb γ)))))}
  one_mem' := ⟨(adelicTwistedCent F d γ).one_mem, fun _ ↦ ⟨fun _ hwσ _ ↦ by simpa only [map_one] using (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL _ (diagEmb γ)))).one_mem,
    fun _ _ _ _ _ _ _ _ _ _ ↦ by simp only [map_one]; exact (maxCompactSubgroup (splitTwistedZ F _ _)).one_mem⟩⟩
  mul_mem' ha hb := ⟨(adelicTwistedCent F d γ).mul_mem ha.1 hb.1, fun v ↦ ⟨fun w hwσ hwb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ((ha.2 v).1 w hwσ hwb) ((hb.2 v).1 w hwσ hwb),
    fun w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ ↦ by have hm := (maxCompactSubgroup (splitTwistedZ F _ _)).mul_mem ((ha.2 v).2 w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ) ((hb.2 v).2 w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ); simpa only [map_mul, Prod.mk_mul_mk] using hm⟩⟩
  inv_mem' ha := ⟨(adelicTwistedCent F d γ).inv_mem ha.1, fun v ↦ ⟨fun w hwσ hwb ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ((ha.2 v).1 w hwσ hwb),
    fun w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ ↦ by have hi := (maxCompactSubgroup (splitTwistedZ F _ _)).inv_mem ((ha.2 v).2 w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ); simpa only [map_inv, Prod.inv_mk] using hi⟩⟩
lemma adelicTwistedCentMax_le_adelicTwistedCent (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : adelicTwistedCentMax F d γ ≤ adelicTwistedCent F d γ := fun _ h ↦ h.1
lemma quadTwistedStrictCent_map_le_adelicTwistedCent (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : (quadTwistedStrictCent F d γ).map diagEmb ≤ adelicTwistedCent F d γ := by
  rintro _ ⟨g, hg, rfl⟩; change diagEmb g * diagEmb γ * (quadSigmaGL2Adele F d (diagEmb g))⁻¹ = diagEmb γ; rw [← diagEmb_quadSigmaGL2, ← map_inv, ← map_mul, ← map_mul, (hg : g * γ * (quadSigmaGL2 F d g)⁻¹ = γ)]
lemma quadTwistedStrictCent_inter_Z0_map_le (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    (gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb ≤ (quadTwistedStrictCent F d γ).map diagEmb ⊓ K1 (quadExtLevel F d 𝔫) := fun _ ⟨z, ⟨hzZ, hzT⟩, h⟩ ↦ h ▸ ⟨⟨z, hzT, rfl⟩, hzZ.2⟩
lemma quadTwistedStrictCent_inter_Z0_map_comm (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    ∀ z ∈ (gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb, ∀ a : GL (Fin 2) (New.𝔸f (quadExtField F d)), z * a = a * z := by
  rintro _ ⟨z, ⟨⟨⟨c, rfl⟩, _⟩, _⟩, rfl⟩ a; apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
/-- Base center units whose image in `GL₂(F₀)` lies in `gl2CenterUnitsIn (quadExtLevel F d 𝔫)`. -/
def quadCenterFixedInZ0 (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) F) := (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).comap (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)))
lemma gl2CenterUnitsIn_le_quadCenterFixedInZ0 (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : gl2CenterUnitsIn 𝔫 ≤ quadCenterFixedInZ0 F d 𝔫 := fun _ hz ↦ map_mem_Z0_of_mem_Z F 𝔫 hz
private lemma quadCenterFixedInZ0_le_gl2CenterUnitsIn (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : quadCenterFixedInZ0 F d 𝔫 ≤ gl2CenterUnitsIn 𝔫 := fun z (hz : _ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) ↦ by
  let F₀ := quadExtField F d; obtain ⟨ε₀, hε₀, hε₀K⟩ := exists_ringUnit_of_mem_gl2CenterUnitsIn hz
  have hinj := (algebraMap F F₀).injective; have hent (i j : Fin 2) := congrArg (fun M : GL (Fin 2) F₀ ↦ M.1 i j) hε₀
  have ha0 : algebraMap F F₀ (z.1 0 0) = ((ε₀ : 𝓞 F₀) : F₀) := by simpa [Matrix.GeneralLinearGroup.coe_scalar] using hent 0 0
  have hai0 : algebraMap F F₀ ((z⁻¹).1 0 0) = (((ε₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) := by simpa [← map_inv, Matrix.GeneralLinearGroup.coe_scalar] using congrArg (fun M : GL (Fin 2) F₀ ↦ M⁻¹.1 0 0) hε₀
  let ε : (𝓞 F)ˣ := ⟨⟨z.1 0 0, isIntegral_algebraMap_iff.mp (ha0 ▸ (show IsIntegral ℤ ((ε₀ : 𝓞 F₀) : F₀) from (ε₀ : 𝓞 F₀).2))⟩,
    ⟨(z⁻¹).1 0 0, isIntegral_algebraMap_iff.mp (hai0 ▸ (show IsIntegral ℤ (((ε₀⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀) from (ε₀⁻¹ : (𝓞 F₀)ˣ).1.2))⟩,
    Subtype.ext (hinj (by change algebraMap F F₀ (z.1 0 0 * (z⁻¹).1 0 0) = algebraMap F F₀ 1; rw [map_mul, map_one, ha0, hai0, NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])),
    Subtype.ext (hinj (by change algebraMap F F₀ ((z⁻¹).1 0 0 * z.1 0 0) = algebraMap F F₀ 1; rw [map_mul, map_one, ha0, hai0, NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]))⟩
  have hε1 : (ε : 𝓞 F) - 1 ∈ 𝔫.1 := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 F₀) 𝔫.1]; show algebraMap (𝓞 F) (𝓞 F₀) ((ε : 𝓞 F) - 1) ∈ (quadExtLevel F d 𝔫).1
    rw [map_sub, map_one, show algebraMap (𝓞 F) (𝓞 F₀) (ε : 𝓞 F) = (ε₀ : 𝓞 F₀) from NumberField.RingOfIntegers.ext ha0]; exact (scalarGL_unit_mem_K1_iff (quadExtLevel F d 𝔫) ε₀).mp hε₀K
  rw [show z = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) from Units.ext (Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact hinj (by change algebraMap F F₀ (z.1 0 1) = algebraMap F F₀ 0; rw [map_zero]; simpa [Matrix.GeneralLinearGroup.coe_scalar] using hent 0 1)
    · exact hinj (by change algebraMap F F₀ (z.1 1 0) = algebraMap F F₀ 0; rw [map_zero]; simpa [Matrix.GeneralLinearGroup.coe_scalar] using hent 1 0)
    · change z.1 1 1 = z.1 0 0; have h11 := hent 1 1; have h00 := hent 0 0; simp [Matrix.GeneralLinearGroup.coe_scalar] at h11 h00; exact hinj (h11.trans h00.symm))]
  refine ⟨⟨_, rfl⟩, ?_⟩; change diagEmb _ ∈ K1 𝔫
  rw [show diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) = scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) from Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)]
  exact (scalarGL_unit_mem_K1_iff 𝔫 ε).mpr hε1
lemma quadCenterFixedInZ0_subgroupOf_eq_top (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (gl2CenterUnitsIn 𝔫).subgroupOf (quadCenterFixedInZ0 F d 𝔫) = ⊤ := eq_top_iff.mpr fun z _ ↦ quadCenterFixedInZ0_le_gl2CenterUnitsIn F d 𝔫 z.2
lemma finite_quadCenterFixedInZ0_quot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Finite (quadCenterFixedInZ0 F d 𝔫 ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (quadCenterFixedInZ0 F d 𝔫)) := by
  rw [quadCenterFixedInZ0_subgroupOf_eq_top]; exact @Finite.of_subsingleton _ ⟨fun a b ↦ by induction a using Quotient.inductionOn' with | h _ => induction b using Quotient.inductionOn' with | h _ => exact QuotientGroup.eq.mpr trivial⟩
theorem quadTwistedStrictCent_inter_Z0_eq_map {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) :
    gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ = (quadCenterFixedInZ0 F d 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d))) := by
  ext z₀; constructor
  · rintro ⟨hz₀, hcent⟩
    have hσz : quadSigmaGL2 F d z₀ = z₀ := by
      have h1 : z₀ * γ * (quadSigmaGL2 F d z₀)⁻¹ = γ := hcent; rw [gl2CenterUnitsIn_comm_gl2 hz₀ γ, mul_assoc] at h1; nth_rw 2 [← mul_one γ] at h1; exact inv_inj.mp (eq_inv_of_mul_eq_one_right (mul_left_cancel h1))
    obtain ⟨a₀, ha₀⟩ := hz₀.1; obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ (by simpa [← ha₀, quadSigmaGL2, Matrix.GeneralLinearGroup.coe_scalar] using congrArg (fun M : GL (Fin 2) _ ↦ M.1 0 0) hσz)
    let z := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 a fun h0 ↦ a₀.ne_zero (by rw [← ha, h0, map_zero]))
    have hz_map : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z = z₀ := Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z, ← ha₀, Matrix.GeneralLinearGroup.coe_scalar, ha])
    exact ⟨z, show Matrix.GeneralLinearGroup.map _ z ∈ _ from hz_map.symm ▸ hz₀, hz_map⟩
  · rintro ⟨z, hz, rfl⟩; have hz' : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := hz
    refine ⟨hz', ?_⟩; change _ * γ * (quadSigmaGL2 F d _)⁻¹ = γ; rw [show quadSigmaGL2 F d (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z) =
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z from Units.ext (Matrix.ext fun i j ↦ (quadExtGalAut F d).commutes _), gl2CenterUnitsIn_comm_gl2 hz' γ]; group
/-- Twisted global torus volume factor `τ_{F₀}(γ, 𝔫)` matching `global_torus_unfold_sum`. -/
def twistedTorusVolumeFactor (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) : ℂ :=
  let T₀ := adelicTwistedCent F d γ; let L₀ := (quadTwistedStrictCent F d γ).map diagEmb; let M₀ := adelicTwistedCentMax F d γ
  let Z₀_sub := (gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb
  (Nat.card (T₀ ⧸ (L₀.subgroupOf T₀ ⊔ M₀.subgroupOf T₀)) : ℂ) / (Nat.card (↥(L₀.subgroupOf T₀ ⊓ M₀.subgroupOf T₀) ⧸ (Z₀_sub.subgroupOf T₀).subgroupOf _) : ℂ)
private lemma evalGL_adelicInclGL {d : ℕ} {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)} (hw : w.below F = v) (s : GL (Fin 2) (New.𝔸f F)) :
    evalGL w (adelicInclGL F d s) = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hw) (evalGL v s) := Units.ext (Matrix.ext fun i j ↦ New.adeleMap_apply _ hw (s.1 i j))
private lemma evalGL_quadSigmaGL2Adele {d : ℕ} {w w' : New.FinPlace (quadExtField F d)} (hw : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w') (t : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    evalGL w (quadSigmaGL2Adele F d t) = Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hw) (evalGL w' t) := Units.ext (Matrix.ext fun i j ↦ New.adeleMap_apply _ hw (t.1 i j))
private lemma splitLocGLEquivAt_symm_adelicInclGL {d : ℕ} {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)} (hb : w.below F = v) (hr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q) (s : GL (Fin 2) (New.𝔸f F)) :
    (splitLocGLEquivAt F hb hr hq).symm (evalGL w (adelicInclGL F d s)) = evalGL v s := by
  rw [evalGL_adelicInclGL F hb, show Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hb) (evalGL v s) = splitLocGLEquivAt F hb hr hq (evalGL v s) from by subst hb; rfl]; exact (splitLocGLEquivAt F hb hr hq).symm_apply_apply _
private lemma evalGL_split_sigma_cancel {d : ℕ} {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)} (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q) (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) (t : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    (splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ (quadSigmaGL2Adele F d t)) = (splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ t) := by
  let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂; apply E₁.injective; rw [E₁.apply_symm_apply, evalGL_quadSigmaGL2Adele F hwσ]; conv_lhs => rw [← E₂.apply_symm_apply (evalGL w₂ t)]
  set g := E₂.symm (evalGL w₂ t); rw [show E₁ g = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hb₁) g from by subst hb₁; rfl, show E₂ g = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hb₂) g from by subst hb₂; rfl]
  refine Units.ext (Matrix.ext fun i j ↦ ?_); subst hb₁; exact locSigma_comp_splitLocMap F hb₂.symm hwσ (g.1 i j)
private lemma reg_evalGL_incl {d : ℕ} [NumberField.IsTotallyReal F] {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (w : New.FinPlace (quadExtField F d)) :
    let δw := evalGL w (diagEmb (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)); δw.1.trace ^ 2 ≠ 4 * (δw.det : New.LocField w) := fun heq ↦ by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl; rw [← adelicInclGL_diagEmb, evalGL_adelicInclGL F rfl] at heq; apply (reg_of_isTotallyImaginaryElliptic hδ).2 (w.below F); apply ι.injective
  simpa only [map_pow, map_mul, map_ofNat, ← show (Matrix.GeneralLinearGroup.map ι (evalGL (w.below F) (diagEmb δ))).1.trace = ι (evalGL (w.below F) (diagEmb δ)).1.trace by simp [Matrix.trace_fin_two],
    ← show ((Matrix.GeneralLinearGroup.map ι (evalGL (w.below F) (diagEmb δ))).det : New.LocField w) = ι ((evalGL (w.below F) (diagEmb δ)).det : New.LocField (w.below F)) by rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]; rfl] using heq
private lemma split_norm_rel {d : ℕ} {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)} (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q) (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)} (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    (splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ (diagEmb γ)) * (splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ (diagEmb γ)) = evalGL v (diagEmb δ) := by
  rw [← evalGL_split_sigma_cancel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ (diagEmb γ), ← map_mul, ← diagEmb_quadSigmaGL2, ← map_mul, ← map_mul, show γ * quadSigmaGL2 F d γ = quadTwistedNormGL2 F d γ from rfl, hnorm, ← adelicInclGL_diagEmb, splitLocGLEquivAt_symm_adelicInclGL]
private lemma nonsplit_norm_rel {d : ℕ} {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) (evalGL (w.below F) (diagEmb δ)) = evalGL w (diagEmb γ) * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) (evalGL w (diagEmb γ)) := by
  rw [← evalGL_adelicInclGL F rfl, adelicInclGL_diagEmb, ← hnorm, quadTwistedNormGL2, map_mul, map_mul, diagEmb_quadSigmaGL2, evalGL_quadSigmaGL2Adele F hwσ]
omit [Algebra F New.Ω] in
private lemma split_gamma1_mem_centralizer {v : New.FinPlace F} {d₀ γ₁ γ₂ : GL (Fin 2) (New.LocField v)} (h12 : γ₁ * γ₂ = d₀) (h21 : γ₂ * γ₁ = d₀) : γ₁ ∈ Subgroup.centralizer {d₀} :=
  Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; nth_rw 1 [← h12]; rw [mul_assoc, h21]
private lemma mem_maxCompact_incl_iff {d : ℕ} [NumberField.IsTotallyReal F] {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (w : New.FinPlace (quadExtField F d))
    {s : GL (Fin 2) (New.LocField (w.below F))} (hs : s ∈ Subgroup.centralizer {evalGL (w.below F) (diagEmb δ)}) :
    let incl := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl)
    incl s ∈ maxCompactSubgroup (Subgroup.centralizer {incl (evalGL (w.below F) (diagEmb δ))}) ↔ s ∈ maxCompactSubgroup (Subgroup.centralizer {evalGL (w.below F) (diagEmb δ)}) := by
  intro incl; have hreg_w : (incl (evalGL (w.below F) (diagEmb δ))).1.trace ^ 2 ≠ 4 * ((incl (evalGL (w.below F) (diagEmb δ))).det : New.LocField w) := by
    rw [show incl (evalGL (w.below F) (diagEmb δ)) = evalGL w (diagEmb (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)) from by rw [← adelicInclGL_diagEmb, evalGL_adelicInclGL F rfl]]; exact reg_evalGL_incl F hδ w
  rw [maxCompactSubgroup_centralizer_eq_localTorusCompact w hreg_w, maxCompactSubgroup_centralizer_eq_localTorusCompact (w.below F) ((reg_of_isTotallyImaginaryElliptic hδ).2 _)]
  obtain ⟨e, he0, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl
  have he_one (x : New.LocField (w.below F)) : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x) = 1 ↔ Valued.v x = 1 := by
    rw [he_pow]; exact ⟨fun hx ↦ lt_trichotomy (Valued.v x) 1 |>.elim (fun h ↦ absurd hx (pow_lt_one₀ zero_le h he0).ne) (fun h ↦ h.elim id fun h ↦ absurd hx (one_lt_pow₀ h he0).ne'), fun hx ↦ by rw [hx, one_pow]⟩
  have htr : (incl s).1.trace = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl s.1.trace := by simp [incl, Matrix.trace_fin_two]
  have hdet : ((incl s).det : New.LocField w) = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl (s.det : New.LocField (w.below F)) := by rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]; rfl
  exact ⟨fun h ↦ ⟨hs, (he_one _).mp (hdet ▸ h.2.1), (New.v_locMap_le_one_iff _ rfl).mp (htr ▸ h.2.2)⟩,
    fun h ↦ ⟨Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, ← map_mul, ← map_mul, (hs (evalGL (w.below F) (diagEmb δ)) rfl)], hdet ▸ (he_one _).mpr h.2.1, htr ▸ (New.v_locMap_le_one_iff _ rfl).mpr h.2.2⟩⟩
private def quotEquivOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hH : ∀ x, x ∈ H₁ ↔ e x ∈ H₂) : (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂) where
  toFun := Quotient.map' e fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (by have := (hH _).mp (QuotientGroup.leftRel_apply.mp h); rwa [map_mul, map_inv] at this)
  invFun := Quotient.map' e.symm fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr ((hH _).mpr (by simpa [map_mul, map_inv] using QuotientGroup.leftRel_apply.mp h))
  left_inv q := by induction q using Quotient.inductionOn' with | h _ => simp
  right_inv q := by induction q using Quotient.inductionOn' with | h _ => simp

section WithNorm
variable [NumberField.IsTotallyReal F] {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
  (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
  {γ : GL (Fin 2) (quadExtField F d)} (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
include hd h2 hσ hδ hnorm

/-- **M6**: `adelicTwistedCent F d γ = (adelicCent δ).map (adelicInclGL F d)`. -/
theorem adelicTwistedCent_eq_map : adelicTwistedCent F d γ = (adelicCent δ).map (adelicInclGL F d) := by
  let F₀ := quadExtField F d; let δ₀ := Matrix.GeneralLinearGroup.map (algebraMap F F₀) δ
  have hγ_comm : γ * δ₀ = δ₀ * γ := by
    have h1 := quadSigmaGL2_twistedNorm F hσ γ; rw [hnorm, show quadSigmaGL2 F d (Matrix.GeneralLinearGroup.map (algebraMap F F₀) δ) = δ₀ from Units.ext (Matrix.ext fun i j ↦ (quadExtGalAut F d).commutes _)] at h1
    nth_rw 1 [h1]; group; rfl
  ext t; constructor
  · intro ht
    have htw : t * diagEmb γ = diagEmb γ * quadSigmaGL2Adele F d t := eq_mul_of_mul_inv_eq ht
    have htwσ : quadSigmaGL2Adele F d t * diagEmb (quadSigmaGL2 F d γ) = diagEmb (quadSigmaGL2 F d γ) * t := by simpa [map_mul, diagEmb_quadSigmaGL2, quadSigmaGL2Adele_involutive F hσ] using congrArg (quadSigmaGL2Adele F d) htw
    have htδ : t * diagEmb δ₀ = diagEmb δ₀ * t := by rw [show diagEmb δ₀ = diagEmb γ * diagEmb (quadSigmaGL2 F d γ) from by rw [← map_mul]; exact congrArg diagEmb hnorm.symm, ← mul_assoc, htw, mul_assoc, htwσ, ← mul_assoc]
    have hσt : quadSigmaGL2Adele F d t = t := gl2_adele_ext fun w ↦ by
      rcases quadExt_place_dichotomy F h2 hσ (w.below F) with ⟨w₁, w₂, -, hb₁, hb₂, hwσ, hq₁, hq₂, hr₁, hr₂, hall⟩ | ⟨w₀, _, hwσ, -, hall⟩
      · have hwσ' : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ := by rw [← hwσ]; exact comap_quadExtGalAut_sq F hσ w₁
        let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂; let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
        have h12 := split_norm_rel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ hnorm; have h21 := split_norm_rel F hb₂ hb₁ hr₂ hq₂ hr₁ hq₁ hwσ' hnorm
        have hσt₁ := evalGL_split_sigma_cancel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ t; have hσt₂ := evalGL_split_sigma_cancel F hb₂ hb₁ hr₂ hq₂ hr₁ hq₁ hwσ' t
        obtain ⟨hp₁_mem, hp_pair⟩ := QBCS.splitOrb_pi_mem (p := (E₁.symm (evalGL w₁ t), E₂.symm (evalGL w₂ t))) F γ₁ γ₂
          ⟨by have h1 := congrArg (fun x ↦ E₁.symm (evalGL w₁ x)) ht; simp only [map_mul, map_inv] at h1; rw [hσt₁] at h1; exact h1,
           by have h2' := congrArg (fun x ↦ E₂.symm (evalGL w₂ x)) ht; simp only [map_mul, map_inv] at h2'; rw [hσt₂] at h2'; exact h2'⟩
        have hp12 : E₂.symm (evalGL w₂ t) = E₁.symm (evalGL w₁ t) := by
          have hpair := (congrArg Prod.snd hp_pair).symm; dsimp only at hpair
          rw [hpair, mul_assoc, localCent_comm (w.below F) (reg_of_isTotallyImaginaryElliptic hδ |>.2 _) _ (h12 ▸ hp₁_mem) γ₁ (split_gamma1_mem_centralizer F h12 h21)]; group
        rcases hall w rfl with rfl | rfl; exact E₁.symm.injective (hσt₁.trans hp12); exact E₂.symm.injective (hσt₂.trans hp12.symm)
      · obtain rfl := hall w rfl; have hw_mem : evalGL w t ∈ nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) := by simpa [nonSplitTwistedZ, evalGL_quadSigmaGL2Adele F hwσ] using congrArg (evalGL w) ht
        rw [nonSplitTwistedZ_eq_map F hd h2 hσ hwσ _ _ (reg_of_isTotallyImaginaryElliptic hδ |>.2 _) (nonsplit_norm_rel F hwσ hnorm)] at hw_mem
        obtain ⟨tv, _, htv⟩ := hw_mem; rw [evalGL_quadSigmaGL2Adele F hwσ, ← htv]; exact Units.ext (Matrix.ext fun i j ↦ QBCI.locSigma_comp_locIncl F hwσ (tv.1 i j))
    have _ : IsGalois F F₀ := isGalois_quadExtField F d
    have hrange (u : GL (Fin 2) (New.𝔸f F₀)) (hu : quadSigmaGL2Adele F d u = u) (i j : Fin 2) : ∃ a : New.𝔸f F, New.finAdeleIncl F F₀ a = u.1 i j :=
      (New.mem_range_finAdeleIncl_iff (K := F) (L := F₀)).mpr fun τ ↦ by
        let pb := IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d); have hgen : pb.gen = quadExtSqrtMem F d := rfl
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, QBCI.quadExtSqrtMem_sq_inert F d, map_natCast] : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2) with h | h
        · have hτ : τ = AlgEquiv.refl := AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (f := τ.toAlgHom) (g := (AlgEquiv.refl : F₀ ≃ₐ[F] F₀).toAlgHom) (by change τ pb.gen = pb.gen; rw [hgen]; exact h))
          rw [hτ]; exact New.adeleMap_id _
        · have hτ : τ = quadExtGalAut F d := AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (f := τ.toAlgHom) (g := (quadExtGalAut F d).toAlgHom) (by change τ pb.gen = quadExtGalAut F d pb.gen; rw [hgen, hσ, h]))
          rw [hτ]; exact congrArg (fun M : GL (Fin 2) _ ↦ M.1 i j) hu
    choose M hM using hrange t hσt; choose Mi hMi using hrange t⁻¹ (by rw [map_inv, hσt]); have hinj := New.adeleMap_injective (algebraMap F F₀)
    have hinv (A B : Fin 2 → Fin 2 → New.𝔸f F) {x y : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀)} (hxy : x * y = 1) (hA : ∀ i j, New.finAdeleIncl F F₀ (A i j) = x i j)
        (hB : ∀ i j, New.finAdeleIncl F F₀ (B i j) = y i j) : Matrix.of A * Matrix.of B = 1 := Matrix.ext fun i j ↦ hinj (by
      have h1 : ((Matrix.of A * Matrix.of B).map (New.finAdeleIncl F F₀)) i j = (x * y) i j := by simp [Matrix.mul_apply, hA, hB]
      rw [hxy] at h1; simpa [Matrix.one_apply, apply_ite (New.finAdeleIncl F F₀)] using h1)
    let s : GL (Fin 2) (New.𝔸f F) := ⟨Matrix.of M, Matrix.of Mi, hinv M Mi t.mul_inv hM hMi, hinv Mi M t.inv_mul hMi hM⟩; have hs_eq : adelicInclGL F d s = t := Units.ext (Matrix.ext hM)
    refine ⟨s, Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ ?_, hs_eq⟩; rw [Set.mem_singleton_iff.mp hx]; apply adelicInclGL_injective F d; rw [map_mul, map_mul, hs_eq, adelicInclGL_diagEmb, htδ]
  · rintro ⟨s, hs, rfl⟩; change adelicInclGL F d s * diagEmb γ * (quadSigmaGL2Adele F d (adelicInclGL F d s))⁻¹ = diagEmb γ
    rw [show quadSigmaGL2Adele F d (adelicInclGL F d s) = adelicInclGL F d s from Units.ext (Matrix.ext fun i j ↦ by
      change quadSigmaAdele F d (New.finAdeleIncl F F₀ (s.1 i j)) = New.finAdeleIncl F F₀ (s.1 i j); rw [quadSigmaAdele, New.finAdeleIncl, New.adeleMap_adeleMap, show (quadExtGalAut F d).toRingHom.comp (algebraMap F F₀) = algebraMap F F₀ from RingHom.ext (quadExtGalAut F d).commutes])]
    have hsδ : adelicInclGL F d s * diagEmb δ₀ = diagEmb δ₀ * adelicInclGL F d s := by rw [← adelicInclGL_diagEmb, ← map_mul, ← map_mul, (hs (diagEmb δ) rfl).symm]
    have hcomm : adelicInclGL F d s * diagEmb γ = diagEmb γ * adelicInclGL F d s := gl2_adele_ext fun w ↦ by
      rw [map_mul, map_mul]; refine localCent_comm w (reg_evalGL_incl F hδ w) _ (Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, ← map_mul, ← map_mul, hsδ]) _
        (Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; change evalGL w (diagEmb δ₀) * evalGL w (diagEmb γ) = evalGL w (diagEmb γ) * evalGL w (diagEmb δ₀); rw [← map_mul (evalGL w), ← map_mul diagEmb, ← map_mul (evalGL w), ← map_mul diagEmb, hγ_comm.symm])
    rw [hcomm]; group
/-- Transport isomorphism `adelicCent δ ≃* adelicTwistedCent F d γ`. -/
def adelicTwistedCentEquiv : adelicCent δ ≃* adelicTwistedCent F d γ :=
  (Subgroup.equivMapOfInjective (adelicCent δ) (adelicInclGL F d) (adelicInclGL_injective F d)).trans (MulEquiv.subgroupCongr (adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm).symm)
/-- The twisted global adelic torus `adelicTwistedCent F d γ` is commutative. -/
theorem adelicTwistedCent_comm : ∀ a ∈ adelicTwistedCent F d γ, ∀ b ∈ adelicTwistedCent F d γ, a * b = b * a := fun a ha b hb ↦ by
  rw [adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm] at ha hb; obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb; rw [← map_mul, ← map_mul, adelicCent_comm hδ a' ha' b' hb']
theorem adelicTwistedCentMax_eq_map : adelicTwistedCentMax F d γ = (adelicCentMax δ).map (adelicInclGL F d) := by
  have hmem_iff (s : GL (Fin 2) (New.𝔸f F)) (hs : s ∈ adelicCent δ) : adelicInclGL F d s ∈ adelicTwistedCentMax F d γ ↔ s ∈ adelicCentMax δ := by
    rw [mem_adelicCentMax_iff]; have htT : adelicInclGL F d s ∈ adelicTwistedCent F d γ := (adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm).symm ▸ Subgroup.mem_map_of_mem _ hs
    refine ⟨fun h v ↦ ?_, fun h ↦ ⟨htT, fun v ↦ ⟨fun w hwσ hwb ↦ ?_, fun w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ _ hwσ ↦ ?_⟩⟩⟩
    · rcases quadExt_place_dichotomy F h2 hσ v with ⟨w₁, w₂, hne, hb₁, hb₂, hwσ, hq₁, hq₂, hr₁, hr₂, _⟩ | ⟨w, rfl, hwσ, _, _⟩
      · obtain ⟨u, hu, hu_eq⟩ := by simpa [maxCompactSubgroup_splitTwistedZ_eq_map, split_norm_rel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ hnorm] using (h.2 v).2 w₁ w₂ hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hne hwσ
        have hfst := congrArg Prod.fst hu_eq; dsimp [splitTwistedZEmb] at hfst; rwa [← splitLocGLEquivAt_symm_adelicInclGL F hb₁ hr₁ hq₁ s, ← hfst]
      · have hloc := (h.2 (w.below F)).1 w hwσ rfl; rw [maxCompactSubgroup_nonSplitTwistedZ_eq_inf F hσ hwσ (reg_of_isTotallyImaginaryElliptic hδ |>.2 _) (nonsplit_norm_rel F hwσ hnorm)] at hloc
        exact (mem_maxCompact_incl_iff F hδ w ((mem_adelicCent_iff δ s).mp hs _)).mp (by simpa [evalGL_adelicInclGL F rfl] using hloc.2)
    · subst hwb; rw [maxCompactSubgroup_nonSplitTwistedZ_eq_inf F hσ hwσ (reg_of_isTotallyImaginaryElliptic hδ |>.2 _) (nonsplit_norm_rel F hwσ hnorm)]
      exact ⟨by simpa [nonSplitTwistedZ, evalGL_quadSigmaGL2Adele F hwσ] using congrArg (evalGL w) htT, by simpa [evalGL_adelicInclGL F rfl] using (mem_maxCompact_incl_iff F hδ w ((mem_adelicCent_iff δ s).mp hs _)).mpr (h _)⟩
    · let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂; let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
      have h12 := split_norm_rel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ hnorm; have h21 := split_norm_rel F hb₂ hb₁ hr₂ hq₂ hr₁ hq₁ (by rw [← hwσ]; exact comap_quadExtGalAut_sq F hσ w₁) hnorm
      rw [maxCompactSubgroup_splitTwistedZ_eq_map, h12]; have hcomm := localCent_comm v (reg_of_isTotallyImaginaryElliptic hδ |>.2 v) _ ((mem_adelicCent_iff δ s).mp hs v) γ₁ (split_gamma1_mem_centralizer F h12 h21)
      refine ⟨evalGL v s, h v, Prod.ext (splitLocGLEquivAt_symm_adelicInclGL F hb₁ hr₁ hq₁ s).symm ?_⟩
      change γ₁⁻¹ * evalGL v s * γ₁ = E₂.symm (evalGL w₂ (adelicInclGL F d s)); rw [splitLocGLEquivAt_symm_adelicInclGL F hb₂ hr₂ hq₂ s, mul_assoc, hcomm]; group
  ext t; exact ⟨fun ht ↦ by obtain ⟨s, hs, rfl⟩ := (adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm).le ht.1; exact ⟨s, (hmem_iff s hs).mp ht, rfl⟩, fun ⟨s, hs, h⟩ ↦ h ▸ (hmem_iff s hs.1).mpr hs⟩

theorem adelicTwistedCent_inf_K1_conj_le_max (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom ≤ adelicTwistedCentMax F d γ := by
  intro t ⟨htT, htK⟩; obtain ⟨s, hs, rfl⟩ := (adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm).le htT; rw [adelicTwistedCentMax_eq_map F hd h2 hσ hδ hnorm]
  refine ⟨s, (mem_adelicCentMax_iff δ s).mpr fun v ↦ ?_, rfl⟩; rw [maxCompactSubgroup_centralizer_eq_localTorusCompact v ((reg_of_isTotallyImaginaryElliptic hδ).2 v)]
  obtain ⟨w, rfl⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
  have hwK := New.mem_intGL.mp ((mem_localK1_iff_factor (quadExtLevel F d 𝔫) w _).mp ((mem_K1_iff_forall_evalAt_factor _ _).mp ((restrictedFactor_mem_map_conj_iff (K1 (quadExtLevel F d 𝔫)) q _).mp htK) w)).1
  let ι := New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl; let g := (evalGL w q)⁻¹ * Matrix.GeneralLinearGroup.map ι (evalGL (w.below F) s) * evalGL w q
  have hg : g = evalGL w (q⁻¹ * adelicInclGL F d s * q) := by rw [map_mul, map_mul, map_inv, evalGL_adelicInclGL F rfl]
  have htr_mem : ι (evalGL (w.below F) s).1.trace ∈ New.LocInt w := by
    have htr_eq : g.1.trace = ι (evalGL (w.below F) s).1.trace := by
      simp only [g, Units.val_mul]; rw [Matrix.trace_mul_comm, ← mul_assoc, show (evalGL w q).1 * (evalGL w q)⁻¹.1 = 1 from (evalGL w q).mul_inv, one_mul]; simp [Matrix.trace_fin_two]
    rw [← htr_eq, hg, Matrix.trace_fin_two]; exact add_mem (hwK.1 0 0) (hwK.1 1 1)
  have hdet_eq : ι ((evalGL (w.below F) s).det : New.LocField (w.below F)) = (g.det : New.LocField w) := by
    rw [show (g.det : New.LocField w) = ((Matrix.GeneralLinearGroup.map ι (evalGL (w.below F) s)).det : New.LocField w) by
      simp only [g, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; rw [mul_right_comm, inv_mul_cancel₀ ((evalGL w q).det.ne_zero), one_mul], Matrix.GeneralLinearGroup.map_det, Units.coe_map]; rfl
  have hdet_le (m : GL (Fin 2) (New.LocField w)) (hm : ∀ i j, m.1 i j ∈ New.LocInt w) : Valued.v (m.det : New.LocField w) ≤ 1 :=
    New.mem_LocInt.mp (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; exact sub_mem (mul_mem (hm 0 0) (hm 1 1)) (mul_mem (hm 0 1) (hm 1 0)))
  have hdet1 : Valued.v ((evalGL (w.below F) s).det : New.LocField (w.below F)) = 1 := by
    have hdet_inv : (ι ((evalGL (w.below F) s).det : New.LocField (w.below F)))⁻¹ = ((g⁻¹).det : New.LocField w) := by simp [Units.val_inv_eq_inv_val]; exact hdet_eq
    have hv_inv := (New.v_locMap_le_one_iff (algebraMap F (quadExtField F d)) rfl).mp (by rw [map_inv₀, hdet_inv, hg]; exact hdet_le _ hwK.2)
    rw [map_inv₀] at hv_inv
    exact le_antisymm ((New.v_locMap_le_one_iff (algebraMap F (quadExtField F d)) rfl).mp (hdet_eq ▸ hg ▸ hdet_le _ hwK.1))
      ((inv_le_one_iff₀.mp hv_inv).resolve_left (by rw [nonpos_iff_eq_zero, Valuation.zero_iff Valued.v]; exact (evalGL (w.below F) s).det.ne_zero))
  exact ⟨(mem_adelicCent_iff δ s).mp hs _, hdet1, (New.v_locMap_le_one_iff (algebraMap F (quadExtField F d)) rfl).mp (New.mem_LocInt.mp htr_mem)⟩

private lemma mem_L_iff (t : adelicCent δ) : t ∈ ((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ↔
    adelicTwistedCentEquiv F hd h2 hσ hδ hnorm t ∈ ((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) := by
  have _ := isTotallyReal_quadExtField F hd.pos; change (∃ s ∈ elemCentralizer δ, diagEmb s = t.1) ↔ ∃ g, g * γ * (quadSigmaGL2 F d g)⁻¹ = γ ∧ diagEmb g = adelicInclGL F d t.1
  simp_rw [twistedCentralizer_eq_base F h2 hσ hδ hnorm]; exact ⟨fun ⟨s, hs, hst⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, by rw [← adelicInclGL_diagEmb, hst]⟩, fun ⟨_, ⟨s, hs, rfl⟩, hst⟩ ↦ ⟨s, hs, adelicInclGL_injective F d (by rw [adelicInclGL_diagEmb, hst])⟩⟩
private lemma mem_M_iff (t : adelicCent δ) : t ∈ (adelicCentMax δ).subgroupOf (adelicCent δ) ↔
    adelicTwistedCentEquiv F hd h2 hσ hδ hnorm t ∈ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ) := by
  change t.1 ∈ adelicCentMax δ ↔ adelicInclGL F d t.1 ∈ adelicTwistedCentMax F d γ; rw [adelicTwistedCentMax_eq_map F hd h2 hσ hδ hnorm]; exact ⟨fun h ↦ ⟨t.1, h, rfl⟩, fun ⟨_, hu, h⟩ ↦ adelicInclGL_injective F d h ▸ hu⟩
private def supQuotEquiv : (↥(adelicCent δ) ⧸ (((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔ (adelicCentMax δ).subgroupOf (adelicCent δ))) ≃
    (↥(adelicTwistedCent F d γ) ⧸ (((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊔ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ))) := by
  let e := adelicTwistedCentEquiv F hd h2 hσ hδ hnorm
  have hsup : ((((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔ (adelicCentMax δ).subgroupOf (adelicCent δ)).map e.toMonoidHom) =
      ((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊔ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ) := by
    rw [Subgroup.map_sup]; congr 1
    · ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mem_L_iff F hd h2 hσ hδ hnorm x).mp hx, fun hy ↦ ⟨e.symm y, (mem_L_iff F hd h2 hσ hδ hnorm _).mpr (by rw [show adelicTwistedCentEquiv F hd h2 hσ hδ hnorm (e.symm y) = y from e.apply_symm_apply y]; exact hy), e.apply_symm_apply y⟩⟩
    · ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mem_M_iff F hd h2 hσ hδ hnorm x).mp hx, fun hy ↦ ⟨e.symm y, (mem_M_iff F hd h2 hσ hδ hnorm _).mpr (by rw [show adelicTwistedCentEquiv F hd h2 hσ hδ hnorm (e.symm y) = y from e.apply_symm_apply y]; exact hy), e.apply_symm_apply y⟩⟩
  exact quotEquivOfMulEquiv e fun t ↦ ⟨fun ht ↦ hsup ▸ Subgroup.mem_map_of_mem _ ht, fun ht ↦ by obtain ⟨x, hx, hxe⟩ := hsup.symm ▸ ht; exact e.injective hxe ▸ hx⟩

theorem finite_adelicTwistedCentMax_quot_K1_conj (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    Finite (↥(adelicTwistedCentMax F d γ) ⧸ (adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicTwistedCentMax F d γ)) := by
  let F₀ := quadExtField F d
  have hfin (h : GL (Fin 2) (New.𝔸f F₀)) : {w : New.FinPlace F₀ | ∃ i j, (evalGL w h).1 i j ∉ New.LocInt w}.Finite :=
    (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ (Filter.mem_cofinite (s := {w : New.FinPlace F₀ | (evalGL w h).1 i j ∉ New.LocInt w}ᶜ)).mp
      (by filter_upwards [(h.1 i j).2] with w hw; exact not_not.mpr ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F₀) F₀ w).mpr hw))).subset fun w ⟨i, j, hw⟩ ↦ Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, not_not.mpr hw⟩⟩
  have hS_fin : (New.FinPlace.below F '' {w : New.FinPlace F₀ | evalGL w q ∉ New.localIntGL (Fin 2) w} ∪ {v : New.FinPlace F | v.asIdeal ∣ 𝔫.1}).Finite :=
    ((((hfin q).union (hfin q⁻¹)).subset fun w hw ↦ by by_contra h'; exact hw (New.mem_intGL.mpr ⟨fun i j ↦ by_contra fun hn ↦ h' (Or.inl ⟨i, j, hn⟩), fun i j ↦ by_contra fun hn ↦ h' (Or.inr ⟨i, j, by simpa [map_inv] using hn⟩)⟩)).image _).union
      (Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
  let S : Finset (New.FinPlace F) := hS_fin.toFinset
  have hfib_fin (v : New.FinPlace F) : Finite {w : New.FinPlace F₀ // w.below F = v} := by
    have _ : IsGalois F F₀ := isGalois_quadExtField F d; obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F F₀) v
    have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w; change w.below F = v at hw; rw [h2, hw] at hmul; exact (Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega).to_subtype
  let kw (v : New.FinPlace F) (w : {w : New.FinPlace F₀ // w.below F = v}) : Subgroup (GL (Fin 2) (New.LocField v)) :=
    ((localK1 (quadExtLevel F d 𝔫) w.1).map (MulAut.conj (evalGL w.1 q)).toMonoidHom).comap (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F F₀) w.2))
  let K_loc (v : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v)) := if v ∈ S then New.localIntGL (Fin 2) v ⊓ ⨅ w, kw v w else New.localIntGL (Fin 2) v
  let K_base : Subgroup (GL (Fin 2) (New.𝔸f F)) := ⟨⟨⟨{g | ∀ v, evalGL v g ∈ K_loc v}, fun ha hb v ↦ by rw [map_mul]; exact (K_loc v).mul_mem (ha v) (hb v)⟩, fun v ↦ by rw [map_one]; exact (K_loc v).one_mem⟩, fun ha v ↦ by rw [map_inv]; exact (K_loc v).inv_mem (ha v)⟩
  have hK_open (v : New.FinPlace F) : IsOpen (K_loc v : Set (GL (Fin 2) (New.LocField v))) := by
    dsimp only [K_loc]; split_ifs
    · refine (New.isOpen_localIntGL v).inter ?_; have _ := hfib_fin v
      have hopen : IsOpen (⋂ w : {w : New.FinPlace F₀ // w.below F = v}, (kw v w : Set (GL (Fin 2) (New.LocField v)))) := isOpen_iInter_of_finite fun w ↦ by
        have hconj : IsOpen (↑((localK1 (quadExtLevel F d 𝔫) w.1).map (MulAut.conj (evalGL w.1 q)).toMonoidHom) : Set (GL (Fin 2) (New.LocField w.1))) := by
          convert (isOpen_localK1_factor (quadExtLevel F d 𝔫) w.1).preimage ((Homeomorph.mulRight (evalGL w.1 q)).trans (Homeomorph.mulLeft (evalGL w.1 q)⁻¹)).continuous
          ext y; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_preimage, Homeomorph.trans_apply, Homeomorph.coe_mulRight, Homeomorph.coe_mulLeft]; exact ⟨fun ⟨k, hk, h⟩ ↦ by rw [← h, show (evalGL w.1 q)⁻¹ * (evalGL w.1 q * k * (evalGL w.1 q)⁻¹ * evalGL w.1 q) = k by group]; exact hk, fun hk ↦ ⟨_, hk, by group⟩⟩
        have hv : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ (g.1 : Fin 2 → Fin 2 → New.LocField v)) := Units.continuous_val
        have hm : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1.map (New.locMap (algebraMap F F₀) w.2)) := continuous_matrix fun i j ↦ (New.continuous_locMap _ w.2).comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
        exact hconj.preimage (Units.continuous_iff.mpr ⟨hm, by
          have : (fun g : GL (Fin 2) (New.LocField v) ↦ ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F F₀) w.2) g)⁻¹).1) = fun g ↦ (g⁻¹).1.map (New.locMap (algebraMap F F₀) w.2) := funext fun g ↦ by rw [← map_inv]; rfl
          rw [this]; exact hm.comp continuous_inv⟩)
      convert hopen; ext x; simp
    · exact New.isOpen_localIntGL v
  have hfin_base := finite_adelicCentMax_quot_inf_conj hδ (K := K_base) K_loc (fun _ ↦ Iff.rfl) hK_open
    (fun v ↦ (New.isCompact_localIntGL v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hK_open v)) fun x hx ↦ by dsimp only [K_loc] at hx; split_ifs at hx; exact hx.1; exact hx)
    (by filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv; have hv' : v ∉ S := hv; simp [K_loc, hv']) 1
  rw [show K_base.map (MulAut.conj (1 : GL (Fin 2) (New.𝔸f F))).toMonoidHom = K_base by ext x; simp] at hfin_base
  have hmap_le : (adelicCent δ ⊓ K_base).map (adelicInclGL F d) ≤ adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom := by
    rintro _ ⟨s, ⟨hsT, hsK⟩, rfl⟩; refine ⟨(adelicTwistedCent_eq_map F hd h2 hσ hδ hnorm).symm ▸ Subgroup.mem_map_of_mem _ hsT, (restrictedFactor_mem_map_conj_iff _ _ _).mpr ((mem_K1_iff_forall_evalAt_factor _ _).mpr fun w ↦ ?_)⟩
    change (evalGL w q)⁻¹ * evalGL w (adelicInclGL F d s) * evalGL w q ∈ localK1 (quadExtLevel F d 𝔫) w
    by_cases hv : w.below F ∈ S
    · obtain ⟨k, hk, heqk⟩ := (Subgroup.mem_iInf.mp (by simpa [K_loc, hv] using hsK (w.below F) : evalGL (w.below F) s ∈ New.localIntGL (Fin 2) (w.below F) ⊓ ⨅ w', kw (w.below F) w').2) ⟨w, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at heqk hk; rw [evalGL_adelicInclGL F rfl, ← heqk, show ((evalGL w q)⁻¹ * (evalGL w q * k * (evalGL w q)⁻¹) * evalGL w q) = k by group]; exact hk
    · have hndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1 := fun hdvd ↦ hv (hS_fin.mem_toFinset.mpr (Set.mem_union_right _ (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)))))
      have hq_int : evalGL w q ∈ New.localIntGL (Fin 2) w := by by_contra hq; exact hv (hS_fin.mem_toFinset.mpr (Set.mem_union_left _ ⟨w, hq, rfl⟩))
      have hsv := New.mem_intGL.mp (by simpa [K_loc, hv] using hsK (w.below F) : evalGL (w.below F) s ∈ New.localIntGL (Fin 2) (w.below F))
      have hs_int : evalGL w (adelicInclGL F d s) ∈ New.localIntGL (Fin 2) w := by rw [evalGL_adelicInclGL F rfl, New.mem_intGL]; exact ⟨fun i j ↦ New.mem_LocInt.mpr ((New.v_locMap_le_one_iff _ rfl).mpr (New.mem_LocInt.mp (hsv.1 i j))), fun i j ↦ by rw [← map_inv]; exact New.mem_LocInt.mpr ((New.v_locMap_le_one_iff _ rfl).mpr (New.mem_LocInt.mp (by simpa [map_inv] using hsv.2 i j)))⟩
      rw [localK1_eq_localIntGL_of_not_dvd_factor _ hndvd]; exact (New.localIntGL (Fin 2) w).mul_mem ((New.localIntGL (Fin 2) w).mul_mem ((New.localIntGL (Fin 2) w).inv_mem hq_int) hs_int) hq_int
  let e_M := (Subgroup.equivMapOfInjective (adelicCentMax δ) (adelicInclGL F d) (adelicInclGL_injective F d)).trans (MulEquiv.subgroupCongr (adelicTwistedCentMax_eq_map F hd h2 hσ hδ hnorm).symm)
  refine Finite.of_surjective (Quotient.map' e_M fun a b hab ↦ QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr (hmap_le ⟨(a⁻¹ * b).1, Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab), by simp [e_M]⟩))) fun y ↦ ?_
  induction y using Quotient.inductionOn' with | h y => exact ⟨QuotientGroup.mk (e_M.symm y), QuotientGroup.eq.mpr (by rw [e_M.apply_symm_apply, inv_mul_cancel]; exact Subgroup.one_mem _)⟩
theorem finite_adelicTwistedCent_quot_sup_max (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (↥(adelicTwistedCent F d γ) ⧸ (((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊔ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ))) :=
  have _ := finite_adelicCent_quot_sup_max hδ 𝔫; Finite.of_equiv _ (supQuotEquiv F hd h2 hσ hδ hnorm)
private def lmEquiv : ↥(((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊓ (adelicCentMax δ).subgroupOf (adelicCent δ)) ≃*
    ↥(((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ)) where
  toFun t := ⟨adelicTwistedCentEquiv F hd h2 hσ hδ hnorm t.1, ⟨(mem_L_iff F hd h2 hσ hδ hnorm t.1).mp t.2.1, (mem_M_iff F hd h2 hσ hδ hnorm t.1).mp t.2.2⟩⟩
  invFun t := ⟨(adelicTwistedCentEquiv F hd h2 hσ hδ hnorm).symm t.1, ⟨(mem_L_iff F hd h2 hσ hδ hnorm _).mpr (by simpa using t.2.1), (mem_M_iff F hd h2 hσ hδ hnorm _).mpr (by simpa using t.2.2)⟩⟩
  left_inv t := Subtype.ext ((adelicTwistedCentEquiv F hd h2 hσ hδ hnorm).symm_apply_apply t.1)
  right_inv t := Subtype.ext ((adelicTwistedCentEquiv F hd h2 hσ hδ hnorm).apply_symm_apply t.1)
  map_mul' a b := Subtype.ext (map_mul (adelicTwistedCentEquiv F hd h2 hσ hδ hnorm) a.1 b.1)
private def lmQuotEquiv (𝔫 : (Ideal (𝓞 F))⁰) :
    (↥(((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊓ (adelicCentMax δ).subgroupOf (adelicCent δ)) ⧸ (((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf (adelicCent δ)).subgroupOf _) ≃
    (↥(((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ)) ⧸ (((gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ)).subgroupOf _) := by
  refine quotEquivOfMulEquiv (lmEquiv F hd h2 hσ hδ hnorm) fun t ↦ ?_
  change t.1.1 ∈ (gl2CenterUnitsIn 𝔫).map diagEmb ↔ adelicInclGL F d t.1.1 ∈ (gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb
  rw [quadTwistedStrictCent_inter_Z0_eq_map F h2 hσ 𝔫 γ]; exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨_, ⟨z, gl2CenterUnitsIn_le_quadCenterFixedInZ0 F d 𝔫 hz, rfl⟩, by rw [← adelicInclGL_diagEmb, h]⟩, fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, quadCenterFixedInZ0_le_gl2CenterUnitsIn F d 𝔫 hz, adelicInclGL_injective F d (by rw [adelicInclGL_diagEmb, h])⟩⟩
theorem finite_adelicTwistedCent_quot_LM (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (↥(((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ)) ⧸
      (((gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ)).subgroupOf _) := by
  let LM₁ := ((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊓ (adelicCentMax δ).subgroupOf (adelicCent δ)
  let Z₁ := ((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf (adelicCent δ); let e₁ : ↥((elemCentralizer δ).map diagEmb ⊓ adelicCentMax δ) ≃* ↥LM₁ := ⟨⟨fun t ↦ ⟨⟨t.1, t.2.2.1⟩, t.2.1, t.2.2⟩, fun t ↦ ⟨t.1.1, t.2.1, t.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let Z₀ := ((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf ((elemCentralizer δ).map diagEmb ⊓ adelicCentMax δ)
  have _ := finite_adelicCent_quot_LM hδ 𝔫; have _ : Finite (↥LM₁ ⧸ Z₁.subgroupOf LM₁) := Finite.of_equiv _ (quotEquivOfMulEquiv (H₁ := Z₀) e₁ fun _ ↦ Iff.rfl); exact Finite.of_equiv _ (lmQuotEquiv F hd h2 hσ hδ hnorm 𝔫)
theorem finite_adelicTwistedCent_quot_LU (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    Finite (↥(((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicTwistedCent F d γ)) ⧸
      (((gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ)).subgroupOf _) := by
  have _ := finite_adelicTwistedCent_quot_LM F hd h2 hσ hδ hnorm 𝔫
  let Z_sub := ((gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ)
  let LM := ((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ)
  let LU := ((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicTwistedCent F d γ)
  let inc : LU → LM := fun t ↦ ⟨t.1, ⟨t.2.1, adelicTwistedCent_inf_K1_conj_le_max F hd h2 hσ hδ hnorm 𝔫 q t.2.2⟩⟩
  let f : (↥LU ⧸ Z_sub.subgroupOf LU) → (↥LM ⧸ Z_sub.subgroupOf LM) := Quotient.map' inc fun a b h ↦
    (QuotientGroup.leftRel_apply (s := Z_sub.subgroupOf LM)).mpr (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply (s := Z_sub.subgroupOf LU)).mp h)))
  have hf_inj : Function.Injective f := fun a b h ↦ by
    induction a using Quotient.inductionOn' with | h a => induction b using Quotient.inductionOn' with | h b =>
    have h' : (inc a)⁻¹ * inc b ∈ Z_sub.subgroupOf LM := (QuotientGroup.eq (s := Z_sub.subgroupOf LM)).mp h
    exact (QuotientGroup.eq (s := Z_sub.subgroupOf LU)).mpr h'
  exact Finite.of_injective f hf_inj
theorem finite_adelicTwistedCent_quot_fib (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    Finite (↥(adelicTwistedCent F d γ) ⧸ (((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊔ (adelicTwistedCent F d γ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicTwistedCent F d γ))) := by
  let T₀ := adelicTwistedCent F d γ; let L' := ((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf T₀; let M' := (adelicTwistedCentMax F d γ).subgroupOf T₀
  let U' := (T₀ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf T₀; have hUM : U' ≤ M' := fun _ ht ↦ adelicTwistedCent_inf_K1_conj_le_max F hd h2 hσ hδ hnorm 𝔫 q ht
  have _ := finite_adelicTwistedCent_quot_sup_max F hd h2 hσ hδ hnorm 𝔫; have _ := finite_adelicTwistedCentMax_quot_K1_conj F hd h2 hσ hδ hnorm 𝔫 q; have hcomm := adelicTwistedCent_comm F hd h2 hσ hδ hnorm
  have _ : Finite (↥(L' ⊔ M') ⧸ (L' ⊔ U').subgroupOf (L' ⊔ M')) := by
    let LM_prod : Subgroup T₀ := ⟨⟨⟨{x | ∃ l ∈ L', ∃ m ∈ M', l * m = x},
      by rintro _ _ ⟨l₁, hl₁, m₁, hm₁, rfl⟩ ⟨l₂, hl₂, m₂, hm₂, rfl⟩; exact ⟨l₁ * l₂, L'.mul_mem hl₁ hl₂, m₁ * m₂, M'.mul_mem hm₁ hm₂, Subtype.ext (by simp only [Subgroup.coe_mul]; rw [mul_assoc, mul_assoc]; congr 1; rw [← mul_assoc, hcomm l₂.1 l₂.2 m₁.1 m₁.2, mul_assoc])⟩⟩,
      ⟨1, L'.one_mem, 1, M'.one_mem, one_mul 1⟩⟩,
      by rintro _ ⟨l, hl, m, hm, rfl⟩; exact ⟨l⁻¹, L'.inv_mem hl, m⁻¹, M'.inv_mem hm, Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]; exact hcomm l⁻¹.1 (T₀.inv_mem l.2) m⁻¹.1 (T₀.inv_mem m.2))⟩⟩
    let φ : (↥(adelicTwistedCentMax F d γ) ⧸ (T₀ ⊓ (K1 (quadExtLevel F d 𝔫)).map (MulAut.conj q).toMonoidHom).subgroupOf _) → (↥(L' ⊔ M') ⧸ (L' ⊔ U').subgroupOf (L' ⊔ M')) :=
      Quotient.map' (fun m ↦ ⟨⟨m.1, m.2.1⟩, Subgroup.mem_sup_right m.2⟩) fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)))
    refine Finite.of_surjective φ fun x ↦ ?_; induction x using Quotient.inductionOn' with | h lm =>
    obtain ⟨l, hl, m, hm, hlm⟩ := (sup_le (fun l hl ↦ ⟨l, hl, 1, M'.one_mem, mul_one l⟩) (fun m hm ↦ ⟨1, L'.one_mem, m, hm, one_mul m⟩) : L' ⊔ M' ≤ LM_prod) lm.2
    exact ⟨QuotientGroup.mk ⟨m.1, hm⟩, QuotientGroup.eq.mpr (by change m⁻¹ * lm.1 ∈ L' ⊔ U'; rw [← hlm, show m⁻¹ * (l * m) = l from Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [hcomm l.1 l.2 m.1 m.2, inv_mul_cancel_left])]; exact Subgroup.mem_sup_left hl)⟩
  let U_LM := (L' ⊔ U').subgroupOf (L' ⊔ M'); let π : (↥T₀ ⧸ (L' ⊔ U')) → (↥T₀ ⧸ (L' ⊔ M')) := Quotient.map' id fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (sup_le_sup_left hUM L' (QuotientGroup.leftRel_apply.mp h))
  refine Finite.of_injective (fun x : ↥T₀ ⧸ (L' ⊔ U') ↦ (π x, QuotientGroup.mk (s := U_LM) ⟨_, QuotientGroup.eq.mp ((QuotientGroup.out_eq' (π x)).trans (congrArg π (QuotientGroup.out_eq' x)).symm)⟩)) fun x y h ↦ ?_
  have hq : π x = π y := congrArg Prod.fst h; have ha := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (congrArg Prod.snd h))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at ha; rw [hq] at ha; simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at ha; rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]; exact ha
theorem twistedTorusVolumeFactor_ne_zero (𝔫 : (Ideal (𝓞 F))⁰) : twistedTorusVolumeFactor F d γ 𝔫 ≠ 0 := by
  have _ := finite_adelicTwistedCent_quot_sup_max F hd h2 hσ hδ hnorm 𝔫; have _ := finite_adelicTwistedCent_quot_LM F hd h2 hσ hδ hnorm 𝔫
  have _ : Nonempty (↥(adelicTwistedCent F d γ) ⧸ (((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊔ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ))) := ⟨QuotientGroup.mk 1⟩
  have _ : Nonempty (↥(((quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ) ⊓ (adelicTwistedCentMax F d γ).subgroupOf (adelicTwistedCent F d γ)) ⧸ (((gl2CenterUnitsIn (quadExtLevel F d 𝔫) ⊓ quadTwistedStrictCent F d γ).map diagEmb).subgroupOf (adelicTwistedCent F d γ)).subgroupOf _) := ⟨QuotientGroup.mk 1⟩
  exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
/-- **M10 `τ`-ratio theorem**: `τ_F(δ, 𝔫) = [Z_fixed : Z_𝔫]⁻¹ · τ_{F₀}(γ, 𝔫)`. -/
theorem twisted_tau_ratio_eq (𝔫 : (Ideal (𝓞 F))⁰) :
    baseTorusVolumeFactor δ 𝔫 = (Nat.card (quadCenterFixedInZ0 F d 𝔫 ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (quadCenterFixedInZ0 F d 𝔫)) : ℂ)⁻¹ * twistedTorusVolumeFactor F d γ 𝔫 := by
  have hZ_triv : Nat.card (quadCenterFixedInZ0 F d 𝔫 ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (quadCenterFixedInZ0 F d 𝔫)) = 1 := by
    rw [quadCenterFixedInZ0_subgroupOf_eq_top]; exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ by induction a using Quotient.inductionOn' with | h _ => induction b using Quotient.inductionOn' with | h _ => exact QuotientGroup.eq.mpr trivial⟩, ⟨QuotientGroup.mk 1⟩⟩
  rw [hZ_triv, Nat.cast_one, inv_one, one_mul]; dsimp only [baseTorusVolumeFactor, twistedTorusVolumeFactor]; rw [Nat.card_congr (supQuotEquiv F hd h2 hσ hδ hnorm), Nat.card_congr (lmQuotEquiv F hd h2 hσ hδ hnorm 𝔫)]
end WithNorm
end Lib.HilbertGalois
