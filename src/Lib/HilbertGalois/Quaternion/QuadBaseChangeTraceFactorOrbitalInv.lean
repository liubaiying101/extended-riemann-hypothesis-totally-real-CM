module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalGlobal
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLevelBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Orbital invariance and `quadRamConjAvg` finite-support bridges

* `quadRamConjAvg_mul_diagEmb_eq`, `quadRamConjAvg_conj_K1`: central `Z_𝔪` and `K₁(𝔪)`-conjugation
  invariance of `quadRamConjAvg`.
* `gl2EllDoubleCoset_conj_scalar_eq`: conjugation and central `Z_𝔪` invariance of `gl2EllDoubleCosetSetoid` sums.
* `finite_support_gl2EllOrbitalTerm_quadRamConjAvg`, `finite_ellDoubleCoset_support_quadRamConjAvg`:
  finite support via `exists_detTwistChar` and `sum_quadRamTestProj`.
* `quadTwisted_doubleCoset_conj_tsum`: twisted orbital sum invariance under `quadTwistedConjSetoid`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section BaseOrbitalInv

omit [Algebra F New.Ω] in
lemma gl2CenterUnits_conj {K : Type*} [Field K] {z : GL (Fin 2) K}
    (hz : z ∈ gl2CenterUnits K) (y : GL (Fin 2) K) : y * z * y⁻¹ = z := by
  obtain ⟨a, rfl⟩ := hz
  have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) a * y⁻¹ =
      y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  rw [mul_assoc, hc, ← mul_assoc, mul_inv_cancel, one_mul]

lemma diagEmb_mem_quadRamCore_of_mem_gl2CenterUnitsIn {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {z : GL (Fin 2) F} (hz : z ∈ gl2CenterUnitsIn (quadRamModulus F d 𝔫)) :
    diagEmb z ∈ quadRamCore F d 𝔫 := by
  obtain ⟨⟨a, rfl⟩, hzK⟩ := hz
  refine mem_quadRamCore_of_diag_eq F d 𝔫 hzK ?_
  simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar]

lemma quadRamConjAvg_mul_diagEmb_eq {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    {z : GL (Fin 2) F} (hz : z ∈ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
    (g : GL (Fin 2) (New.𝔸f F)) :
    quadRamConjAvg F d 𝔫 φ (diagEmb z * g) = quadRamConjAvg F d 𝔫 φ g := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  rw [quadRamConjAvg_eq_sum, quadRamConjAvg_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hz_mem := diagEmb_mem_quadRamCore_of_mem_gl2CenterUnitsIn F 𝔫 hz
  obtain ⟨⟨a, ha⟩, _⟩ := hz
  have hz_comm : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * u.out.1 =
      u.out.1 * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  rw [← ha, show u.out.1 * (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * g) * u.out.1⁻¹ =
      diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * (u.out.1 * g * u.out.1⁻¹) by
    rw [← mul_assoc u.out.1, ← hz_comm, mul_assoc (diagEmb _), mul_assoc (diagEmb _)]]
  exact hφ.1 _ (quadRamCore_le F d 𝔫 (ha ▸ hz_mem)) _

lemma quadRamConjAvg_conj_K1 {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    {k : GL (Fin 2) (New.𝔸f F)} (hk : k ∈ K1 (quadRamModulus F d 𝔫)) (g : GL (Fin 2) (New.𝔸f F)) :
    quadRamConjAvg F d 𝔫 φ (k⁻¹ * g * k) = quadRamConjAvg F d 𝔫 φ g := by
  let 𝔪 := quadRamModulus F d 𝔫; let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  rw [quadRamConjAvg_eq_sum, quadRamConjAvg_eq_sum]
  let mk : QuadRamQuot F d 𝔫 := QuotientGroup.mk ⟨k⁻¹, (K1 𝔪).inv_mem hk⟩
  refine Fintype.sum_equiv (Equiv.mulRight mk) _ _ fun u ↦ ?_
  have hrel : ∃ c ∈ quadRamCore F d 𝔫, u.out.1 * k⁻¹ = c * (u * mk).out.1 := by
    have hq : QuotientGroup.mk (s := (quadRamCore F d 𝔫).subgroupOf (K1 𝔪))
        (u.out * ⟨k⁻¹, (K1 𝔪).inv_mem hk⟩) = QuotientGroup.mk (u * mk).out := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    have hc0 : (u.out.1 * k⁻¹)⁻¹ * (u * mk).out.1 ∈ quadRamCore F d 𝔫 := by
      have hsub := QuotientGroup.eq.mp hq
      simpa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using hsub
    refine ⟨(u * mk).out.1 * ((u.out.1 * k⁻¹)⁻¹ * (u * mk).out.1)⁻¹ * (u * mk).out.1⁻¹,
      quadRamCore_conj_mem F d 𝔫 (u * mk).out.2 ((quadRamCore F d 𝔫).inv_mem hc0), ?_⟩
    group
  obtain ⟨c, hc, hce⟩ := hrel
  have hrel2 : u.out.1 * (k⁻¹ * g * k) * u.out.1⁻¹ =
      c * ((u * mk).out.1 * g * (u * mk).out.1⁻¹) * c⁻¹ := by
    calc u.out.1 * (k⁻¹ * g * k) * u.out.1⁻¹
        = (u.out.1 * k⁻¹) * g * (u.out.1 * k⁻¹)⁻¹ := by group
      _ = (c * (u * mk).out.1) * g * (c * (u * mk).out.1)⁻¹ := by rw [hce]
      _ = c * ((u * mk).out.1 * g * (u * mk).out.1⁻¹) * c⁻¹ := by group
  rw [hrel2, hφ.2.1 _ ((quadRamBaseSubgroup F d 𝔫).inv_mem (quadRamCore_le F d 𝔫 hc)),
    hφ.1 _ (quadRamCore_le F d 𝔫 hc)]
  rfl

omit [Algebra F New.Ω] in
lemma gl2EllDoubleCoset_conj_scalar_eq (𝔪 : (Ideal (𝓞 F))⁰)
    {δ δ' h z : GL (Fin 2) F} (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    (hz : z ∈ gl2CenterUnitsIn 𝔪) (hrel : h * δ * h⁻¹ * z = δ')
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ_conj : ∀ k ∈ K1 𝔪, ∀ g, φ (k⁻¹ * g * k) = φ g)
    (hφ_z : ∀ g, φ (diagEmb z * g) = φ g) :
    (∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ'),
        (gl2EllStabCard 𝔪 δ' q.out : ℂ)⁻¹ * φ (q.out⁻¹ * diagEmb δ' * q.out)) =
      ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ),
        (gl2EllStabCard 𝔪 δ q.out : ℂ)⁻¹ * φ (q.out⁻¹ * diagEmb δ * q.out) := by
  have hzC : z ∈ gl2CenterUnits F := hz.1
  have hz_comm (x : GL (Fin 2) F) : x * z = z * x := by
    obtain ⟨a, rfl⟩ := hzC; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hzA_comm (x : GL (Fin 2) (New.𝔸f F)) : diagEmb z * x = x * diagEmb z := by
    obtain ⟨a, rfl⟩ := hzC; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have htr' : Matrix.trace (δ' : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
    obtain ⟨a, ha⟩ := hzC; intro h0; apply htr
    have htr_m : ((h * δ * h⁻¹ * z : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace =
        (a : F) * (δ : Matrix (Fin 2) (Fin 2) F).trace := by
      rw [← ha, show ((h * δ * h⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = (a : F) • ((h * δ * h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) from by
        ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]]
      rw [Matrix.trace_smul, smul_eq_mul]; congr 1
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [hrel, h0] at htr_m
    exact (mul_eq_zero.mp htr_m.symm).resolve_left a.ne_zero
  have hproj := gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔪 htr
  have hproj' := gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔪 htr'
  have hcent {x : GL (Fin 2) F} : x ∈ elemCentralizer δ ↔ h * x * h⁻¹ ∈ elemCentralizer δ' := by
    change x * δ = δ * x ↔ (h * x * h⁻¹) * δ' = δ' * (h * x * h⁻¹)
    rw [← hrel]; constructor <;> intro hc
    · calc (h * x * h⁻¹) * (h * δ * h⁻¹ * z)
          = h * (x * δ) * h⁻¹ * z := by group
        _ = h * (δ * x) * h⁻¹ * z := by rw [hc]
        _ = h * δ * h⁻¹ * (z * (h * x * h⁻¹)) := by rw [← hz_comm]; group
        _ = h * δ * h⁻¹ * z * (h * x * h⁻¹) := by group
    · have hc' : h * (x * δ) * h⁻¹ * z = h * (δ * x) * h⁻¹ * z := by
        calc h * (x * δ) * h⁻¹ * z
            = (h * x * h⁻¹) * (h * δ * h⁻¹ * z) := by group
          _ = (h * δ * h⁻¹ * z) * (h * x * h⁻¹) := hc
          _ = h * δ * h⁻¹ * (z * (h * x * h⁻¹)) := by group
          _ = h * δ * h⁻¹ * ((h * x * h⁻¹) * z) := by rw [← hz_comm]
          _ = h * (δ * x) * h⁻¹ * z := by group
      have hc'' := mul_right_cancel (b := z) hc'
      calc x * δ = h⁻¹ * (h * (x * δ) * h⁻¹) * h := by group
        _ = h⁻¹ * (h * (δ * x) * h⁻¹) * h := by rw [hc'']
        _ = δ * x := by group
  have hrel_equiv (g₁ g₂ : GL (Fin 2) (New.𝔸f F)) :
      (gl2EllDoubleCosetSetoid 𝔪 δ).r g₁ g₂ ↔ (gl2EllDoubleCosetSetoid 𝔪 δ').r (diagEmb h * g₁) (diagEmb h * g₂) := by
    change (∃ t : gl2ProjCentralizer 𝔪 δ, ∃ k : K1 𝔪, g₂ = diagEmb t.1 * g₁ * k.1) ↔
      (∃ t' : gl2ProjCentralizer 𝔪 δ', ∃ k : K1 𝔪, diagEmb h * g₂ = diagEmb t'.1 * (diagEmb h * g₁) * k.1)
    rw [hproj, hproj']; constructor
    · rintro ⟨⟨t, ht⟩, ⟨k, hk⟩, hEq⟩
      refine ⟨⟨h * t * h⁻¹, hcent.mp ht⟩, ⟨k, hk⟩, ?_⟩
      rw [hEq, map_mul, map_mul, map_inv]; group
    · rintro ⟨⟨t', ht'⟩, ⟨k, hk⟩, hEq⟩
      refine ⟨⟨h⁻¹ * t' * h, hcent.mpr (by simpa [mul_assoc] using ht')⟩, ⟨k, hk⟩, ?_⟩
      calc g₂ = diagEmb h⁻¹ * (diagEmb h * g₂) := by simp
        _ = diagEmb h⁻¹ * (diagEmb t' * (diagEmb h * g₁) * k) := by rw [hEq]
        _ = diagEmb (h⁻¹ * t' * h) * g₁ * k := by simp only [map_mul, map_inv]; group
  let e : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ) ≃ Quotient (gl2EllDoubleCosetSetoid 𝔪 δ') :=
    { toFun := Quotient.map' (fun g ↦ diagEmb h * g) fun _ _ hr ↦ (hrel_equiv _ _).mp hr
      invFun := Quotient.map' (fun g ↦ diagEmb h⁻¹ * g) fun _ _ hr ↦ (hrel_equiv _ _).mpr (by
        simpa using hr)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ Quotient.sound (by
        change (gl2EllDoubleCosetSetoid 𝔪 δ).r _ _; simp)
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ Quotient.sound (by
        change (gl2EllDoubleCosetSetoid 𝔪 δ').r _ _; simp) }
  refine (Equiv.tsum_eq e fun q' ↦
    (gl2EllStabCard 𝔪 δ' q'.out : ℂ)⁻¹ * φ (q'.out⁻¹ * diagEmb δ' * q'.out)).symm.trans
    (tsum_congr fun q ↦ ?_)
  obtain ⟨t, k, htk⟩ := Quotient.exact ((Quotient.out_eq (e q)).trans (congrArg e (Quotient.out_eq q)).symm).symm
  have ht_elem : t.1 ∈ elemCentralizer δ' := hproj' ▸ t.2
  have hval : φ ((e q).out⁻¹ * diagEmb δ' * (e q).out) = φ (q.out⁻¹ * diagEmb δ * q.out) := by
    have hteq : t.1⁻¹ * δ' * t.1 = δ' := by
      have hcomm : δ' * t.1 = t.1 * δ' := Eq.symm ht_elem
      calc t.1⁻¹ * δ' * t.1 = t.1⁻¹ * (δ' * t.1) := mul_assoc _ _ _
        _ = t.1⁻¹ * (t.1 * δ') := by rw [hcomm]
        _ = δ' := by group
    rw [htk, show (diagEmb t.1 * (diagEmb h * q.out) * k.1)⁻¹ * diagEmb δ' * (diagEmb t.1 * (diagEmb h * q.out) * k.1) =
        k.1⁻¹ * (q.out⁻¹ * diagEmb h⁻¹ * (diagEmb t.1⁻¹ * diagEmb δ' * diagEmb t.1) * diagEmb h * q.out) * k.1 by
      simp [mul_assoc]]
    rw [hφ_conj k.1 k.2, show diagEmb t.1⁻¹ * diagEmb δ' * diagEmb t.1 = diagEmb δ' by simp only [← map_mul, hteq]]
    have hconj : h⁻¹ * δ' * h = δ * z := by
      rw [← hrel]
      calc h⁻¹ * (h * δ * h⁻¹ * z) * h = δ * (h⁻¹ * z * h) := by group
        _ = δ * (z * h⁻¹ * h) := by rw [← hz_comm h⁻¹]
        _ = δ * z := by group
    have hzq : q.out⁻¹ * diagEmb h⁻¹ * diagEmb δ' * diagEmb h * q.out =
        diagEmb z * (q.out⁻¹ * diagEmb δ * q.out) := by
      calc q.out⁻¹ * diagEmb h⁻¹ * diagEmb δ' * diagEmb h * q.out
          = q.out⁻¹ * diagEmb (h⁻¹ * δ' * h) * q.out := by simp only [map_mul, mul_assoc]
        _ = q.out⁻¹ * (diagEmb δ * diagEmb z) * q.out := by rw [hconj, map_mul]
        _ = q.out⁻¹ * (diagEmb z * diagEmb δ) * q.out := by rw [← hzA_comm (diagEmb δ)]
        _ = (q.out⁻¹ * diagEmb z) * diagEmb δ * q.out := by simp only [mul_assoc]
        _ = (diagEmb z * q.out⁻¹) * diagEmb δ * q.out := by rw [← hzA_comm q.out⁻¹]
        _ = diagEmb z * (q.out⁻¹ * diagEmb δ * q.out) := by group
    rw [hzq]
    exact hφ_z _
  let S' : Subgroup (GL (Fin 2) F) :=
    gl2ProjCentralizer 𝔪 δ' ⊓ ((K1 𝔪).map (MulAut.conj (e q).out).toMonoidHom).comap diagEmb
  let S : Subgroup (GL (Fin 2) F) :=
    gl2ProjCentralizer 𝔪 δ ⊓ ((K1 𝔪).map (MulAut.conj q.out).toMonoidHom).comap diagEmb
  have hconj_S : ∀ x : GL (Fin 2) F, x ∈ S' ↔ h⁻¹ * t.1⁻¹ * x * t.1 * h ∈ S := fun x ↦ by
    simp only [S', S, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe,
      hproj', hproj]
    constructor
    · rintro ⟨hx, u, hu, hux⟩
      change (e q).out * u * (e q).out⁻¹ = diagEmb x at hux
      refine ⟨hcent.mpr (by
        have ht_inv : t.1⁻¹ ∈ elemCentralizer δ' := (elemCentralizer δ').inv_mem ht_elem
        simpa [mul_assoc] using (elemCentralizer δ').mul_mem ((elemCentralizer δ').mul_mem ht_inv hx) ht_elem),
        k.1 * u * k.1⁻¹, (K1 𝔪).mul_mem ((K1 𝔪).mul_mem k.2 hu) ((K1 𝔪).inv_mem k.2), ?_⟩
      change q.out * (k.1 * u * k.1⁻¹) * q.out⁻¹ = diagEmb (h⁻¹ * t.1⁻¹ * x * t.1 * h)
      have hu' : q.out * (k.1 * u * k.1⁻¹) * q.out⁻¹ =
          diagEmb h⁻¹ * diagEmb t.1⁻¹ * ((e q).out * u * (e q).out⁻¹) * diagEmb t.1 * diagEmb h := by
        rw [htk]; simp only [map_inv]; group
      rw [hu', hux, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
    · rintro ⟨hy, u, hu, huy⟩
      change q.out * u * q.out⁻¹ = diagEmb (h⁻¹ * t.1⁻¹ * x * t.1 * h) at huy
      refine ⟨by
        have htx := hcent.mp hy
        have hx' : t.1 * (h * (h⁻¹ * t.1⁻¹ * x * t.1 * h) * h⁻¹) * t.1⁻¹ = x := by group
        rw [← hx']
        exact (elemCentralizer δ').mul_mem ((elemCentralizer δ').mul_mem ht_elem htx) ((elemCentralizer δ').inv_mem ht_elem),
        k.1⁻¹ * u * k.1, (K1 𝔪).mul_mem ((K1 𝔪).mul_mem ((K1 𝔪).inv_mem k.2) hu) k.2, ?_⟩
      change (e q).out * (k.1⁻¹ * u * k.1) * (e q).out⁻¹ = diagEmb x
      have hu' : (e q).out * (k.1⁻¹ * u * k.1) * (e q).out⁻¹ =
          diagEmb t.1 * diagEmb h * (q.out * u * q.out⁻¹) * diagEmb h⁻¹ * diagEmb t.1⁻¹ := by
        rw [htk]; simp only [map_inv]; group
      rw [hu', huy, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1; group
  let fQ : (S' ⧸ (gl2CenterUnitsIn 𝔪).subgroupOf S') ≃ (S ⧸ (gl2CenterUnitsIn 𝔪).subgroupOf S) :=
    Equiv.ofBijective
      (Quotient.map' (fun x ↦ ⟨h⁻¹ * t.1⁻¹ * x.1 * t.1 * h, (hconj_S x.1).mp x.2⟩) fun x₁ x₂ hq ↦ by
        obtain hz₀ := QuotientGroup.leftRel_apply.mp hq
        refine QuotientGroup.leftRel_apply.mpr ?_
        change (h⁻¹ * t.1⁻¹ * x₁.1 * t.1 * h)⁻¹ * (h⁻¹ * t.1⁻¹ * x₂.1 * t.1 * h) ∈ gl2CenterUnitsIn 𝔪
        have hcon : (t.1 * h)⁻¹ * (x₁.1⁻¹ * x₂.1) * (t.1 * h) = x₁.1⁻¹ * x₂.1 := by
          have hz0_val : x₁.1⁻¹ * x₂.1 ∈ gl2CenterUnits F := hz₀.1
          simpa only [inv_inv] using gl2CenterUnits_conj hz0_val (t.1 * h)⁻¹
        rw [show (h⁻¹ * t.1⁻¹ * x₁.1 * t.1 * h)⁻¹ * (h⁻¹ * t.1⁻¹ * x₂.1 * t.1 * h) =
            (t.1 * h)⁻¹ * (x₁.1⁻¹ * x₂.1) * (t.1 * h) by group, hcon]
        exact hz₀)
      ⟨fun q₁ q₂ hq ↦ by
        induction q₁ using Quotient.inductionOn' with | h x₁ =>
        induction q₂ using Quotient.inductionOn' with | h x₂ =>
        change (QuotientGroup.mk ⟨h⁻¹ * t.1⁻¹ * x₁.1 * t.1 * h, (hconj_S x₁.1).mp x₁.2⟩ :
            S ⧸ (gl2CenterUnitsIn 𝔪).subgroupOf S) =
          QuotientGroup.mk ⟨h⁻¹ * t.1⁻¹ * x₂.1 * t.1 * h, (hconj_S x₂.1).mp x₂.2⟩ at hq
        have hq' : (h⁻¹ * t.1⁻¹ * x₁.1 * t.1 * h)⁻¹ * (h⁻¹ * t.1⁻¹ * x₂.1 * t.1 * h) ∈ gl2CenterUnitsIn 𝔪 :=
          (QuotientGroup.eq (s := (gl2CenterUnitsIn 𝔪).subgroupOf S)).mp hq
        change QuotientGroup.mk x₁ = QuotientGroup.mk x₂
        refine QuotientGroup.eq.mpr ?_
        change x₁.1⁻¹ * x₂.1 ∈ gl2CenterUnitsIn 𝔪
        have hres : (t.1 * h) * ((h⁻¹ * t.1⁻¹ * x₁.1 * t.1 * h)⁻¹ *
            (h⁻¹ * t.1⁻¹ * x₂.1 * t.1 * h)) * (t.1 * h)⁻¹ = x₁.1⁻¹ * x₂.1 := by group
        rw [← hres, gl2CenterUnits_conj hq'.1 (t.1 * h)]
        exact hq',
       fun q ↦ by
        induction q using Quotient.inductionOn' with | h y =>
        let x : S' := ⟨t.1 * h * y.1 * h⁻¹ * t.1⁻¹, (hconj_S _).mpr (by
          rw [show h⁻¹ * t.1⁻¹ * (t.1 * h * y.1 * h⁻¹ * t.1⁻¹) * t.1 * h = y.1 by group]
          exact y.2)⟩
        refine ⟨QuotientGroup.mk x, Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)⟩
        change (h⁻¹ * t.1⁻¹ * x.1 * t.1 * h)⁻¹ * y.1 ∈ gl2CenterUnitsIn 𝔪
        rw [show (h⁻¹ * t.1⁻¹ * x.1 * t.1 * h)⁻¹ * y.1 = 1 by dsimp only [x]; group]
        exact (gl2CenterUnitsIn 𝔪).one_mem⟩
  have hstab : gl2EllStabCard 𝔪 δ' (e q).out = gl2EllStabCard 𝔪 δ q.out := Nat.card_congr fQ
  rw [hstab, hval]

end BaseOrbitalInv

end Lib.HilbertGalois
