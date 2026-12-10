module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitKernel
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Orbit Representatives and Finite-Index Normal Core `Γ_core ◁ Γ_dia(c₀)`

For any polarization datum `P`, nonzero ideal `𝔫`, narrow class `c₀ ∈ Cl⁺(F)`, and family of
finite-index subgroups `H c ≤ Gamma P 𝔫 c`:
1. `orbitClass 𝔫 c₀ q`: the narrow class `sqClass 𝔫 d * c₀` indexed by `q : D ⧸ diamondStab 𝔫`.
2. `orbitRep P 𝔫 c₀ q ∈ GL₂⁺(F)`: chosen diamond-translate representative sending `c₀` to
   `orbitClass 𝔫 c₀ q`, with `orbitRep P 𝔫 c₀ 1 = 1` and exact conjugation
   `orbitRep_conj_mem_Gamma_iff`.
3. `orbitCoreSubgroup P 𝔫 c₀ H ◁ diamondOrbitSubgroup P 𝔫 c₀`: normal finite-index subgroup
   contained in `ker (diamondOrbitProj P 𝔫 c₀)` such that every `γ ∈ orbitCoreSubgroup` conjugates
   under every `orbitRep P 𝔫 c₀ q` into `posCongrScalarSubgroup 𝔫 · H (orbitClass 𝔫 c₀ q)`.
4. `orbitQuotProj : (diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCoreSubgroup P 𝔫 c₀ H) ↠ diamondStab 𝔫`
   with finite domain.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OrbitCoreGroup

variable {F : Type} [Field F] [NumberField F]

/-- Narrow class `sqClass 𝔫 d * c₀` attached to a coset `q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫`. -/
def orbitClass (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) : NarrowClassGroup F :=
  QuotientGroup.lift (diamondStab 𝔫) (sqClass 𝔫) (fun _ h ↦ h) q * c₀

@[simp]
theorem orbitClass_one (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    orbitClass 𝔫 c₀ 1 = c₀ := by
  simp [orbitClass]

@[simp]
theorem orbitClass_mk (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (d : NarrowRayClassGroup 𝔫) :
    orbitClass 𝔫 c₀ (QuotientGroup.mk d) = sqClass 𝔫 d * c₀ :=
  rfl

lemma exists_orbitRepData (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    ∃ (ρ : GL (Fin 2) F) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      ρ ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
        QuotientGroup.mk (s := diamondStab 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞) = q ∧
        componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
          diagEmb ρ⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u := by
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d
  obtain ⟨γ, hγ, u, hu, heq⟩ := exists_decomp_componentRep_mul_scalarGL P 𝔫 c₀ 𝔞
  exact ⟨γ⁻¹, 𝔞, u, inv_mem hγ, hu, rfl, by simpa [orbitClass_mk] using heq⟩

/-- Chosen `GL₂⁺(F)` orbit representative sending component `c₀` to `orbitClass 𝔫 c₀ q`
(normalized to `1` at `q = 1`). -/
def orbitRep (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) : GL (Fin 2) F :=
  open Classical in
  if q = 1 then 1 else (exists_orbitRepData P 𝔫 c₀ q).choose

@[simp]
theorem orbitRep_one (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    orbitRep P 𝔫 c₀ 1 = 1 := by
  classical simp [orbitRep]

theorem orbitRep_spec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    orbitRep P 𝔫 c₀ q ∈ GL2Plus F ∧
      ∃ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
        u ∈ K1 𝔫 ∧
          QuotientGroup.mk (s := diamondStab 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞) = q ∧
          componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
            diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u := by
  classical
  by_cases hq : q = 1
  · subst hq
    refine ⟨by simp [orbitRep_one], 1, scalarGL (primeToIdele 𝔫 1),
      scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
        (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv),
      by simp, by simp [orbitRep_one]⟩
  · obtain ⟨𝔞, u, hρ, hu, hq_eq, heq⟩ := (exists_orbitRepData P 𝔫 c₀ q).choose_spec
    exact ⟨by simpa [orbitRep, hq] using hρ, 𝔞, u, hu, hq_eq, by simpa [orbitRep, hq] using heq⟩

theorem orbitRep_mem_GL2Plus (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    orbitRep P 𝔫 c₀ q ∈ GL2Plus F :=
  (orbitRep_spec P 𝔫 c₀ q).1

/-- Conjugation by `orbitRep P 𝔫 c₀ q` maps `Gamma P 𝔫 c₀` isomorphically onto
`Gamma P 𝔫 (orbitClass 𝔫 c₀ q)`. -/
theorem orbitRep_conj_mem_Gamma_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) (γ : GL (Fin 2) F) :
    orbitRep P 𝔫 c₀ q * γ * (orbitRep P 𝔫 c₀ q)⁻¹ ∈ Gamma P 𝔫 (orbitClass 𝔫 c₀ q) ↔
      γ ∈ Gamma P 𝔫 c₀ := by
  obtain ⟨hρ, 𝔞, u, hu, -, heq⟩ := orbitRep_spec P 𝔫 c₀ q
  set ρ := orbitRep P 𝔫 c₀ q
  set c_q := orbitClass 𝔫 c₀ q
  set s := primeToIdele 𝔫 𝔞
  have hrel : diagEmb ρ * componentRep P c₀ = componentRep P c_q * u * (scalarGL s)⁻¹ := by
    have h1 := congrArg (fun z ↦ diagEmb ρ * z * (scalarGL s)⁻¹) heq
    have hL : diagEmb ρ * (componentRep P c₀ * scalarGL s) * (scalarGL s)⁻¹ =
        diagEmb ρ * componentRep P c₀ := by simp [mul_assoc]
    have hR : diagEmb ρ * (diagEmb ρ⁻¹ * componentRep P c_q * u) * (scalarGL s)⁻¹ =
        componentRep P c_q * u * (scalarGL s)⁻¹ := by
      simp only [← mul_assoc]; rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul]
    rw [← hL, h1, hR]
  have hrel_inv : (componentRep P c₀)⁻¹ * diagEmb ρ⁻¹ =
      scalarGL s * u⁻¹ * (componentRep P c_q)⁻¹ := by
    have := congrArg Inv.inv hrel
    simpa [mul_inv_rev, map_inv, mul_assoc] using this
  constructor
  · rintro ⟨hGL, k, hk, hgk⟩
    have hγGL : γ ∈ GL2Plus F := by
      have := mul_mem (mul_mem (inv_mem hρ) hGL) hρ
      simpa [mul_assoc] using this
    refine ⟨hγGL, u⁻¹ * k * u, mul_mem (mul_mem (inv_mem hu) hk) hu, ?_⟩
    change componentRep P c₀ * (u⁻¹ * k * u) * (componentRep P c₀)⁻¹ = diagEmb γ
    have hgk' : diagEmb (ρ * γ * ρ⁻¹) = componentRep P c_q * k * (componentRep P c_q)⁻¹ := by
      simpa [MulAut.conj_apply] using hgk.symm
    have hconj : diagEmb γ = diagEmb ρ⁻¹ * (componentRep P c_q * k * (componentRep P c_q)⁻¹) * diagEmb ρ := by
      rw [← hgk']; simp [map_mul, map_inv, mul_assoc]
    rw [hconj]
    have hleft : diagEmb ρ⁻¹ * componentRep P c_q = componentRep P c₀ * scalarGL s * u⁻¹ := by
      have := congrArg (fun z ↦ z * u⁻¹) heq; simpa [mul_assoc] using this.symm
    have hright : (componentRep P c_q)⁻¹ * diagEmb ρ = u * (scalarGL s)⁻¹ * (componentRep P c₀)⁻¹ := by
      have := congrArg Inv.inv hleft; simpa [mul_inv_rev, map_inv, mul_assoc] using this
    calc componentRep P c₀ * (u⁻¹ * k * u) * (componentRep P c₀)⁻¹
        = componentRep P c₀ * (scalarGL s * (u⁻¹ * k * u) * (scalarGL s)⁻¹) * (componentRep P c₀)⁻¹ := by
            rw [← scalarGL_comm, mul_assoc (u⁻¹ * k * u), mul_inv_cancel, mul_one]
      _ = (componentRep P c₀ * scalarGL s * u⁻¹) * k * (u * (scalarGL s)⁻¹ * (componentRep P c₀)⁻¹) := by
            simp only [mul_assoc]
      _ = diagEmb ρ⁻¹ * (componentRep P c_q * k * (componentRep P c_q)⁻¹) * diagEmb ρ := by
            rw [← hleft, ← hright]; simp only [mul_assoc]
  · rintro ⟨hGL, k, hk, hgk⟩
    have hGL' : γ ∈ GL2Plus F := hGL
    refine ⟨(GL2Plus F).mul_mem ((GL2Plus F).mul_mem hρ hGL') ((GL2Plus F).inv_mem hρ), u * k * u⁻¹,
      mul_mem (mul_mem hu hk) (inv_mem hu), ?_⟩
    change componentRep P c_q * (u * k * u⁻¹) * (componentRep P c_q)⁻¹ = diagEmb (ρ * γ * ρ⁻¹)
    have hgk' : diagEmb γ = componentRep P c₀ * k * (componentRep P c₀)⁻¹ := by
      simpa [MulAut.conj_apply] using hgk.symm
    rw [map_mul, map_mul, map_inv, hgk']
    calc componentRep P c_q * (u * k * u⁻¹) * (componentRep P c_q)⁻¹
        = componentRep P c_q * (u * ((scalarGL s)⁻¹ * k * scalarGL s) * u⁻¹) * (componentRep P c_q)⁻¹ := by
            rw [← map_inv scalarGL, ← scalarGL_comm s⁻¹ k, mul_assoc k, map_inv, inv_mul_cancel, mul_one]
      _ = (componentRep P c_q * u * (scalarGL s)⁻¹) * k * (scalarGL s * u⁻¹ * (componentRep P c_q)⁻¹) := by
            simp only [mul_assoc]
      _ = (diagEmb ρ * componentRep P c₀) * k * ((componentRep P c₀)⁻¹ * diagEmb ρ⁻¹) := by
            rw [← hrel, ← hrel_inv]
      _ = diagEmb ρ * (componentRep P c₀ * k * (componentRep P c₀)⁻¹) * (diagEmb ρ)⁻¹ := by
            rw [map_inv]; simp only [mul_assoc]

/-- Conjugation isomorphism `Gamma P 𝔫 c₀ ≃* Gamma P 𝔫 (orbitClass 𝔫 c₀ q)`. -/
def orbitRepConjGammaEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    Gamma P 𝔫 c₀ ≃* Gamma P 𝔫 (orbitClass 𝔫 c₀ q) where
  toFun γ := ⟨orbitRep P 𝔫 c₀ q * γ * (orbitRep P 𝔫 c₀ q)⁻¹,
    (orbitRep_conj_mem_Gamma_iff P 𝔫 c₀ q γ).mpr γ.2⟩
  invFun γ := ⟨(orbitRep P 𝔫 c₀ q)⁻¹ * γ * orbitRep P 𝔫 c₀ q,
    (orbitRep_conj_mem_Gamma_iff P 𝔫 c₀ q _).mp (by simp [mul_assoc])⟩
  left_inv γ := Subtype.ext (by simp [mul_assoc])
  right_inv γ := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

/-- Intersection inside `Gamma P 𝔫 c₀` of the conjugates of a family `H c ≤ Gamma P 𝔫 c` over the
entire `Cl⁺(F)²`-orbit of `c₀`. -/
def orbitGammaInf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)) : Subgroup (GL (Fin 2) F) :=
  ⨅ q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫,
    (H (orbitClass 𝔫 c₀ q)).comap (MulAut.conj (orbitRep P 𝔫 c₀ q)).toMonoidHom

lemma orbitGammaInf_le_Gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)}
    (hH_le : ∀ c, H c ≤ Gamma P 𝔫 c) :
    orbitGammaInf P 𝔫 c₀ H ≤ Gamma P 𝔫 c₀ := fun γ hγ ↦ by
  have h1 := (Subgroup.mem_iInf.mp hγ) 1
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, orbitRep_one,
    inv_one, one_mul, mul_one, orbitClass_one] at h1
  exact hH_le c₀ h1

lemma finiteIndex_orbitGammaInf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)}
    (hH_fin : ∀ c, ((H c).subgroupOf (Gamma P 𝔫 c)).FiniteIndex) :
    ((orbitGammaInf P 𝔫 c₀ H).subgroupOf (Gamma P 𝔫 c₀)).FiniteIndex := by
  have : Finite (NarrowRayClassGroup 𝔫) := finite_rayClassGroup (narrowRayModulus 𝔫)
  have : Finite (NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) := Quotient.finite _
  have hfin_q (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
      Finite (Gamma P 𝔫 (orbitClass 𝔫 c₀ q) ⧸
        (H (orbitClass 𝔫 c₀ q)).subgroupOf (Gamma P 𝔫 (orbitClass 𝔫 c₀ q))) := by
    have := hH_fin (orbitClass 𝔫 c₀ q)
    exact Subgroup.finite_quotient_of_finiteIndex
  let S := (orbitGammaInf P 𝔫 c₀ H).subgroupOf (Gamma P 𝔫 c₀)
  let φ : Gamma P 𝔫 c₀ ⧸ S →
      ∀ q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫,
        Gamma P 𝔫 (orbitClass 𝔫 c₀ q) ⧸
          (H (orbitClass 𝔫 c₀ q)).subgroupOf (Gamma P 𝔫 (orbitClass 𝔫 c₀ q)) :=
    Quotient.lift (s := QuotientGroup.leftRel S)
      (fun g q ↦ QuotientGroup.mk (orbitRepConjGammaEquiv P 𝔫 c₀ q g))
      fun a b hab ↦ funext fun q ↦ QuotientGroup.eq.mpr <| by
        rw [← map_inv, ← map_mul, Subgroup.mem_subgroupOf]
        have hab' : (a⁻¹ * b : Gamma P 𝔫 c₀) ∈ S := QuotientGroup.leftRel_apply.mp hab
        have hq := (Subgroup.mem_iInf.mp hab') q
        simpa [orbitRepConjGammaEquiv, MulAut.conj_apply] using hq
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.eq.mpr (Subgroup.mem_iInf.mpr fun q ↦ ?_)
    have hq := QuotientGroup.eq.mp (congrFun hxy q)
    rw [← map_inv, ← map_mul, Subgroup.mem_subgroupOf] at hq
    simpa [orbitRepConjGammaEquiv, MulAut.conj_apply] using hq
  have : Finite (Gamma P 𝔫 c₀ ⧸ S) := Finite.of_injective φ hφ_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Pre-core subgroup `(posCongrScalarSubgroup 𝔫 ⊔ orbitGammaInf P 𝔫 c₀ H) ∩ Γ_dia(c₀)`. -/
def orbitPreCoreSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)) :
    Subgroup (diamondOrbitSubgroup P 𝔫 c₀) :=
  (posCongrScalarSubgroup 𝔫).subgroupOf (diamondOrbitSubgroup P 𝔫 c₀) ⊔
    (orbitGammaInf P 𝔫 c₀ H).subgroupOf (diamondOrbitSubgroup P 𝔫 c₀)

/-- Finite-index normal core `Γ_core ◁ Γ_dia(c₀)` stabilizing the base model and torsion over
every class in the `Cl⁺(F)²`-orbit of `c₀`. -/
def orbitCoreSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)) :
    Subgroup (diamondOrbitSubgroup P 𝔫 c₀) :=
  (orbitPreCoreSubgroup P 𝔫 c₀ H).normalCore

instance orbitCoreSubgroup_normal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)) :
    (orbitCoreSubgroup P 𝔫 c₀ H).Normal :=
  Subgroup.normalCore_normal _

lemma orbitCoreSubgroup_le_ker (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)}
    (hH_le : ∀ c, H c ≤ Gamma P 𝔫 c) :
    orbitCoreSubgroup P 𝔫 c₀ H ≤ (diamondOrbitProj P 𝔫 c₀).ker := by
  refine (Subgroup.normalCore_le _).trans (sup_le ?_ ?_)
  · intro γ hγ
    exact (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ).mpr ⟨γ, hγ, 1, one_mem _, (mul_one _).symm⟩
  · intro γ hγ
    exact (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ).mpr
      ⟨1, one_mem _, γ, orbitGammaInf_le_Gamma P 𝔫 c₀ hH_le hγ, (one_mul _).symm⟩

private lemma posCongrScalar_comm (𝔫 : (Ideal (𝓞 F))⁰) {s : GL (Fin 2) F}
    (hs : s ∈ posCongrScalarSubgroup 𝔫) (g : GL (Fin 2) F) : s * g = g * s := by
  rcases hs with ⟨a, rfl⟩
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem mem_orbitPreCoreSubgroup_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F))
    (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    γ ∈ orbitPreCoreSubgroup P 𝔫 c₀ H ↔
      ∃ s ∈ posCongrScalarSubgroup 𝔫, ∃ h ∈ orbitGammaInf P 𝔫 c₀ H, (γ : GL (Fin 2) F) = s * h := by
  let M : Subgroup (diamondOrbitSubgroup P 𝔫 c₀) :=
    { carrier := {x | ∃ s ∈ posCongrScalarSubgroup 𝔫, ∃ h ∈ orbitGammaInf P 𝔫 c₀ H,
        (x : GL (Fin 2) F) = s * h}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
      mul_mem' := by
        rintro a b ⟨s₁, hs₁, h₁, hh₁, ha⟩ ⟨s₂, hs₂, h₂, hh₂, hb⟩
        refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, h₁ * h₂, mul_mem hh₁ hh₂, ?_⟩
        change (a : GL (Fin 2) F) * b = _
        rw [ha, hb, mul_assoc s₁, ← mul_assoc h₁, ← posCongrScalar_comm 𝔫 hs₂ h₁,
          mul_assoc s₂, ← mul_assoc s₁]
      inv_mem' := by
        rintro a ⟨s, hs, h, hh, ha⟩
        refine ⟨s⁻¹, inv_mem hs, h⁻¹, inv_mem hh, ?_⟩
        change (a : GL (Fin 2) F)⁻¹ = _
        rw [ha, mul_inv_rev, ← posCongrScalar_comm 𝔫 (inv_mem hs) h⁻¹] }
  constructor
  · intro hγ
    exact (sup_le (fun x hx ↦ ⟨x, hx, 1, one_mem _, (mul_one _).symm⟩)
      (fun x hx ↦ ⟨1, one_mem _, x, hx, (one_mul _).symm⟩) : orbitPreCoreSubgroup P 𝔫 c₀ H ≤ M) hγ
  · rintro ⟨s, hs, h, hh, hEq⟩
    have hH_dia : h ∈ diamondOrbitSubgroup P 𝔫 c₀ := by
      have : h = s⁻¹ * γ := by rw [hEq, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem (posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs)) γ.2
    have hsub : γ = ⟨s, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs⟩ * ⟨h, hH_dia⟩ :=
      Subtype.ext hEq
    rw [hsub]
    exact mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right hh)

theorem orbitCoreSubgroup_conj_decomp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F))
    {γ : diamondOrbitSubgroup P 𝔫 c₀} (hγ : γ ∈ orbitCoreSubgroup P 𝔫 c₀ H)
    (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    ∃ s ∈ posCongrScalarSubgroup 𝔫, ∃ γ_q ∈ H (orbitClass 𝔫 c₀ q),
      orbitRep P 𝔫 c₀ q * (γ : GL (Fin 2) F) * (orbitRep P 𝔫 c₀ q)⁻¹ = s * γ_q := by
  obtain ⟨s, hs, h, hh, hEq⟩ :=
    (mem_orbitPreCoreSubgroup_iff P 𝔫 c₀ H γ).mp (Subgroup.normalCore_le _ hγ)
  have hq := (Subgroup.mem_iInf.mp hh) q
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hq
  refine ⟨s, hs, orbitRep P 𝔫 c₀ q * h * (orbitRep P 𝔫 c₀ q)⁻¹, hq, ?_⟩
  rw [hEq, ← mul_assoc, ← posCongrScalar_comm 𝔫 hs (orbitRep P 𝔫 c₀ q), mul_assoc, mul_assoc,
    ← mul_assoc (orbitRep P 𝔫 c₀ q)]

theorem finiteIndex_orbitCoreSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)}
    (hH_le : ∀ c, H c ≤ Gamma P 𝔫 c)
    (hH_fin : ∀ c, ((H c).subgroupOf (Gamma P 𝔫 c)).FiniteIndex) :
    (orbitCoreSubgroup P 𝔫 c₀ H).FiniteIndex := by
  have : Finite (NarrowRayClassGroup 𝔫) := finite_rayClassGroup (narrowRayModulus 𝔫)
  have : Finite (diamondStab 𝔫) := Subtype.finite
  have : (diamondOrbitProj P 𝔫 c₀).ker.FiniteIndex := Subgroup.finiteIndex_ker _
  have : ((orbitGammaInf P 𝔫 c₀ H).subgroupOf (Gamma P 𝔫 c₀)).FiniteIndex :=
    finiteIndex_orbitGammaInf P 𝔫 c₀ hH_fin
  have : Finite (Gamma P 𝔫 c₀ ⧸ (orbitGammaInf P 𝔫 c₀ H).subgroupOf (Gamma P 𝔫 c₀)) :=
    Subgroup.finite_quotient_of_finiteIndex
  let K := (diamondOrbitProj P 𝔫 c₀).ker
  let P_K := (orbitPreCoreSubgroup P 𝔫 c₀ H).subgroupOf K
  let f : Gamma P 𝔫 c₀ → K ⧸ P_K := fun g ↦
    QuotientGroup.mk ⟨⟨g.1, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ g.2⟩,
      (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ _).mpr ⟨1, one_mem _, g.1, g.2, (one_mul _).symm⟩⟩
  let S := (orbitGammaInf P 𝔫 c₀ H).subgroupOf (Gamma P 𝔫 c₀)
  have hf_lift : ∀ a b : Gamma P 𝔫 c₀, (QuotientGroup.leftRel S).r a b → f a = f b := fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab
    refine QuotientGroup.eq.mpr ?_
    change (⟨a.1, _⟩⁻¹ * ⟨b.1, _⟩ : diamondOrbitSubgroup P 𝔫 c₀) ∈ orbitPreCoreSubgroup P 𝔫 c₀ H
    exact Subgroup.mem_sup_right (by simpa [S, Subgroup.mem_subgroupOf] using hab)
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨s, hs, g, hg, hEq⟩ := (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ x).mp hx
    refine ⟨⟨g, hg⟩, QuotientGroup.eq.mpr ?_⟩
    change (⟨g, _⟩⁻¹ * x : diamondOrbitSubgroup P 𝔫 c₀) ∈ orbitPreCoreSubgroup P 𝔫 c₀ H
    refine Subgroup.mem_sup_left ?_
    change g⁻¹ * (x : GL (Fin 2) F) ∈ posCongrScalarSubgroup 𝔫
    rw [hEq, posCongrScalar_comm 𝔫 hs g, inv_mul_cancel_left]; exact hs
  have : Finite (K ⧸ P_K) :=
    Finite.of_surjective (Quotient.lift (s := QuotientGroup.leftRel S) f hf_lift) fun q ↦ by
      obtain ⟨g, rfl⟩ := hf_surj q; exact ⟨QuotientGroup.mk g, rfl⟩
  have hPK_idx : P_K.index ≠ 0 := by
    rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'
  have hP_le_K : orbitPreCoreSubgroup P 𝔫 c₀ H ≤ K :=
    sup_le (fun γ hγ ↦ (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ).mpr
        ⟨γ, hγ, 1, one_mem _, (mul_one _).symm⟩)
      (fun γ hγ ↦ (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ).mpr
        ⟨1, one_mem _, γ, orbitGammaInf_le_Gamma P 𝔫 c₀ hH_le hγ, (one_mul _).symm⟩)
  have : (orbitPreCoreSubgroup P 𝔫 c₀ H).FiniteIndex := ⟨by
    have hmul := Subgroup.relIndex_mul_index hP_le_K
    have hrel : (orbitPreCoreSubgroup P 𝔫 c₀ H).relIndex K = P_K.index := rfl
    rw [← hmul, hrel]
    exact mul_ne_zero hPK_idx Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.finiteIndex_normalCore _

/-- Finite quotient group `G₀ := Γ_dia(c₀) ⧸ orbitCoreSubgroup P 𝔫 c₀ H` surjecting onto
`diamondStab 𝔫`. -/
def orbitQuotProj (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)} (hH_le : ∀ c, H c ≤ Gamma P 𝔫 c) :
    (diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCoreSubgroup P 𝔫 c₀ H) →* diamondStab 𝔫 :=
  QuotientGroup.lift (orbitCoreSubgroup P 𝔫 c₀ H) (diamondOrbitProj P 𝔫 c₀)
    (orbitCoreSubgroup_le_ker P 𝔫 c₀ hH_le)

theorem orbitQuotProj_surjective (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)}
    (hH_le : ∀ c, H c ≤ Gamma P 𝔫 c) :
    Function.Surjective (orbitQuotProj P 𝔫 c₀ hH_le) := fun d ↦ by
  obtain ⟨γ, rfl⟩ := diamondOrbitProj_surjective P 𝔫 c₀ d
  exact ⟨QuotientGroup.mk γ, rfl⟩

end OrbitCoreGroup

end Lib.HilbertModularForms.Silliman.ConstTerm
