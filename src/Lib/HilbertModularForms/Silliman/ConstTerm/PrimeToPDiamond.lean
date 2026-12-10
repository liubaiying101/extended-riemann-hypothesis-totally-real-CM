module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitCoreGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma

/-!
# Prime-to-`p` Diamond Representatives in `OrbitG0` and `orbitRep`

Even when `p ∤ 𝔫` or `p` splits in `F` with a factor `𝔭 ∤ 𝔫`, every element of `NarrowRayClassGroup 𝔫`
admits a representative prime to both `𝔫` and all primes above `p` (via surjectivity of
`classMap : NarrowRayClassGroup (𝔫 * natIdeal F p) ↠ NarrowRayClassGroup 𝔫`).

Since `posCongrScalarSubgroup 𝔫` is central in `GL₂(F)` and contained in `orbitCoreSubgroup`,
multiplying any `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` or `orbitRep P 𝔫 c₀ q` by an appropriate scalar
`s ∈ posCongrScalarSubgroup 𝔫`:
1. preserves the Möbius action on `ℍ^F` identically (`(s * γ) • τ = γ • τ`),
2. preserves the coset in `diamondOrbitSubgroup P 𝔫 c₀ ⧸ orbitCoreSubgroup P 𝔫 c₀ H`, and
3. ensures the associated diamond ideal `𝔟` is prime to both `𝔫` and all primes above `p`, so every
   corresponding diamond isogeny has degree coprime to `p` (étale over `O_unr`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section PrimeToPDiamond

variable {F : Type} [Field F] [NumberField F]

/-- Auxiliary modulus `𝔫 * (p)` capturing coprimality to both `𝔫` and all primes above `p`. -/
abbrev levelMulPrime (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  𝔫 * natIdeal F (Fact.out : p.Prime).ne_zero

/-- Modulus divisibility `narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔫 * (p))`. -/
theorem narrowRayModulus_dvd_levelMulPrime (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    narrowRayModulus 𝔫 ∣ narrowRayModulus (levelMulPrime (F := F) p 𝔫) := by
  rw [Modulus.dvd_iff, narrowRayModulus_finitePart, narrowRayModulus_finitePart]
  exact ⟨dvd_mul_right 𝔫.1 _, Finset.Subset.refl _⟩

/-- Every narrow ray class modulo `𝔫` is represented by a fractional ideal prime to both `𝔫` and
all primes above `p`. -/
theorem exists_primeToP_ideal_in_rayClass (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) :
    ∃ 𝔟 : idealsPrimeTo (narrowRayModulus (levelMulPrime (F := F) p 𝔫)),
      rayClassMk (narrowRayModulus 𝔫)
        (idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟) = d := by
  obtain ⟨d', hd'⟩ := classMap_surjective (narrowRayModulus_dvd_levelMulPrime (F := F) p 𝔫) d
  obtain ⟨𝔟, rfl⟩ := rayClassMk_surjective (narrowRayModulus (levelMulPrime (F := F) p 𝔫)) d'
  refine ⟨𝔟, ?_⟩
  rw [← hd', classMap_rayClassMk]

/-- Scalar matrices in `posCongrScalarSubgroup 𝔫` act trivially on `ℍ^F`. -/
theorem posCongrScalar_smul_eq [NumberField.IsTotallyReal F] (𝔫 : (Ideal (𝓞 F))⁰)
    {s : GL (Fin 2) F} (hs : s ∈ posCongrScalarSubgroup 𝔫) (τ : HilbertHalfSpace F) :
    s • τ = τ := by
  rcases hs with ⟨a, rfl⟩
  have hpos : Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) ∈ GL2Plus F := by
    have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)).det : F) =
        ((a : Fˣ) : F) ^ 2 := by
      simp [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [mem_GL2Plus_iff, hdet, NumberField.isTotallyPositive_iff]; intro w _; simp [sq]
  funext w
  apply UpperHalfPlane.ext
  rw [smul_apply]
  change ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)) • τ w : UpperHalfPlane) : ℂ) =
    (τ w : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hpos w)]
  have ha0 : (realEmb w (a : Fˣ) : ℂ) ≠ 0 := by
    exact_mod_cast (map_ne_zero (realEmb w)).mpr (Units.ne_zero (a : Fˣ))
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.scalar, ha0]

/-- `posCongrScalarSubgroup 𝔫` is contained in `orbitCoreSubgroup P 𝔫 c₀ H` (since scalars are
central in `GL₂(F)`). -/
theorem posCongrScalarSubgroup_le_orbitCoreSubgroup (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F)) :
    (posCongrScalarSubgroup 𝔫).subgroupOf (diamondOrbitSubgroup P 𝔫 c₀) ≤
      orbitCoreSubgroup P 𝔫 c₀ H := by
  let N := (posCongrScalarSubgroup 𝔫).subgroupOf (diamondOrbitSubgroup P 𝔫 c₀)
  have hN_norm : N.Normal := ⟨fun s hs g ↦ by
    rcases hs with ⟨a, ha⟩
    have hs_eq : (s : GL (Fin 2) F) = Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) := ha.symm
    have hc : (g : GL (Fin 2) F) * (s : GL (Fin 2) F) = (s : GL (Fin 2) F) * g := by
      rw [hs_eq]
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hcomm : (g : GL (Fin 2) F) * (s : GL (Fin 2) F) * (g : GL (Fin 2) F)⁻¹ = s := by
      rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    have heq : g * s * g⁻¹ = s := Subtype.ext hcomm
    rw [heq]; exact ⟨a, ha⟩⟩
  exact Subgroup.normal_le_normalCore.mpr (fun s hs ↦ Subgroup.mem_sup_left hs)

/-- Helper: multiplying by `scalar(a)` (`a ∈ congruenceSubgroup 𝔫`) multiplies `diamondOrbitIdeal`
by `rayHom (narrowRayModulus 𝔫) a⁻¹`. -/
lemma diamondOrbitIdeal_posCongrScalar (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : congruenceSubgroup (narrowRayModulus 𝔫)) :
    let s : diamondOrbitSubgroup P 𝔫 c₀ :=
      ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ),
        posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ ⟨a, rfl⟩⟩
    diamondOrbitIdeal P 𝔫 c₀ s = rayHom (narrowRayModulus 𝔫) a⁻¹ := by
  intro s
  let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  have hdiag : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ))⁻¹ =
      scalarGL a_ad⁻¹ := by
    rw [map_inv, map_inv]; congr 1
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagEmb, scalarGL, a_ad, unitEmbedding, Matrix.GeneralLinearGroup.scalar]
  refine diamondOrbitIdeal_eq s (scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a) ?_
  change componentRep P c₀ * scalarGL (primeToIdele 𝔫 (rayHom _ a⁻¹)) =
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ))⁻¹ * componentRep P c₀ *
      scalarGL (a_ad * primeToIdele 𝔫 (rayHom _ a⁻¹))
  rw [hdiag, ← scalarGL_comm, mul_assoc, ← map_mul, inv_mul_cancel_left]

/-- **Prime-to-`p` Diamond Orbit Representative:** every `γ : diamondOrbitSubgroup P 𝔫 c₀` can be
multiplied by a central scalar `s ∈ posCongrScalarSubgroup 𝔫` (preserving the `ℍ^F` Möbius action
and the coset modulo `orbitCoreSubgroup`) so that its associated diamond ideal is prime to both
`𝔫` and ALL primes above `p`. -/
theorem exists_primeToP_diamondOrbitRep [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (H : NarrowClassGroup F → Subgroup (GL (Fin 2) F))
    (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    ∃ (s : diamondOrbitSubgroup P 𝔫 c₀)
      (𝔟 : idealsPrimeTo (narrowRayModulus (levelMulPrime (F := F) p 𝔫))),
      (s : GL (Fin 2) F) ∈ posCongrScalarSubgroup 𝔫 ∧
      s ∈ orbitCoreSubgroup P 𝔫 c₀ H ∧
      (∀ τ : HilbertHalfSpace F, ((s * γ : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F) • τ =
        (γ : GL (Fin 2) F) • τ) ∧
      QuotientGroup.mk (s := orbitCoreSubgroup P 𝔫 c₀ H) (s * γ) =
        QuotientGroup.mk (s := orbitCoreSubgroup P 𝔫 c₀ H) γ ∧
      diamondOrbitIdeal P 𝔫 c₀ (s * γ) =
        idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟 := by
  let 𝔞 := diamondOrbitIdeal P 𝔫 c₀ γ
  obtain ⟨𝔟, h𝔟⟩ := exists_primeToP_ideal_in_rayClass (F := F) p 𝔫
    (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  let 𝔟' : idealsPrimeTo (narrowRayModulus 𝔫) :=
    idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟
  have hray : 𝔟' * 𝔞⁻¹ ∈ ray (narrowRayModulus 𝔫) := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_inv, h𝔟, mul_inv_cancel]
  obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray
  let a : congruenceSubgroup (narrowRayModulus 𝔫) :=
    ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
  let s_gl : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  have hs_mem : s_gl ∈ posCongrScalarSubgroup 𝔫 := ⟨a, rfl⟩
  let s : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨s_gl, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs_mem⟩
  have hs_core : s ∈ orbitCoreSubgroup P 𝔫 c₀ H :=
    posCongrScalarSubgroup_le_orbitCoreSubgroup P 𝔫 c₀ H hs_mem
  have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = 𝔟' * 𝔞⁻¹ := by
    apply Subtype.ext; apply Units.ext; simpa [a] using hxI
  refine ⟨s, 𝔟, hs_mem, hs_core, fun τ ↦ ?_, ?_, ?_⟩
  · change (s_gl * (γ : GL (Fin 2) F)) • τ = (γ : GL (Fin 2) F) • τ
    rw [mul_smul, posCongrScalar_smul_eq 𝔫 hs_mem]
  · rw [QuotientGroup.eq]
    have : (s * γ)⁻¹ * γ = γ⁻¹ * s⁻¹ * γ := by group
    rw [this]
    have hnorm := (orbitCoreSubgroup_normal P 𝔫 c₀ H).conj_mem _ (inv_mem hs_core) γ⁻¹
    simpa [inv_inv] using hnorm
  · rw [map_mul, diamondOrbitIdeal_posCongrScalar P 𝔫 c₀ a, ha_id, inv_mul_cancel_right]

/-- **Prime-to-`p` `orbitRep` Variant:** for every coset `q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫`,
there exists a matrix `ρ' ∈ GL₂⁺(F)` differing from `orbitRep P 𝔫 c₀ q` by a central scalar
`s ∈ posCongrScalarSubgroup 𝔫` (hence acting identically on `ℍ^F` and on conjugation) whose
associated diamond ideal `𝔟` is prime to both `𝔫` and ALL primes above `p`. -/
theorem exists_primeToP_orbitRep [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (q : NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫) :
    ∃ (ρ' : GL (Fin 2) F) (𝔟 : idealsPrimeTo (narrowRayModulus (levelMulPrime (F := F) p 𝔫)))
      (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      ρ' ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
      (∀ τ : HilbertHalfSpace F, ρ' • τ = orbitRep P 𝔫 c₀ q • τ) ∧
      (∀ γ : GL (Fin 2) F, ρ' * γ * ρ'⁻¹ = orbitRep P 𝔫 c₀ q * γ * (orbitRep P 𝔫 c₀ q)⁻¹) ∧
      QuotientGroup.mk (s := diamondStab 𝔫)
        (rayClassMk (narrowRayModulus 𝔫)
          (idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟)) = q ∧
      componentRep P c₀ *
          scalarGL (primeToIdele 𝔫
            (idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟)) =
        diagEmb ρ'⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u := by
  obtain ⟨hρ, 𝔞, u₀, hu₀, hq, heq⟩ := orbitRep_spec P 𝔫 c₀ q
  obtain ⟨𝔟, h𝔟⟩ := exists_primeToP_ideal_in_rayClass (F := F) p 𝔫
    (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  let 𝔟' : idealsPrimeTo (narrowRayModulus 𝔫) :=
    idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_levelMulPrime p 𝔫)) 𝔟
  have hray : 𝔟' * 𝔞⁻¹ ∈ ray (narrowRayModulus 𝔫) := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_inv, h𝔟, mul_inv_cancel]
  obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray
  let a : congruenceSubgroup (narrowRayModulus 𝔫) :=
    ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
  let s_gl : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  have hs_mem : s_gl ∈ posCongrScalarSubgroup 𝔫 := ⟨a, rfl⟩
  have hs_pos : s_gl ∈ GL2Plus F :=
    (posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs_mem).1
  let ρ' : GL (Fin 2) F := s_gl * orbitRep P 𝔫 c₀ q
  have hcomm_s (g : GL (Fin 2) F) : s_gl * g = g * s_gl := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [s_gl, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = 𝔟' * 𝔞⁻¹ := by
    apply Subtype.ext; apply Units.ext; simpa [a] using hxI
  let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  let err : 𝔸ᶠ[𝓞 F, F]ˣ :=
    (primeToIdele 𝔫 𝔟')⁻¹ * (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  have herr_K1 : scalarGL err⁻¹ ∈ K1 𝔫 := by
    refine scalarGL_mem_K1_of_idele_one 𝔫 ?_ fun v hv ↦ ?_
    · rw [map_inv, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele,
        toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, ha_id]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_comm 𝔟'.1 (𝔞.1)⁻¹, ← mul_assoc 𝔞.1, mul_inv_cancel, one_mul,
        inv_mul_cancel, inv_one]
    · rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
        Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 𝔟' hv,
        primeToIdele_apply_eq_one 𝔫 𝔞 hv,
        primeToIdele_apply_eq_one 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) hv]
      simp
  let u_s : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  have hu_s : u_s ∈ K1 𝔫 := scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a
  refine ⟨ρ', 𝔟, u₀ * u_s * scalarGL err⁻¹, mul_mem hs_pos hρ,
    mul_mem (mul_mem hu₀ hu_s) herr_K1, fun τ ↦ ?_, fun γ ↦ ?_,
    (congrArg (QuotientGroup.mk (s := diamondStab 𝔫)) h𝔟).trans hq, ?_⟩
  · change (s_gl * orbitRep P 𝔫 c₀ q) • τ = _
    rw [mul_smul, posCongrScalar_smul_eq 𝔫 hs_mem]
  · simp only [ρ', mul_inv_rev]
    rw [mul_assoc s_gl, hcomm_s (orbitRep P 𝔫 c₀ q * γ), mul_assoc, ← mul_assoc s_gl,
      hcomm_s (orbitRep P 𝔫 c₀ q)⁻¹, mul_assoc (orbitRep P 𝔫 c₀ q)⁻¹, mul_inv_cancel, mul_one,
      mul_assoc]
  · have hdiag_s : diagEmb s_gl⁻¹ = scalarGL a_ad⁻¹ := by
      rw [map_inv, map_inv]; congr 1
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [s_gl, diagEmb, scalarGL, a_ad, unitEmbedding, Matrix.GeneralLinearGroup.scalar]
    have hprod : scalarGL (primeToIdele 𝔫 𝔟') =
        scalarGL (primeToIdele 𝔫 𝔞) * scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) *
          scalarGL err⁻¹ := by
      rw [← map_mul, ← map_mul]; congr 1
      dsimp only [err]; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    have hdiag_ρ' : diagEmb ρ'⁻¹ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * scalarGL a_ad⁻¹ := by
      rw [show ρ'⁻¹ = (orbitRep P 𝔫 c₀ q)⁻¹ * s_gl⁻¹ from mul_inv_rev _ _, map_mul, hdiag_s]
    calc componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔟')
        = (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)) *
            scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by
          rw [hprod]; simp only [mul_assoc]
      _ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u₀ *
            scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by
          rw [heq]
      _ = diagEmb (orbitRep P 𝔫 c₀ q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u₀ *
            (scalarGL a_ad⁻¹ * u_s) * scalarGL err⁻¹ := by
          congr 2; dsimp only [u_s]; rw [← map_mul, inv_mul_cancel_left]
      _ = diagEmb ρ'⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * (u₀ * u_s * scalarGL err⁻¹) := by
          rw [hdiag_ρ']; simp only [mul_assoc]
          rw [← mul_assoc u₀ (scalarGL a_ad⁻¹), scalarGL_comm a_ad⁻¹ u₀, mul_assoc,
            ← mul_assoc (componentRep P (orbitClass 𝔫 c₀ q)) (scalarGL a_ad⁻¹),
            scalarGL_comm a_ad⁻¹ (componentRep P (orbitClass 𝔫 c₀ q)), mul_assoc]

end PrimeToPDiamond

end Lib.HilbertModularForms.Silliman.ConstTerm
