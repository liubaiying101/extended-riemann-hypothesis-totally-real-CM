module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
public import Lib.HilbertModularForms.Analytic.Forms
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Local base-change definitions, convolution powers, and norm-character cusp forms

Defines `commensIndex`, `maxCompactSubgroup`, `adeleEvalRingHom`, `resBorel`, `resRamSubgroup`,
`localIwahori`, `localRamBaseSubgroup`, `quadRamBaseSubgroup`, `localQuadChar`, `localQuadCharVal`,
`localSphericalUnit`, `localSphericalHeckeT`, `localConv`, `localConvPow`, `localConvNorm`,
`localInertBaseFn` (with exact `(v.q : ℂ)` scalar factor), `localRamUnitFn`, `localRamHeckeTFn`,
`localRamHeckeTPow`, `localKAvg`, `CuspFormsNormChar`, and `cuspFormsChar_le_cuspFormsNormChar`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Rational Haar volume ratio `μ(A) / μ(B)` for commensurable subgroups `A, B ≤ G`. -/
def commensIndex {G : Type*} [Group G] (A B : Subgroup G) : ℂ :=
  (Nat.card (A ⧸ (A ⊓ B).subgroupOf A) : ℂ) / (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ)

/-- Unique maximal compact subgroup of a commutative local torus `Z ≤ G`. -/
def maxCompactSubgroup {G : Type*} [Group G] [TopologicalSpace G] (Z : Subgroup G) : Subgroup G :=
  ⨆ (U : Subgroup G) (_ : U ≤ Z) (_ : IsCompact (U : Set G)), U

/-- Evaluation ring homomorphism `New.𝔸f F →+* New.LocField v` at a finite place `v`. -/
def adeleEvalRingHom {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    New.𝔸f K →+* New.LocField v where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Upper-triangular Borel subgroup of `GL₂(k)` over a field `k`. -/
def resBorel (k : Type*) [Field k] : Subgroup (GL (Fin 2) k) where
  carrier := {M | M.1 1 0 = 0}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    have hA' : A.1 1 0 = 0 := hA; have hB' : B.1 1 0 = 0 := hB
    change (A * B).1 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA', hB']
  inv_mem' {A} hA := by
    have hA' : A.1 1 0 = 0 := hA
    have h10 : (A⁻¹).1 1 0 * A.1 0 0 + (A⁻¹).1 1 1 * A.1 1 0 = 0 := by
      have h := congr_fun (congr_fun (Units.inv_mul A) 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have h00 : A.1 0 0 ≠ 0 := fun h0 ↦ by
      have hd : A.1.det = 0 := by simp [Matrix.det_fin_two, h0, hA']
      exact A.det.ne_zero hd
    rw [hA', mul_zero, add_zero] at h10
    exact (mul_eq_zero.mp h10).resolve_right h00

/-- Subgroup of `resBorel k` whose diagonal entries are squares in `kˣ`. -/
def resRamSubgroup (k : Type*) [Field k] : Subgroup (GL (Fin 2) k) where
  carrier := {M | M ∈ resBorel k ∧ (∃ u : kˣ, M.1 0 0 = u.1 ^ 2) ∧ (∃ u : kˣ, M.1 1 1 = u.1 ^ 2)}
  one_mem' := ⟨(resBorel k).one_mem, ⟨1, by simp⟩, ⟨1, by simp⟩⟩
  mul_mem' {A B} hA hB := by
    have hA10 : A.1 1 0 = 0 := hA.1; have hB10 : B.1 1 0 = 0 := hB.1
    refine ⟨(resBorel k).mul_mem hA.1 hB.1, ?_, ?_⟩
    · obtain ⟨u₁, hu₁⟩ := hA.2.1; obtain ⟨u₂, hu₂⟩ := hB.2.1
      exact ⟨u₁ * u₂, by simp [Matrix.mul_apply, Fin.sum_univ_two, hB10, hu₁, hu₂, mul_pow]⟩
    · obtain ⟨u₁, hu₁⟩ := hA.2.2; obtain ⟨u₂, hu₂⟩ := hB.2.2
      exact ⟨u₁ * u₂, by simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hu₁, hu₂, mul_pow]⟩
  inv_mem' {A} hA := by
    have hA10 : A.1 1 0 = 0 := hA.1
    have hinv := (resBorel k).inv_mem hA.1
    have hinv10 : (A⁻¹).1 1 0 = 0 := hinv
    refine ⟨hinv, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hA.2.1; refine ⟨u⁻¹, ?_⟩
      have h00 : (A⁻¹).1 0 0 * A.1 0 0 + (A⁻¹).1 0 1 * A.1 1 0 = 1 := by
        have h := congr_fun (congr_fun (Units.inv_mul A) 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      rw [hA10, mul_zero, add_zero, hu] at h00
      calc (A⁻¹).1 0 0 = (A⁻¹).1 0 0 * u.1 ^ 2 * (u⁻¹.1) ^ 2 := by rw [mul_assoc, ← mul_pow]; simp
        _ = (u⁻¹.1) ^ 2 := by rw [h00, one_mul]
    · obtain ⟨u, hu⟩ := hA.2.2; refine ⟨u⁻¹, ?_⟩
      have h11 : (A⁻¹).1 1 0 * A.1 0 1 + (A⁻¹).1 1 1 * A.1 1 1 = 1 := by
        have h := congr_fun (congr_fun (Units.inv_mul A) 1) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      rw [hinv10, zero_mul, zero_add, hu] at h11
      calc (A⁻¹).1 1 1 = (A⁻¹).1 1 1 * u.1 ^ 2 * (u⁻¹.1) ^ 2 := by rw [mul_assoc, ← mul_pow]; simp
        _ = (u⁻¹.1) ^ 2 := by rw [h11, one_mul]

/-- Local Iwahori subgroup `Γ₀(v) ≤ GL₂(𝓞_v)` and tamely ramified base subgroup `K_ram,v ≤ Γ₀(v)`. -/
def localIwahori {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    Subgroup (GL (Fin 2) (New.LocField v)) :=
  ((resBorel (New.ResField v)).comap
    (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v)))).map
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)))

def localRamBaseSubgroup {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    Subgroup (GL (Fin 2) (New.LocField v)) :=
  ((resRamSubgroup (New.ResField v)).comap
    (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v)))).map
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)))

/-- Global open compact subgroup `K₁(𝔫) ∩ ∏_{v ram in F(√d)/F} K_ram,v` of `GL₂(𝔸_F^f)`. -/
def quadRamBaseSubgroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) (New.𝔸f F)) :=
  K1 𝔫 ⊓ ⨅ (v : New.FinPlace F)
    (_ : ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.asIdeal.ramificationIdx (𝓞 F) = 2),
    (localRamBaseSubgroup v).comap (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v))

/-- Local quadratic norm-residue character `η_v : (New.LocField v)ˣ → {±1}` of `E_w/F_v`. -/
def localQuadChar (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : (New.LocField (w.below F))ˣ) : ℂ :=
  if ∃ y : (New.LocField w)ˣ,
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom x =
        y * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom y
  then 1 else -1

def localQuadCharVal (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField (w.below F)) : ℂ :=
  if h : x = 0 then 0 else localQuadChar F d w hwσ (Units.mk0 x h)

/-- Local spherical indicator `1_{GL₂(𝓞_w)}` and Hecke `T_w`. -/
def localSphericalUnit {K : Type} [Field K] [NumberField K] (w : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField w)) : ℂ :=
  if g ∈ New.localIntGL (Fin 2) w then 1 else 0

def localSphericalHeckeT {K : Type} [Field K] [NumberField K] (w : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField w)) : ℂ :=
  let d_w : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer w : New.LocField w), 1])
      (by simp [Matrix.det_diagonal])
  if g ∈ DoubleCoset.doubleCoset d_w (New.localIntGL (Fin 2) w) (New.localIntGL (Fin 2) w)
  then 1 else 0

/-- Local convolution over `GL₂(F_v) ⧸ U` and `n`-fold convolution power. -/
def localConv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  ∑' r : GL (Fin 2) (New.LocField v) ⧸ U, φ₁ r.out * φ₂ (r.out⁻¹ * g)

def localConvPow {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ : GL (Fin 2) (New.LocField v) → ℂ) : ℕ → GL (Fin 2) (New.LocField v) → ℂ
  | 0 => fun g ↦ if g ∈ U then 1 else 0
  | n + 1 => localConv v U φ (localConvPow v U φ n)

/-- Haar-normalized local convolution at `U ≤ GL₂(𝓞_v)` (divided by `[GL₂(𝓞_v) : U]`). -/
def localConvNorm {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  ((Nat.card (New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v)) : ℂ))⁻¹ *
    localConv v U φ₁ φ₂ g

/-- Exact inert Shintani base function `T_v ⋆ T_v - 2 q_v S_v`. -/
def localInertBaseFn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  let s_v : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) (localSphericalHeckeT v) g -
    2 * (v.q : ℂ) *
      (if g ∈ DoubleCoset.doubleCoset s_v (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v)
       then 1 else 0)

def localRamUnitFn (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (g : GL (Fin 2) (New.LocField (w.below F))) : ℂ :=
  let v := w.below F
  (if g ∈ New.localIntGL (Fin 2) v then 1 + localQuadChar F d w hwσ g.det else 0) +
  (if g ∈ localIwahori v then ((v.q : ℂ) + 1) * localQuadCharVal F d w hwσ (g.1 0 0) else 0)

def localRamHeckeTFn (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (g : GL (Fin 2) (New.LocField (w.below F))) : ℂ :=
  let v := w.below F
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  (if g ∈ DoubleCoset.doubleCoset d₁ (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v) then
    1 + localQuadChar F d w hwσ g.det else 0) +
  (if g ∈ DoubleCoset.doubleCoset d₂ (localIwahori v) (localIwahori v) then
    ((v.q : ℂ) + 1) * localQuadCharVal F d w hwσ (g.1 0 0) else 0) +
  (if g ∈ DoubleCoset.doubleCoset d₁ (localIwahori v) (localIwahori v) then
    ((v.q : ℂ) + 1) * localQuadCharVal F d w hwσ ((g.det : New.LocField v) / g.1 1 1) else 0)

/-- `n`-fold ramified Hecke base function matching `(T_w)^{⋆ n}` at a tamely ramified place `w`. -/
def localRamHeckeTPow (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ℕ → GL (Fin 2) (New.LocField (w.below F)) → ℂ
  | 0 => localRamUnitFn F d w hwσ
  | n + 1 => localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
      (localRamHeckeTFn F d w hwσ) (localRamHeckeTPow d w hwσ n)

/-- `K_v`-conjugation average of a `U`-bi-invariant function (`U ≤ GL₂(𝓞_v)`). -/
def localKAvg {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v))) (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  ((Nat.card (New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v)) : ℂ))⁻¹ *
    ∑' k : New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v),
      φ ((k.out : GL (Fin 2) (New.LocField v))⁻¹ * g * k.out)

/-- Subspace of `CuspForms k (quadRamBaseSubgroup F d 𝔫)` transforming by `ψ` on the norm
subgroup `im(quadNormRayClassMap F d 𝔫)` (containing `CuspFormsChar k 𝔫 ψ`). -/
def CuspFormsNormChar [NumberField.IsTotallyReal F] (d : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : Submodule ℂ (AdelicFn F) :=
  CuspForms k (quadRamBaseSubgroup F d 𝔫) ⊓
    ⨅ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (_ : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ Set.range (quadNormRayClassMap F d 𝔫)),
      LinearMap.ker (diamond 𝔫 𝔞 - (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • LinearMap.id)

/-- `CuspFormsChar k 𝔫 ψ` embeds into `CuspFormsNormChar F d k 𝔫 ψ`. -/
theorem cuspFormsChar_le_cuspFormsNormChar [NumberField.IsTotallyReal F] (d : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    CuspFormsChar k 𝔫 ψ ≤ CuspFormsNormChar F d k 𝔫 ψ := by
  intro f hf
  have hC : f ∈ CuspForms k (K1 𝔫) := CuspFormsChar_le_CuspForms k 𝔫 ψ hf
  refine ⟨⟨⟨⟨⟨hC.1.1.1.1, mem_invariantSubmodule_iff.mpr fun u hu z g ↦
      mem_invariantSubmodule_iff.mp hC.1.1.1.2 u hu.1 z g⟩, hC.1.1.2⟩, hC.1.2⟩, hC.2⟩, ?_⟩
  change f ∈ ⨅ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (_ : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ Set.range (quadNormRayClassMap F d 𝔫)),
    LinearMap.ker (diamond 𝔫 𝔞 - (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • LinearMap.id)
  simp only [Submodule.mem_iInf]
  intro 𝔞 _
  exact (Submodule.mem_iInf _).mp hf.1.2 𝔞

end Lib.HilbertGalois
