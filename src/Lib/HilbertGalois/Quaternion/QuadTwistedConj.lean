module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twisted conjugacy classes, double-coset stabilizers, and general-level elliptic orbital terms

Defines `quadTwistedConjSetoid` (modulo `gl2CenterUnitsIn (quadExtLevel F d 𝔫)`),
`quadTwistedProjCentralizer`, `quadTwistedEllDoubleCosetSetoid`, `quadTwistedEllStabCard`,
`quadTwistedEllOrbitalTerm`, and the general-level `gl2SubProjCentralizer` /
`gl2SubEllDoubleCosetSetoid` / `gl2SubEllStabCard` used by `QuadTwistedTrace`.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma gl2CenterUnitsIn_comm {K : Type*} [Field K] [NumberField K]
    (𝔫 : (Ideal (𝓞 K))⁰) {z : GL (Fin 2) K} (hz : z ∈ gl2CenterUnitsIn 𝔫) (g : GL (Fin 2) K) :
    g * z = z * g := by
  obtain ⟨⟨a, rfl⟩, _⟩ := hz
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Twisted conjugacy relation on `GL₂(F₀)` modulo `gl2CenterUnitsIn (quadExtLevel F d 𝔫)`:
`γ₁ ~_σ γ₂` iff `∃ g z, g * γ₁ * σ(g)⁻¹ * z = γ₂`. -/
def quadTwistedConjSetoid (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Setoid (GL (Fin 2) (quadExtField F d)) where
  r γ₁ γ₂ := ∃ (g : GL (Fin 2) (quadExtField F d))
    (z : gl2CenterUnitsIn (quadExtLevel F d 𝔫)),
    g * γ₁ * (quadSigmaGL2 F d g)⁻¹ * z.1 = γ₂
  iseqv :=
    ⟨fun γ ↦ ⟨1, 1, by simp⟩,
     fun {γ₁ γ₂} ⟨g, z, h⟩ ↦ ⟨g⁻¹, z⁻¹, by
       rw [← h, map_inv, inv_inv, Subgroup.coe_inv]
       have hz := gl2CenterUnitsIn_comm (quadExtLevel F d 𝔫) z.2 (quadSigmaGL2 F d g)
       calc g⁻¹ * (g * γ₁ * (quadSigmaGL2 F d g)⁻¹ * z.1) * quadSigmaGL2 F d g * z.1⁻¹
           = g⁻¹ * (g * γ₁ * (quadSigmaGL2 F d g)⁻¹) * (z.1 * quadSigmaGL2 F d g) * z.1⁻¹ := by group
         _ = g⁻¹ * (g * γ₁ * (quadSigmaGL2 F d g)⁻¹) * (quadSigmaGL2 F d g * z.1) * z.1⁻¹ := by rw [← hz]
         _ = γ₁ := by group⟩,
     fun {γ₁ γ₂ γ₃} ⟨g₁, z₁, h₁⟩ ⟨g₂, z₂, h₂⟩ ↦ ⟨g₂ * g₁, z₁ * z₂, by
       rw [← h₂, ← h₁, map_mul, mul_inv_rev, Subgroup.coe_mul]
       have hz := gl2CenterUnitsIn_comm (quadExtLevel F d 𝔫) z₁.2 (quadSigmaGL2 F d g₂)⁻¹
       calc g₂ * g₁ * γ₁ * ((quadSigmaGL2 F d g₁)⁻¹ * (quadSigmaGL2 F d g₂)⁻¹) * (z₁.1 * z₂.1)
           = g₂ * (g₁ * γ₁ * (quadSigmaGL2 F d g₁)⁻¹) * ((quadSigmaGL2 F d g₂)⁻¹ * z₁.1) * z₂.1 := by group
         _ = g₂ * (g₁ * γ₁ * (quadSigmaGL2 F d g₁)⁻¹) * (z₁.1 * (quadSigmaGL2 F d g₂)⁻¹) * z₂.1 := by rw [hz]
         _ = g₂ * (g₁ * γ₁ * (quadSigmaGL2 F d g₁)⁻¹ * z₁.1) * (quadSigmaGL2 F d g₂)⁻¹ * z₂.1 := by group⟩⟩

/-- Twisted projective centralizer `{t ∈ GL₂(F₀) | t γ σ(t)⁻¹ γ⁻¹ ∈ Z_{K₁(𝔫₀)}}`. -/
def quadTwistedProjCentralizer (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) : Subgroup (GL (Fin 2) (quadExtField F d)) where
  carrier := {t | t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)}
  one_mem' := by simp
  mul_mem' {t₁ t₂} h₁ h₂ := by
    show (t₁ * t₂) * γ * (quadSigmaGL2 F d (t₁ * t₂))⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    let z₂ := t₂ * γ * (quadSigmaGL2 F d t₂)⁻¹ * γ⁻¹
    have hcomm1 := gl2CenterUnitsIn_comm (quadExtLevel F d 𝔫) h₂ t₁
    have hcomm2 := gl2CenterUnitsIn_comm (quadExtLevel F d 𝔫) h₂ (γ * (quadSigmaGL2 F d t₁)⁻¹ * γ⁻¹)
    have heq : (t₁ * t₂) * γ * (quadSigmaGL2 F d (t₁ * t₂))⁻¹ * γ⁻¹ =
        z₂ * (t₁ * γ * (quadSigmaGL2 F d t₁)⁻¹ * γ⁻¹) := by
      rw [map_mul, mul_inv_rev]
      calc t₁ * t₂ * γ * ((quadSigmaGL2 F d t₂)⁻¹ * (quadSigmaGL2 F d t₁)⁻¹) * γ⁻¹
          = (t₁ * z₂) * (γ * (quadSigmaGL2 F d t₁)⁻¹ * γ⁻¹) := by simp only [z₂]; group
        _ = (z₂ * t₁) * (γ * (quadSigmaGL2 F d t₁)⁻¹ * γ⁻¹) := by rw [hcomm1]
        _ = z₂ * (t₁ * γ * (quadSigmaGL2 F d t₁)⁻¹ * γ⁻¹) := by group
    rw [heq]
    exact (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).mul_mem h₂ h₁
  inv_mem' {t} ht := by
    show t⁻¹ * γ * (quadSigmaGL2 F d t⁻¹)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)
    let z := t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹
    have hcomm := gl2CenterUnitsIn_comm (quadExtLevel F d 𝔫) ((gl2CenterUnitsIn _).inv_mem ht) t⁻¹
    have heq : t⁻¹ * γ * (quadSigmaGL2 F d t⁻¹)⁻¹ * γ⁻¹ = z⁻¹ := by
      rw [map_inv, inv_inv]
      have hz_inv : z⁻¹ = γ * quadSigmaGL2 F d t * γ⁻¹ * t⁻¹ := by simp only [z]; group
      calc t⁻¹ * γ * quadSigmaGL2 F d t * γ⁻¹
          = t⁻¹ * (γ * quadSigmaGL2 F d t * γ⁻¹ * t⁻¹) * t := by group
        _ = t⁻¹ * z⁻¹ * t := by rw [← hz_inv]
        _ = z⁻¹ * t⁻¹ * t := by rw [show t⁻¹ * z⁻¹ = z⁻¹ * t⁻¹ from hcomm]
        _ = z⁻¹ := by group
    rw [heq]
    exact (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem ht

/-- Double-coset setoid `T_{γ,σ} \ GL₂(𝔸_{F₀}^f) / K₁(𝔫₀)` for twisted elliptic orbital integrals. -/
def quadTwistedEllDoubleCosetSetoid (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) : Setoid (GL (Fin 2) (New.𝔸f (quadExtField F d))) where
  r g₁ g₂ := ∃ (t : quadTwistedProjCentralizer F d 𝔫 γ) (u : K1 (quadExtLevel F d 𝔫)),
    g₂ = diagEmb t.1 * g₁ * u.1
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦
       ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

/-- Finite projective stabilizer cardinality `|S / Z_{K₁(𝔫₀)}|` for a twisted elliptic double coset. -/
def quadTwistedEllStabCard (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (γ : GL (Fin 2) (quadExtField F d)) (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) : ℕ :=
  let S : Subgroup (GL (Fin 2) (quadExtField F d)) :=
    quadTwistedProjCentralizer F d 𝔫 γ ⊓
      ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb
  Nat.card (S ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf S)

/-- Twisted elliptic orbital term for a `σ`-conjugacy class `c` modulo `Z_{K₁(𝔫₀)}`. -/
def quadTwistedEllOrbitalTerm [NumberField.IsTotallyReal F] (d k : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) (φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ)
    (c : Quotient (quadTwistedConjSetoid F d 𝔫)) : ℂ :=
  let γ := c.out
  let δ := quadTwistedNormGL2 F d γ
  if h : ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        h_conj * δ * h_conj⁻¹ ∧
      IsTotallyImaginaryElliptic δ_F then
    let δ_F := Classical.choose h
    (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ_F τ) + ellOrbital1D k (-ellAngle δ_F τ))) *
      ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        ((quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹) *
          φ₀ (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out)
  else 0

/-- Central units of `GL₂(F)` whose finite adelic image lies in an open compact `K ≤ GL₂(𝔸_F^f)`. -/
def gl2CenterUnitsInSub (K : Subgroup (GL (Fin 2) (New.𝔸f F))) : Subgroup (GL (Fin 2) F) where
  carrier := {g | ∃ ε : (𝓞 F)ˣ,
    g = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) ∧
    scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K}
  one_mem' := ⟨1, by simp, by simp [scalarGL]⟩
  mul_mem' := by
    rintro _ _ ⟨ε₁, rfl, h₁⟩ ⟨ε₂, rfl, h₂⟩
    exact ⟨ε₁ * ε₂, by simp [map_mul], by simpa [map_mul] using K.mul_mem h₁ h₂⟩
  inv_mem' := by
    rintro _ ⟨ε, rfl, h⟩
    exact ⟨ε⁻¹, by simp [map_inv], by simpa [map_inv] using K.inv_mem h⟩

instance instNormal_gl2CenterUnitsInSub (K : Subgroup (GL (Fin 2) (New.𝔸f F))) :
    (gl2CenterUnitsInSub F K).Normal where
  conj_mem := by
    rintro _ ⟨ε, rfl, h⟩ g
    have hcomm : g * Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) * g⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) := by
      have hc : g * Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) * g := by
        apply Units.ext; ext i j
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      rw [hc, mul_inv_cancel_right]
    exact ⟨ε, hcomm, h⟩

/-- Projective centralizer `{t ∈ GL₂(F) | t γ t⁻¹ γ⁻¹ ∈ gl2CenterUnitsInSub F K}` at general level `K`. -/
def gl2SubProjCentralizer (K : Subgroup (GL (Fin 2) (New.𝔸f F))) (γ : GL (Fin 2) F) :
    Subgroup (GL (Fin 2) F) where
  carrier := {t | t * γ * t⁻¹ * γ⁻¹ ∈ gl2CenterUnitsInSub F K}
  one_mem' := by simp
  mul_mem' {t₁ t₂} h₁ h₂ := by
    show (t₁ * t₂) * γ * (t₁ * t₂)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsInSub F K
    have heq : (t₁ * t₂) * γ * (t₁ * t₂)⁻¹ * γ⁻¹ =
        (t₁ * (t₂ * γ * t₂⁻¹ * γ⁻¹) * t₁⁻¹) * (t₁ * γ * t₁⁻¹ * γ⁻¹) := by group
    rw [heq]
    exact (gl2CenterUnitsInSub F K).mul_mem ((instNormal_gl2CenterUnitsInSub F K).conj_mem _ h₂ t₁) h₁
  inv_mem' {t} ht := by
    show t⁻¹ * γ * t⁻¹⁻¹ * γ⁻¹ ∈ gl2CenterUnitsInSub F K
    have heq : t⁻¹ * γ * t⁻¹⁻¹ * γ⁻¹ = (t⁻¹ * (t * γ * t⁻¹ * γ⁻¹) * t⁻¹⁻¹)⁻¹ := by group
    rw [heq]
    exact (gl2CenterUnitsInSub F K).inv_mem ((instNormal_gl2CenterUnitsInSub F K).conj_mem _ ht t⁻¹)

/-- Double-coset setoid `T_{γ,K} \ GL₂(𝔸_F^f) / K` and stabilizer cardinality at general level `K`. -/
def gl2SubEllDoubleCosetSetoid (K : Subgroup (GL (Fin 2) (New.𝔸f F))) (γ : GL (Fin 2) F) :
    Setoid (GL (Fin 2) (New.𝔸f F)) where
  r g₁ g₂ := ∃ (t : gl2SubProjCentralizer F K γ) (u : K), g₂ = diagEmb t.1 * g₁ * u.1
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦
       ⟨t₂ * t₁, u₁ * u₂, by rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

def gl2SubEllStabCard (K : Subgroup (GL (Fin 2) (New.𝔸f F))) (γ : GL (Fin 2) F)
    (g : GL (Fin 2) (New.𝔸f F)) : ℕ :=
  let S : Subgroup (GL (Fin 2) F) :=
    gl2SubProjCentralizer F K γ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap diagEmb
  Nat.card (S ⧸ (gl2CenterUnitsInSub F K).subgroupOf S)

end Lib.HilbertGalois
