module

public import Lib.HilbertGalois.Carayol.CarayolQuatRealCoords
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The real norm-one group `∏_τ D_τ¹` acting on weighted coordinates

Left multiplication by a family `h τ ∈ D_τ` acts on `ℝ^{4g}` through the weighted coordinates.
For `h` of reduced norm `1` at every place the action preserves each signed form `quatRealForm D τ`,
and on global elements it is left multiplication in `D`.

* `quatRealNormOne`, `quatRealAct`, `quatRealActLin`.
* `quatRealForm_act`: `quatRealForm D τ (h • y) = nrd (h τ) * quatRealForm D τ y`.
* `quatRealAct_coords`: `quatToReal D γ • coords x = coords (γ * x)`.
* `quatRealAct_mul`, `quatRealAct_one`, `star_mem_quatRealNormOne`, `mul_star_of_mem_quatRealNormOne`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatRealGroup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The real norm-one group `∏_τ D_τ¹`, as a set of families of real quaternions. -/
def quatRealNormOne (D : QuatAlg F) : Set (∀ τ : InfinitePlace F, D.atInfPlace τ) :=
  {h | ∀ τ : InfinitePlace F, quatNrd (h τ) = 1}

/-- Left multiplication by `h` in weighted coordinates. -/
def quatRealAct (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ) (y : quatRealSpace F) :
    quatRealSpace F :=
  quatRealEncode D fun τ ↦ h τ * quatRealDecode D y τ

private lemma quatRealDecode_add (D : QuatAlg F) (y y' : quatRealSpace F) :
    quatRealDecode D (y + y') = quatRealDecode D y + quatRealDecode D y' := by
  calc quatRealDecode D (y + y')
      = quatRealDecode D (quatRealEncode D (quatRealDecode D y) +
          quatRealEncode D (quatRealDecode D y')) := by
        rw [quatRealEncode_decode, quatRealEncode_decode]
    _ = quatRealDecode D (quatRealEncode D (quatRealDecode D y + quatRealDecode D y')) := by
        rw [← quatRealEncode_add]
    _ = quatRealDecode D y + quatRealDecode D y' := quatRealDecode_encode D _

private lemma quatRealDecode_smul (D : QuatAlg F) (c : ℝ) (y : quatRealSpace F) :
    quatRealDecode D (c • y) = c • quatRealDecode D y := by
  calc quatRealDecode D (c • y)
      = quatRealDecode D (c • quatRealEncode D (quatRealDecode D y)) := by
        rw [quatRealEncode_decode]
    _ = quatRealDecode D (quatRealEncode D (c • quatRealDecode D y)) := by
        rw [← quatRealEncode_smul]
    _ = c • quatRealDecode D y := quatRealDecode_encode D _

private lemma quatNrd_star {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    quatNrd (star x) = quatNrd x := by
  simp [quatNrd]

/-- The action is additive in the vector. -/
theorem quatRealAct_add (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ)
    (y y' : quatRealSpace F) : quatRealAct D h (y + y') = quatRealAct D h y + quatRealAct D h y' := by
  simp only [quatRealAct, quatRealDecode_add]
  rw [← quatRealEncode_add]
  congr 1; funext τ; simp [mul_add]

/-- The action is `ℝ`-homogeneous in the vector. -/
theorem quatRealAct_smul (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ) (c : ℝ)
    (y : quatRealSpace F) : quatRealAct D h (c • y) = (RingHom.id ℝ) c • quatRealAct D h y := by
  simp only [quatRealAct, quatRealDecode_smul, RingHom.id_apply]
  rw [← quatRealEncode_smul]
  congr 1; funext τ; simp

/-- Left multiplication by `h` as an `ℝ`-linear map of `ℝ^{4g}`. -/
def quatRealActLin (D : QuatAlg F) (h : ∀ τ : InfinitePlace F, D.atInfPlace τ) :
    quatRealSpace F →ₗ[ℝ] quatRealSpace F where
  toFun := quatRealAct D h
  map_add' := quatRealAct_add D h
  map_smul' := quatRealAct_smul D h

/-- The identity acts trivially. -/
theorem quatRealAct_one (D : QuatAlg F) (y : quatRealSpace F) : quatRealAct D 1 y = y := by
  simp [quatRealAct, quatRealEncode_decode]

/-- The action is multiplicative. -/
theorem quatRealAct_mul (D : QuatAlg F) (h h' : ∀ τ : InfinitePlace F, D.atInfPlace τ)
    (y : quatRealSpace F) : quatRealAct D (h * h') y = quatRealAct D h (quatRealAct D h' y) := by
  simp [quatRealAct, quatRealDecode_encode, mul_assoc]

/-- On global elements the action is left multiplication in `D`. -/
theorem quatRealAct_coords (D : QuatAlg F) (γ x : D.Carrier) :
    quatRealAct D (quatToReal D γ) (quatRealCoords D x) = quatRealCoords D (γ * x) := by
  simp only [quatRealAct, quatRealCoords, quatRealDecode_encode]
  congr 1; funext τ; exact (map_mul (quatMap (realEmb τ)) γ x).symm

/-- The signed form at `τ` is multiplied by the reduced norm of `h τ`. -/
theorem quatRealForm_act (D : QuatAlg F) (τ : InfinitePlace F)
    (h : ∀ τ : InfinitePlace F, D.atInfPlace τ) (y : quatRealSpace F) :
    quatRealForm D τ (quatRealAct D h y) = quatNrd (h τ) * quatRealForm D τ y := by
  rw [quatRealAct, quatRealForm_encode, map_mul, ← quatRealForm_encode D τ (quatRealDecode D y),
    quatRealEncode_decode]

/-- The norm-one group is closed under products. -/
theorem mul_mem_quatRealNormOne {D : QuatAlg F} {h h' : ∀ τ : InfinitePlace F, D.atInfPlace τ}
    (hh : h ∈ quatRealNormOne D) (hh' : h' ∈ quatRealNormOne D) : h * h' ∈ quatRealNormOne D := by
  let _ := ‹NumberField F›
  intro τ
  simp only [Pi.mul_apply, map_mul]
  rw [hh τ, hh' τ, mul_one]

/-- The norm-one group is closed under conjugation, which is the inverse there. -/
theorem star_mem_quatRealNormOne {D : QuatAlg F} {h : ∀ τ : InfinitePlace F, D.atInfPlace τ}
    (hh : h ∈ quatRealNormOne D) : star h ∈ quatRealNormOne D := by
  let _ := ‹NumberField F›
  intro τ
  change quatNrd (star (h τ)) = 1
  rw [quatNrd_star, hh τ]

/-- On the norm-one group, `h * star h = 1` and `star h * h = 1`. -/
theorem mul_star_of_mem_quatRealNormOne {D : QuatAlg F} {h : ∀ τ : InfinitePlace F, D.atInfPlace τ}
    (hh : h ∈ quatRealNormOne D) : h * star h = 1 ∧ star h * h = 1 := by
  let _ := ‹NumberField F›
  refine ⟨funext fun τ ↦ ?_, funext fun τ ↦ ?_⟩
  · have h1 : (h τ * star (h τ)).re = 1 := hh τ
    change h τ * star (h τ) = 1
    rw [QuaternionAlgebra.mul_star_eq_coe, h1, QuaternionAlgebra.coe_one]
  · have hss : star (h τ) * h τ = star (h τ) * star (star (h τ)) := by rw [star_star]
    have h2 : (star (h τ) * star (star (h τ))).re = 1 :=
      (quatNrd_star (h τ)).trans (hh τ)
    change star (h τ) * h τ = 1
    rw [hss, QuaternionAlgebra.mul_star_eq_coe, h2, QuaternionAlgebra.coe_one]

/-- A global element of reduced norm `1` lies in the real norm-one group. -/
theorem quatToReal_mem_quatRealNormOne {D : QuatAlg F} {γ : D.Carrier} (hγ : D.nrd γ = 1) :
    quatToReal D γ ∈ quatRealNormOne D := by
  intro τ
  change quatNrd (quatMap (realEmb τ) γ) = 1
  have hnrd : quatNrd (quatMap (realEmb τ) γ) = realEmb τ (D.nrd γ) := by
    simp [quatNrd, quatMap]
  rw [hnrd, hγ, map_one]

/-- `quatToReal` is multiplicative. -/
theorem quatToReal_mul (D : QuatAlg F) (γ γ' : D.Carrier) :
    quatToReal D (γ * γ') = quatToReal D γ * quatToReal D γ' := by
  let _ := ‹NumberField F›
  funext τ
  exact map_mul (quatMap (realEmb τ)) γ γ'

/-- The action is jointly continuous for the product topology on `∏_τ D_τ`. -/
theorem continuous_quatRealAct (D : QuatAlg F) :
    Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      quatRealAct D p.1 p.2 := by
  have hq : ∀ τ : InfinitePlace F,
      Continuous (QuaternionAlgebra.equivTuple (realEmb τ D.a) 0 (realEmb τ D.b) :
        D.atInfPlace τ → Fin 4 → ℝ) := fun τ ↦ continuous_induced_dom
  have hcoord : ∀ (τ : InfinitePlace F) (i : Fin 4),
      Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
        QuaternionAlgebra.equivTuple (realEmb τ D.a) 0 (realEmb τ D.b) (p.1 τ) i :=
    fun τ i ↦ (continuous_apply i).comp ((hq τ).comp ((continuous_apply τ).comp continuous_fst))
  have hre : ∀ τ, Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      (p.1 τ).re := fun τ ↦ hcoord τ 0
  have himI : ∀ τ, Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      (p.1 τ).imI := fun τ ↦ hcoord τ 1
  have himJ : ∀ τ, Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      (p.1 τ).imJ := fun τ ↦ hcoord τ 2
  have himK : ∀ τ, Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      (p.1 τ).imK := fun τ ↦ hcoord τ 3
  have hy : ∀ τ i, Continuous fun p : (∀ τ : InfinitePlace F, D.atInfPlace τ) × quatRealSpace F ↦
      p.2 (τ, i) := fun τ i ↦
    (PiLp.continuous_apply 2 _ (τ, i)).comp continuous_snd
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : InfinitePlace F × Fin 4 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun ⟨τ, i⟩ ↦ continuous_const.mul ?_
  fin_cases i <;>
    simp [quatCoordVec, quatRealDecode] <;>
    fun_prop (disch := exact fun_prop)

end QuatRealGroup

end Lib.HilbertGalois.Carayol
