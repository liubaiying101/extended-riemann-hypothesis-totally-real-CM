module

public import Lib.BrumerStark.Interface.EisensteinCongruenceDatum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Ring Bridges and `#`-Twisted Modules

Sets up the canonical ring homomorphisms connecting the minus group ring
`R_ℓ⁻ = ℤ_ℓ[G]⁻` (`ellMinusGroupRing F H ℓ`), the `χ`-component `R = O[G]_χ`
(`chiComponent O G G' χ`), and its trivial-zero-free quotient `R_Ψ = R / Ann_R(θ)`
(`trivialZeroFreeChiComponent O G G' χ θ`), together with the `#`-twisted module wrapper
`TwistMod` (`M(ψ⁻¹)` in Dasgupta–Kakde (2023), §9.4).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.Ribet

section BasicUnits

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- For an odd prime `ℓ`, `2` is a unit in `ℤ_[ℓ]`. -/
theorem isUnit_two_padicInt (hℓ_odd : ℓ ≠ 2) : IsUnit (2 : ℤ_[ℓ]) := by
  by_contra hnu
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ (2 : ℤ_[ℓ]) :=
    (PadicInt.norm_lt_one_iff_dvd (2 : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
  obtain ⟨a, ha⟩ := hdvd
  have hval := congrArg PadicInt.toZMod ha
  have hℓ0 : (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_ofNat, map_mul, hℓ0, zero_mul] at hval
  have h2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hval
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
  · exact (Fact.out : ℓ.Prime).ne_one h1
  · exact hℓ_odd h2'

/-- For an odd prime `ℓ`, `2` is a unit in any commutative `ℤ_[ℓ]`-algebra. -/
theorem isUnit_two_of_padicIntAlgebra (hℓ_odd : ℓ ≠ 2)
    (A : Type*) [CommRing A] [Algebra ℤ_[ℓ] A] : IsUnit (2 : A) := by
  simpa only [map_ofNat] using (isUnit_two_padicInt hℓ_odd).map (algebraMap ℤ_[ℓ] A)

end BasicUnits

section ComponentMaps

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)}

/-- Since `ℓ` is odd and `G'` has index a power of `ℓ` in `Gal(H/F)`, the involution
`cmConjAut F H` lies in `G'`. -/
theorem cmConjAut_mem_G' (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k) :
    cmConjAut F H ∈ G' := by
  classical
  obtain ⟨k, hk⟩ := hG'_index
  have : Fintype ((H ≃ₐ[F] H) ⧸ G') := Fintype.ofFinite _
  have hpow : cmConjAut F H ^ G'.index ∈ G' := by
    have hq : (QuotientGroup.mk (s := G') (cmConjAut F H)) ^ G'.index = 1 := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    exact hq
  rw [hk] at hpow
  obtain ⟨r, hr⟩ := (Nat.Prime.odd_of_ne_two Fact.out hℓ_odd).pow (n := k)
  have hsq : cmConjAut F H ^ 2 = 1 := by
    rw [sq]
    exact cmConjAut_mul_self F H
  have heq : cmConjAut F H ^ (ℓ ^ k) = cmConjAut F H := by
    rw [hr, pow_succ, pow_mul, hsq, one_pow, one_mul]
  rwa [heq] at hpow

/-- Auxiliary ring map `ℤ_[ℓ][G] →+* O[G]_χ` sending `r • g ↦ (algebraMap r) • [g]`. -/
def padicGroupRingToChi (χ : G' →* Oˣ) :
    MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H) →+* chiComponent O (H ≃ₐ[F] H) G' χ :=
  MonoidAlgebra.liftNCRingHom
    ((Ideal.Quotient.mk _).comp (MonoidAlgebra.singleOneRingHom.comp (algebraMap ℤ_[ℓ] O)))
    ((Ideal.Quotient.mk _).toMonoidHom.comp (MonoidAlgebra.of O (H ≃ₐ[F] H)))
    fun _ _ ↦ Commute.all _ _

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H] in
lemma padicGroupRingToChi_single (χ : G' →* Oˣ) (g : H ≃ₐ[F] H) (r : ℤ_[ℓ]) :
    padicGroupRingToChi χ (MonoidAlgebra.single g r) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single g (algebraMap ℤ_[ℓ] O r)) := by
  change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.liftNC_single]
  change Ideal.Quotient.mk _ (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O r)) *
      Ideal.Quotient.mk _ (MonoidAlgebra.single g 1) = _
  rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- Canonical ring homomorphism `ℤ_ℓ[G]⁻ → O[G]_χ` sending `[g] ↦ [g]`. Well-defined because
`c = cmConjAut F H ∈ G'` and `χ(c) = -1`, so `1 + c` maps to `0` in `O[G]_χ`. -/
def minusToChi (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) :
    ellMinusGroupRing F H ℓ →+* chiComponent O (H ≃ₐ[F] H) G' χ :=
  Ideal.Quotient.lift _ (padicGroupRingToChi χ) fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [map_mul]
    suffices h0 : padicGroupRingToChi χ
        (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
          MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[ℓ])) = 0 by
      rw [h0, zero_mul]
    rw [map_add, padicGroupRingToChi_single, padicGroupRingToChi_single, map_one, ← map_add,
      Ideal.Quotient.eq_zero_iff_mem]
    let c' : G' := ⟨cmConjAut F H, cmConjAut_mem_G' hℓ_odd hG'_index⟩
    have hχc : (χ c' : O) = -1 := by
      rw [hχ_odd c' rfl]
      simp
    have heq : MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : O) +
        MonoidAlgebra.single (cmConjAut F H) (1 : O) =
        MonoidAlgebra.single (c' : H ≃ₐ[F] H) (1 : O) -
          MonoidAlgebra.single (1 : H ≃ₐ[F] H) (χ c' : O) := by
      rw [hχc]
      change MonoidAlgebra.single 1 1 + MonoidAlgebra.single (cmConjAut F H) 1 =
        MonoidAlgebra.single (cmConjAut F H) 1 - MonoidAlgebra.single 1 (-1 : O)
      rw [MonoidAlgebra.single_neg, sub_neg_eq_add, add_comm]
    rw [heq]
    exact Ideal.subset_span ⟨c', rfl⟩

/-- The `#`-twisted ring homomorphism `ℤ_ℓ[G]⁻ → O[G]_χ` sending `[g] ↦ [g⁻¹]`. -/
def minusToChiSharp (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) :
    ellMinusGroupRing F H ℓ →+* chiComponent O (H ≃ₐ[F] H) G' χ :=
  (minusToChi hℓ_odd hG'_index χ hχ_odd).comp
    (minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)).toRingHom

/-- Canonical ring homomorphism `ℤ_ℓ[G]⁻ → R_Ψ` sending `[g] ↦ ψ(g)`. -/
def minusToRΨ (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (θ : chiComponent O (H ≃ₐ[F] H) G' χ) :
    ellMinusGroupRing F H ℓ →+* trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ :=
  (Ideal.Quotient.mk (annihilatorIdeal θ)).comp (minusToChi hℓ_odd hG'_index χ hχ_odd)

/-- The `#`-twisted ring homomorphism `ℤ_ℓ[G]⁻ → R_Ψ` sending `[g] ↦ ψ(g)⁻¹`
(DK §9.4, `dk.txt L3885–3890`). -/
def minusToRΨSharp (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (θ : chiComponent O (H ≃ₐ[F] H) G' χ) :
    ellMinusGroupRing F H ℓ →+* trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ :=
  (Ideal.Quotient.mk (annihilatorIdeal θ)).comp (minusToChiSharp hℓ_odd hG'_index χ hχ_odd)

/-- `minusToChi` is compatible with the `ℤ[G]`-algebra structures on `ℤ_ℓ[G]⁻` and `O[G]_χ`. -/
theorem minusToChi_algebraMap (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (a : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    minusToChi hℓ_odd hG'_index χ hχ_odd
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) a) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g z =>
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ),
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (MonoidAlgebra O (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ)]
    simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
      Ideal.Quotient.algebraMap_eq]
    rw [minusToChi, Ideal.Quotient.lift_mk, padicGroupRingToChi_single, eq_intCast, eq_intCast,
      map_intCast]

/-- On a group element `g ∈ Gal(H/F)`, `minusToRΨSharp [g]` is the image of `g⁻¹` in `R_Ψ`. -/
theorem minusToRΨSharp_single (hℓ_odd : ℓ ≠ 2) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (θ : chiComponent O (H ≃ₐ[F] H) G' χ) (g : H ≃ₐ[F] H) :
    minusToRΨSharp hℓ_odd hG'_index χ hχ_odd θ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g (1 : ℤ))) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
        (MonoidAlgebra.single g⁻¹ (1 : ℤ)) := by
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ),
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (chiComponent O (H ≃ₐ[F] H) G' χ)
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ),
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (MonoidAlgebra O (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ)]
  simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, map_one,
    Ideal.Quotient.algebraMap_eq]
  change Ideal.Quotient.mk (annihilatorIdeal θ)
      (minusToChi hℓ_odd hG'_index χ hχ_odd
        (minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
          (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : ℤ_[ℓ]))))) = _
  have hinv :
      minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
          (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : ℤ_[ℓ]))) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single g⁻¹ (1 : ℤ_[ℓ])) := by
    rw [minusGroupRingInvolution]
    change Ideal.Quotient.mk _ (groupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H)
        (MonoidAlgebra.single g (1 : ℤ_[ℓ]))) = _
    rw [groupRingInvolution_single]
  rw [hinv, minusToChi, Ideal.Quotient.lift_mk, padicGroupRingToChi_single, map_one]

end ComponentMaps

/-! ### The `#`-twisted module wrapper `TwistMod` (`M(ψ⁻¹)`) -/

section Twist

/-- Carrier of the `#`-twisted module `M(ψ⁻¹)` along a ring homomorphism `f : R₀ →+* R₁`:
underlying abelian group `M`, with `R₀`-action pulled back along `f` (`r₀ • ⟨m⟩ = ⟨f r₀ • m⟩`).
Used with `f = minusToRΨSharp : ℤ_ℓ[G]⁻ →+* R_Ψ` so `g ∈ G` acts by `ψ(g)⁻¹`
without creating `Module (ellMinusGroupRing F H ℓ)` instance diamonds. -/
@[ext]
structure TwistMod {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] (f : R₀ →+* R₁)
    (M : Type) where
  val : M

namespace TwistMod

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {f : R₀ →+* R₁}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

instance : Zero (TwistMod f M) := ⟨⟨0⟩⟩
instance : Add (TwistMod f M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (TwistMod f M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (TwistMod f M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (TwistMod f M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (TwistMod f M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : AddCommGroup (TwistMod f M) :=
  Function.Injective.addCommGroup TwistMod.val (fun _ _ h ↦ TwistMod.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] lemma val_add (x y : TwistMod f M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_sub (x y : TwistMod f M) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_neg (x : TwistMod f M) : (-x).val = -x.val := rfl
@[simp] lemma val_zero : (0 : TwistMod f M).val = 0 := rfl

variable [Module R₁ M] [Module R₁ N]

instance instModuleBase : Module R₀ (TwistMod f M) where
  smul r x := ⟨f r • x.val⟩
  one_smul x := by ext; change f 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul r s x := by ext; change f (r * s) • x.val = f r • f s • x.val; rw [map_mul, mul_smul]
  smul_zero r := by ext; change f r • (0 : M) = 0; rw [smul_zero]
  smul_add r x y := by ext; change f r • (x.val + y.val) = f r • x.val + f r • y.val; rw [smul_add]
  add_smul r s x := by ext; change f (r + s) • x.val = f r • x.val + f s • x.val; rw [map_add, add_smul]
  zero_smul x := by ext; change f 0 • x.val = 0; rw [map_zero, zero_smul]

@[simp] lemma val_smul (r : R₀) (x : TwistMod f M) : (r • x).val = f r • x.val := rfl

/-- Transport an `R₁`-linear map `g : M →ₗ[R₁] N` to an `R₀`-linear map
`TwistMod f M →ₗ[R₀] TwistMod f N`. -/
def map (g : M →ₗ[R₁] N) : TwistMod f M →ₗ[R₀] TwistMod f N where
  toFun x := ⟨g x.val⟩
  map_add' x y := by ext; exact map_add g x.val y.val
  map_smul' r x := by ext; exact map_smul g (f r) x.val

@[simp] lemma map_val (g : M →ₗ[R₁] N) (x : TwistMod f M) : (map g x).val = g x.val := rfl

/-- An `R₀`-linear map `β : P →ₗ[R₀] TwistMod f M` extends uniquely to an `R₁`-linear map
`R₁ ⊗[R₀] P →ₗ[R₁] M` (with `Algebra R₀ R₁ := f.toAlgebra`), sending `r₁ ⊗ p ↦ r₁ • (β p).val`. -/
def extendLinear {P : Type} [AddCommGroup P] [Module R₀ P]
    (β : P →ₗ[R₀] TwistMod f M) :
    letI : Algebra R₀ R₁ := f.toAlgebra
    (R₁ ⊗[R₀] P) →ₗ[R₁] M :=
  letI : Algebra R₀ R₁ := f.toAlgebra
  letI : Module R₀ M := Module.compHom M f
  letI : IsScalarTower R₀ R₁ M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r₁ ↦
        { toFun := fun p ↦ r₁ • (β p).val
          map_add' := fun p q ↦ by
            rw [map_add, val_add, smul_add]
          map_smul' := fun r₀ p ↦ by
            rw [map_smul, val_smul]
            change r₁ • f r₀ • (β p).val = f r₀ • r₁ • (β p).val
            rw [smul_comm] }
      map_add' := fun r₁ s₁ ↦ LinearMap.ext fun p ↦ add_smul r₁ s₁ (β p).val
      map_smul' := fun r₁ s₁ ↦ LinearMap.ext fun p ↦ mul_smul r₁ s₁ (β p).val }

@[simp]
lemma extendLinear_tmul {P : Type} [AddCommGroup P] [Module R₀ P]
    (β : P →ₗ[R₀] TwistMod f M) (r₁ : R₁) (p : P) :
    letI : Algebra R₀ R₁ := f.toAlgebra
    extendLinear β (r₁ ⊗ₜ[R₀] p) = r₁ • (β p).val :=
  rfl

end TwistMod

end Twist

end Lib.BrumerStark.Ribet
