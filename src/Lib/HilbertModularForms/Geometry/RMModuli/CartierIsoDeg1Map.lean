module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1
import Mathlib.Tactic.Lemma

/-!
# Degree-1 Inverse Cartier Map (`existsUnique_invCartier1`)

Constructs the canonical `FrobTwist`-linear (equivalently `FrobBase.toRingEquiv`-semilinear and
`TauCeti.powRingHom`-semilinear) inverse Cartier map
`invCartier1 : Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] →ₛₗ[FrobBase.toRingEquiv] DeRhamH1 R A`,
characterizing it uniquely on generators `x • d(1 ⊗ₜ a) ↦ [F_{A/R}(x) · a^{p-1} da]` over any
`𝔽_p`-ring `R` (including `p = 2` and singular `R`).
-/

@[expose] public section

noncomputable section

open KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section InvCartierConstruction

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)

/-- Action of `x : FrobTwist R A p hR` on `DeRhamH1 R A` via multiplication by `relFrobHom x`. -/
def frobTwistH1SMul (x : FrobTwist R A p hR) : DeRhamH1 R A →ₗ[R] DeRhamH1 R A :=
  let g : deRhamCycles1 R A →ₗ[R] deRhamCycles1 R A :=
    { toFun ω := ⟨relFrobHom R A p hR x • ω.1, relFrobHom_smul_mem_cycles1 R A p hR x ω.2⟩
      map_add' _ _ := Subtype.ext (smul_add _ _ _)
      map_smul' r ω := Subtype.ext (by
        change relFrobHom R A p hR x • (r • ω.1) = r • (relFrobHom R A p hR x • ω.1)
        rw [smul_comm]) }
  Submodule.mapQ ((deRhamBoundaries1 R A).submoduleOf (deRhamCycles1 R A))
    ((deRhamBoundaries1 R A).submoduleOf (deRhamCycles1 R A)) g
    (fun ω hω ↦ relFrobHom_smul_mem_boundaries1 R A p hR x hω)

@[simp]
theorem frobTwistH1SMul_mk (x : FrobTwist R A p hR) (ω : deRhamCycles1 R A) :
    frobTwistH1SMul R A p hR x (deRhamH1Mk R A ω) =
      deRhamH1Mk R A ⟨relFrobHom R A p hR x • ω.1, relFrobHom_smul_mem_cycles1 R A p hR x ω.2⟩ :=
  rfl

/-- Wrapper around `DeRhamH1 R A` carrying the canonical `FrobTwist R A p hR`-module and
`FrobBase R p hR`-module structures (avoiding diamonds with `Module R (DeRhamH1 R A)`). -/
structure DeRhamH1Frob (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) where
  /-- Underlying degree-1 de Rham cohomology class. -/
  val : DeRhamH1 R A

namespace DeRhamH1Frob

variable {R A p hR}

/-- Underlying bijection `DeRhamH1Frob R A p hR ≃ DeRhamH1 R A`. -/
def equiv : DeRhamH1Frob R A p hR ≃ DeRhamH1 R A :=
  ⟨DeRhamH1Frob.val, DeRhamH1Frob.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup (DeRhamH1Frob R A p hR) := equiv.addCommGroup

instance instModuleFrobTwist : Module (FrobTwist R A p hR) (DeRhamH1Frob R A p hR) where
  smul x m := ⟨frobTwistH1SMul R A p hR x m.val⟩
  one_smul m := by
    obtain ⟨m⟩ := m
    refine congrArg DeRhamH1Frob.mk ?_
    induction m using Submodule.Quotient.induction_on with
    | _ ω =>
      change frobTwistH1SMul R A p hR 1 (deRhamH1Mk R A ω) = deRhamH1Mk R A ω
      rw [frobTwistH1SMul_mk]; congr 1; apply Subtype.ext; dsimp only; rw [map_one, one_smul]
  mul_smul x y m := by
    obtain ⟨m⟩ := m
    refine congrArg DeRhamH1Frob.mk ?_
    induction m using Submodule.Quotient.induction_on with
    | _ ω =>
      change frobTwistH1SMul R A p hR (x * y) (deRhamH1Mk R A ω) =
        frobTwistH1SMul R A p hR x (frobTwistH1SMul R A p hR y (deRhamH1Mk R A ω))
      rw [frobTwistH1SMul_mk, frobTwistH1SMul_mk, frobTwistH1SMul_mk]
      congr 1; apply Subtype.ext; dsimp only; rw [map_mul, mul_smul]
  smul_zero x := congrArg DeRhamH1Frob.mk (map_zero _)
  smul_add x m₁ m₂ := congrArg DeRhamH1Frob.mk (map_add _ _ _)
  add_smul x y m := by
    obtain ⟨m⟩ := m
    refine congrArg DeRhamH1Frob.mk ?_
    induction m using Submodule.Quotient.induction_on with
    | _ ω =>
      change frobTwistH1SMul R A p hR (x + y) (deRhamH1Mk R A ω) =
        frobTwistH1SMul R A p hR x (deRhamH1Mk R A ω) +
        frobTwistH1SMul R A p hR y (deRhamH1Mk R A ω)
      rw [frobTwistH1SMul_mk, frobTwistH1SMul_mk, frobTwistH1SMul_mk, ← map_add]
      congr 1; apply Subtype.ext; dsimp only [Submodule.coe_add]; rw [map_add, add_smul]
  zero_smul m := by
    obtain ⟨m⟩ := m
    refine congrArg DeRhamH1Frob.mk ?_
    induction m using Submodule.Quotient.induction_on with
    | _ ω =>
      change frobTwistH1SMul R A p hR 0 (deRhamH1Mk R A ω) = 0
      rw [frobTwistH1SMul_mk, ← map_zero (deRhamH1Mk R A)]
      congr 1; apply Subtype.ext; dsimp only [Submodule.coe_zero]; rw [map_zero, zero_smul]

instance instModuleFrobBase : Module (FrobBase R p hR) (DeRhamH1Frob R A p hR) :=
  Module.compHom (DeRhamH1Frob R A p hR) (Algebra.ofId (FrobBase R p hR) (FrobTwist R A p hR)).toRingHom

instance instIsScalarTower :
    IsScalarTower (FrobBase R p hR) (FrobTwist R A p hR) (DeRhamH1Frob R A p hR) :=
  ⟨fun c x m ↦ by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap (FrobBase R p hR) (FrobTwist R A p hR) c) x m⟩

theorem frobBase_smul_val (c : FrobBase R p hR) (m : DeRhamH1Frob R A p hR) :
    (c • m).val = c.val • m.val := by
  obtain ⟨m⟩ := m
  induction m using Submodule.Quotient.induction_on with
  | _ ω =>
    change frobTwistH1SMul R A p hR (c ⊗ₜ[R] 1) (deRhamH1Mk R A ω) = c.val • deRhamH1Mk R A ω
    rw [frobTwistH1SMul_mk, ← map_smul]; congr 1; apply Subtype.ext
    dsimp only [SetLike.val_smul]
    rw [relFrobHom_tmul, one_pow, mul_one, algebraMap_smul]

end DeRhamH1Frob

private lemma frobBase_algebraMap_val (r : R) :
    (algebraMap R (FrobBase R p hR) r).val = r ^ p := by
  change (FrobBase.toRingEquiv (hR := hR))
    ((FrobBase.toRingEquiv (hR := hR)).symm (TauCeti.powRingHom R p hR r)) = r ^ p
  rw [(FrobBase.toRingEquiv (hR := hR)).apply_symm_apply, TauCeti.powRingHom_apply]

private lemma frobBase_mul_val (c₁ c₂ : FrobBase R p hR) : (c₁ * c₂).val = c₁.val * c₂.val :=
  map_mul (FrobBase.toRingEquiv (hR := hR)) c₁ c₂

private lemma frobBase_add_val (c₁ c₂ : FrobBase R p hR) : (c₁ + c₂).val = c₁.val + c₂.val :=
  map_add (FrobBase.toRingEquiv (hR := hR)) c₁ c₂

private lemma frobBase_one_val : (1 : FrobBase R p hR).val = 1 :=
  map_one (FrobBase.toRingEquiv (hR := hR))

private lemma cartierElemClass_smul (r : R) (a : A) :
    cartierElemClass R A p (r • a) = r ^ p • cartierElemClass R A p a := by
  have hform : cartierElemForm R A p (r • a) = r ^ p • cartierElemForm R A p a := by
    apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    simp only [cartierElemForm, ← algebraMap_smul A (r ^ p), map_smul,
      LinearEquiv.apply_symm_apply]
    rw [Algebra.smul_def r a, mul_pow, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, smul_smul, smul_smul,
      mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp1, map_pow]
  dsimp only [cartierElemClass]
  rw [← map_smul]
  exact congrArg (deRhamH1Mk R A) (Subtype.ext hform)

instance instModuleRDeRhamH1Frob : Module R (DeRhamH1Frob R A p hR) :=
  Module.compHom (DeRhamH1Frob R A p hR) (algebraMap R (FrobBase R p hR))

private lemma r_smul_val (r : R) (m : DeRhamH1Frob R A p hR) :
    (r • m).val = r ^ p • m.val := by
  change (algebraMap R (FrobBase R p hR) r • m).val = r ^ p • m.val
  rw [DeRhamH1Frob.frobBase_smul_val, frobBase_algebraMap_val]

/-- `R`-linear underlying map of the inverse Cartier derivation on `A^(p)`. -/
def cartierDerivR : FrobTwist R A p hR →ₗ[R] DeRhamH1Frob R A p hR :=
  TensorProduct.lift
    { toFun c :=
        { toFun a := ⟨c.val • cartierElemClass R A p a⟩
          map_add' a b := congrArg DeRhamH1Frob.mk (by rw [cartierElemClass_add, smul_add]; rfl)
          map_smul' r a := by
            dsimp only [RingHom.id_apply]
            apply DeRhamH1Frob.equiv.injective
            dsimp only [DeRhamH1Frob.equiv, Equiv.coe_fn_mk]
            rw [r_smul_val, cartierElemClass_smul, smul_comm] }
      map_add' c₁ c₂ := LinearMap.ext fun a ↦ by
        apply DeRhamH1Frob.equiv.injective
        change (c₁ + c₂).val • cartierElemClass R A p a =
          c₁.val • cartierElemClass R A p a + c₂.val • cartierElemClass R A p a
        rw [frobBase_add_val, add_smul]
      map_smul' r c := LinearMap.ext fun a ↦ by
        apply DeRhamH1Frob.equiv.injective
        change (algebraMap R (FrobBase R p hR) r * c).val • cartierElemClass R A p a =
          (r • (⟨c.val • cartierElemClass R A p a⟩ : DeRhamH1Frob R A p hR)).val
        rw [r_smul_val, frobBase_mul_val, frobBase_algebraMap_val, mul_smul] }

theorem cartierDerivR_tmul (c : FrobBase R p hR) (a : A) :
    cartierDerivR R A p hR (c ⊗ₜ[R] a) = ⟨c.val • cartierElemClass R A p a⟩ :=
  TensorProduct.lift.tmul _ _

/-- Underlying `FrobBase`-linear map of the inverse Cartier derivation on `A^(p)`. -/
def cartierDerivAux : FrobTwist R A p hR →ₗ[FrobBase R p hR] DeRhamH1Frob R A p hR where
  toFun := cartierDerivR R A p hR
  map_add' := map_add (cartierDerivR R A p hR)
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | tmul d a =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, cartierDerivR_tmul, cartierDerivR_tmul]
      apply DeRhamH1Frob.equiv.injective
      dsimp only [DeRhamH1Frob.equiv, Equiv.coe_fn_mk]
      rw [DeRhamH1Frob.frobBase_smul_val, frobBase_mul_val, mul_smul]

theorem cartierDerivAux_tmul (c : FrobBase R p hR) (a : A) :
    cartierDerivAux R A p hR (c ⊗ₜ[R] a) = ⟨c.val • cartierElemClass R A p a⟩ :=
  cartierDerivR_tmul R A p hR c a

/-- The inverse Cartier derivation `A^(p) → DeRhamH1Frob R A p hR` over `FrobBase R p hR`. -/
def cartierDeriv :
    Derivation (FrobBase R p hR) (FrobTwist R A p hR) (DeRhamH1Frob R A p hR) where
  toLinearMap := cartierDerivAux R A p hR
  map_one_eq_zero' := by
    change cartierDerivAux R A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] (1 : A)) = 0
    rw [cartierDerivAux_tmul]
    apply DeRhamH1Frob.equiv.injective
    change (1 : FrobBase R p hR).val • cartierElemClass R A p (1 : A) = 0
    rw [frobBase_one_val, one_smul, show (1 : A) = algebraMap R A 1 from (map_one _).symm,
      cartierElemClass_algebraMap]
  leibniz' x y := by
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_mul, map_add, hx₁, hx₂, map_add, add_smul, smul_add, add_add_add_comm]
    | tmul c₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        rw [mul_add, map_add, hy₁, hy₂, map_add, add_smul, smul_add, add_add_add_comm]
      | tmul c₂ a₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, cartierDerivAux_tmul, cartierDerivAux_tmul,
          cartierDerivAux_tmul]
        apply DeRhamH1Frob.equiv.injective
        change (c₁ * c₂).val • cartierElemClass R A p (a₁ * a₂) =
          frobTwistH1SMul R A p hR (c₁ ⊗ₜ[R] a₁) (c₂.val • cartierElemClass R A p a₂) +
          frobTwistH1SMul R A p hR (c₂ ⊗ₜ[R] a₂) (c₁.val • cartierElemClass R A p a₁)
        rw [frobBase_mul_val, cartierElemClass_mul R A p hR, smul_add, map_smul, map_smul]
        dsimp only [cartierElemClass]
        rw [frobTwistH1SMul_mk, frobTwistH1SMul_mk, add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [← map_smul, ← map_smul]; congr 1; apply Subtype.ext
          dsimp only [SetLike.val_smul]
          rw [relFrobHom_tmul, mul_smul, mul_smul, algebraMap_smul, smul_comm c₁.val c₂.val]
        · rw [← map_smul, ← map_smul]; congr 1; apply Subtype.ext
          dsimp only [SetLike.val_smul]
          rw [relFrobHom_tmul, mul_smul, mul_smul, algebraMap_smul]

/-- The canonical `FrobTwist`-linear inverse Cartier map
`Ω[A^(p) / FrobBase R p hR] →ₗ[FrobTwist R A p hR] DeRhamH1Frob R A p hR`. -/
def invCartier1Twist :
    Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] →ₗ[FrobTwist R A p hR] DeRhamH1Frob R A p hR :=
  (cartierDeriv R A p hR).liftKaehlerDifferential

/-- The canonical inverse Cartier map
`C⁻¹ : Ω[A^(p) / FrobBase R p hR] →ₛₗ[FrobBase.toRingEquiv] DeRhamH1 R A`, sending
`x • d(1 ⊗ₜ a) ↦ [F_{A/R}(x) · a^{p-1} da]`. -/
def invCartier1 :
    Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] →ₛₗ[(FrobBase.toRingEquiv (hR := hR)).toRingHom]
      DeRhamH1 R A where
  toFun ω := (invCartier1Twist R A p hR ω).val
  map_add' _ _ := map_add (invCartier1Twist R A p hR) _ _ |> congrArg DeRhamH1Frob.val
  map_smul' c ω := by
    change (invCartier1Twist R A p hR (c • ω)).val = c.val • (invCartier1Twist R A p hR ω).val
    rw [LinearMap.map_smul_of_tower, DeRhamH1Frob.frobBase_smul_val]

/-- Evaluation of `invCartier1` on generators `x • d(1 ⊗ₜ a)`. -/
theorem invCartier1_smul_D (x : FrobTwist R A p hR) (a : A) :
    invCartier1 R A p hR (x • KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R A p hR)
      ((1 : FrobBase R p hR) ⊗ₜ[R] a)) =
    deRhamH1Mk R A ⟨relFrobHom R A p hR x • cartierElemForm R A p a,
      relFrobHom_smul_mem_cycles1 R A p hR x (cartierElemForm_mem_cycles1 R A p a)⟩ := by
  change (invCartier1Twist R A p hR (x • D _ _ ((1 : FrobBase R p hR) ⊗ₜ[R] a))).val = _
  rw [map_smul]
  have hD : invCartier1Twist R A p hR (D _ _ ((1 : FrobBase R p hR) ⊗ₜ[R] a)) =
      ⟨cartierElemClass R A p a⟩ := by
    rw [invCartier1Twist, Derivation.liftKaehlerDifferential_comp_D]
    change cartierDerivAux R A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] a) = _
    rw [cartierDerivAux_tmul]
    apply DeRhamH1Frob.equiv.injective
    change (1 : FrobBase R p hR).val • cartierElemClass R A p a = cartierElemClass R A p a
    rw [frobBase_one_val, one_smul]
  rw [hD]
  exact frobTwistH1SMul_mk R A p hR x _

/-- Frobenius-semilinear (`r ↦ r^p`) version of `invCartier1` over `R`. -/
def invCartier1PowSemilinear :
    Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] →ₛₗ[TauCeti.powRingHom R p hR] DeRhamH1 R A where
  toFun := invCartier1 R A p hR
  map_add' := map_add (invCartier1 R A p hR)
  map_smul' r ω := by
    change invCartier1 R A p hR ((algebraMap R (FrobBase R p hR) r) • ω) = _
    rw [map_smulₛₗ]
    change (algebraMap R (FrobBase R p hR) r).val • _ = (TauCeti.powRingHom R p hR r) • _
    rw [frobBase_algebraMap_val, TauCeti.powRingHom_apply]

/-- Existence and uniqueness of
`C⁻¹ : Ω[A^(p) / FrobBase R p hR] →ₛₗ[FrobBase.toRingEquiv] H¹(Ω•_{A/R})`
characterized by `C⁻¹(x • d(1 ⊗ₜ a)) = [F_{A/R}(x) · a^{p-1} da]`. -/
theorem existsUnique_invCartier1 :
    ∃! Cinv : Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] →ₛₗ[(FrobBase.toRingEquiv (hR := hR)).toRingHom]
        DeRhamH1 R A,
      ∀ (x : FrobTwist R A p hR) (a : A),
        Cinv (x • KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R A p hR)
          ((1 : FrobBase R p hR) ⊗ₜ[R] a)) =
        deRhamH1Mk R A ⟨relFrobHom R A p hR x • cartierElemForm R A p a,
          relFrobHom_smul_mem_cycles1 R A p hR x (cartierElemForm_mem_cycles1 R A p a)⟩ := by
  refine ⟨invCartier1 R A p hR, invCartier1_smul_D R A p hR, fun C hC ↦ ?_⟩
  ext ω
  suffices h : ∀ x : FrobTwist R A p hR, C (x • ω) = invCartier1 R A p hR (x • ω) by
    simpa [one_smul] using h 1
  have hmem : ω ∈ Submodule.span (FrobTwist R A p hR)
      (Set.range (KaehlerDifferential.D (FrobBase R p hR) (FrobTwist R A p hR))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (fun _ ↦ by rw [smul_zero, map_zero, map_zero])
    (fun _ _ _ _ h₁ h₂ x ↦ by rw [smul_add, map_add, map_add, h₁, h₂])
    (fun w _ _ hω x ↦ by rw [← mul_smul]; exact hω (x * w)) hmem
  rintro _ ⟨y, rfl⟩ x
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, smul_add, map_add, map_add, hy₁, hy₂]
  | tmul c a =>
    have hc : c ⊗ₜ[R] a = c • ((1 : FrobBase R p hR) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, Derivation.map_smul, smul_comm, C.map_smulₛₗ, (invCartier1 R A p hR).map_smulₛₗ,
      hC, invCartier1_smul_D]

end InvCartierConstruction

end Lib.HilbertModularForms.Geometry.RMModuli
