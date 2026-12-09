module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1
import TauCeti.AlgebraicGeometry.Frobenius.Etale

/-!
# Flat `H¹` Base Change and Étale Relative Frobenius Pushout

Proves:
1. `flatBaseChangeH1Equiv`: for any flat ring map `S → T` and 3-term complex
   `M₀ →[f] M₁ →[g] M₂` with `g ∘ f = 0`, `T ⊗[S] (ker g / im f) ≃ₗ[T] ker (id ⊗ g) / im (id ⊗ f)`.
2. For an étale `R`-algebra map `P → A` over an `𝔽_p`-ring `R`:
   - `frobTwistBaseChangeEquiv : P^(p) ⊗[P] A ≃ₐ[P^(p)] A^(p)` (so `P^(p) → A^(p)` is étale & flat);
   - `etaleRelFrobPushoutEquiv : A^(p) ⊗[P^(p)] P ≃ₐ[A^(p)] A`, derived from
     `TauCeti.AlgebraicGeometry.Frobenius.Etale.isPullback_frobenius_of_etale`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct TauCeti
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section FlatBaseChangeH1

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] [Module.Flat S T]
  {M₀ M₁ M₂ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module S M₀] [Module S M₁] [Module S M₂]

/-- For a flat algebra `S → T` and a 3-term complex `M₀ →[f] M₁ →[g] M₂` with `g ∘ f = 0`,
tensoring with `T` commutes with middle cohomology `ker g / im f`. -/
def flatBaseChangeH1Equiv (f : M₀ →ₗ[S] M₁) (g : M₁ →ₗ[S] M₂) (hfg : g.comp f = 0) :
    T ⊗[S] (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[T]
      LinearMap.ker (g.baseChange T) ⧸
        (LinearMap.range (f.baseChange T)).submoduleOf (LinearMap.ker (g.baseChange T)) := by
  let Z := LinearMap.ker g
  let B : Submodule S Z := (LinearMap.range f).submoduleOf Z
  let ZT := LinearMap.ker (g.baseChange T)
  let BT : Submodule T ZT := (LinearMap.range (f.baseChange T)).submoduleOf ZT
  have hmem_im (m : M₀) : f m ∈ Z := by rw [LinearMap.mem_ker]; exact LinearMap.congr_fun hfg m
  let fZ : M₀ →ₗ[S] Z := f.codRestrict Z hmem_im
  let ι : Z →ₗ[S] M₁ := Z.subtype
  have hι_ex : Function.Exact ι g := by rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hιT_inj : Function.Injective (ι.lTensor T) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
  have hιT_ex : Function.Exact (ι.lTensor T) (g.lTensor T) := Module.Flat.lTensor_exact T hι_ex
  have hιT_mem (x : T ⊗[S] Z) : ι.baseChange T x ∈ ZT := by
    rw [LinearMap.mem_ker]; exact (hιT_ex (ι.lTensor T x)).mpr ⟨x, rfl⟩
  let eZ : T ⊗[S] Z ≃ₗ[T] ZT :=
    LinearEquiv.ofBijective ((ι.baseChange T).codRestrict ZT hιT_mem)
      ⟨fun x y h ↦ hιT_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := (hιT_ex y).mp hy; exact ⟨x, Subtype.ext hx⟩⟩
  have hB_eq : B = LinearMap.range fZ := by
    ext ⟨m, hm⟩
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩⟩
  have hBT_eq : BT = Submodule.map eZ.toLinearMap (LinearMap.range (fZ.baseChange T)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fZ.baseChange T x, ⟨x, rfl⟩, Subtype.ext ?_⟩
      change ι.baseChange T (fZ.baseChange T x) = y
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; exact hx
    · rintro ⟨_, ⟨x, rfl⟩, hxy⟩
      refine ⟨x, ?_⟩
      have hv := congrArg Subtype.val hxy
      change ι.baseChange T (fZ.baseChange T x) = y at hv
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp] at hv; exact hv
  let π : Z →ₗ[S] Z ⧸ B := B.mkQ
  have hπ_ex : Function.Exact fZ π := by rw [LinearMap.exact_iff, Submodule.ker_mkQ, hB_eq]
  have hπT_ex : Function.Exact (fZ.lTensor T) (π.lTensor T) := Module.Flat.lTensor_exact T hπ_ex
  have hπT_surj : Function.Surjective (π.baseChange T) :=
    LinearMap.lTensor_surjective T (Submodule.mkQ_surjective B)
  have hker_πT : LinearMap.ker (π.baseChange T) = LinearMap.range (fZ.baseChange T) := by
    ext x
    change x ∈ LinearMap.ker (π.lTensor T) ↔ x ∈ LinearMap.range (fZ.lTensor T)
    exact (LinearMap.exact_iff.mp hπT_ex ▸ Iff.rfl)
  let e1 := (π.baseChange T).quotKerEquivOfSurjective hπT_surj
  let φ := Submodule.mapQ (LinearMap.range (fZ.baseChange T))
    (Submodule.map eZ.toLinearMap (LinearMap.range (fZ.baseChange T)))
    eZ.toLinearMap (Submodule.le_comap_map eZ.toLinearMap _)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩
    · induction a using Submodule.Quotient.induction_on with
      | _ x =>
        induction b using Submodule.Quotient.induction_on with
        | _ y =>
          rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub] at hab
          rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]
          change Submodule.Quotient.mk (eZ (x - y)) = 0 at hab
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_map] at hab
          obtain ⟨z, hz, hze⟩ := hab
          rw [Submodule.Quotient.mk_eq_zero, eZ.injective hze.symm]; exact hz
    · induction w using Submodule.Quotient.induction_on with
      | _ y =>
        refine ⟨Submodule.Quotient.mk (eZ.symm y), ?_⟩
        change Submodule.Quotient.mk (eZ (eZ.symm y)) = Submodule.Quotient.mk y
        rw [LinearEquiv.apply_symm_apply]
  exact e1.symm.trans ((Submodule.quotEquivOfEq _ _ hker_πT).trans
    ((LinearEquiv.ofBijective φ hφ_bij).trans (Submodule.quotEquivOfEq _ _ hBT_eq.symm)))

theorem flatBaseChangeH1Equiv_tmul (f : M₀ →ₗ[S] M₁) (g : M₁ →ₗ[S] M₂) (hfg : g.comp f = 0)
    (t : T) (m : LinearMap.ker g) :
    flatBaseChangeH1Equiv f g hfg (t ⊗ₜ[S] Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨t ⊗ₜ[S] m.1, by
        rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp m.2,
          TensorProduct.tmul_zero]⟩ := by
  dsimp only [flatBaseChangeH1Equiv, LinearEquiv.trans_apply]
  have h1 : (((LinearMap.range f).submoduleOf (LinearMap.ker g)).mkQ.baseChange T).quotKerEquivOfSurjective
      (LinearMap.lTensor_surjective T (Submodule.mkQ_surjective _))
      (Submodule.Quotient.mk (t ⊗ₜ[S] m)) = t ⊗ₜ[S] Submodule.Quotient.mk m := rfl
  rw [← h1, LinearEquiv.symm_apply_apply]; rfl

end FlatBaseChangeH1

section EtaleRelFrobPushout

variable (R P A : Type u) [CommRing R] [CommRing P] [CommRing A]
  [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
  (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)

/-- Induced `FrobBase`-algebra map `P^(p) →ₐ[FrobBase] A^(p)` from `P → A`. -/
def frobTwistAlgHom :
    FrobTwist R P p hR →ₐ[FrobBase R p hR] FrobTwist R A p hR :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (FrobBase R p hR) (FrobTwist R A p hR))
    (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom R P A))
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem frobTwistAlgHom_tmul (c : FrobBase R p hR) (q : P) :
    frobTwistAlgHom R P A p hR (c ⊗ₜ[R] q) = c ⊗ₜ[R] algebraMap P A q := by
  change Algebra.TensorProduct.lift _ _ _ (c ⊗ₜ[R] q) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change (c ⊗ₜ[R] (1 : A)) * ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap P A q) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The `P^(p)`-algebra structure on `A^(p)` induced by `P → A`. -/
abbrev frobTwistAlgebra : Algebra (FrobTwist R P p hR) (FrobTwist R A p hR) :=
  (frobTwistAlgHom R P A p hR).toRingHom.toAlgebra

/-- The `P`-algebra structure on `P^(p)` via `q ↦ 1 ⊗ₜ q`. -/
abbrev frobTwistRightAlgebra : Algebra P (FrobTwist R P p hR) :=
  (Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR) (B := P)).toRingHom.toAlgebra

/-- Base change identification `P^(p) ⊗[P] A ≃ₐ[P^(p)] A^(p)`. -/
def frobTwistBaseChangeEquiv :
    letI := frobTwistAlgebra R P A p hR
    letI := frobTwistRightAlgebra R P p hR
    FrobTwist R P p hR ⊗[P] A ≃ₐ[FrobTwist R P p hR] FrobTwist R A p hR := by
  letI := frobTwistAlgebra R P A p hR
  letI := frobTwistRightAlgebra R P p hR
  letI : Algebra P (FrobTwist R A p hR) :=
    ((Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR) (B := A)).comp
      (IsScalarTower.toAlgHom R P A)).toRingHom.toAlgebra
  have htw : IsScalarTower R P (FrobTwist R P p hR) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R (FrobTwist R P p hR) r = (1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R P r
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have htwPA : IsScalarTower P (FrobTwist R P p hR) (FrobTwist R A p hR) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      change (1 : FrobBase R p hR) ⊗ₜ[R] algebraMap P A q =
        frobTwistAlgHom R P A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] q)
      rw [frobTwistAlgHom_tmul]
  let fwd : FrobTwist R P p hR ⊗[P] A →ₐ[FrobTwist R P p hR] FrobTwist R A p hR :=
    Algebra.TensorProduct.lift
      (Algebra.ofId (FrobTwist R P p hR) (FrobTwist R A p hR))
      { toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR)
          (B := A)).toRingHom, commutes' := fun _ ↦ rfl }
      (fun _ _ ↦ Commute.all _ _)
  let bwdR : FrobTwist R A p hR →ₐ[R] FrobTwist R P p hR ⊗[P] A :=
    Algebra.TensorProduct.lift
      { toRingHom := (Algebra.TensorProduct.includeLeft (R := P)
          (S := FrobTwist R P p hR) (A := FrobTwist R P p hR) (B := A)).toRingHom.comp
            (Algebra.ofId (FrobBase R p hR) (FrobTwist R P p hR)).toRingHom
        commutes' := fun _ ↦ rfl }
      { toRingHom := (Algebra.TensorProduct.includeRight (R := P)
          (A := FrobTwist R P p hR) (B := A)).toRingHom
        commutes' := fun r ↦ by
          change (1 : FrobTwist R P p hR) ⊗ₜ[P] algebraMap R A r =
            (algebraMap R (FrobTwist R P p hR) r) ⊗ₜ[P] (1 : A)
          rw [IsScalarTower.algebraMap_apply R P A,
            ← mul_one (algebraMap P A (algebraMap R P r)), ← Algebra.smul_def,
            ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            ← IsScalarTower.algebraMap_apply R P (FrobTwist R P p hR)] }
      (fun _ _ ↦ Commute.all _ _)
  let bwd : FrobTwist R A p hR →ₐ[FrobTwist R P p hR] FrobTwist R P p hR ⊗[P] A :=
    { toRingHom := bwdR.toRingHom
      commutes' := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | add x y hx hy =>
          change bwdR (frobTwistAlgHom R P A p hR (x + y)) =
            (x + y) ⊗ₜ[P] (1 : A)
          rw [map_add, map_add, TensorProduct.add_tmul]; exact congrArg₂ (· + ·) hx hy
        | tmul c q =>
          change bwdR (frobTwistAlgHom R P A p hR (c ⊗ₜ[R] q)) = (c ⊗ₜ[R] q) ⊗ₜ[P] (1 : A)
          rw [frobTwistAlgHom_tmul]
          change Algebra.TensorProduct.lift _ _ _ (c ⊗ₜ[R] algebraMap P A q) = _
          rw [Algebra.TensorProduct.lift_tmul]
          change ((c ⊗ₜ[R] (1 : P)) ⊗ₜ[P] (1 : A)) *
            ((1 : FrobTwist R P p hR) ⊗ₜ[P] algebraMap P A q) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            ← mul_one (algebraMap P A q), ← Algebra.smul_def, ← TensorProduct.smul_tmul]
          congr 1
          change ((1 : FrobBase R p hR) ⊗ₜ[R] q) * (c ⊗ₜ[R] (1 : P)) = c ⊗ₜ[R] q
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c a =>
      change fwd (bwdR (c ⊗ₜ[R] a)) = c ⊗ₜ[R] a
      have hb : bwdR (c ⊗ₜ[R] a) = (c ⊗ₜ[R] (1 : P)) ⊗ₜ[P] a := by
        change Algebra.TensorProduct.lift _ _ _ (c ⊗ₜ[R] a) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change ((c ⊗ₜ[R] (1 : P)) ⊗ₜ[P] (1 : A)) * ((1 : FrobTwist R P p hR) ⊗ₜ[P] a) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hb]
      change Algebra.TensorProduct.lift _ _ _ ((c ⊗ₜ[R] (1 : P)) ⊗ₜ[P] a) = c ⊗ₜ[R] a
      rw [Algebra.TensorProduct.lift_tmul]
      change frobTwistAlgHom R P A p hR (c ⊗ₜ[R] (1 : P)) *
        ((1 : FrobBase R p hR) ⊗ₜ[R] a) = c ⊗ₜ[R] a
      rw [frobTwistAlgHom_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · apply Algebra.TensorProduct.ext
    · ext
    · apply AlgHom.ext; intro a
      change bwdR (fwd ((1 : FrobTwist R P p hR) ⊗ₜ[P] a)) = (1 : FrobTwist R P p hR) ⊗ₜ[P] a
      have hf : fwd ((1 : FrobTwist R P p hR) ⊗ₜ[P] a) = (1 : FrobBase R p hR) ⊗ₜ[R] a := by
        change Algebra.TensorProduct.lift _ _ _ ((1 : FrobTwist R P p hR) ⊗ₜ[P] a) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
      rw [hf]
      change Algebra.TensorProduct.lift _ _ _ ((1 : FrobBase R p hR) ⊗ₜ[R] a) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

theorem frobTwistBaseChangeEquiv_tmul (x : FrobTwist R P p hR) (a : A) :
    letI := frobTwistAlgebra R P A p hR
    letI := frobTwistRightAlgebra R P p hR
    frobTwistBaseChangeEquiv R P A p hR (x ⊗ₜ[P] a) =
      frobTwistAlgHom R P A p hR x * ((1 : FrobBase R p hR) ⊗ₜ[R] a) := by
  let _ := frobTwistAlgebra R P A p hR; let _ := frobTwistRightAlgebra R P p hR
  let _ : Algebra P (FrobTwist R A p hR) :=
    ((Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR) (B := A)).comp
      (IsScalarTower.toAlgHom R P A)).toRingHom.toAlgebra
  have : IsScalarTower P (FrobTwist R P p hR) (FrobTwist R A p hR) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      change (1 : FrobBase R p hR) ⊗ₜ[R] algebraMap P A q =
        frobTwistAlgHom R P A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] q)
      rw [frobTwistAlgHom_tmul]
  dsimp only [frobTwistBaseChangeEquiv]
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) x a

/-- If `P → A` is étale, then the induced Frobenius-twist map `P^(p) → A^(p)` is étale. -/
theorem frobTwist_etale [Algebra.Etale P A] :
    letI := frobTwistAlgebra R P A p hR
    Algebra.Etale (FrobTwist R P p hR) (FrobTwist R A p hR) := by
  let _ := frobTwistAlgebra R P A p hR
  let _ := frobTwistRightAlgebra R P p hR
  exact Algebra.Etale.of_equiv (frobTwistBaseChangeEquiv R P A p hR)

/-- Reflect an `IsPullback` of `Spec.map` squares to `IsPushout` in `CommRingCat`. -/
theorem isPushout_of_isPullback_SpecMap {C₀ C₁ C₂ C₃ : CommRingCat.{u}}
    (f : C₀ ⟶ C₁) (g : C₀ ⟶ C₂) (inl : C₁ ⟶ C₃) (inr : C₂ ⟶ C₃)
    (h : IsPullback (Spec.map inl) (Spec.map inr) (Spec.map f) (Spec.map g)) :
    IsPushout f g inl inr := by
  let hpo := isPullback_SpecMap_pushout f g
  let eSpec : Scheme.Spec.obj (Opposite.op C₃) ≅ Scheme.Spec.obj (Opposite.op (pushout f g)) :=
    h.isoIsPullback _ _ hpo
  let e : pushout f g ≅ C₃ := (Spec.fullyFaithful.preimageIso eSpec).unop
  have he : Spec.map e.hom = eSpec.hom := Spec.fullyFaithful.map_preimage _
  have hinl : pushout.inl f g ≫ e.hom = inl := by
    apply Quiver.Hom.op_inj; apply Spec.fullyFaithful.map_injective
    change Spec.map (pushout.inl f g ≫ e.hom) = Spec.map inl
    rw [Spec.map_comp, he]; exact h.isoIsPullback_hom_fst _ _ hpo
  have hinr : pushout.inr f g ≫ e.hom = inr := by
    apply Quiver.Hom.op_inj; apply Spec.fullyFaithful.map_injective
    change Spec.map (pushout.inr f g ≫ e.hom) = Spec.map inr
    rw [Spec.map_comp, he]; exact h.isoIsPullback_hom_snd _ _ hpo
  exact IsPushout.of_iso (IsPushout.of_hasPushout f g) (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simpa using hinl) (by simpa using hinr)

/-- Categorical pushout of the relative Frobenius square for an étale morphism `P → A`. -/
theorem isPushout_etaleRelFrob [Algebra.Etale P A] :
    IsPushout (CommRingCat.ofHom (relFrobHom R P p hR))
      (CommRingCat.ofHom (frobTwistAlgHom R P A p hR).toRingHom)
      (CommRingCat.ofHom (algebraMap P A)) (CommRingCat.ofHom (relFrobHom R A p hR)) := by
  let _ := frobTwistAlgebra R P A p hR; let _ := frobTwistRightAlgebra R P p hR
  have hP : (p : P) = 0 := by simpa using congrArg (algebraMap R P) hR
  have hA : (p : A) = 0 := by simpa using congrArg (algebraMap R A) hR
  let φ := CommRingCat.ofHom (algebraMap P A)
  let FP := CommRingCat.ofHom (TauCeti.powRingHom P p hP)
  let FA := CommRingCat.ofHom (TauCeti.powRingHom A p hA)
  have : AlgebraicGeometry.Etale (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have hSpecPb : IsPullback (Spec.map FA) (Spec.map φ) (Spec.map φ) (Spec.map FP) := by
    have hpb := AlgebraicGeometry.Scheme.Hom.isPullback_frobenius_of_etale (Spec.map φ) p
      (by simpa using congr((Scheme.ΓSpecIso (CommRingCat.of P)).inv $hP))
    rw [← Scheme.Spec_map_powRingHom (CommRingCat.of P) hP,
      ← Scheme.Spec_map_powRingHom (CommRingCat.of A) hA] at hpb
    exact hpb
  have hOuter : IsPushout FP φ φ FA := isPushout_of_isPullback_SpecMap FP φ φ FA hSpecPb.flip
  let incP : CommRingCat.of P ⟶ CommRingCat.of (FrobTwist R P p hR) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR) (B := P)).toRingHom
  let incA : CommRingCat.of A ⟶ CommRingCat.of (FrobTwist R A p hR) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := FrobBase R p hR) (B := A)).toRingHom
  let tw : CommRingCat.of (FrobTwist R P p hR) ⟶ CommRingCat.of (FrobTwist R A p hR) :=
    CommRingCat.ofHom (frobTwistAlgHom R P A p hR).toRingHom
  let rfP := CommRingCat.ofHom (relFrobHom R P p hR)
  let rfA := CommRingCat.ofHom (relFrobHom R A p hR)
  have hLeft : IsPushout incP φ tw incA := by
    have htp := CommRingCat.isPushout_tensorProduct P (FrobTwist R P p hR) A
    exact IsPushout.of_iso htp (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (frobTwistBaseChangeEquiv R P A p hR).toRingEquiv.toCommRingCatIso
      (by apply CommRingCat.hom_ext; rfl) (by apply CommRingCat.hom_ext; rfl)
      (by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        change (frobTwistBaseChangeEquiv R P A p hR) (x ⊗ₜ[P] 1) = frobTwistAlgHom R P A p hR x
        rw [frobTwistBaseChangeEquiv_tmul, show ((1 : FrobBase R p hR) ⊗ₜ[R] (1 : A)) = 1 from rfl, mul_one])
      (by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro a
        change (frobTwistBaseChangeEquiv R P A p hR) ((1 : FrobTwist R P p hR) ⊗ₜ[P] a) = _
        rw [frobTwistBaseChangeEquiv_tmul, map_one, one_mul]; rfl)
  have h1 : (1 : FrobBase R p hR).val = 1 := map_one (FrobBase.toRingEquiv (hR := hR))
  have hFP : incP ≫ rfP = FP := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    change relFrobHom R P p hR ((1 : FrobBase R p hR) ⊗ₜ[R] q) = TauCeti.powRingHom P p hP q
    rw [relFrobHom_tmul, h1, map_one, one_mul, TauCeti.powRingHom_apply]
  have hFA : incA ≫ rfA = FA := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change relFrobHom R A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] a) = TauCeti.powRingHom A p hA a
    rw [relFrobHom_tmul, h1, map_one, one_mul, TauCeti.powRingHom_apply]
  refine IsPushout.of_left ?_ (by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      change algebraMap P A (relFrobHom R P p hR (x + y)) =
        relFrobHom R A p hR (frobTwistAlgHom R P A p hR (x + y))
      rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy
    | tmul c q =>
      change algebraMap P A (relFrobHom R P p hR (c ⊗ₜ[R] q)) =
        relFrobHom R A p hR (frobTwistAlgHom R P A p hR (c ⊗ₜ[R] q))
      rw [frobTwistAlgHom_tmul, relFrobHom_tmul, relFrobHom_tmul, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply R P A]) hLeft
  rw [hFP, hFA]; exact hOuter

/-- For an étale `R`-algebra map `P → A` over an `𝔽_p`-ring `R`, the relative Frobenius square
is a pushout: `A^(p) ⊗[P^(p)] P ≃ₐ[A^(p)] A`. -/
def etaleRelFrobPushoutEquiv [Algebra.Etale P A] :
    letI := frobTwistAlgebra R P A p hR
    letI : Algebra (FrobTwist R P p hR) P := (relFrobHom R P p hR).toAlgebra
    letI : Algebra (FrobTwist R A p hR) A := (relFrobHom R A p hR).toAlgebra
    FrobTwist R A p hR ⊗[FrobTwist R P p hR] P ≃ₐ[FrobTwist R A p hR] A := by
  letI := frobTwistAlgebra R P A p hR
  letI : Algebra (FrobTwist R P p hR) P := (relFrobHom R P p hR).toAlgebra
  letI : Algebra (FrobTwist R A p hR) A := (relFrobHom R A p hR).toAlgebra
  have htp2 := CommRingCat.isPushout_tensorProduct (FrobTwist R P p hR) (FrobTwist R A p hR) P
  let eCR := htp2.isoIsPushout _ _ (isPushout_etaleRelFrob R P A p hR).flip
  refine AlgEquiv.ofRingEquiv (f := eCR.commRingCatIsoToRingEquiv) fun a' ↦ ?_
  have hw := htp2.inl_isoIsPushout_hom _ _ (isPushout_etaleRelFrob R P A p hR).flip
  exact congrArg (fun h : CommRingCat.of (FrobTwist R A p hR) ⟶ CommRingCat.of A ↦ h a') hw

theorem etaleRelFrobPushoutEquiv_tmul [Algebra.Etale P A]
    (a' : FrobTwist R A p hR) (q : P) :
    letI := frobTwistAlgebra R P A p hR
    letI : Algebra (FrobTwist R P p hR) P := (relFrobHom R P p hR).toAlgebra
    letI : Algebra (FrobTwist R A p hR) A := (relFrobHom R A p hR).toAlgebra
    etaleRelFrobPushoutEquiv R P A p hR (a' ⊗ₜ[FrobTwist R P p hR] q) =
      relFrobHom R A p hR a' * algebraMap P A q := by
  let _ := frobTwistAlgebra R P A p hR
  let _ : Algebra (FrobTwist R P p hR) P := (relFrobHom R P p hR).toAlgebra
  let _ : Algebra (FrobTwist R A p hR) A := (relFrobHom R A p hR).toAlgebra
  have hsplit : a' ⊗ₜ[FrobTwist R P p hR] q =
      (algebraMap (FrobTwist R A p hR) _ a') * ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] q) := by
    change a' ⊗ₜ[FrobTwist R P p hR] q = (a' ⊗ₜ[FrobTwist R P p hR] (1 : P)) *
      ((1 : FrobTwist R A p hR) ⊗ₜ[FrobTwist R P p hR] q)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit, map_mul, AlgEquiv.commutes]
  congr 1
  dsimp only [etaleRelFrobPushoutEquiv, AlgEquiv.ofRingEquiv_apply]
  have hw := (CommRingCat.isPushout_tensorProduct (FrobTwist R P p hR) (FrobTwist R A p hR) P).inr_isoIsPushout_hom
    _ _ (isPushout_etaleRelFrob R P A p hR).flip
  exact congrArg (fun h : CommRingCat.of P ⟶ CommRingCat.of A ↦ h q) hw

end EtaleRelFrobPushout

end Lib.HilbertModularForms.Geometry.RMModuli
