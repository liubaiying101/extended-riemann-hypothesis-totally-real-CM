module

public import Lib.BrumerStark.Statement.OddTarget
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.LinearAlgebra.Dual.Contragredient.Dual
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integral Contragredient Duals for Transpose Duality (DK Lemma A.8)

Auxiliary constructions for `TransposeDuality`: the `#`-semilinear base-change equivalence
`tensorSemilinearEquiv`, the contragredient integral dual `Hom_ℤ(M, ℤ)` of a `ℤ[G]`-representation
(`contragredientIntDualRep`, `contragredientIntDualEquiv`), its functoriality `dualIntHom`, and
surjectivity/factorisation lemmas for integral duals of exact sequences of free abelian groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

section Helpers

lemma minusGroupRingInvolution_algebraMap (a : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) a) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (groupRingInvolution ℤ (H ≃ₐ[F] H) a) := by
  let I : Ideal (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) := Ideal.span
    {MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) + MonoidAlgebra.single (cmConjAut F H) 1}
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have hmap (x : H ≃ₐ[F] H) : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (MonoidAlgebra.single x (1 : ℤ)) =
        MonoidAlgebra.single x (1 : ℤ_[ℓ]) := by simp
    rw [MonoidAlgebra.of_apply, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ), hmap g,
      groupRingInvolution_single, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ), hmap g⁻¹]
    change Ideal.Quotient.mk I (groupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H)
      (MonoidAlgebra.single g (1 : ℤ_[ℓ]))) = Ideal.Quotient.mk I (MonoidAlgebra.single g⁻¹ 1)
    rw [groupRingInvolution_single]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul n x hx => simp only [map_zsmul, hx]

def tensorSemilinearEquiv {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {τA : A ≃+* A} {τB : B ≃+* B}
    (hτ : ∀ a : A, τB (algebraMap A B a) = algebraMap A B (τA a))
    (e : letI : RingHomInvPair (τA : A →+* A) (τA.symm : A →+* A) := RingHomInvPair.of_ringEquiv τA
         letI : RingHomInvPair (τA.symm : A →+* A) (τA : A →+* A) := RingHomInvPair.of_ringEquiv_symm τA
         M ≃ₛₗ[(τA : A →+* A)] N) :
    let : RingHomInvPair (τB : B →+* B) (τB.symm : B →+* B) := RingHomInvPair.of_ringEquiv τB
    let : RingHomInvPair (τB.symm : B →+* B) (τB : B →+* B) := RingHomInvPair.of_ringEquiv_symm τB
    (B ⊗[A] M) ≃ₛₗ[(τB : B →+* B)] (B ⊗[A] N) :=
  letI : RingHomInvPair (τA : A →+* A) (τA.symm : A →+* A) := RingHomInvPair.of_ringEquiv τA
  letI : RingHomInvPair (τA.symm : A →+* A) (τA : A →+* A) := RingHomInvPair.of_ringEquiv_symm τA
  letI : RingHomInvPair (τB : B →+* B) (τB.symm : B →+* B) := RingHomInvPair.of_ringEquiv τB
  letI : RingHomInvPair (τB.symm : B →+* B) (τB : B →+* B) := RingHomInvPair.of_ringEquiv_symm τB
  let eB : B ≃ₛₗ[(τA : A →+* A)] B :=
    { __ := τB.toAddEquiv
      map_smul' := fun a b ↦ by
        change τB (a • b) = τA a • τB b
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ] }
  let f := TensorProduct.congr eB e
  { __ := f
    map_smul' := fun b t ↦ by
      change f (b • t) = τB b • f t
      induction t using TensorProduct.inductionOn with
      | tmul b' m =>
        change (τB (b * b')) ⊗ₜ[A] e m = τB b • (τB b' ⊗ₜ[A] e m)
        rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

def monoidAlgebraLinearMap {G M N : Type*} [CommGroup G] [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N]
    (f : M →+ N) (hf : ∀ (g : G) (m : M),
      f (MonoidAlgebra.of ℤ G g • m) = MonoidAlgebra.of ℤ G g • f m) :
    M →ₗ[MonoidAlgebra ℤ G] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r m := by
    rw [RingHom.id_apply]
    induction r using MonoidAlgebra.induction_on with
    | of g => exact hf g m
    | add a b ha hb => rw [add_smul, f.map_add, ha, hb, add_smul]
    | smul n a ha => rw [smul_assoc, f.map_zsmul, ha, smul_assoc]

def contragredientIntDualRep (M : Rep ℤ (H ≃ₐ[F] H)) :
    Representation ℤ (H ≃ₐ[F] H) (M.V →+ ℤ) where
  toFun g := (AddMonoidHom.mk' (fun φ : M.V →+ ℤ ↦ φ.comp (M.ρ g⁻¹).toAddMonoidHom)
    fun _ _ ↦ rfl).toIntLinearMap
  map_one' := LinearMap.ext fun φ ↦ AddMonoidHom.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun φ ↦ AddMonoidHom.ext fun x ↦ by
    change φ (M.ρ (g * h)⁻¹ x) = φ (M.ρ h⁻¹ (M.ρ g⁻¹ x))
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

private lemma coeff_one_single_inv_mul {G : Type*} [CommGroup G] (g : G) (z : MonoidAlgebra ℤ G) :
    (MonoidAlgebra.single g⁻¹ (1 : ℤ) * z).coeff 1 = z.coeff g := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of h =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : h = g
    · simp [hg]
    · simp [hg, inv_mul_eq_one.not.mpr (Ne.symm hg)]
  | add a b ha hb => simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
  | smul n a ha => simp only [Algebra.mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, ha]

def contragredientIntDualEquiv (M : Rep ℤ (H ≃ₐ[F] H)) :
    ContragredientDual (groupRingInvolution ℤ (H ≃ₐ[F] H)) M.ρ.asModule ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (contragredientIntDualRep F H M).asModule :=
  let G := H ≃ₐ[F] H
  let σ := groupRingInvolution ℤ G
  let eM := M.ρ.asModuleEquiv
  let eR := (contragredientIntDualRep F H M).asModuleEquiv
  let mkHom (Φ : ContragredientDual σ M.ρ.asModule) : M.V →+ ℤ :=
    AddMonoidHom.mk' (fun x ↦ (Φ (eM.symm x)).coeff 1) fun _ _ ↦ by rw [map_add, map_add]; rfl
  let toLin := monoidAlgebraLinearMap
    { toFun := fun Φ ↦ eR.symm (mkHom Φ)
      map_zero' := eR.injective (AddMonoidHom.ext fun _ ↦ by rw [map_zero, eR.apply_symm_apply]; rfl)
      map_add' := fun _ _ ↦ eR.injective (AddMonoidHom.ext fun _ ↦ by
        rw [map_add, eR.apply_symm_apply, eR.apply_symm_apply, eR.apply_symm_apply]; rfl) }
    fun g Φ ↦ by
      apply eR.injective
      change eR (eR.symm (mkHom (MonoidAlgebra.of ℤ G g • Φ))) =
        eR (MonoidAlgebra.of ℤ G g • eR.symm (mkHom Φ))
      rw [eR.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single_one, eR.apply_symm_apply]
      refine AddMonoidHom.ext fun x ↦ ?_
      have hs : σ (MonoidAlgebra.single g (1 : ℤ)) • eM.symm x = eM.symm (M.ρ g⁻¹ x) :=
        eM.injective (by rw [groupRingInvolution_single, Representation.asModuleEquiv_map_smul,
          Representation.asAlgebraHom_single_one, eM.apply_symm_apply, eM.apply_symm_apply])
      change ((MonoidAlgebra.of ℤ G g • Φ) (eM.symm x)).coeff 1 = (Φ (eM.symm (M.ρ g⁻¹ x))).coeff 1
      rw [MonoidAlgebra.of_apply, ContragredientDual.smul_apply, hs]
  let invFun : (contragredientIntDualRep F H M).asModule → ContragredientDual σ M.ρ.asModule :=
    fun y ↦ ContragredientDual.ofDual <| monoidAlgebraLinearMap
      { toFun := fun m ↦ ∑ g : G, MonoidAlgebra.single g (eR y (M.ρ g⁻¹ (eM m)))
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp only [map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib] }
      fun h m ↦ by
        have hm : eM (MonoidAlgebra.of ℤ G h • m) = M.ρ h (eM m) := by
          rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
            Representation.asAlgebraHom_single_one]
        change (∑ g : G, MonoidAlgebra.single g (eR y (M.ρ g⁻¹ (eM (MonoidAlgebra.of ℤ G h • m))))) =
          MonoidAlgebra.of ℤ G h * ∑ g : G, MonoidAlgebra.single g (eR y (M.ρ g⁻¹ (eM m)))
        rw [hm, MonoidAlgebra.of_apply, Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_).symm
        change MonoidAlgebra.single h 1 * MonoidAlgebra.single g (eR y (M.ρ g⁻¹ (eM m))) =
          MonoidAlgebra.single (h * g) (eR y (M.ρ (h * g)⁻¹ (M.ρ h (eM m))))
        rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev, ← mul_apply_eq_comp,
          ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  { __ := toLin, invFun := invFun
    left_inv := fun Φ ↦ ContragredientDual.ext fun m ↦ by
      classical
      have hsmul (g : G) : eM.symm (M.ρ g⁻¹ (eM m)) = MonoidAlgebra.single g⁻¹ (1 : ℤ) • m :=
        eM.injective (by rw [eM.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asAlgebraHom_single_one])
      have hterm (g : G) : (Φ (eM.symm (M.ρ g⁻¹ (eM m)))).coeff 1 = (Φ m).coeff g := by
        rw [hsmul g, ← ContragredientDual.toDual_apply, map_smul, smul_eq_mul,
          coeff_one_single_inv_mul]; rfl
      change (∑ g : G, MonoidAlgebra.single g ((Φ (eM.symm (M.ρ g⁻¹ (eM m)))).coeff 1)) = Φ m
      simp_rw [hterm]; ext h; simp
    right_inv := fun y ↦ eR.injective (AddMonoidHom.ext fun x ↦ by
      classical
      change (∑ g : G, MonoidAlgebra.single g (eR y (M.ρ g⁻¹ (eM (eM.symm x))))).coeff 1 = eR y x
      rw [eM.apply_symm_apply]; simp [Finsupp.single_apply]) }

omit [IsTotallyReal F] [IsCMField H] in
@[simp]
lemma contragredientIntDualEquiv_apply (M : Rep ℤ (H ≃ₐ[F] H))
    (Φ : ContragredientDual (groupRingInvolution ℤ (H ≃ₐ[F] H)) M.ρ.asModule) (x : M.V) :
    (contragredientIntDualRep F H M).asModuleEquiv (contragredientIntDualEquiv F H M Φ) x =
      (Φ (M.ρ.asModuleEquiv.symm x)).coeff 1 := rfl

def dualIntHom {M N : Rep ℤ (H ≃ₐ[F] H)} (f : M ⟶ N) :
    (contragredientIntDualRep F H N).asModule →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (contragredientIntDualRep F H M).asModule :=
  let eM := (contragredientIntDualRep F H M).asModuleEquiv
  let eN := (contragredientIntDualRep F H N).asModuleEquiv
  monoidAlgebraLinearMap
    { toFun := fun y ↦ eM.symm ((eN y).comp f.hom.toAddMonoidHom)
      map_zero' := eM.injective (AddMonoidHom.ext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ eM.injective (AddMonoidHom.ext fun _ ↦ by simp) }
    fun g y ↦ by
      apply eM.injective
      change eM (eM.symm ((eN (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g • y)).comp f.hom.toAddMonoidHom)) =
        eM (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g • eM.symm ((eN y).comp f.hom.toAddMonoidHom))
      rw [eM.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
        Representation.asAlgebraHom_single_one, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_single_one, eM.apply_symm_apply]
      exact AddMonoidHom.ext fun m ↦ congrArg (eN y) (Rep.hom_comm_apply f g⁻¹ m).symm

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
@[simp]
lemma dualIntHom_apply {M N : Rep ℤ (H ≃ₐ[F] H)} (f : M ⟶ N)
    (y : (contragredientIntDualRep F H N).asModule) (m : M.V) :
    (contragredientIntDualRep F H M).asModuleEquiv (dualIntHom F H f y) m =
      (contragredientIntDualRep F H N).asModuleEquiv y (f.hom m) := rfl

private lemma dual_surjective_of_free {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {mC : Module ℤ C} [Module.Free ℤ C] (i : A →+ B) (p : B →+ C)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (φ : A →+ ℤ) : ∃ ψ : B →+ ℤ, ψ.comp i = φ := by
  obtain rfl : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  have : Module.Projective ℤ C := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p.toIntLinearMap .id hp
  have hsc (c : C) : p (s c) = c := LinearMap.congr_fun hs c
  let j : A × C →+ B :=
    { toFun := fun x ↦ i x.1 + s x.2, map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hj : Function.Bijective j := by
    refine ⟨(injective_iff_map_eq_zero j).2 fun ⟨a, c⟩ h ↦ ?_, fun b ↦ ?_⟩
    · have h0 : p (i a + s c) = 0 := by rw [show i a + s c = j (a, c) from rfl, h, map_zero]
      rw [map_add, (hex _).2 ⟨a, rfl⟩, zero_add, hsc c] at h0
      subst h0; exact Prod.ext (hi (by simpa [j] using h)) rfl
    · obtain ⟨a, ha⟩ := (hex _).1 (show p (b - s (p b)) = 0 by rw [map_sub, hsc (p b), sub_self])
      exact ⟨(a, p b), by simp [j, ha]⟩
  let e := AddEquiv.ofBijective j hj
  refine ⟨(φ.coprod 0).comp e.symm.toAddMonoidHom, AddMonoidHom.ext fun a ↦ ?_⟩
  have ha : e (a, 0) = i a := by simp [e, j]
  change (φ.coprod 0) (e.symm (i a)) = φ a; rw [← ha, e.symm_apply_apply]; simp

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
lemma dualIntHom_surjective_of_shortExact {S : ShortComplex (Rep ℤ (H ≃ₐ[F] H))}
    (h : S.ShortExact) [Module.Free ℤ S.X₃.V] : Function.Surjective (dualIntHom F H S.f) := fun y ↦ by
  let eM := (contragredientIntDualRep F H S.X₁).asModuleEquiv
  let eN := (contragredientIntDualRep F H S.X₂).asModuleEquiv
  obtain ⟨ψ, hψ⟩ := dual_surjective_of_free S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom
    ((Rep.mono_iff_injective _).1 h.mono_f) ((Rep.epi_iff_surjective _).1 h.epi_g)
    ((Rep.exact_iff_function_exact _).1 h.exact) (eM y)
  exact ⟨eN.symm ψ, eM.injective (AddMonoidHom.ext fun m ↦ by
    dsimp only [eM]; rw [dualIntHom_apply, eN.apply_symm_apply]; exact DFunLike.congr_fun hψ m)⟩

lemma dual_factor_of_exact_surjective {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (i : A →+ B) (p : B →+ C) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (φ : B →+ ℤ) (hφ : φ.comp i = 0) :
    ∃ ψ : C →+ ℤ, ψ.comp p = φ := by
  have hle : LinearMap.ker p.toIntLinearMap ≤ LinearMap.ker φ.toIntLinearMap := fun b hb ↦ by
    obtain ⟨a, rfl⟩ := (hex b).1 hb; exact DFunLike.congr_fun hφ a
  let hp' : Function.Surjective p.toIntLinearMap := hp
  let q := (p.toIntLinearMap.quotKerEquivOfSurjective hp').symm
  let lift := (LinearMap.ker p.toIntLinearMap).liftQ φ.toIntLinearMap hle
  refine ⟨(lift.comp q.toLinearMap).toAddMonoidHom, AddMonoidHom.ext fun b ↦ ?_⟩
  have hqp : q (p.toIntLinearMap b) = Submodule.Quotient.mk b := by
    apply (p.toIntLinearMap.quotKerEquivOfSurjective hp').injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  change lift (q (p.toIntLinearMap b)) = φ b; rw [hqp]; rfl

end Helpers

end Lib.BrumerStark.RitterWeiss
