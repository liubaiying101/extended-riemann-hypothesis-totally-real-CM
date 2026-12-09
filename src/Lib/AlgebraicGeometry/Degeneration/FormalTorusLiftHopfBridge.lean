module

public import Lib.AlgebraicGeometry.Degeneration.FormalTorusHopfBase
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import Lib.AlgebraicGeometry.Degeneration.FormalTorusHopfLift
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Hopf-Algebra Bridge for Square-Zero Torus Lifting

Bridges `FormalTorusHopfLift.existsUnique_monoidAlgebra_hopfEquiv_lift` to Mathlib's `Bialgebra`
and `CommHopfAlgCat`:
* `commBialgDataOfBialgebra`: canonical `CommBialgData` from a Mathlib `Bialgebra`.
* `bijective_of_sqZero_lift_monoidAlgebra`: any `AlgHom` `B →ₐ[R] R[M]` from a flat `R`-algebra
  reducing mod a square-zero ideal to an equivalence is bijective.
* `existsUnique_hopfHom_lift_of_sqZero`: unique lifting of a `CommHopfAlgCat` isomorphism
  `S ⊗[R] B ≅ S[M]` along a surjective square-zero ring map `R → S`.
* `isIso_of_sqZero_hopfHom_lift`: any such lift is automatically an isomorphism.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

/-- Canonical `CommBialgData` structure extracted from a Mathlib `Bialgebra`. -/
noncomputable def commBialgDataOfBialgebra (R B : Type*) [CommRing R] [CommRing B]
    [Bialgebra R B] : CommBialgData R B where
  comul := Bialgebra.comulAlgHom R B
  counit := Bialgebra.counitAlgHom R B
  coassoc := by
    apply AlgHom.toLinearMap_injective
    exact Coalgebra.coassoc
  counit_left := by
    apply AlgHom.toLinearMap_injective
    ext b
    change TensorProduct.lid R B ((Coalgebra.counit.rTensor B) (Coalgebra.comul b)) = b
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  counit_right := by
    apply AlgHom.toLinearMap_injective
    ext b
    change TensorProduct.rid R B ((Coalgebra.counit.lTensor B) (Coalgebra.comul b)) = b
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

private lemma commBialgData_ext {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {H₁ H₂ : CommBialgData R B} (h1 : H₁.comul = H₂.comul) (h2 : H₁.counit = H₂.counit) :
    H₁ = H₂ := by
  cases H₁; cases H₂; congr

lemma commBialgDataOfBialgebra_monoidAlgebra (R M : Type*) [CommRing R] [CommMonoid M] :
    commBialgDataOfBialgebra R (MonoidAlgebra R M) = monoidAlgebraBialgData R M := by
  apply commBialgData_ext
  · apply (MonoidAlgebra.lift R _ M).symm.injective; ext m
    simp [commBialgDataOfBialgebra, monoidAlgebraBialgData]
  · apply (MonoidAlgebra.lift R _ M).symm.injective; ext m
    simp [commBialgDataOfBialgebra, monoidAlgebraBialgData]

private lemma mem_idealMap_monoidAlgebra_of_mapRingHom_eq_zero {R M : Type*} [CommRing R]
    [CommMonoid M] (I : Ideal R) {p : MonoidAlgebra R M}
    (hp : MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk I) p = 0) :
    p ∈ I.map (algebraMap R (MonoidAlgebra R M)) := by
  classical
  let c : M →₀ R := (MonoidAlgebra.coeffLinearEquiv R) p
  have hsum : p = ∑ m ∈ c.support, (c m) • MonoidAlgebra.single m (1 : R) := by
    apply (MonoidAlgebra.coeffLinearEquiv R).injective
    rw [map_sum]
    conv_lhs => change c; rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul]; ext k
    change (Finsupp.single m (c m)) k = c m * (MonoidAlgebra.single m (1 : R)).coeff k
    simp [Finsupp.single_apply, MonoidAlgebra.coeff_single]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hm : c m ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    have hcoeff := congrArg (fun q ↦ q.coeff m) hp
    simpa [c, MonoidAlgebra.coeffLinearEquiv, MonoidAlgebra.coeff_mapRingHom] using hcoeff
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hm)

/-- Any `R`-algebra map `B →ₐ[R] R[M]` from a flat `R`-algebra that reduces mod a square-zero ideal
to an algebra equivalence is automatically bijective. -/
theorem bijective_of_sqZero_lift_monoidAlgebra {R B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] {I : Ideal R} (hI : I ^ 2 = ⊥) [CommMonoid M]
    (e₀ : (B ⧸ I.map (algebraMap R B)) ≃ₐ[R ⧸ I] MonoidAlgebra (R ⧸ I) M)
    (φ : B →ₐ[R] MonoidAlgebra R M)
    (hφ : ∀ b : B, MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk I) (φ b) =
      e₀ (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) :
    Function.Bijective φ := by
  classical
  let mkR := Ideal.Quotient.mk I
  let mkB := Ideal.Quotient.mk (I.map (algebraMap R B))
  let eB : (B ⧸ I.map (algebraMap R B)) ≃ₗ[R ⧸ I] (M →₀ (R ⧸ I)) :=
    e₀.toLinearEquiv ≪≫ₗ MonoidAlgebra.coeffLinearEquiv (R ⧸ I)
  let a : M → B := fun m ↦ Classical.choose (Ideal.Quotient.mk_surjective
    (e₀.symm (MonoidAlgebra.single m 1)))
  have ha : ∀ m, mkB (a m) = e₀.symm (MonoidAlgebra.single m 1) :=
    fun m ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective _)
  have ha_sub : ∀ m, φ (a m) - MonoidAlgebra.single m (1 : R) ∈
      I.map (algebraMap R (MonoidAlgebra R M)) := fun m ↦
    mem_idealMap_monoidAlgebra_of_mapRingHom_eq_zero I (by
      rw [map_sub, hφ, ha, AlgEquiv.apply_symm_apply]; simp)
  constructor
  · intro b₁ b₂ h12
    set b := b₁ - b₂
    have hb0 : φ b = 0 := by simp [b, h12]
    have hb_mem : b ∈ I.map (algebraMap R B) := Ideal.Quotient.eq_zero_iff_mem.mp <|
      e₀.injective (by rw [← hφ, hb0, map_zero, map_zero])
    let d := flatIdealFinsuppEquiv hI eB ⟨b, hb_mem⟩
    have hb_sum : b = ∑ m ∈ d.support, (d m).1 • a m :=
      flatIdeal_eq_sum hI eB a (fun m ↦ by simpa [eB] using ha m) hb_mem
    have hφb : φ b = ∑ m ∈ d.support, MonoidAlgebra.single m (d m).1 := by
      conv_lhs => rw [hb_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsm := smul_linearMap_eq_of_sub_mem hI (d m).2 LinearMap.id (ha_sub m)
      simp only [LinearMap.id_apply] at hsm
      rw [map_smul, hsm]; simp
    have hd0 : d = 0 := Finsupp.ext fun m ↦ Subtype.ext <| by
      let evm : MonoidAlgebra R M →ₗ[R] R :=
        (Finsupp.lapply m).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
      have hm := congrArg evm (hb0.symm.trans hφb)
      rw [map_zero, map_sum] at hm
      by_cases hmem : m ∈ d.support
      · rw [Finset.sum_eq_single m
          (fun k _ hk ↦ by
            change (MonoidAlgebra.single k (d k).1).coeff m = 0
            simp [MonoidAlgebra.coeff_single, hk.symm])
          (fun h ↦ (h hmem).elim)] at hm
        change 0 = (MonoidAlgebra.single m (d m).1).coeff m at hm
        simpa [MonoidAlgebra.coeff_single] using hm.symm
      · exact congrArg Subtype.val (Finsupp.notMem_support_iff.mp hmem)
    exact sub_eq_zero.mp (congrArg Subtype.val ((flatIdealFinsuppEquiv hI eB).injective
      (by simpa [d] using hd0)))
  · intro p
    obtain ⟨b₁, hb₁⟩ := Ideal.Quotient.mk_surjective (e₀.symm (MonoidAlgebra.mapRingHom M mkR p))
    have hsub : p - φ b₁ ∈ I.map (algebraMap R (MonoidAlgebra R M)) :=
      mem_idealMap_monoidAlgebra_of_mapRingHom_eq_zero I (by
        rw [map_sub, hφ, hb₁, AlgEquiv.apply_symm_apply, sub_self])
    have hI_range : ∀ x ∈ I.map (algebraMap R (MonoidAlgebra R M)), ∃ c : B, φ c = x := by
      intro x hx
      have hx' : x ∈ I • (⊤ : Submodule R (MonoidAlgebra R M)) := by rwa [Ideal.smul_top_eq_map]
      refine Submodule.smul_induction_on hx' (fun r hr q _ ↦ ?_)
        (fun _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩)
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e₀.symm (MonoidAlgebra.mapRingHom M mkR q))
      have hqc : φ c - q ∈ I.map (algebraMap R (MonoidAlgebra R M)) :=
        mem_idealMap_monoidAlgebra_of_mapRingHom_eq_zero I (by
          rw [map_sub, hφ, hc, AlgEquiv.apply_symm_apply, sub_self])
      exact ⟨r • c, by rw [map_smul]; exact smul_linearMap_eq_of_sub_mem hI hr LinearMap.id hqc⟩
    obtain ⟨c, hc⟩ := hI_range _ hsub
    exact ⟨b₁ + c, by rw [map_add, hc, add_sub_cancel]⟩

private noncomputable def ringEquivMonoidAlgebraEquiv {R₁ R₂ M : Type*} [CommRing R₁] [CommRing R₂]
    [CommMonoid M] (e : R₁ ≃+* R₂) : MonoidAlgebra R₁ M ≃+* MonoidAlgebra R₂ M where
  toFun := MonoidAlgebra.mapRingHom M (e : R₁ →+* R₂)
  invFun := MonoidAlgebra.mapRingHom M (e.symm : R₂ →+* R₁)
  left_inv p := by
    rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp]
    have h : (e.symm : R₂ →+* R₁).comp (e : R₁ →+* R₂) = RingHom.id R₁ := by
      ext r; exact e.symm_apply_apply r
    rw [h, MonoidAlgebra.mapRingHom_id]; rfl
  right_inv p := by
    rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp]
    have h : (e : R₁ →+* R₂).comp (e.symm : R₂ →+* R₁) = RingHom.id R₂ := by
      ext r; exact e.apply_symm_apply r
    rw [h, MonoidAlgebra.mapRingHom_id]; rfl
  map_mul' := map_mul _
  map_add' := map_add _

private noncomputable def quotientBaseChangeEquiv {R S B M : Type} [CommRing R] [CommRing S]
    [CommRing B] [HopfAlgebra R B] [CommGroup M] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S))
    (eS : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ≅ .of S (MonoidAlgebra S M)) :
    (B ⧸ (RingHom.ker (algebraMap R S)).map (algebraMap R B)) ≃ₐ[R ⧸ RingHom.ker (algebraMap R S)]
      MonoidAlgebra (R ⧸ RingHom.ker (algebraMap R S)) M := by
  let I := RingHom.ker (algebraMap R S)
  let q : R ⧸ I ≃+* S := RingHom.quotientKerEquivOfSurjective hπ
  have hq : ∀ r : R, q (Ideal.Quotient.mk I r) = algebraMap R S r := fun _ ↦ rfl
  let qt := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  let fwd := Algebra.TensorProduct.mapRingHom (RingHom.id R) (q : R ⧸ I →+* S) (RingHom.id B)
    (RingHom.ext fun r ↦ hq r) rfl
  let bwd := Algebra.TensorProduct.mapRingHom (RingHom.id R) (q.symm : S →+* R ⧸ I) (RingHom.id B)
    (RingHom.ext fun r ↦ q.injective (by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      exact (hq r).symm)) rfl
  let qBase : (R ⧸ I) ⊗[R] B ≃+* S ⊗[R] B :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r₀ b => simp [fwd, bwd]
        | add x y hx hy => simp [hx, hy]
      right_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul s b => simp [fwd, bwd]
        | add x y hx hy => simp [hx, hy]
      map_mul' := map_mul fwd
      map_add' := map_add fwd }
  let eSRing : S ⊗[R] B ≃+* MonoidAlgebra S M :=
    { toFun := eS.hom.hom.toAlgHom
      invFun := eS.inv.hom.toAlgHom
      left_inv := fun x ↦ congrArg (fun f : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ⟶ _ ↦ f x)
        eS.hom_inv_id
      right_inv := fun x ↦ congrArg (fun f : CommHopfAlgCat.of S (MonoidAlgebra S M) ⟶ _ ↦ f x)
        eS.inv_hom_id
      map_mul' := map_mul _
      map_add' := map_add _ }
  let e₀Ring : (B ⧸ I.map (algebraMap R B)) ≃+* MonoidAlgebra (R ⧸ I) M :=
    qt.toRingEquiv.trans (qBase.trans (eSRing.trans (ringEquivMonoidAlgebraEquiv q.symm)))
  refine { e₀Ring with commutes' := fun r₀ ↦ ?_ }
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
  change MonoidAlgebra.mapRingHom M (q.symm : S →+* R ⧸ I)
      (eS.hom.hom.toAlgHom (fwd (qt (Ideal.Quotient.mk (I.map (algebraMap R B)) (algebraMap R B r))))) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  simp only [fwd, Algebra.TensorProduct.mapRingHom_tmul, RingHom.id_apply, map_one]
  rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R S (S ⊗[R] B),
    AlgHom.commutes]
  rw [← RingHom.comp_apply, MonoidAlgebra.mapRingHom_comp_algebraMap]
  simp [← hq]; rfl

private lemma quotientBaseChangeEquiv_mk {R S B M : Type} [CommRing R] [CommRing S]
    [CommRing B] [HopfAlgebra R B] [CommGroup M] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S))
    (eS : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ≅ .of S (MonoidAlgebra S M))
    (b : B) :
    quotientBaseChangeEquiv hπ eS (Ideal.Quotient.mk ((RingHom.ker (algebraMap R S)).map
      (algebraMap R B)) b) =
      MonoidAlgebra.mapRingHom M ((RingHom.quotientKerEquivOfSurjective hπ).symm : S →+* _)
        (eS.hom (1 ⊗ₜ[R] b)) := by
  let I := RingHom.ker (algebraMap R S)
  let q := RingHom.quotientKerEquivOfSurjective hπ
  change MonoidAlgebra.mapRingHom M (q.symm : S →+* R ⧸ I)
      (eS.hom (Algebra.TensorProduct.mapRingHom (RingHom.id R) (q : R ⧸ I →+* S) (RingHom.id B)
        (RingHom.ext fun _ ↦ rfl) rfl
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
          (Ideal.Quotient.mk _ b)))) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    Algebra.TensorProduct.mapRingHom_tmul, map_one, RingHom.id_apply]

private lemma mapRingHom_quotient_eq_of_baseChange {R S B M : Type} [CommRing R] [CommRing S]
    [CommRing B] [HopfAlgebra R B] [CommGroup M] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S))
    (eS : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ≅ .of S (MonoidAlgebra S M))
    (ψ : B →ₐ[R] MonoidAlgebra R M)
    (hψ : ∀ b : B, MonoidAlgebra.mapRingHom M (algebraMap R S) (ψ b) = eS.hom (1 ⊗ₜ[R] b)) :
    ∀ b : B, MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk (RingHom.ker (algebraMap R S))) (ψ b) =
      quotientBaseChangeEquiv hπ eS
        (Ideal.Quotient.mk ((RingHom.ker (algebraMap R S)).map (algebraMap R B)) b) := fun b ↦ by
  let q := RingHom.quotientKerEquivOfSurjective hπ
  have h1 := congrArg (MonoidAlgebra.mapRingHom M (q.symm : S →+* R ⧸ RingHom.ker (algebraMap R S)))
    (hψ b)
  have hq_symm : (q.symm : S →+* R ⧸ RingHom.ker (algebraMap R S)).comp (algebraMap R S) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap R S)) := by
    ext r; exact q.symm_apply_apply (Ideal.Quotient.mk _ r)
  rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, hq_symm] at h1
  exact h1.trans (quotientBaseChangeEquiv_mk hπ eS b).symm

/-- Given a surjective ring hom `algebraMap R S` with square-zero kernel and a Hopf isomorphism
`S ⊗[R] B ≅ S[M]` where `B` is flat over `R`, there is a unique Hopf morphism `B ⟶ R[M]`
lifting it. -/
theorem existsUnique_hopfHom_lift_of_sqZero {R S B M : Type} [CommRing R] [CommRing S]
    [CommRing B] [HopfAlgebra R B] [Module.Flat R B] [CommGroup M] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S)) (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    (eS : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ≅ .of S (MonoidAlgebra S M)) :
    ∃! φ : CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R (MonoidAlgebra R M),
      ∀ b : B, MonoidAlgebra.mapRingHom M (algebraMap R S) (φ b) = eS.hom (1 ⊗ₜ[R] b) := by
  let I := RingHom.ker (algebraMap R S)
  let q : R ⧸ I ≃+* S := RingHom.quotientKerEquivOfSurjective hπ
  let qs : S →+* R ⧸ I := q.symm
  let e₀ := quotientBaseChangeEquiv hπ eS
  let H := commBialgDataOfBialgebra R B
  have he₀ : (Algebra.TensorProduct.map e₀.toAlgHom e₀.toAlgHom).comp (H.quotient I).comul =
      (monoidAlgebraBialgData (R ⧸ I) M).comul.comp e₀.toAlgHom := by
    apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext; refine RingHom.ext fun b ↦ ?_
    change (Algebra.TensorProduct.map e₀.toAlgHom e₀.toAlgHom)
        ((H.quotient I).comul (Ideal.Quotient.mk _ b)) =
      (monoidAlgebraBialgData (R ⧸ I) M).comul (e₀ (Ideal.Quotient.mk _ b))
    rw [CommBialgData.quotient_comul_mk]
    let m2 := Algebra.TensorProduct.mapRingHom qs (MonoidAlgebra.mapRingHom M qs)
      (MonoidAlgebra.mapRingHom M qs)
      (MonoidAlgebra.mapRingHom_comp_algebraMap qs)
      (MonoidAlgebra.mapRingHom_comp_algebraMap qs)
    have hmap_comul : ∀ p : MonoidAlgebra S M,
        (monoidAlgebraBialgData (R ⧸ I) M).comul (MonoidAlgebra.mapRingHom M qs p) =
          m2 (Bialgebra.comulAlgHom S (MonoidAlgebra S M) p) := fun p ↦ by
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single m s =>
        rw [show MonoidAlgebra.single m s = algebraMap S (MonoidAlgebra S M) s *
            MonoidAlgebra.single m (1 : S) by
              rw [← Algebra.smul_def, MonoidAlgebra.smul_single', mul_one],
          map_mul, map_mul, map_mul, map_mul, AlgHom.commutes]
        have hqs : MonoidAlgebra.mapRingHom M qs (algebraMap S (MonoidAlgebra S M) s) =
            algebraMap (R ⧸ I) (MonoidAlgebra (R ⧸ I) M) (qs s) := by
          rw [← RingHom.comp_apply, MonoidAlgebra.mapRingHom_comp_algebraMap]; rfl
        have hcomul_single : Bialgebra.comulAlgHom S (MonoidAlgebra S M)
            (MonoidAlgebra.single m (1 : S)) =
            MonoidAlgebra.single m (1 : S) ⊗ₜ[S] MonoidAlgebra.single m (1 : S) := by
          change (commBialgDataOfBialgebra S (MonoidAlgebra S M)).comul _ = _
          rw [commBialgDataOfBialgebra_monoidAlgebra, monoidAlgebraBialgData_comul_single]
        rw [hqs, AlgHom.commutes, hcomul_single]
        simp only [m2, MonoidAlgebra.mapRingHom_single, map_one, monoidAlgebraBialgData_comul_single,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.mapRingHom_tmul]
        rw [hqs]
    have hRHS : (monoidAlgebraBialgData (R ⧸ I) M).comul (e₀ (Ideal.Quotient.mk _ b)) =
        m2 ((Algebra.TensorProduct.map eS.hom.hom.toAlgHom eS.hom.hom.toAlgHom)
          (Bialgebra.comulAlgHom S (S ⊗[R] B) (1 ⊗ₜ[R] b))) := by
      dsimp only [e₀]
      rw [quotientBaseChangeEquiv_mk, show ((RingHom.quotientKerEquivOfSurjective hπ).symm : S →+* _) =
        qs from rfl, hmap_comul]
      have hc := AlgHom.congr_fun eS.hom.hom.map_comp_comulAlgHom (1 ⊗ₜ[R] b)
      simp only [AlgHom.comp_apply] at hc
      exact congrArg m2 hc.symm
    rw [hRHS, TensorProduct.comulAlgHom_baseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (Algebra.TensorProduct.map e₀.toAlgHom e₀.toAlgHom)
        (quotientMap2 I B B (Bialgebra.comulAlgHom R B b)) = _
    induction Bialgebra.comulAlgHom R B b using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b₁ b₂ =>
      simp only [quotientMap2_tmul]
      rw [Algebra.TensorProduct.map_tmul]
      dsimp only [AlgEquiv.coe_toAlgHom, e₀]
      rw [quotientBaseChangeEquiv_mk, quotientBaseChangeEquiv_mk]
      simp only [AlgebraTensorModule.distribBaseChange_tmul, Algebra.TensorProduct.map_tmul,
        m2, Algebra.TensorProduct.mapRingHom_tmul, qs]
      rfl
  obtain ⟨e, ⟨he_comul, he_counit, he_mod⟩, he_uniq⟩ :=
    existsUnique_monoidAlgebra_hopfEquiv_lift hker H e₀ he₀
  have hcomul_eq : (monoidAlgebraBialgData R M).comul =
      Bialgebra.comulAlgHom R (MonoidAlgebra R M) := by
    rw [← commBialgDataOfBialgebra_monoidAlgebra]; rfl
  have hcounit_eq : (monoidAlgebraBialgData R M).counit =
      Bialgebra.counitAlgHom R (MonoidAlgebra R M) := by
    rw [← commBialgDataOfBialgebra_monoidAlgebra]; rfl
  let φ_bialg : B →ₐc[R] MonoidAlgebra R M :=
    BialgHom.ofAlgHom e.toAlgHom (by rwa [← hcounit_eq]) (by rwa [← hcomul_eq])
  refine ⟨CommHopfAlgCat.ofHom φ_bialg, fun b ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hq_comp : (q : R ⧸ I →+* S).comp (Ideal.Quotient.mk I) = algebraMap R S := rfl
    have h1 := congrArg (MonoidAlgebra.mapRingHom M (q : R ⧸ I →+* S)) (he_mod b)
    rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, hq_comp,
      quotientBaseChangeEquiv_mk] at h1
    have hq_cancel : (q : R ⧸ I →+* S).comp qs = RingHom.id S := by
      ext s; exact q.apply_symm_apply s
    change MonoidAlgebra.mapRingHom M (algebraMap R S) (e b) = _
    rw [h1, ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp,
      show (q : R ⧸ I →+* S).comp ((RingHom.quotientKerEquivOfSurjective hπ).symm : S →+* _) =
        RingHom.id S from hq_cancel, MonoidAlgebra.mapRingHom_id]; rfl
  · have hψ_mod := mapRingHom_quotient_eq_of_baseChange hπ eS ψ.hom.toAlgHom hψ
    have hbij := bijective_of_sqZero_lift_monoidAlgebra hker e₀ ψ.hom.toAlgHom hψ_mod
    let e' := AlgEquiv.ofBijective ψ.hom.toAlgHom hbij
    have he'_eq : e' = e := he_uniq e' ⟨by rw [hcomul_eq]; exact ψ.hom.map_comp_comulAlgHom,
      by rw [hcounit_eq]; exact ψ.hom.counitAlgHom_comp, hψ_mod⟩
    apply CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
    exact AlgHom.ext fun b ↦ congrArg (fun f : B ≃ₐ[R] MonoidAlgebra R M ↦ f b) he'_eq

/-- Any `CommHopfAlgCat` morphism lifting a Hopf isomorphism along a surjective square-zero map
from a flat Hopf algebra is automatically an isomorphism. -/
theorem isIso_of_sqZero_hopfHom_lift {R S B M : Type} [CommRing R] [CommRing S]
    [CommRing B] [HopfAlgebra R B] [Module.Flat R B] [CommGroup M] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S)) (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    (eS : TauCeti.CommHopfAlgCat.baseChange (K := S) (.of R B) ≅ .of S (MonoidAlgebra S M))
    (φ : CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R (MonoidAlgebra R M))
    (hφ : ∀ b : B, MonoidAlgebra.mapRingHom M (algebraMap R S) (φ b) = eS.hom (1 ⊗ₜ[R] b)) :
    IsIso φ := by
  have hbij := bijective_of_sqZero_lift_monoidAlgebra hker (quotientBaseChangeEquiv hπ eS)
    φ.hom.toAlgHom (mapRingHom_quotient_eq_of_baseChange hπ eS φ.hom.toAlgHom hφ)
  let e := BialgEquiv.ofAlgEquiv (AlgEquiv.ofBijective φ.hom.toAlgHom hbij)
    φ.hom.counitAlgHom_comp φ.hom.map_comp_comulAlgHom
  have hEq : φ = (CommHopfAlgCat.isoMk e).hom := by
    apply CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective; ext b; rfl
  rw [hEq]; infer_instance

end Lib.AlgebraicGeometry.Degeneration
