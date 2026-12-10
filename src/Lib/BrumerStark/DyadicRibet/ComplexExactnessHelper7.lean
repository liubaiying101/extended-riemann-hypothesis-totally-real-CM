module

public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper4
public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper6
public import Lib.General.Algebra.Determinantal.BaseChangeNaturality
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Helper part 7 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma tensorChainComplex_deg0_range {R : Type} [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ)
    (eP : P.X 0 ≃ₗ[R] R) (IP : Ideal R)
    (hP : Submodule.map eP.toLinearMap (LinearMap.range (P.d 1 0).hom) = IP)
    (eQ : Q.X 0 ≃ₗ[R] R) (IQ : Ideal R)
    (hQ : Submodule.map eQ.toLinearMap (LinearMap.range (Q.d 1 0).hom) = IQ) :
    ∃ e0 : (tensorChainComplex R P Q).X 0 ≃ₗ[R] R,
      Submodule.map e0.toLinearMap
        (LinearMap.range ((tensorChainComplex R P Q).d 1 0).hom) = IP ⊔ IQ := by
  let eval0 : (∀ p : Fin 1, P.X p.1 ⊗[R] Q.X (0 - p.1)) ≃ₗ[R] P.X 0 ⊗[R] Q.X 0 :=
    { toFun := fun f ↦ f 0
      invFun := fun x p ↦ (Fin.eq_zero p).symm ▸ x
      left_inv := fun f ↦ funext fun p ↦ by obtain rfl := Fin.eq_zero p; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e0 : (tensorChainComplex R P Q).X 0 ≃ₗ[R] R :=
    eval0.trans ((TensorProduct.congr eP eQ).trans (TensorProduct.lid R R))
  refine ⟨e0, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    let x0 : P.X 0 ⊗[R] Q.X 1 := x (0 : Fin 2)
    let x1 : P.X 1 ⊗[R] Q.X 0 := x (1 : Fin 2)
    have hdiff : ((tensorChainComplex R P Q).d 1 0).hom x (0 : Fin 1) =
        TensorProduct.map (P.d 1 0).hom LinearMap.id x1 +
        TensorProduct.map LinearMap.id (Q.d 1 0).hom x0 := by
      rw [tensorChainComplex_d_hom_apply']
      simp only [Fin.val_zero, pow_zero, one_smul, Nat.sub_zero]
      rfl
    change TensorProduct.lid R R (TensorProduct.congr eP eQ (((tensorChainComplex R P Q).d 1 0).hom x (0 : Fin 1))) ∈ _
    rw [hdiff, map_add, map_add]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.mem_sup_left ?_
      generalize x1 = u
      induction u using TensorProduct.inductionOn with
      | add _ _ h1 h2 => rw [map_add, map_add, map_add]; exact Ideal.add_mem _ h1 h2
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.congr_tmul,
          TensorProduct.lid_tmul, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (hP ▸ ⟨(P.d 1 0).hom a, ⟨a, rfl⟩, rfl⟩)
    · refine Ideal.mem_sup_right ?_
      generalize x0 = u
      induction u using TensorProduct.inductionOn with
      | add _ _ h1 h2 => rw [map_add, map_add, map_add]; exact Ideal.add_mem _ h1 h2
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.congr_tmul,
          TensorProduct.lid_tmul, smul_eq_mul]
        exact Ideal.mul_mem_left _ _ (hQ ▸ ⟨(Q.d 1 0).hom b, ⟨b, rfl⟩, rfl⟩)
  · refine sup_le ?_ ?_
    · intro r hr
      rw [← hP] at hr
      obtain ⟨y, ⟨a, rfl⟩, rfl⟩ := hr
      let u1 : (tensorChainComplex R P Q).X 1 := Pi.single (1 : Fin 2) (a ⊗ₜ[R] eQ.symm 1)
      refine ⟨((tensorChainComplex R P Q).d 1 0).hom u1, ⟨u1, rfl⟩, ?_⟩
      change TensorProduct.lid R R (TensorProduct.congr eP eQ (((tensorChainComplex R P Q).d 1 0).hom u1 (0 : Fin 1))) = _
      rw [tensorChainComplex_d_hom_apply']
      have h0 : u1 ⟨0, by omega⟩ = 0 := Pi.single_eq_of_ne (by decide) _
      have h1 : u1 ⟨0 + 1, by omega⟩ = a ⊗ₜ[R] eQ.symm 1 := Pi.single_eq_same (1 : Fin 2) _
      simp only [Fin.val_zero]
      rw [h0, h1, map_zero, smul_zero, add_zero, TensorProduct.map_tmul, qCast_self,
        TensorProduct.congr_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        TensorProduct.lid_tmul, smul_eq_mul, mul_one]
    · intro r hr
      rw [← hQ] at hr
      obtain ⟨y, ⟨b, rfl⟩, rfl⟩ := hr
      let u0 : (tensorChainComplex R P Q).X 1 := Pi.single (0 : Fin 2) (eP.symm 1 ⊗ₜ[R] b)
      refine ⟨((tensorChainComplex R P Q).d 1 0).hom u0, ⟨u0, rfl⟩, ?_⟩
      change TensorProduct.lid R R (TensorProduct.congr eP eQ (((tensorChainComplex R P Q).d 1 0).hom u0 (0 : Fin 1))) = _
      rw [tensorChainComplex_d_hom_apply']
      have h1 : u0 ⟨0 + 1, by omega⟩ = 0 := Pi.single_eq_of_ne (by decide) _
      have h0 : u0 ⟨0, by omega⟩ = eP.symm 1 ⊗ₜ[R] b := Pi.single_eq_same (0 : Fin 2) _
      simp only [Fin.val_zero, pow_zero, one_smul, Nat.sub_zero]
      rw [h1, h0, map_zero, zero_add, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, qCast_self, TensorProduct.congr_tmul, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, smul_eq_mul, one_mul]

noncomputable def extendScalarsIsoLocal {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars f).obj M ≅ ModuleCat.of S (S ⊗[R] M) := by
  subst hf
  let E := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  letI : IsScalarTower R S E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact LinearEquiv.toModuleIso
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S : E ≃ₗ[S] S) (LinearEquiv.refl R M))

lemma extendScalarsIsoLocal_naturality {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f) {M N : ModuleCat.{0} R} (g : M ⟶ N) :
    (ModuleCat.extendScalars f).map g ≫ (extendScalarsIsoLocal f hf N).hom =
      (extendScalarsIsoLocal f hf M).hom ≫ ModuleCat.ofHom (g.hom.baseChange S) := by
  subst hf; exact ModuleCat.ExtendScalars.hom_ext fun _ ↦ rfl

lemma function_exact_rTensor_of_baseChangeComplex_exactAt {R S : Type}
    [CommRing R] [CommRing S] (f : R →+* S) [Algebra R S] (hf : algebraMap R S = f)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) {n : ℕ}
    (hex : (Lib.General.Algebra.Determinantal.baseChangeComplex f C).ExactAt (n + 1)) :
    Function.Exact ((C.d (n + 2) (n + 1)).hom.rTensor S) ((C.d (n + 1) n).hom.rTensor S) := by
  have hbc : Function.Exact
      (((Lib.General.Algebra.Determinantal.baseChangeComplex f C).d (n + 2) (n + 1)).hom)
      (((Lib.General.Algebra.Determinantal.baseChangeComplex f C).d (n + 1) n).hom) :=
    (chainComplex_exactAt_iff_exact _ n).1 hex
  let e : ∀ k, (C.X k ⊗[R] S) ≃+ ((Lib.General.Algebra.Determinantal.baseChangeComplex f C).X k) :=
    fun k ↦ (TensorProduct.comm R (C.X k) S).toAddEquiv.trans
      (extendScalarsIsoLocal f hf (C.X k)).symm.toLinearEquiv.toAddEquiv
  have he_tmul : ∀ k a s, e k (a ⊗ₜ[R] s) = (extendScalarsIsoLocal f hf (C.X k)).inv (s ⊗ₜ[R] a) :=
    fun _ _ _ ↦ rfl
  have hcomm : ∀ (k : ℕ) (x : C.X (k + 1) ⊗[R] S),
      ((Lib.General.Algebra.Determinantal.baseChangeComplex f C).d (k + 1) k).hom (e (k + 1) x) =
        e k (((C.d (k + 1) k).hom.rTensor S) x) := fun k x ↦ by
    induction x using TensorProduct.inductionOn with
    | add _ _ h1 h2 => simp [map_add, h1, h2]
    | tmul a s =>
      rw [he_tmul, LinearMap.rTensor_tmul, he_tmul]
      have hnat := congrArg
        (fun φ ↦ (extendScalarsIsoLocal f hf (C.X k)).inv
          (φ.hom ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv (s ⊗ₜ[R] a))))
        (extendScalarsIsoLocal_naturality f hf (C.d (k + 1) k))
      have hL : (extendScalarsIsoLocal f hf (C.X k)).inv
          (((ModuleCat.extendScalars f).map (C.d (k + 1) k) ≫
            (extendScalarsIsoLocal f hf (C.X k)).hom).hom
            ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv (s ⊗ₜ[R] a))) =
          ((ModuleCat.extendScalars f).map (C.d (k + 1) k)).hom
            ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv (s ⊗ₜ[R] a)) := by
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          Iso.hom_inv_id]
        simp
      have hR : (extendScalarsIsoLocal f hf (C.X k)).inv
          (((extendScalarsIsoLocal f hf (C.X (k + 1))).hom ≫
            ModuleCat.ofHom ((C.d (k + 1) k).hom.baseChange S)).hom
            ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv (s ⊗ₜ[R] a))) =
          (extendScalarsIsoLocal f hf (C.X k)).inv (s ⊗ₜ[R] (C.d (k + 1) k).hom a) := by
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        have hhi : (extendScalarsIsoLocal f hf (C.X (k + 1))).hom
            ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv (s ⊗ₜ[R] a)) = s ⊗ₜ[R] a := by
          change ((extendScalarsIsoLocal f hf (C.X (k + 1))).inv ≫
            (extendScalarsIsoLocal f hf (C.X (k + 1))).hom).hom (s ⊗ₜ[R] a) = _
          simp
        rw [hhi, ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
      rw [hL, hR] at hnat
      exact hnat
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hy' : ((Lib.General.Algebra.Determinantal.baseChangeComplex f C).d (n + 1) n).hom
        (e (n + 1) y) = 0 := by
      rw [hcomm n y, hy, map_zero]
    obtain ⟨w, hw⟩ := (hbc _).1 hy'
    refine ⟨(e (n + 2)).symm w, (e (n + 1)).injective ?_⟩
    rw [← hcomm (n + 1), AddEquiv.apply_symm_apply, hw]
  · rintro ⟨w, rfl⟩
    apply (e n).injective
    rw [← hcomm n, ← hcomm (n + 1), map_zero]
    exact (hbc _).2 ⟨e (n + 2) w, rfl⟩

lemma minorsIdeal2_fBR (sh : MatrixShape) (v : Fin sh.s) :
    Lib.General.Algebra.Determinantal.minorsIdeal2 (fBR sh v) = idealJ'v sh v := by
  refine le_antisymm ?_ ?_
  · rw [Lib.General.Algebra.Determinantal.minorsIdeal2, Ideal.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hx : fBR sh v x 0 = ∑ σ : Fin (sh.m v), x σ * fB sh (sh.colL ⟨v, σ⟩) := by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, mul_comm]
    have hy1 : fBR sh v y 1 = ∑ τ : Fin (sh.m v), y τ * fB' sh ⟨v, τ⟩ := by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, mul_comm]
    have hy0 : fBR sh v y 0 = ∑ τ : Fin (sh.m v), y τ * fB sh (sh.colL ⟨v, τ⟩) := by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, mul_comm]
    have hx1 : fBR sh v x 1 = ∑ σ : Fin (sh.m v), x σ * fB' sh ⟨v, σ⟩ := by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, mul_comm]
    have hexp : fBR sh v x 0 * fBR sh v y 1 - fBR sh v y 0 * fBR sh v x 1 =
        ∑ σ : Fin (sh.m v), ∑ τ : Fin (sh.m v), (x σ * y τ) * BForm sh v σ τ := by
      rw [hx, hy1, hy0, hx1]
      trans (∑ σ : Fin (sh.m v), ∑ τ : Fin (sh.m v),
          (x σ * fB sh (sh.colL ⟨v, σ⟩)) * (y τ * fB' sh ⟨v, τ⟩)) -
        (∑ σ : Fin (sh.m v), ∑ τ : Fin (sh.m v),
          (y τ * fB sh (sh.colL ⟨v, τ⟩)) * (x σ * fB' sh ⟨v, σ⟩))
      · congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_mul]
      · simp only [← Finset.sum_sub_distrib, BForm]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        ring
    rw [SetLike.mem_coe, hexp]
    refine Ideal.sum_mem _ fun σ _ ↦ Ideal.sum_mem _ fun τ _ ↦ ?_
    by_cases hst : σ = τ
    · subst hst; simp [BForm]
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ, τ, hst, rfl⟩)
  · rw [idealJ'v, Ideal.span_le]
    rintro _ ⟨σ, τ, _, rfl⟩
    have h0 : ∀ i, fBR sh v (Pi.single i 1) 0 = fB sh (sh.colL ⟨v, i⟩) := fun i ↦ by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, Pi.single_apply]
    have h1 : ∀ i, fBR sh v (Pi.single i 1) 1 = fB' sh ⟨v, i⟩ := fun i ↦ by
      rw [fBR_eq_toLin']; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fBRMat, Pi.single_apply]
    exact Ideal.subset_span ⟨Pi.single σ 1, Pi.single τ 1, by simp [BForm, h0, h1]⟩

lemma brFactorC_deg0_range (sh : MatrixShape) (v : Fin sh.s) :
    ∃ e0 : (brFactorC sh v).X 0 ≃ₗ[RPoly sh] RPoly sh,
      Submodule.map e0.toLinearMap (LinearMap.range ((brFactorC sh v).d 1 0).hom) = idealJ'v sh v := by
  let e : ⋀[RPoly sh]^2 (Fin 2 → RPoly sh) ≃ₗ[RPoly sh] RPoly sh :=
    (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
  have hdet (x y : Fin (sh.m v) → RPoly sh) :
      e (exteriorPower.map 2 (fBR sh v) (exteriorPower.ιMulti (RPoly sh) 2 ![x, y])) =
        fBR sh v x 0 * fBR sh v y 1 - fBR sh v y 0 * fBR sh v x 1 := by
    have hcomp : fBR sh v ∘ ![x, y] = ![fBR sh v x, fBR sh v y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [exteriorPower.map_apply_ιMulti, hcomp]
    dsimp only [e]
    rw [Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply, Matrix.det_fin_two]
    simp; ring
  have hmem (z : ⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh)) :
      e.toLinearMap (exteriorPower.map 2 (fBR sh v) z) ∈
        Lib.General.Algebra.Determinantal.minorsIdeal2 (fBR sh v) := by
    have hx : z ∈ Submodule.span (RPoly sh) (Set.range (exteriorPower.ιMulti (RPoly sh) 2)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, rfl⟩ := hy
      exact Ideal.subset_span ⟨w 0, w 1, by
        have hw : ![w 0, w 1] = w := funext fun i ↦ by fin_cases i <;> rfl
        simpa [hw] using hdet (w 0) (w 1)⟩
    | zero => rw [map_zero, map_zero]; exact Ideal.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add, map_add]; exact Ideal.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  refine ⟨e, ?_⟩
  rw [← minorsIdeal2_fBR sh v]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hmem ((TensorProduct.lid (RPoly sh) (⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh))) (x Fin.elim0))
  · rw [Lib.General.Algebra.Determinantal.minorsIdeal2, Ideal.span_le]
    rintro _ ⟨x, y, rfl⟩
    refine ⟨exteriorPower.map 2 (fBR sh v) (exteriorPower.ιMulti (RPoly sh) 2 ![x, y]),
      ⟨fun _ ↦ (1 : RPoly sh) ⊗ₜ[RPoly sh] exteriorPower.ιMulti (RPoly sh) 2 ![x, y], ?_⟩, hdet x y⟩
    change exteriorPower.map 2 (fBR sh v) ((TensorProduct.lid (RPoly sh) _) ((1 : RPoly sh) ⊗ₜ[RPoly sh] _)) = _
    simp

lemma brTensorListC_spec (sh : MatrixShape) :
    ∀ (l : List (Fin sh.s)), l.Nodup →
      (∀ q : ℕ, (brTensorListC sh l).ExactAt (q + 1)) ∧
      (∀ q : ℕ, Module.Flat (RPoly sh) ((brTensorListC sh l).X q)) ∧
      (∃ e0 : (brTensorListC sh l).X 0 ≃ₗ[RPoly sh] RPoly sh,
        Submodule.map e0.toLinearMap (LinearMap.range ((brTensorListC sh l).d 1 0).hom) =
          idealL sh l)
  | [], _ => by
    refine ⟨fun q ↦ ?_, fun q ↦ ?_,
      (LinearEquiv.refl (RPoly sh) (RPoly sh) : (brTensorListC sh []).X 0 ≃ₗ[RPoly sh] RPoly sh), ?_⟩
    · rw [chainComplex_exactAt_iff_exact]
      have hsub1 : Subsingleton ((brTensorListC sh []).X (q + 1)) :=
        inferInstanceAs (Subsingleton PUnit)
      intro x
      refine ⟨fun _ ↦ ⟨0, @Subsingleton.elim _ hsub1 _ _⟩,
        fun _ ↦ by rw [@Subsingleton.elim _ hsub1 x 0, map_zero]⟩
    · cases q with
      | zero => exact show Module.Flat (RPoly sh) (RPoly sh) from inferInstance
      | succ k =>
        let e : ((brTensorListC sh []).X (k + 1)) ≃ₗ[RPoly sh] (Empty →₀ RPoly sh) :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ PUnit.unit
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ Finsupp.ext fun a ↦ a.elim
            map_add' := fun _ _ ↦ (add_zero (0 : Empty →₀ RPoly sh)).symm
            map_smul' := fun r _ ↦ by
              change (0 : Empty →₀ RPoly sh) = r • (0 : Empty →₀ RPoly sh)
              rw [smul_zero] }
        let : Module.Free (RPoly sh) ((brTensorListC sh []).X (k + 1)) := Module.Free.of_equiv e.symm
        exact Module.Flat.of_free
    · have h0 : LinearMap.range ((brTensorListC sh []).d 1 0).hom = ⊥ := by
        rw [LinearMap.range_eq_bot]; ext x
        have hsub1 : Subsingleton ((brTensorListC sh []).X 1) :=
          inferInstanceAs (Subsingleton PUnit)
        rw [@Subsingleton.elim _ hsub1 x 0, map_zero, LinearMap.zero_apply]
      rw [h0, Submodule.map_bot, idealL]
      simp
  | v :: vs, hl => by
    have hnodup := List.nodup_cons.mp hl
    obtain ⟨hQex, hQflat, eQ0, hQ0⟩ := brTensorListC_spec sh vs hnodup.2
    let R := RPoly sh
    let P := brFactorC sh v
    let Q := brTensorListC sh vs
    have hPflat : ∀ q, Module.Flat R (P.X q) := fun q ↦ barBRObj_flat R q
    obtain ⟨eP0, hP0⟩ := brFactorC_deg0_range sh v
    let M := R ⧸ idealL sh vs
    let π : Q.X 0 →ₗ[R] M := (Submodule.mkQ (idealL sh vs)).comp eQ0.toLinearMap
    have hπ_surj : Function.Surjective π := (Submodule.mkQ_surjective _).comp eQ0.surjective
    have hπ_exact : Function.Exact (Q.d 1 0).hom π := by
      rw [LinearMap.exact_iff]
      have hker : LinearMap.ker π = Submodule.comap eQ0.toLinearMap (idealL sh vs) := by
        dsimp only [π]; rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      rw [hker, ← hQ0, Submodule.comap_map_eq_of_injective eQ0.injective]
    refine ⟨fun q ↦ ?_, fun q ↦ tensorChainComplex_flat R hPflat hQflat q, ?_⟩
    · have hexBC := quot_barBRComplex_exactAt sh vs hnodup.2 v hnodup.1 q
      obtain ⟨iso⟩ := Lib.General.Algebra.Determinantal.barBRComplexBaseChangeIso
        (Ideal.Quotient.mk (idealL sh vs)) (fBRMat sh v)
      have hbc : (Lib.General.Algebra.Determinantal.baseChangeComplex
          (Ideal.Quotient.mk (idealL sh vs)) P).ExactAt (q + 1) := by
        have hP : P = Lib.General.Algebra.Determinantal.barBRComplex (Matrix.toLin' (fBRMat sh v)) := by
          dsimp only [P, brFactorC]; rw [fBR_eq_toLin']
        rw [hP]
        exact HomologicalComplex.ExactAt.of_iso hexBC iso.symm
      have hPM := function_exact_rTensor_of_baseChangeComplex_exactAt
        (Ideal.Quotient.mk (idealL sh vs)) rfl P hbc
      exact tensorChainComplex_exactAt_of_right_exact P Q π hπ_surj hπ_exact hPflat hQex hPM
    · obtain ⟨e0, he0⟩ := tensorChainComplex_deg0_range P Q eP0 (idealJ'v sh v) hP0 eQ0 (idealL sh vs) hQ0
      refine ⟨e0, he0.trans (le_antisymm ?_ ?_)⟩
      · refine sup_le ?_ ?_
        · exact le_iSup₂ (f := fun w (_ : w ∈ v :: vs) ↦ idealJ'v sh w) v List.mem_cons_self
        · exact iSup₂_le fun w hw ↦
            le_iSup₂ (f := fun w (_ : w ∈ v :: vs) ↦ idealJ'v sh w) w (List.mem_cons_of_mem v hw)
      · refine iSup₂_le fun w hw ↦ ?_
        rcases List.mem_cons.mp hw with rfl | hw
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun w (_ : w ∈ vs) ↦ idealJ'v sh w) w hw)

/-- **BS2 Prop. 7.13 Step 1b (`L798`)**: the tensor product `brTensorComplexC sh` of all active
Buchsbaum–Rim factors (`m_v ≥ 2`) is exact in all positive degrees over `R_poly`, and its `H₀`
identifies with `MultiBlockQuot sh`. -/
theorem brTensorComplexC_exactAt (sh : MatrixShape) (q : ℕ) :
    (brTensorComplexC sh).ExactAt (q + 1) :=
  (brTensorListC_spec sh (activeBlocks sh) (List.nodup_finRange sh.s |>.filter _)).1 q

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
