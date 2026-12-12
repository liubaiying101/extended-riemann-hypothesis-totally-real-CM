module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Lib.HilbertModularForms.Geometry.DelignePappas.UnramifiedEisenstein
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public section
noncomputable section
open Matrix NumberField
open Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
noncomputable def rmMatrixHom {K : Type} [Field K] {g : ℕ} (m : 𝓞 F → Matrix (Fin g) (Fin g) K)
    (hm1 : m 1 = 1) (hm_add : ∀ a c, m (a + c) = m a + m c) (hm_mul : ∀ a c, m (a * c) = m a * m c) :
    𝓞 F →+* Matrix (Fin g) (Fin g) K :=
  { toFun := m, map_one' := hm1, map_mul' := hm_mul,
    map_zero' := by have h := hm_add 0 0; simpa using h, map_add' := hm_add }

omit [NumberField F] [NumberField.IsTotallyReal F] in
noncomputable def rmMatrixAlgHom {K : Type} [Field K] {g : ℕ} (m : 𝓞 F → Matrix (Fin g) (Fin g) K)
    (hm1 : m 1 = 1) (hm_add : ∀ a c, m (a + c) = m a + m c) (hm_mul : ∀ a c, m (a * c) = m a * m c) :
    (K ⊗[ℤ] 𝓞 F) →ₐ[K] Matrix (Fin g) (Fin g) K :=
  let mhom := rmMatrixHom m hm1 hm_add hm_mul
  have hcomm : ∀ c : K, ∀ a : 𝓞 F, Commute ((Algebra.ofId K _).restrictScalars ℤ c) (mhom.toIntAlgHom a) :=
    fun c a ↦ by ext i j; simp [Algebra.algebraMap_eq_smul_one]
  { (Algebra.TensorProduct.lift ((Algebra.ofId K _).restrictScalars ℤ) mhom.toIntAlgHom hcomm).toRingHom with
    commutes' r := by
      have h := Algebra.TensorProduct.lift_tmul ((Algebra.ofId K (Matrix (Fin g) (Fin g) K)).restrictScalars ℤ)
        mhom.toIntAlgHom hcomm r 1
      rw [map_one, mul_one] at h
      simp [Algebra.TensorProduct.algebraMap_apply] }

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma rmMatrixAlgHom_tmul {K : Type} [Field K] {g : ℕ} (m : 𝓞 F → Matrix (Fin g) (Fin g) K)
    (hm1 : m 1 = 1) (hm_add : ∀ a c, m (a + c) = m a + m c) (hm_mul : ∀ a c, m (a * c) = m a * m c) (a : 𝓞 F) :
    rmMatrixAlgHom m hm1 hm_add hm_mul (1 ⊗ₜ[ℤ] a) = m a := by
  have h := Algebra.TensorProduct.lift_tmul ((Algebra.ofId K (Matrix (Fin g) (Fin g) K)).restrictScalars ℤ)
    (rmMatrixHom m hm1 hm_add hm_mul).toIntAlgHom (fun c x ↦ by ext i j; simp [Algebra.algebraMap_eq_smul_one]) 1 a
  rw [map_one, one_mul] at h
  dsimp only [rmMatrixAlgHom]
  exact h

lemma idempotent_charpoly {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (T : Module.End K M) (hT : ∀ v, T (T v) = T v) :
    T.charpoly = (Polynomial.X - 1) ^ Module.finrank K (LinearMap.range T) *
      Polynomial.X ^ Module.finrank K (LinearMap.ker T) := by
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) :=
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun v ⟨⟨w, hw⟩, hv⟩ ↦ by
      have : T v = 0 := LinearMap.mem_ker.mp hv; rw [← hw, hT w, hw] at this; exact this ▸ Submodule.zero_mem _),
     codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦
      Submodule.mem_sup.mpr ⟨T v, ⟨v, rfl⟩, v - T v, by simp [hT], add_sub_cancel _ _⟩)⟩
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range T) (LinearMap.ker T) hcompl
  let F₁ : Module.End K (LinearMap.range T) := T.restrict fun _ ⟨w, hw⟩ ↦ ⟨T w, by simp [hw]⟩
  let F₂ : Module.End K (LinearMap.ker T) := T.restrict fun _ hv ↦ by simp [LinearMap.mem_ker.mp hv]
  have hF₁ : F₁ = LinearMap.id := by ext ⟨v, w, rfl⟩; simp [F₁, hT]
  have hF₂ : F₂ = 0 := by ext ⟨v, hv⟩; simp [F₂, LinearMap.mem_ker.mp hv]
  have hconj : F₁.prodMap F₂ = e.symm.conj T := LinearMap.ext fun ⟨⟨x₁, ⟨w, hw⟩⟩, ⟨x₂, hx₂⟩⟩ ↦ by
    apply e.injective
    change e (F₁ ⟨x₁, ⟨w, hw⟩⟩, F₂ ⟨x₂, hx₂⟩) = e (e.symm (T (e (⟨x₁, ⟨w, hw⟩⟩, ⟨x₂, hx₂⟩))))
    rw [e.apply_symm_apply, hF₁, hF₂]
    change (x₁ : M) + 0 = T (x₁ + x₂); simp [← hw, hT w, LinearMap.mem_ker.mp hx₂]
  rw [← e.symm.charpoly_conj T, ← hconj, LinearMap.charpoly_prodMap, hF₁, hF₂]
  let b₁ := Module.Free.chooseBasis K (LinearMap.range T); let b₂ := Module.Free.chooseBasis K (LinearMap.ker T)
  rw [← LinearMap.charpoly_toMatrix _ b₁, ← LinearMap.charpoly_toMatrix _ b₂, LinearMap.toMatrix_id,
    map_zero, Matrix.charpoly_one, Matrix.charpoly_zero, Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂]

omit [IsTotallyReal F] in
lemma exists_cyclic_vec_over_field {K : Type} [Field K] (hdiscr_K : (NumberField.discr F : K) ≠ 0)
    (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
    (mK : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) K)
    (hm1 : mK 1 = 1) (hm_add : ∀ a c, mK (a + c) = mK a + mK c) (hm_mul : ∀ a c, mK (a * c) = mK a * mK c)
    (hchar_m : ∀ c : Fin (Module.finrank ℚ F) → K,
      (∑ j, c j • mK (b j)).charpoly =
        (∑ j, c j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom K)).charpoly) :
    ∃ vK : Fin (Module.finrank ℚ F) → K, (Matrix.of fun k j ↦ (mK (b j) *ᵥ vK) k).det ≠ 0 := by
  classical
  let g := Module.finrank ℚ F; let bK := Algebra.TensorProduct.basis K b
  let actK := rmMatrixAlgHom mK hm1 hm_add hm_mul
  have hact_tmul := rmMatrixAlgHom_tmul mK hm1 hm_add hm_mul
  have hlm (a : 𝓞 F) : Algebra.leftMulMatrix bK (1 ⊗ₜ[ℤ] a) = (Algebra.leftMulMatrix b a).map (Int.castRingHom K) := by
    have hrep (x : 𝓞 F) (i : Fin g) : bK.repr (1 ⊗ₜ[ℤ] x) i = (b.repr x i : K) := by
      have hsum : (1 ⊗ₜ[ℤ] x : K ⊗[ℤ] 𝓞 F) = ∑ l, (b.repr x l : K) • bK l := by
        conv_lhs => rw [← b.sum_repr x, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Algebra.TensorProduct.includeRight_apply (R := ℤ), map_zsmul,
          Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', zsmul_one,
          Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsum, map_sum]; simp [bK.repr_self, Finsupp.single_apply]
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrep]; rfl
  have hchar (u : K ⊗[ℤ] 𝓞 F) : (actK u).charpoly = (Algebra.leftMulMatrix bK u).charpoly := by
    have hu : u = ∑ j, bK.repr u j • (1 ⊗ₜ[ℤ] b j) := by simpa [bK] using (bK.sum_repr u).symm
    conv_lhs => rw [hu, map_sum]; simp only [map_smul, actK, hact_tmul]
    conv_rhs => rw [hu, map_sum]; simp only [map_smul, hlm]
    exact hchar_m fun j ↦ bK.repr u j
  have : IsReduced (K ⊗[ℤ] 𝓞 F) := ⟨fun z ⟨n, hn⟩ ↦ by
    have htr (i : Fin g) : ∑ j, Algebra.trace K (K ⊗[ℤ] 𝓞 F) (bK i * bK j) * bK.repr z j = 0 := by
      have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent (⟨n, by
        rw [← map_pow, mul_pow, hn, mul_zero, map_zero]⟩ :
        IsNilpotent (Algebra.lmul K (K ⊗[ℤ] 𝓞 F) (bK i * z)))).eq_zero
      rw [← h0]; conv_rhs => rw [← bK.sum_repr z]
      rw [Finset.mul_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have h_tr_eq (a : 𝓞 F) : Algebra.trace K (K ⊗[ℤ] 𝓞 F) (1 ⊗ₜ[ℤ] a) = (Algebra.trace ℤ (𝓞 F) a : K) := by
      rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace b, hlm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply]; rw [← map_sum]; rfl
    have hdet : (Matrix.of fun i j ↦ Algebra.trace K (K ⊗[ℤ] 𝓞 F) (bK i * bK j)).det ≠ 0 := by
      have h1 : (Matrix.of fun i j ↦ Algebra.trace K (K ⊗[ℤ] 𝓞 F) (bK i * bK j)).det = (NumberField.discr F : K) := by
        rw [← NumberField.discr_eq_discr F b, Algebra.discr_def]
        change _ = (Int.castRingHom K) (Algebra.traceMatrix ℤ b).det
        rw [RingHom.map_det]; congr 1; ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Algebra.traceMatrix_apply,
          Algebra.traceForm_apply, show bK i * bK j = 1 ⊗ₜ[ℤ] (b i * b j) by simp [bK], h_tr_eq]; rfl
      exact h1 ▸ hdiscr_K
    exact bK.repr.injective (by simpa using Matrix.eq_zero_of_mulVec_eq_zero hdet (funext htr))⟩
  let SpecA := {I : Ideal (K ⊗[ℤ] 𝓞 F) | I.IsPrime}
  have : Module.Finite K (K ⊗[ℤ] 𝓞 F) := Module.Finite.of_basis bK
  have : IsNoetherianRing (K ⊗[ℤ] 𝓞 F) := Algebra.FiniteType.isNoetherianRing K _
  have hmax (I : SpecA) : I.val.IsMaximal :=
    have : I.val.IsPrime := I.2
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient I.val).mpr
      ((Algebra.IsIntegral.isField_iff_isField (R := K) (S := (K ⊗[ℤ] 𝓞 F) ⧸ I.val)
        (RingHom.injective _)).mp (Field.toIsField K))
  have : Finite SpecA := (minimalPrimes.finite_of_isNoetherianRing _).subset
    fun I hI ↦ ⟨⟨hI, bot_le⟩, fun J hJ hJI ↦ ((hmax ⟨J, hJ.1⟩).eq_of_le hI.ne_top hJI).ge⟩
  let _ : Fintype SpecA := Fintype.ofFinite SpecA
  have hinf : ⨅ I : SpecA, I.val = ⊥ := by
    rw [← sInf_eq_iInf', ← nilradical_eq_sInf]
    exact eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (mem_nilradical.mp hx).eq_zero
  let e := AlgEquiv.ofRingEquiv (R := K) (f := (RingEquiv.quotientBot _).symm.trans ((Ideal.quotEquivOfEq hinf.symm).trans
    (Ideal.quotientInfRingEquivPiQuotient _ fun I J hne ↦ Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.mpr hne))))
    fun _ ↦ rfl
  have hV_ex (r : SpecA) :
      (∃ v : Fin g → K, actK (e.symm (Pi.single r 1)) *ᵥ v = v ∧ v ≠ 0) ∧
      Module.finrank K (LinearMap.range (actK (e.symm (Pi.single r 1))).mulVecLin) =
        Module.finrank K ((K ⊗[ℤ] 𝓞 F) ⧸ r.val) := by
    let u := e.symm (Pi.single r 1); let Pu := (actK u).mulVecLin; let Lu := Algebra.lmul K (K ⊗[ℤ] 𝓞 F) u
    have hps (a c : (K ⊗[ℤ] 𝓞 F) ⧸ r.val) :
        (Pi.single r a * Pi.single r c : (i : SpecA) → (K ⊗[ℤ] 𝓞 F) ⧸ i.val) = Pi.single r (a * c) := by
      ext s; rcases eq_or_ne s r with rfl | h
      · simp
      · simp [h]
    have hcp : Pu.charpoly = Lu.charpoly := by
      have hPu : Pu = Matrix.toLin' (actK u) := LinearMap.ext fun _ ↦ rfl
      rw [hPu, Matrix.charpoly_toLin', hchar u, ← LinearMap.charpoly_toMatrix Lu bK]; rfl
    have hPu_id (v : Fin g → K) : Pu (Pu v) = Pu v := by
      simp only [Pu, Matrix.mulVecLin_apply]; rw [Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hps, one_mul]
    rw [idempotent_charpoly Pu hPu_id,
      idempotent_charpoly Lu (fun v ↦ by change u * (u * v) = u * v; rw [← mul_assoc, ← map_mul, hps, one_mul]),
      ← Polynomial.C_1] at hcp
    have hm := congrArg (Polynomial.rootMultiplicity (1 : K)) hcp
    simp only [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (1 : K)))
      (pow_ne_zero _ (Polynomial.X_ne_zero (R := K)))), Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by simp : ¬ (Polynomial.X ^ _ : Polynomial K).IsRoot 1), add_zero] at hm
    let eLr : LinearMap.range Lu ≃ₗ[K] ((K ⊗[ℤ] 𝓞 F) ⧸ r.val) :=
      { toFun x := e x.1 r
        invFun y := ⟨e.symm (Pi.single r y), e.symm (Pi.single r y), by change u * _ = _; rw [← map_mul, hps, one_mul]⟩
        left_inv x := Subtype.ext (e.injective (by
          ext s; rcases eq_or_ne s r with rfl | hrs
          · simp
          · obtain ⟨z, hz⟩ := x.2; change u * z = ↑x at hz; rw [← hz, map_mul]; simp [u, hrs]))
        right_inv _ := by simp, map_add' _ _ := by simp, map_smul' _ _ := by simp }
    have hdim : Module.finrank K (LinearMap.range Pu) = Module.finrank K ((K ⊗[ℤ] 𝓞 F) ⧸ r.val) := hm.trans eLr.finrank_eq
    have : r.val.IsPrime := r.2; let _ := Ideal.Quotient.field r.val
    have hne_bot : LinearMap.range Pu ≠ ⊥ := fun h ↦ by
      have h0 : Module.finrank K (LinearMap.range Pu) = 0 := by simp [h]
      have hpos : 0 < Module.finrank K ((K ⊗[ℤ] 𝓞 F) ⧸ r.val) := Module.finrank_pos
      omega
    obtain ⟨v, ⟨w, rfl⟩, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨⟨Pu w, hPu_id w, hv⟩, hdim⟩
  let vr (r : SpecA) := (hV_ex r).1.choose; let vK : Fin g → K := ∑ r : SpecA, vr r
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun j ↦ mK (b j) *ᵥ vK) := fun w _ ↦ by
    rw [show w = ∑ r : SpecA, actK (e.symm (Pi.single r 1)) *ᵥ w from by
      rw [← Matrix.sum_mulVec, ← map_sum, ← map_sum,
        show e.symm (∑ x : SpecA, Pi.single x (1 : (K ⊗[ℤ] 𝓞 F) ⧸ x.val)) = 1
          from e.injective (by simp; ext s; simp), map_one, one_mulVec]]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have : r.val.IsPrime := r.2; let _ := Ideal.Quotient.field r.val
    have hps (a c : (K ⊗[ℤ] 𝓞 F) ⧸ r.val) :
        (Pi.single r a * Pi.single r c : (i : SpecA) → (K ⊗[ℤ] 𝓞 F) ⧸ i.val) = Pi.single r (a * c) := by
      ext s; rcases eq_or_ne s r with rfl | h
      · simp
      · simp [h]
    let f_r : ((K ⊗[ℤ] 𝓞 F) ⧸ r.val) →ₗ[K] LinearMap.range (actK (e.symm (Pi.single r 1))).mulVecLin :=
      { toFun y := ⟨actK (e.symm (Pi.single r y)) *ᵥ vr r,
          ⟨actK (e.symm (Pi.single r y)) *ᵥ vr r, by
            simp only [Matrix.mulVecLin_apply]; rw [Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hps, one_mul]⟩⟩
        map_add' _ _ := by ext i; simp [Pi.single_add, map_add, Matrix.add_mulVec]
        map_smul' _ _ := by ext i; simp [Pi.single_smul, map_smul, Matrix.smul_mulVec] }
    have hf_inj : Function.Injective f_r := (injective_iff_map_eq_zero f_r).mpr fun y hy ↦ by
      by_contra hy0
      have h1 : f_r (y⁻¹ * y) = 0 := Subtype.ext (by
        have hmul : actK (e.symm (Pi.single r y⁻¹)) *ᵥ (f_r y).1 = 0 := by rw [hy, Submodule.coe_zero, mulVec_zero]
        simpa [f_r, Matrix.mulVec_mulVec, ← map_mul, hps] using hmul)
      rw [inv_mul_cancel₀ hy0] at h1
      have hv_fix : actK (e.symm (Pi.single r 1)) *ᵥ vr r = vr r := (hV_ex r).1.choose_spec.1
      exact (hV_ex r).1.choose_spec.2 (by
        change vr r = 0; rw [← hv_fix]; simpa [f_r] using Subtype.ext_iff.mp h1)
    obtain ⟨y, hy⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV_ex r).2.symm).mp hf_inj)
      ⟨actK (e.symm (Pi.single r 1)) *ᵥ w, w, rfl⟩
    have hsum_r : actK (e.symm (Pi.single r y)) *ᵥ vK = actK (e.symm (Pi.single r 1)) *ᵥ w := by
      have : actK (e.symm (Pi.single r y)) *ᵥ vK = actK (e.symm (Pi.single r y)) *ᵥ vr r := by
        simp only [vK, Matrix.mulVec_sum]
        refine Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun hr ↦ absurd (Finset.mem_univ r) hr)
        have hps_ne : Pi.single (M := fun i : SpecA ↦ (K ⊗[ℤ] 𝓞 F) ⧸ i.val) r y * Pi.single s 1 = 0 := by
          ext t; by_cases h1 : t = r <;> by_cases h2 : t = s <;> simp [h1, h2, hsr.symm]
        rw [show vr s = actK (e.symm (Pi.single s 1)) *ᵥ vr s from (hV_ex s).1.choose_spec.1.symm,
          Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hps_ne, map_zero, map_zero, zero_mulVec]
      exact this.trans (Subtype.ext_iff.mp hy)
    rw [← hsum_r, show e.symm (Pi.single r y) = ∑ j, bK.repr (e.symm (Pi.single r y)) j • (1 ⊗ₜ[ℤ] b j)
      from by simpa [bK] using (bK.sum_repr _).symm, map_sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hact_tmul, smul_mulVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b0 := basisOfTopLeSpanOfCardEqFinrank (fun j ↦ mK (b j) *ᵥ vK) hspan (by simp)
  have hunit := ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin g))).mp
    ⟨b0.linearIndependent, b0.span_eq⟩).ne_zero
  refine ⟨vK, ?_⟩
  convert hunit using 2
  rw [Module.Basis.det_apply]; congr 1; ext k j
  simp [b0, Module.Basis.toMatrix_apply, Pi.basisFun_repr, coe_basisOfTopLeSpanOfCardEqFinrank]


section
open scoped TensorProduct

private theorem algEquiv_tensor_adjoinRoot {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (P : Polynomial R) :
    Nonempty ((R' ⊗[R] AdjoinRoot P) ≃ₐ[R'] AdjoinRoot (P.map (algebraMap R R'))) := by
  let P' := P.map (algebraMap R R')
  let i : R →ₐ[R] AdjoinRoot P' := (AdjoinRoot.ofAlgHom R P').comp (Algebra.ofId R R')
  have hic : (i : R →+* AdjoinRoot P') = (AdjoinRoot.of P').comp (algebraMap R R') := rfl
  have hi : P.eval₂ i (AdjoinRoot.root P') = 0 := by
    rw [hic, ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root P'
  let fR : AdjoinRoot P →ₐ[R] AdjoinRoot P' := AdjoinRoot.liftAlgHom P i (AdjoinRoot.root P') hi
  let toFun : R' ⊗[R] AdjoinRoot P →ₐ[R'] AdjoinRoot P' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' _) fR fun _ _ ↦ Commute.all _ _
  have hcomp : (algebraMap R' (R' ⊗[R] AdjoinRoot P)).comp (algebraMap R R') =
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := AdjoinRoot P)).toRingHom.comp
        (AdjoinRoot.of P) := by
    ext r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [← IsScalarTower.algebraMap_apply R R' (R' ⊗[R] AdjoinRoot P),
      ← AdjoinRoot.algebraMap_eq (f := P)]
    exact (Algebra.TensorProduct.includeRight (R := R) (A := R')
      (B := AdjoinRoot P)).commutes r |>.symm
  have hinv : P'.eval₂ (Algebra.ofId R' (R' ⊗[R] AdjoinRoot P))
      ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) = 0 := by
    dsimp [P']
    rw [Polynomial.eval₂_map, hcomp]
    have h1 := Polynomial.hom_eval₂ P (AdjoinRoot.of P)
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := AdjoinRoot P)).toRingHom
      (AdjoinRoot.root P)
    change _ = Polynomial.eval₂ ((Algebra.TensorProduct.includeRight (R := R) (A := R')
      (B := AdjoinRoot P)).toRingHom.comp (AdjoinRoot.of P))
      ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) P at h1
    rw [← h1, AdjoinRoot.eval₂_root, map_zero]
  let invFun : AdjoinRoot P' →ₐ[R'] R' ⊗[R] AdjoinRoot P :=
    AdjoinRoot.liftAlgHom P' (Algebra.ofId R' _) ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) hinv
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_⟩
  · refine AdjoinRoot.algHom_ext ?_
    change toFun (invFun (AdjoinRoot.root P')) = AdjoinRoot.root P'
    rw [AdjoinRoot.liftAlgHom_root]
    simp [toFun, fR]
  · refine Algebra.TensorProduct.ext (by ext) (AdjoinRoot.algHom_ext ?_)
    have h1 : fR (AdjoinRoot.root P) = AdjoinRoot.root P' := by simp [fR]
    change invFun (toFun ((1 : R') ⊗ₜ[R] AdjoinRoot.root P)) = (1 : R') ⊗ₜ[R] AdjoinRoot.root P
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, h1, AdjoinRoot.liftAlgHom_root]

private theorem adjoinRoot_X_pow_frobenius (L : Type) [Field L] (e : ℕ) (he : 0 < e) :
    ∃ φ : AdjoinRoot (Polynomial.X ^ e : Polynomial L) ≃ₗ[L]
        Module.Dual L (AdjoinRoot (Polynomial.X ^ e : Polynomial L)),
      ∀ a b c, φ (a * b) c = φ b (a * c) := by
  let P : Polynomial L := Polynomial.X ^ e
  let R := AdjoinRoot P
  have hP0 : P ≠ 0 := pow_ne_zero e Polynomial.X_ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have hdim : pb.dim = e := by
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
  let idx : Fin pb.dim := ⟨e - 1, by omega⟩
  let lam : R →ₗ[L] L := (Finsupp.lapply idx).comp pb.basis.repr.toLinearMap
  let φ : R →ₗ[L] Module.Dual L R :=
    { toFun r :=
        { toFun s := lam (r * s)
          map_add' x y := by simp [mul_add]
          map_smul' c x := by simp }
      map_add' x y := by ext s; simp [add_mul]
      map_smul' c x := by ext s; simp }
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    rw [← sub_eq_zero]
    by_contra hne
    set r := r₁ - r₂
    have hrep : pb.basis.repr r ≠ 0 := fun h0 ↦ hne (pb.basis.repr.injective (by simpa using h0))
    have hsupp : (pb.basis.repr r).support.Nonempty := Finsupp.support_nonempty_iff.mpr hrep
    let k0 : Fin pb.dim := (pb.basis.repr r).support.min' hsupp
    have hk0_mem : k0 ∈ (pb.basis.repr r).support := Finset.min'_mem _ hsupp
    have hk0_ne : pb.basis.repr r k0 ≠ 0 := Finsupp.mem_support_iff.mp hk0_mem
    have hk0_lt : k0.val < e := hdim ▸ k0.isLt
    let s : R := pb.gen ^ (e - 1 - k0.val)
    have h0 : φ r s = 0 := by
      have : φ r₁ s = φ r₂ s := congrArg (fun f : Module.Dual L R ↦ f s) h
      dsimp [r, φ] at this ⊢
      rw [sub_mul, map_sub, sub_eq_zero, this]
    have hsum : r = ∑ k : Fin pb.dim, pb.basis.repr r k • pb.gen ^ k.val := by
      conv_lhs => rw [← pb.basis.sum_repr r]
      simp [pb.basis_eq_pow]
    have hpow_e : pb.gen ^ e = 0 := by
      change (AdjoinRoot.root P) ^ e = 0
      rw [← AdjoinRoot.mk_X, ← map_pow]
      exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    have hmul : r * s = pb.basis.repr r k0 • pb.gen ^ (e - 1) := by
      conv_lhs => rw [hsum]
      rw [Finset.sum_mul, Finset.sum_eq_single k0]
      · simp only [s, Algebra.smul_mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (by omega : k0.val ≤ e - 1)]
      · intro k _ hkne
        by_cases hk : pb.basis.repr r k = 0
        · simp [hk]
        · have hk_mem : k ∈ (pb.basis.repr r).support := Finsupp.mem_support_iff.mpr hk
          have hle : k0 < k := lt_of_le_of_ne (Finset.min'_le _ _ hk_mem) hkne.symm
          have hk_lt : k.val < e := hdim ▸ k.isLt
          have hge : e ≤ k.val + (e - 1 - k0.val) := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
          rw [Algebra.smul_mul_assoc, ← pow_add, hm, pow_add, hpow_e, zero_mul, smul_zero]
      · intro hk0; exact absurd (Finset.mem_univ k0) hk0
    have hlam : lam (r * s) = pb.basis.repr r k0 := by
      rw [hmul]
      have hidx : pb.gen ^ (e - 1) = pb.basis idx := by simp [pb.basis_eq_pow, idx]
      rw [hidx, map_smul, smul_eq_mul]
      simp only [lam, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply, pb.basis.repr_self, Finsupp.single_eq_same, mul_one]
    exact hk0_ne (hlam ▸ h0)
  have : FiniteDimensional L R := pb.finite
  have hfin : Module.finrank L R = Module.finrank L (Module.Dual L R) :=
    (Subspace.dual_finrank_eq (K := L) (V := R)).symm
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact ⟨LinearEquiv.ofBijective φ hbij, fun a b c ↦ by simp [φ, mul_assoc, mul_left_comm]⟩

omit [NumberField.IsTotallyReal F] in
lemma exists_frobenius_dual_charP {k : Type} [Field k] [IsAlgClosed k] {p : ℕ}
    [Fact p.Prime] [CharP k p] :
    ∃ toDual : (k ⊗[ℤ] 𝓞 F) →ₗ[k] Module.Dual k (k ⊗[ℤ] 𝓞 F),
      Function.Injective toDual ∧ ∀ x y z, toDual (x * y) z = toDual y (x * z) := by
  classical
  let _ : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  obtain ⟨W_p, _, _, _, _, _, _, _, ιW, _, E, ⟨eW⟩, _⟩ := DelignePappas.exists_unramified_eisenstein_splitting F p
  let kW := IsLocalRing.ResidueField W_p
  have hne : (IsLocalRing.maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] W_p) ≠ ⊤ := fun ht ↦
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top (by
      have h := Ideal.comap_map_eq_self_of_faithfullyFlat (A := ℤ_[p]) (B := W_p) (IsLocalRing.maximalIdeal ℤ_[p])
      rw [ht, Ideal.comap_top] at h; exact h.symm)
  have hp_mem : (p : W_p) ∈ IsLocalRing.maximalIdeal W_p := by
    rw [← map_natCast (algebraMap ℤ_[p] W_p)]
    exact IsLocalRing.le_maximalIdeal hne (Ideal.mem_map_of_mem _ (PadicInt.irreducible_p (p := p)).not_isUnit)
  have hchar_kW : CharP kW p := ringChar.of_eq (((Nat.dvd_prime Fact.out).mp (ringChar.dvd (by
    change (algebraMap W_p kW) (p : W_p) = 0
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]; exact hp_mem))).resolve_left
    fun h1 ↦ one_ne_zero (by rw [← Nat.cast_one, ← h1, ringChar.Nat.cast_ringChar] : (1 : kW) = 0))
  let _ : Algebra (ZMod p) kW := (ZMod.castHom (dvd_refl p) kW).toAlgebra
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  have _ : IsScalarTower ℤ_[p] (ZMod p) kW := IsScalarTower.of_algebraMap_eq fun x ↦ by
    have hmem : x - ((PadicInt.toZMod x).val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have h0 : algebraMap ℤ_[p] kW (x - ((PadicInt.toZMod x).val : ℤ_[p])) = 0 := by
      rw [IsScalarTower.algebraMap_eq ℤ_[p] W_p kW, RingHom.comp_apply,
        IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
      exact IsLocalRing.le_maximalIdeal hne (Ideal.mem_map_of_mem _ hmem)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, map_natCast]; change ((PadicInt.toZMod x).val : kW) = (ZMod.castHom (dvd_refl p) kW) (PadicInt.toZMod x)
    rw [← map_natCast (ZMod.castHom (dvd_refl p) kW), ZMod.natCast_zmod_val]
  have : Algebra.FiniteType ℤ_[p] kW := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom ℤ_[p] W_p kW) IsLocalRing.residue_surjective
  have : Algebra.FiniteType (ZMod p) kW := Algebra.FiniteType.of_restrictScalars_finiteType ℤ_[p] (ZMod p) kW
  have : Module.Finite (ZMod p) kW := Module.finite_of_isArtinianRing (ZMod p) kW
  let toK_kW : kW →ₐ[ZMod p] k := IsAlgClosed.lift
  let _ : Algebra kW k := toK_kW.toRingHom.toAlgebra
  let _ : Algebra W_p k := ((algebraMap kW k).comp (algebraMap W_p kW)).toAlgebra
  let _ : IsScalarTower W_p kW k := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℤ W_p k := IsScalarTower.of_algebraMap_eq fun z ↦ by simp [map_intCast]
  have hEmap (j : ιW) : (E j).poly.map (algebraMap W_p k) = Polynomial.X ^ (E j).poly.natDegree := by
    rw [IsScalarTower.algebraMap_eq W_p kW k]
    have hEk : (E j).poly.map (algebraMap W_p kW) = Polynomial.X ^ (E j).poly.natDegree := by
      ext d; rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]; split_ifs with hd
      · rw [hd]; change (algebraMap W_p kW) (E j).poly.leadingCoeff = 1; rw [(E j).monic.leadingCoeff, map_one]
      · rcases lt_or_gt_of_ne hd with hlt | hgt
        · rw [← RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
          exact (E j).eisenstein.mem hlt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [← Polynomial.map_map, hEk, Polynomial.map_pow, Polynomial.map_X]
  let eA : (k ⊗[ℤ] 𝓞 F) ≃ₐ[k] (∀ j : ιW, AdjoinRoot (Polynomial.X ^ (E j).poly.natDegree : Polynomial k)) :=
    (Algebra.TensorProduct.cancelBaseChange ℤ W_p k k (𝓞 F)).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl eW).trans
        ((Algebra.TensorProduct.piRight W_p k k (fun j ↦ AdjoinRoot (E j).poly)).trans
          (AlgEquiv.piCongrRight fun j ↦
            ((algEquiv_tensor_adjoinRoot (R' := k) (E j).poly).some).trans
              (AlgEquiv.ofAlgHom
                (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (AdjoinRoot.root _) (by rw [hEmap j]; exact AdjoinRoot.eval₂_root _))
                (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (AdjoinRoot.root _) (by rw [← hEmap j]; exact AdjoinRoot.eval₂_root _))
                (AdjoinRoot.algHom_ext (by simp))
                (AdjoinRoot.algHom_ext (by simp))))))
  choose φR hφR using fun j : ιW ↦
    adjoinRoot_X_pow_frobenius k (E j).poly.natDegree (E j).pos_deg
  let toDual : (k ⊗[ℤ] 𝓞 F) →ₗ[k] Module.Dual k (k ⊗[ℤ] 𝓞 F) :=
    { toFun x := { toFun y := ∑ j, φR j (eA x j) (eA y j), map_add' _ _ := by simp [Finset.sum_add_distrib]
                   map_smul' _ _ := by simp [Finset.mul_sum] }
      map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [Finset.mul_sum] }
  refine ⟨toDual, (injective_iff_map_eq_zero toDual).mpr fun x hx ↦ ?_, fun x y z ↦ ?_⟩
  · apply eA.injective; ext j; apply (φR j).injective; ext r
    have h0 := congrArg (fun ψ : Module.Dual k _ ↦ ψ (eA.symm (Pi.single j r))) hx
    dsimp [toDual] at h0
    rw [Finset.sum_eq_single j (fun s _ hs ↦ by simp [eA.apply_symm_apply, Pi.single_eq_of_ne hs])
      (fun h ↦ absurd (Finset.mem_univ j) h), eA.apply_symm_apply, Pi.single_eq_same] at h0
    exact h0.trans (by simp)
  · change ∑ j, φR j (eA (x * y) j) (eA z j) = ∑ j, φR j (eA y j) (eA (x * z) j)
    simp only [map_mul, Pi.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ hφR j _ _ _
end


end Lib.HilbertModularForms.Geometry.Engine
