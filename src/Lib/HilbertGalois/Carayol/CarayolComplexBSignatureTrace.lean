module

public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Complex Signature Trace Algebra

Proves:
* `carayol_trace_cm_quat_eq`: explicit trace of `carayolCMActionLin c ∘ₗ carayolQuatActionHom q`.
* `carayol_two_mul_d_mul_trace_eq_emb`: `(2 * d) * trace` equals `cmEmbAt F d τ₀ ξ` for an
  explicit `ξ : 𝓞 (cmCompositum F d)` independent of `z : UpperHalfPlane`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule Matrix
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol

section TraceComputation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma quatOrder_trd_isIntegral {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (q : 𝒪.carrier) : IsIntegral ℤ (D.trd q.val) := by
  let E := cmCompositum F d
  let _ : Algebra (𝓞 F) D.Carrier := Algebra.compHom D.Carrier (algebraMap (𝓞 F) F)
  have _ : IsScalarTower (𝓞 F) F D.Carrier := IsScalarTower.of_algebraMap_eq' rfl
  let A : Subalgebra (𝓞 F) D.Carrier :=
    { carrier := 𝒪.carrier, mul_mem' := 𝒪.carrier.mul_mem, one_mem' := 𝒪.carrier.one_mem,
      add_mem' := 𝒪.carrier.add_mem, zero_mem' := 𝒪.carrier.zero_mem, algebraMap_mem' := 𝒪.int_mem }
  have hfg : A.toSubmodule.FG := by
    obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
    refine ⟨s, le_antisymm (Submodule.span_le.mpr fun y hy ↦ hs_mem y hy) fun x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hs_span x hx
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ (c y) (Submodule.subset_span y.2)
  obtain ⟨P, hP_monic, hP_eval⟩ := IsIntegral.of_mem_of_fg A hfg q.val q.2
  have hs := splitQuatToMat_hom_and_trace (D := D) (τ₀ := τ₀) d e₀
  let ρM : D.Carrier →+* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun x := splitQuatToMat F d e₀ (quatMap (algebraMap F E) x)
      map_one' := by simp [map_one, hs.1]
      map_mul' x y := by simp [map_mul, hs.2.2.1]
      map_zero' := by simp [map_zero, (show splitQuatToMat F d e₀ 0 = 0 from by
        have := hs.2.1 0 0; simpa using this)]
      map_add' x y := by simp [map_add, hs.2.1] }
  let M : Matrix (Fin 2) (Fin 2) ℂ := ρM q.val
  let φF : F →+* ℂ := (cmEmbAt F d τ₀).comp (algebraMap F E)
  let φ0 : 𝓞 F →+* ℂ := φF.comp (algebraMap (𝓞 F) F)
  have hPM : Polynomial.eval₂ ((Matrix.scalar (Fin 2)).comp φ0) M P = 0 := by
    have hcomp : ρM.comp (algebraMap (𝓞 F) D.Carrier) = (Matrix.scalar (Fin 2)).comp φ0 := by
      ext r i j
      have h1 : e₀ 1 = 1 := e₀.map_one
      have hre : ((algebraMap (𝓞 F) D.Carrier r : D.Carrier) : D.Carrier) =
          ⟨(r : F), 0, 0, 0⟩ := rfl
      change (splitQuatToMat F d e₀ (quatMap (algebraMap F E)
        (algebraMap (𝓞 F) D.Carrier r))) i j = _
      rw [hre]
      fin_cases i <;> fin_cases j <;> simp [φ0, φF, splitQuatToMat, quatMap, h1]
    rw [← hcomp, ← Polynomial.hom_eval₂ P (algebraMap (𝓞 F) D.Carrier) ρM q.val]
    convert congrArg ρM hP_eval
    simp [map_zero]
  have h_root_int : ∀ μ ∈ M.charpoly.roots, IsIntegral ℤ μ := fun μ hμ ↦ by
    have hne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
    have hdet : (Matrix.scalar (Fin 2) μ - M).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots hne).mp hμ
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hmv : M *ᵥ v = μ • v := by
      have : μ • v - M *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hMv
      exact (sub_eq_zero.mp this).symm
    have h_ev : Polynomial.eval₂ φ0 μ P • v = 0 := by
      have hev_v : ∀ Q : Polynomial (𝓞 F),
          (Polynomial.eval₂ ((Matrix.scalar (Fin 2)).comp φ0) M Q) *ᵥ v =
            Polynomial.eval₂ φ0 μ Q • v := fun Q ↦ by
        induction Q using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [Polynomial.eval₂_add, Matrix.add_mulVec, hp, hq, add_smul]
        | monomial n a =>
          have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul, ih, smul_smul,
                mul_comm μ (μ ^ k), ← pow_succ]
          simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, Matrix.scalar_apply,
            ← Matrix.smul_eq_diagonal_mul]
          rw [Matrix.smul_mulVec, hpow n, smul_smul]
      rw [← hev_v P, hPM, Matrix.zero_mulVec]
    have hμ0 : Polynomial.eval₂ φ0 μ P = 0 := (smul_eq_zero.mp h_ev).resolve_right hv
    let _ : Algebra (𝓞 F) ℂ := φ0.toAlgebra
    have _ : IsScalarTower ℤ (𝓞 F) ℂ := IsScalarTower.of_algebraMap_eq fun n ↦ by
      simp [RingHom.algebraMap_toAlgebra, φ0]
    exact isIntegral_trans _ ⟨P, hP_monic, by
      simpa [RingHom.algebraMap_toAlgebra] using hμ0⟩
  have htr_int : IsIntegral ℤ (φF (D.trd q.val)) := by
    have htr : M.trace = φF (D.trd q.val) := by
      have h2 : quatTrd (quatMap (algebraMap F E) q.val) = algebraMap F E (D.trd q.val) := by
        simp [QuatAlg.trd, quatTrd, quatMap, map_ofNat]
      simpa [M, ρM, φF, h2] using hs.2.2.2 (quatMap (algebraMap F E) q.val)
    rw [← htr, M.trace_eq_sum_roots_charpoly]
    exact IsIntegral.multiset_sum h_root_int
  have htr_elem : (φF.comp (Int.castRingHom F)).IsIntegralElem (φF (D.trd q.val)) := by
    obtain ⟨Qp, hQm, hQe⟩ := htr_int
    refine ⟨Qp, hQm, ?_⟩
    convert hQe
    ext n
    simp
  exact RingHom.IsIntegralElem.of_map φF.injective htr_elem

private lemma cmCompositum_decompose (d : ℕ) [Fact (d % 4 = 3)] (x : cmCompositum F d) :
    ∃ u v : F, x = algebraMap F (cmCompositum F d) u +
      algebraMap F (cmCompositum F d) v * sqrtNegDGen F d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega)
  have hsqO : sqrtNegDOmega d ^ 2 = -(d : New.Ω) := sqrtNegDOmega_sq d
  let τ₀ : InfinitePlace F := Classical.arbitrary _
  let S : IntermediateField F New.Ω :=
    { carrier := {y | ∃ u v : F, y = algebraMap F New.Ω u + algebraMap F New.Ω v * sqrtNegDOmega d}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        exact ⟨u₁ + u₂, v₁ + v₂, by simp only [map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        refine ⟨u₁ * u₂ - (d : F) * v₁ * v₂, u₁ * v₂ + v₁ * u₂, ?_⟩
        simp only [map_sub, map_mul, map_add, map_natCast]
        ring_nf
        rw [hsqO]
        ring
      inv_mem' := by
        rintro _ ⟨u, v, rfl⟩
        by_cases h : u = 0 ∧ v = 0
        · simp [h.1, h.2]; exact ⟨0, 0, by simp⟩
        · let denom : F := u ^ 2 + (d : F) * v ^ 2
          have hden : denom ≠ 0 := fun h0 ↦ h <| by
            have hτ := congrArg (Lib.HilbertModularForms.realEmb τ₀) h0
            simp only [denom, map_add, map_pow, map_mul, map_natCast, map_zero] at hτ
            have h1 : 0 ≤ Lib.HilbertModularForms.realEmb τ₀ u ^ 2 := sq_nonneg _
            have h2 : 0 ≤ (d : ℝ) * Lib.HilbertModularForms.realEmb τ₀ v ^ 2 :=
              mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
            have hu0 : Lib.HilbertModularForms.realEmb τ₀ u = 0 := sq_eq_zero_iff.mp (by linarith)
            have hv0 : Lib.HilbertModularForms.realEmb τ₀ v = 0 :=
              sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd0)
            exact ⟨(Lib.HilbertModularForms.realEmb τ₀).injective (by simpa using hu0),
              (Lib.HilbertModularForms.realEmb τ₀).injective (by simpa using hv0)⟩
          refine ⟨u / denom, -v / denom, ?_⟩
          have hprod : (algebraMap F New.Ω u + algebraMap F New.Ω v * sqrtNegDOmega d) *
              (algebraMap F New.Ω (u / denom) + algebraMap F New.Ω (-v / denom) * sqrtNegDOmega d) = 1 := by
            have hdenO : algebraMap F New.Ω denom ≠ 0 := by simpa using hden
            have hden' : algebraMap F New.Ω u ^ 2 + (d : New.Ω) * algebraMap F New.Ω v ^ 2 ≠ 0 := by
              simpa [denom, map_add, map_pow, map_mul, map_natCast] using hdenO
            simp only [denom, map_div₀, map_neg, map_add, map_pow, map_mul, map_natCast]
            calc (algebraMap F New.Ω u + algebraMap F New.Ω v * sqrtNegDOmega d) *
                  (algebraMap F New.Ω u / (algebraMap F New.Ω u ^ 2 + ↑d * algebraMap F New.Ω v ^ 2) +
                    -algebraMap F New.Ω v / (algebraMap F New.Ω u ^ 2 + ↑d * algebraMap F New.Ω v ^ 2) *
                      sqrtNegDOmega d)
                = (algebraMap F New.Ω u ^ 2 - algebraMap F New.Ω v ^ 2 * sqrtNegDOmega d ^ 2) /
                    (algebraMap F New.Ω u ^ 2 + ↑d * algebraMap F New.Ω v ^ 2) := by ring
              _ = (algebraMap F New.Ω u ^ 2 + ↑d * algebraMap F New.Ω v ^ 2) /
                    (algebraMap F New.Ω u ^ 2 + ↑d * algebraMap F New.Ω v ^ 2) := by
                  rw [hsqO]; ring_nf
              _ = 1 := div_self hden'
          exact inv_eq_of_mul_eq_one_right hprod
      algebraMap_mem' := fun r ↦ ⟨r, 0, by simp⟩ }
  have hadj : cmCompositum F d ≤ S :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz; exact ⟨0, 1, by simp⟩
  obtain ⟨u, v, huv⟩ := hadj x.2
  exact ⟨u, v, Subtype.ext (by simpa [coe_sqrtNegDGen] using huv)⟩

private lemma carayolQuatActionFun_apply_eq {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ)
    [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolQuatActionFun d e₀ z q u τ i j =
      open scoped Classical in
      if τ = τ₀ then
        if j = 0 then ∑ k : Fin 2, splitQuatToMat F d e₀ q i k * u τ₀ k 0
        else ∑ k : Fin 2, star (splitQuatToMat F d e₀ q i k) * u τ₀ k 1
      else ∑ k : Fin 2, star (ramQuatToMat F d τ q i k) * u τ k j := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ', sgn τ' = 1 ∨ sgn τ' = -1 := fun _ ↦ Or.inr rfl
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  let invX := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ''))
  have hinv_back := htw.2.1 (fun τ'' ↦ Matrix.of (u τ''))
  change carayolTangentMap τ₀ sgn z (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX τ') τ i j = _
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    have hst : splitTangentFun (-1) z (invX τ) = Matrix.of (u τ) := by
      have := congrFun hinv_back τ
      simpa [carayolTangentMap, sgn] using this
    have hc0 : ∀ k, (invX τ * uhpDiagMatrix z) k 0 = u τ k 0 := fun k ↦ by
      have := congrFun (congrFun hst k) 0
      simpa [splitTangentFun, show ¬((0 : ℝ) < -1) by norm_num] using this
    have hc1 : ∀ k, (invX τ * uhpDiagMatrix z) k 1 = star (u τ k 1) := fun k ↦ by
      have := congrArg star (congrFun (congrFun hst k) 1)
      simpa [splitTangentFun, show ¬((0 : ℝ) < -1) by norm_num] using this
    have hmul : (carayolRealEmb F d e₀ q τ * invX τ) * uhpDiagMatrix z =
        splitQuatToMat F d e₀ q * (invX τ * uhpDiagMatrix z) := by
      rw [mul_assoc, carayolRealEmb]; simp
    fin_cases j
    · simp only [carayolTangentMap, ↓reduceIte, splitTangentFun, sgn,
        show ¬((0 : ℝ) < -1) by norm_num]
      change ((carayolRealEmb F d e₀ q τ * invX τ) * uhpDiagMatrix z) i 0 = _
      rw [hmul, Matrix.mul_apply]; simp [hc0]
    · simp only [carayolTangentMap, ↓reduceIte, splitTangentFun, sgn,
        show ¬((0 : ℝ) < -1) by norm_num]
      change star (((carayolRealEmb F d e₀ q τ * invX τ) * uhpDiagMatrix z) i 1) = _
      rw [hmul, Matrix.mul_apply]; simp [hc1, star_mul']
  · have hinv_τ : invX τ = Matrix.of fun a b ↦ star (u τ a b) := by
      ext a b; simp [invX, carayolTangentInvMap, hτ, sgn, show ¬((0 : ℝ) < -1) by norm_num]
    simp [carayolTangentMap, hτ, sgn, show ¬((0 : ℝ) < -1) by norm_num, carayolRealEmb,
      hinv_τ, Matrix.mul_apply]

/-- Explicit trace of `carayolCMActionLin c ∘ₗ carayolQuatActionHom q` on `carayolTangentSpace F`. -/
theorem carayol_trace_cm_quat_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z : UpperHalfPlane)
    (c : 𝓞 (cmCompositum F d)) (q : carayolAlg D (cmCompositum F d)) :
    LinearMap.trace ℂ (carayolTangentSpace F) ((carayolCMActionLin τ₀ d z c).comp
        (carayolQuatActionHom hindef d e₀ z q).toLinearMap) =
      (cmEmbAt F d τ₀ ((c : cmCompositum F d) * quatTrd q) -
        star (cmEmbAt F d τ₀ ((c : cmCompositum F d) * quatTrd q))) +
        2 * ∑ τ : InfinitePlace F, star (cmEmbAt F d τ ((c : cmCompositum F d) * quatTrd q)) := by
  let eTan : carayolTangentSpace F ≃ₗ[ℂ] (InfinitePlace F × Fin 2 × Fin 2 → ℂ) :=
    { toFun u p := u p.1 p.2.1 p.2.2
      invFun f τ i j := f (τ, i, j)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let L : carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F :=
    (carayolCMActionLin τ₀ d z c).comp (carayolQuatActionHom hindef d e₀ z q).toLinearMap
  have htr : LinearMap.trace ℂ (carayolTangentSpace F) L =
      LinearMap.trace ℂ (InfinitePlace F × Fin 2 × Fin 2 → ℂ)
        (eTan.toLinearMap.comp (L.comp eTan.symm.toLinearMap)) := by
    rw [← LinearMap.trace_conj' L eTan]; rfl
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearMap.comp_apply, LinearEquiv.coe_coe, Fintype.sum_prod_type]
  have hs := splitQuatToMat_hom_and_trace (D := D) (τ₀ := τ₀) d e₀
  have hterm (τ : InfinitePlace F) :
      (∑ i : Fin 2, ∑ j : Fin 2,
        eTan (L (eTan.symm (Pi.single (τ, i, j) 1))) (τ, i, j)) =
      open scoped Classical in
      if τ = τ₀ then cmEmbAt F d τ₀ ((c : cmCompositum F d) * quatTrd q) +
        star (cmEmbAt F d τ₀ ((c : cmCompositum F d) * quatTrd q))
      else 2 * star (cmEmbAt F d τ ((c : cmCompositum F d) * quatTrd q)) := by
    have happly (i j : Fin 2) :
        eTan (L (eTan.symm (Pi.single (τ, i, j) 1))) (τ, i, j) =
        open scoped Classical in
        if τ = τ₀ then
          if j = 0 then cmEmbAt F d τ₀ (c : cmCompositum F d) * splitQuatToMat F d e₀ q i i
          else star (cmEmbAt F d τ₀ (c : cmCompositum F d)) * star (splitQuatToMat F d e₀ q i i)
        else star (cmEmbAt F d τ (c : cmCompositum F d)) * star (ramQuatToMat F d τ q i i) := by
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z c
          (carayolQuatActionFun d e₀ z q (eTan.symm (Pi.single (τ, i, j) 1))) τ i j = _
      rw [carayolCMActionFun_apply_eq]
      simp only [carayolQuatActionFun_apply_eq]
      open scoped Classical in by_cases hτ : τ = τ₀
      · subst hτ
        fin_cases j <;> simp [eTan, Pi.single_apply, Finset.sum_ite_eq']
      · simp [hτ, eTan, Pi.single_apply, Finset.sum_ite_eq']
    simp_rw [happly]
    open scoped Classical in by_cases hτ : τ = τ₀
    · subst hτ
      have hsp := hs.2.2.2 q
      simp only [↓reduceIte, Fin.sum_univ_two, show (1 : Fin 2) ≠ 0 by decide]
      rw [map_mul, ← hsp, star_mul']
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, star_add, mul_add]
      ring
    · have hrm := (ramQuatToMat_hom_and_trace (D := D) d (hindef.2 τ hτ)).2.2.2 q
      simp only [hτ, ↓reduceIte, Fin.sum_univ_two]
      rw [map_mul, ← hrm, star_mul']
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, star_add, mul_add]
      ring
  simp_rw [hterm]
  simp only [Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  have hsplit : ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ≠ τ₀),
      2 * star (cmEmbAt F d τ ((c : cmCompositum F d) * quatTrd q)) =
      2 * ∑ τ : InfinitePlace F, star (cmEmbAt F d τ ((c : cmCompositum F d) * quatTrd q)) -
      2 * star (cmEmbAt F d τ₀ ((c : cmCompositum F d) * quatTrd q)) := by
    have htot := Finset.add_sum_erase Finset.univ
      (fun τ ↦ 2 * star (cmEmbAt F d τ ((c : cmCompositum F d) * quatTrd q))) (Finset.mem_univ τ₀)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at htot
    rw [Finset.filter_ne', ← Finset.mul_sum]; linear_combination htot
  rw [hsplit]; ring

/-- Scaled by `2 * d`, the joint `(c, q)` trace equals `cmEmbAt F d τ₀ ξ` for an explicit
`ξ : 𝓞 (cmCompositum F d)` independent of `z`. -/
theorem carayol_two_mul_d_mul_trace_eq_emb {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (c : 𝓞 (cmCompositum F d)) (q : 𝒪.carrier) :
    ∃ ξ : 𝓞 (cmCompositum F d), ∀ z : UpperHalfPlane,
      ((2 * d : ℕ) : ℂ) * LinearMap.trace ℂ (carayolTangentSpace F)
        ((carayolCMActionLin τ₀ d z c).comp
          (carayolQuatActionHom hindef d e₀ z (quatMap (algebraMap F _) q.val)).toLinearMap) =
        cmEmbAt F d τ₀ (ξ : cmCompositum F d) := by
  let E := cmCompositum F d
  have htr_int := quatOrder_trd_isIntegral 𝒪 d e₀ q
  let trq : 𝓞 F := ⟨D.trd q.val, htr_int⟩
  have hqtrd : quatTrd (quatMap (algebraMap F E) q.val) = algebraMap F E (trq : F) := by
    simp [trq, QuatAlg.trd, quatTrd, quatMap, map_ofNat]
  let xE : E := (c : E) * algebraMap F E (trq : F)
  have hxE_int : IsIntegral ℤ xE := c.2.mul htr_int.algebraMap
  obtain ⟨u, v, huv⟩ := cmCompositum_decompose d xE
  have hstar_xE : star xE = algebraMap F E u - algebraMap F E v * sqrtNegDGen F d := by
    rw [huv, star_add, star_mul, cmCompositum_star_algebraMap, cmCompositum_star_algebraMap,
      cmCompositum_star_sqrtNegDGen]
    ring
  have hxE_star_int : IsIntegral ℤ (star xE) := (star ⟨xE, hxE_int⟩ : 𝓞 E).2
  have h2u_int : IsIntegral ℤ (2 * u) := by
    have hsum : algebraMap F E (2 * u) = xE + star xE := by
      rw [hstar_xE, huv]; simp only [two_mul, map_add]; ring
    obtain ⟨Qp, hQm, hQe⟩ := IsIntegral.add hxE_int hxE_star_int
    refine RingHom.IsIntegralElem.of_map (algebraMap F E).injective ⟨Qp, hQm, ?_⟩
    rw [hsum]
    convert hQe
    ext n
    simp
  have h2dv_int : IsIntegral ℤ (2 * (d : F) * v) := by
    have hdiff : algebraMap F E (2 * (d : F) * v) = -((xE - star xE) * sqrtNegDGen F d) := by
      rw [hstar_xE, huv]
      have hsq : sqrtNegDGen F d ^ 2 = -(d : E) := sqrtNegDGen_sq F d
      simp only [map_mul, map_ofNat, map_natCast]
      ring_nf
      rw [hsq]
      ring
    have hrt_int : IsIntegral ℤ (sqrtNegDGen F d) :=
      ⟨Polynomial.X ^ 2 + Polynomial.C (d : ℤ), Polynomial.monic_X_pow_add_C _ two_ne_zero, by
        simp [add_eq_zero_iff_eq_neg.mpr (sqrtNegDGen_sq F d)]⟩
    obtain ⟨Qp, hQm, hQe⟩ := (IsIntegral.sub hxE_int hxE_star_int).mul hrt_int |>.neg
    refine RingHom.IsIntegralElem.of_map (algebraMap F E).injective ⟨Qp, hQm, ?_⟩
    rw [hdiff]
    convert hQe
    ext n
    simp
  have hdu_int : IsIntegral ℤ ((d : F) * (2 * u)) := (isIntegral_natCast d).mul h2u_int
  obtain ⟨nu, hnu⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace hdu_int : IsIntegral ℤ (Algebra.trace ℚ F ((d : F) * (2 * u))))
  obtain ⟨nv, hnv⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace h2dv_int : IsIntegral ℤ (Algebra.trace ℚ F (2 * (d : F) * v)))
  let sqrtOE : 𝓞 E := ⟨sqrtNegDGen F d, ⟨Polynomial.X ^ 2 + Polynomial.C (d : ℤ),
    Polynomial.monic_X_pow_add_C _ two_ne_zero, by
      simp [add_eq_zero_iff_eq_neg.mpr (sqrtNegDGen_sq F d)]⟩⟩
  let xOE : 𝓞 E := c * ⟨algebraMap F E (trq : F), htr_int.algebraMap⟩
  let ξ : 𝓞 E := ((2 * d : ℕ) : 𝓞 E) * (xOE - star xOE) +
    2 * ((nu : 𝓞 E) - (nv : 𝓞 E) * sqrtOE)
  refine ⟨ξ, fun z ↦ ?_⟩
  rw [carayol_trace_cm_quat_eq hindef d e₀ z c _, hqtrd]
  change ((2 * d : ℕ) : ℂ) * ((cmEmbAt F d τ₀ xE - star (cmEmbAt F d τ₀ xE)) +
    2 * ∑ τ : InfinitePlace F, star (cmEmbAt F d τ xE)) = cmEmbAt F d τ₀ (ξ : E)
  have hsum_emb : ((d : ℝ) : ℂ) * 2 * ∑ τ : InfinitePlace F, star (cmEmbAt F d τ xE) =
      cmEmbAt F d τ₀ (((nu : 𝓞 E) - (nv : 𝓞 E) * sqrtOE : 𝓞 E) : E) := by
    have hterm (τ : InfinitePlace F) :
        ((d : ℝ) : ℂ) * 2 * star (cmEmbAt F d τ xE) =
        (Lib.HilbertModularForms.realEmb τ ((d : F) * (2 * u)) : ℂ) -
          (Lib.HilbertModularForms.realEmb τ (2 * (d : F) * v) : ℂ) *
            (Complex.I * Real.sqrt d) := by
      have hspec := cmEmbAt_spec (F := F) d τ
      rw [huv, map_add, map_mul, hspec.1, hspec.1, hspec.2.1, star_add, star_mul']
      simp only [Complex.star_def, Complex.conj_ofReal, map_mul, map_ofNat, map_natCast,
        Complex.conj_I, star_mul', Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Lib.HilbertModularForms.trace_eq_sum_realEmb, ← hnu, ← hnv]
    have hspec₀ := cmEmbAt_spec (F := F) d τ₀
    have hcoe : (((nu : 𝓞 E) - (nv : 𝓞 E) * sqrtOE : 𝓞 E) : E) =
        (nu : E) - (nv : E) * sqrtNegDGen F d := rfl
    rw [hcoe, map_sub, map_mul, map_intCast, map_intCast, hspec₀.2.1]
    rfl
  have hstar_cm : star (cmEmbAt F d τ₀ xE) = cmEmbAt F d τ₀ (star xE) :=
    (cmEmbAt_spec (F := F) d τ₀).2.2 xE |>.symm
  have hξ_coe : (ξ : E) = ((2 * d : ℕ) : E) * (xE - star xE) +
      ((2 : ℕ) : E) * (((nu : 𝓞 E) - (nv : 𝓞 E) * sqrtOE : 𝓞 E) : E) := by
    change ((2 * d : ℕ) : E) * ((xOE : E) - ((star xOE : 𝓞 E) : E)) +
      ((2 : ℕ) : E) * (((nu : 𝓞 E) - (nv : 𝓞 E) * sqrtOE : 𝓞 E) : E) = _
    rw [New.coe_star_ringOfIntegers]; rfl
  rw [hξ_coe, map_add, map_mul (cmEmbAt F d τ₀) ((2 * d : ℕ) : E),
    map_mul (cmEmbAt F d τ₀) ((2 : ℕ) : E), map_sub (cmEmbAt F d τ₀) xE,
    map_natCast (cmEmbAt F d τ₀), map_natCast (cmEmbAt F d τ₀), hstar_cm, ← hsum_emb]
  push_cast; ring
end TraceComputation
end Lib.HilbertGalois.Carayol
