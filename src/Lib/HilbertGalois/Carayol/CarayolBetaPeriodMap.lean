module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolDualLagrangian
public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
import Lib.HilbertGalois.Carayol.CarayolAdelicLattice
import Lib.HilbertGalois.Carayol.CarayolHermitianAction
import Lib.HilbertGalois.Carayol.CarayolHermitianScale
import Lib.HilbertGalois.Carayol.CarayolOrderCommensurable
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Lemma

/-!
# Polarized Carayol period maps & `IsHermitianAction` for all signed frames `(f, z)`

Transports `carayolRealEmb` by `(g₀, q_τ)` into `carayolTangentSpace F`, proving `carayolBetaPeriodLattice`
is full-rank, `carayolHermitianPair (-1) N₀ z` and `carayolCMActionFun (-1)` form an `IsHermitianAction`,
and `CarayolDualTorsion` is `AddEquiv` to `carayolBaseDualQuot`.
-/

@[expose] public section
noncomputable section
open NumberField Complex Matrix Submodule
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
section BetaPeriodDefs
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Every positive-definite `2 × 2` complex matrix factors as `q * qᴴ` for an invertible `q`. -/
theorem exists_gl2_mul_conjTranspose_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    ∃ q : GL (Fin 2) ℂ, q.val * q.valᴴ = M := by
  let hHerm := hM.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℂ := hHerm.eigenvectorUnitary
  let lam := hHerm.eigenvalues
  have hspec : M = U * diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hHerm.spectral_theorem
  have hlam : ∀ i, 0 < lam i := fun i ↦ by
    have hv : (hHerm.eigenvectorBasis i).ofLp ≠ 0 := fun h ↦
      hHerm.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k ↦ congrFun h k)
    change 0 < hHerm.eigenvalues i; rw [hHerm.eigenvalues_eq i]
    exact (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv)).1
  have hsq_pos : ∀ i, (Real.sqrt (lam i) : ℂ) ≠ 0 :=
    fun i ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam i)).ne'
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))
  let SInv : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ))
  have hSSInv : S * SInv = 1 := by simp [S, SInv, diagonal_mul_diagonal, hsq_pos, ← diagonal_one]
  have hSInvS : SInv * S = 1 := by simp [S, SInv, diagonal_mul_diagonal, hsq_pos, ← diagonal_one]
  have hSH : Sᴴ = S := by simp [S, diagonal_conjTranspose]
  have hSS : S * S = diagonal (RCLike.ofReal ∘ lam) := by
    simp [S, diagonal_mul_diagonal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam _).le, Function.comp_def]
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  let q : GL (Fin 2) ℂ := ⟨U * S, SInv * Uᴴ,
    by rw [mul_assoc, ← mul_assoc S, hSSInv, one_mul, hUU],
    by rw [mul_assoc, ← mul_assoc Uᴴ, hU'U, one_mul, hSInvS]⟩
  exact ⟨q, by calc q.val * q.valᴴ = U * (S * Sᴴ) * Uᴴ := by simp [q, Matrix.conjTranspose_mul, mul_assoc]
    _ = U * (S * S) * Uᴴ := by rw [hSH]
    _ = M := by rw [hSS, ← hspec]⟩

/-- Right-multiplication matrix family `(g₀ at τ₀, q_τ at τ ≠ τ₀)` transporting `carayolBetaForm`
into `carayolArchRiemann`. -/
def carayolBetaRightMat {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (τ : InfinitePlace F) : GL (Fin 2) ℂ :=
  open scoped Classical in
  if hτ : τ = τ₀ then f.isPos.1.choose
  else (exists_gl2_mul_conjTranspose_eq (f.isPos.2 τ hτ)).choose

/-- Polarized period map `B → carayolTangentSpace F` attached to `(f, z)` with `sgn = -1`. -/
def carayolBetaPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (a : carayolAlg D (cmCompositum F d)) : carayolTangentSpace F :=
  fun τ i j ↦
    carayolTangentMap τ₀ (fun _ ↦ -1) z
      (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val) τ i j

/-- Period lattice `Λ_{f, z} ⊆ carayolTangentSpace F` of `(f, z)` for the self-dual lattice `ℳ`. -/
def carayolBetaPeriodLattice {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    Submodule ℤ (carayolTangentSpace F) :=
  Submodule.span ℤ
    (carayolBetaPeriodMap f z '' (carayolSelfDualFrameLat 𝒪 d α Q b f.x : Set _))

end BetaPeriodDefs

section BetaPeriodProps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayolRealEmb_smul_cm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
    carayolRealEmb F d e₀ (c • x) = fun τ ↦ cmEmbAt F d τ c • carayolRealEmb F d e₀ x τ := by
  ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
  · simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp <;> ring

private def carayolBetaPeriodLin {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    carayolAlg D (cmCompositum F d) →ₗ[ℚ] carayolTangentSpace F :=
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  let htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  { toFun := carayolBetaPeriodMap f z
    map_add' x y := by
      have hadd : (fun τ ↦ carayolRealEmb F d e₀ (x + y) τ * (carayolBetaRightMat f τ).val) =
          (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) +
          (fun τ ↦ carayolRealEmb F d e₀ y τ * (carayolBetaRightMat f τ).val) := by
        funext τ; open scoped Classical in by_cases hτ : τ = τ₀
        · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
        · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1, add_mul]
      ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _; rw [hadd, htw.2.2.1]; rfl
    map_smul' q x := by
      have hq_smul : q • x = (q : cmCompositum F d) • x := by
        rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Rat.smul_def]
      have hsmul : (fun τ ↦ carayolRealEmb F d e₀ (q • x) τ * (carayolBetaRightMat f τ).val) =
          (q : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) := by
        funext τ; rw [hq_smul, carayolRealEmb_smul_cm]; dsimp only; rw [map_ratCast]
        ext i j; simp [Complex.real_smul]
      ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _; rw [hsmul, htw.2.2.2.1]
      exact (IsScalarTower.algebraMap_smul ℝ q (carayolBetaPeriodMap f z x τ i j)) }

/-- On `carayolBetaPeriodMap`, `carayolArchRiemann` equals `carayolBetaForm α f.β`. -/
theorem carayolArchRiemann_betaPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (f : CarayolSignedFrame d e₀)
    (a₁ a₂ : carayolAlg D (cmCompositum F d)) :
    carayolArchRiemann d e₀ α.val
      (fun τ ↦ carayolRealEmb F d e₀ a₁ τ * (carayolBetaRightMat f τ).val)
      (fun τ ↦ carayolRealEmb F d e₀ a₂ τ * (carayolBetaRightMat f τ).val) =
      (carayolBetaForm α f.β.val a₁ a₂ : ℝ) := by
  let w := a₁ * carayolSkewElem F D d * f.β.val * carayolStar a₂ * α.val
  change _ = ((Algebra.trace ℚ (cmCompositum F d) (quatTrd w) : ℚ) : ℝ)
  rw [(carayolRealEmb_injective_and_trace hindef d e₀).2 w,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀), mul_add]
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hJ0_mul (X : Matrix (Fin 2) (Fin 2) ℂ) : sympJ0C * (-sympJ0C * X) = X := by rw [← mul_assoc, hJ0, one_mul]
  have hskew0 : splitQuatToMat F d e₀ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by
    simp [splitQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ₀).2.1]
  have hg₀ : splitQuatToMat F d e₀ f.β.val =
      (carayolBetaRightMat f τ₀).val * ((-sympJ0C) * (carayolBetaRightMat f τ₀).valᴴ * sympJ0C) := by
    open scoped Classical in simpa [carayolBetaRightMat] using f.isPos.1.choose_spec
  have h0 : (carayolRealEmb F d e₀ w τ₀).trace.re = (Complex.I * (Real.sqrt d : ℂ) *
      ((carayolRealEmb F d e₀ a₁ τ₀ * (carayolBetaRightMat f τ₀).val) *
        ((-sympJ0C) * (carayolRealEmb F d e₀ a₂ τ₀ * (carayolBetaRightMat f τ₀).val)ᴴ * sympJ0C) *
        splitQuatToMat F d e₀ α.val).trace).re := by
    open scoped Classical in
    simp only [carayolRealEmb, ↓reduceIte, w, (splitQuatToMat_hom_and_trace (F := F) d e₀).2.2.1,
      hskew0, hg₀, splitQuatToMat_star, Matrix.conjTranspose_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc, hJ0_mul]
  have hτ : ∀ τ ∈ Finset.univ.erase τ₀, (carayolRealEmb F d e₀ w τ).trace.re =
      (Complex.I * (Real.sqrt d : ℂ) * ((carayolRealEmb F d e₀ a₁ τ * (carayolBetaRightMat f τ).val) *
        (carayolRealEmb F d e₀ a₂ τ * (carayolBetaRightMat f τ).val)ᴴ * ramQuatToMat F d τ α.val).trace).re :=
    fun τ hmem ↦ by
      have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hmem).1
      have hskewτ : ramQuatToMat F (D := D) d τ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ).2.1]
      have hqτ : (carayolBetaRightMat f τ).val * (carayolBetaRightMat f τ).valᴴ = ramQuatToMat F d τ f.β.val := by
        open scoped Classical in simpa [carayolBetaRightMat, hne] using (exists_gl2_mul_conjTranspose_eq (f.isPos.2 τ hne)).choose_spec
      open scoped Classical in
      simp only [carayolRealEmb, hne, ↓reduceIte, w, (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hne)).2.2.1,
        hskewτ, ← hqτ, ramQuatToMat_star d (hindef.2 τ hne), Matrix.conjTranspose_mul, mul_smul_comm,
        smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  rw [h0, Finset.sum_congr rfl hτ, carayolArchRiemann]

/-- `carayolBetaPeriodMap f z` is injective on `B`. -/
theorem carayolBetaPeriodMap_injective {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    Function.Injective (carayolBetaPeriodMap f z) := by
  intro a₁ a₂ h
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  have h2 := congrArg (carayolTangentInvMap τ₀ (fun _ ↦ -1) z)
    (show carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ carayolRealEmb F d e₀ a₁ τ' * (carayolBetaRightMat f τ').val) =
      carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ carayolRealEmb F d e₀ a₂ τ' * (carayolBetaRightMat f τ').val) by
      ext τ i j; exact congrFun (congrFun (congrFun h τ) i) j)
  rw [htw.1, htw.1] at h2
  exact (carayolRealEmb_injective_and_trace hindef d e₀).1 <| funext fun τ ↦ by
    simpa [mul_assoc, ← Units.val_mul] using congrArg (· * ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val) (congrFun h2 τ)

/-- The period lattice `carayolBetaPeriodLattice` is a full-rank lattice in `ℂ^{4g}`. -/
theorem carayolBetaPeriodLattice_isFullRank {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d α Q b f z) := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  let htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  let T_equiv : carayolComplexMatrix F ≃ₗ[ℝ] carayolTangentSpace F :=
    { toFun X τ i j := carayolTangentMap τ₀ sgn z X τ i j
      invFun W τ := carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W τ')) τ
      left_inv := htw.1, right_inv W := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.1 _) τ) i) j
      map_add' X Y := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.2.1 X Y) τ) i) j
      map_smul' r X := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.2.2.1 r X) τ) i) j }
  let R_equiv : carayolComplexMatrix F ≃ₗ[ℝ] carayolComplexMatrix F :=
    { toFun X τ := X τ * (carayolBetaRightMat f τ).val, invFun Y τ := Y τ * ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val
      left_inv X := by funext τ; simp [mul_assoc], right_inv Y := by funext τ; simp [mul_assoc]
      map_add' X Y := by funext τ; simp [add_mul], map_smul' r X := by funext τ; simp }
  let ΨLin := T_equiv.symm.trans (R_equiv.trans T_equiv)
  let Ψ : carayolTangentSpace F ≃L[ℝ] carayolTangentSpace F :=
    { toLinearEquiv := ΨLin, continuous_toFun := ΨLin.toLinearMap.continuous_of_finiteDimensional,
      continuous_invFun := ΨLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hΨ_map (a : carayolAlg D (cmCompositum F d)) : Ψ (carayolPeriodMap d e₀ sgn z a) = carayolBetaPeriodMap f z a := by
    ext τ i j; change T_equiv (R_equiv (T_equiv.symm (T_equiv (carayolRealEmb F d e₀ a)))) τ i j = _; rw [T_equiv.symm_apply_apply]; rfl
  have := carayolPeriodLattice_isFullRank hindef 𝒪 d e₀ sgn hsgn z 1
  let L₁ := carayolPeriodLattice 𝒪 d e₀ sgn z 1; let L₂ : Submodule ℤ (carayolTangentSpace F) := L₁.map (ΨLin.toLinearMap.restrictScalars ℤ)
  have hL₂_disc : DiscreteTopology L₂ := by
    let g : L₂ → L₁ := fun x ↦ ⟨Ψ.symm x.1, by obtain ⟨u, hu, hux⟩ := Submodule.mem_map.mp x.2; rw [← hux]; exact (ΨLin.symm_apply_apply u).symm ▸ hu⟩
    have hg_cont : Continuous g := Continuous.subtype_mk (Ψ.symm.continuous.comp continuous_subtypeVal) _
    exact DiscreteTopology.of_continuous_injective hg_cont (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Ψ.symm.injective (congrArg Subtype.val h)))
  have hL₂_span : Submodule.span ℝ (L₂ : Set (carayolTangentSpace F)) = ⊤ := by
    rw [show (L₂ : Set (carayolTangentSpace F)) = ⇑ΨLin.toLinearMap '' (L₁ : Set (carayolTangentSpace F)) from by ext v; simp [L₂],
      ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := L₁), Submodule.map_top, LinearEquiv.range]
  let Φ := (carayolBetaPeriodLin hindef d f z).restrictScalars ℤ
  have hL₂_eq : L₂ = (carayolRatLattice 𝒪 d 1).map Φ := by
    have him : ⇑(ΨLin.toLinearMap.restrictScalars ℤ) '' (carayolPeriodMap d e₀ sgn z '' (carayolRatLattice 𝒪 d 1 : Set _)) =
        ⇑Φ '' (carayolRatLattice 𝒪 d 1 : Set _) := by
      ext v; exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (hΨ_map a).symm⟩,
        by rintro ⟨a, ha, rfl⟩; exact ⟨carayolPeriodMap d e₀ sgn z a, ⟨a, ha, rfl⟩, hΨ_map a⟩⟩
    change L₁.map (ΨLin.toLinearMap.restrictScalars ℤ) = _
    simp only [L₁, carayolPeriodLattice, Submodule.map_span, him]; rw [← Submodule.map_span, Submodule.span_eq]
  let Lβ := carayolBetaPeriodLattice 𝒪 d α Q b f z
  have hLβ_eq : Lβ = (carayolSelfDualFrameLat 𝒪 d α Q b f.x).map Φ := by
    dsimp only [Lβ, carayolBetaPeriodLattice]; rw [show carayolBetaPeriodMap f z = ⇑Φ from rfl, ← Submodule.map_span, Submodule.span_eq]
  obtain ⟨m₁, m₂, hm₁, hm₂, h1, h2⟩ := carayolRatLattice_commensurable_order 𝒪 d 1
  obtain ⟨_, M₁, M₂, hM₁, hM₂, H1, H2⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b f.x
  have hLβ_disc : DiscreteTopology Lβ := by
    let φ : Lβ → L₂ := fun x ↦ ⟨((m₁ * M₂ : ℕ) : ℤ) • x.1, by
      obtain ⟨a, ha, ha_eq⟩ := Submodule.mem_map.mp (by rw [← hLβ_eq]; exact x.2)
      rw [hL₂_eq, ← ha_eq, ← map_zsmul]; refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
      rw [show ((m₁ * M₂ : ℕ) : ℤ) • a = (m₁ : ℤ) • ((M₂ : ℤ) • a) by rw [← mul_smul, Nat.cast_mul, mul_comm]]; exact h1 _ (H2 a ha)⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk ((continuous_const_smul ((m₁ * M₂ : ℕ) : ℤ)).comp continuous_subtypeVal) _
    exact DiscreteTopology.of_continuous_injective hφ_cont fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ Subtype.ext <| by
      have h' : ((m₁ * M₂ : ℕ) : ℤ) • x₁ = ((m₁ * M₂ : ℕ) : ℤ) • x₂ := congrArg Subtype.val h
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h'
      exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.mul_pos hm₁ hM₂).ne') h'
  have hLβ_lat : IsZLattice ℝ Lβ := ⟨by
    rw [eq_top_iff, ← hL₂_span]; refine Submodule.span_le.mpr fun v hv ↦ ?_
    rw [hL₂_eq] at hv; obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hv
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr (Nat.mul_pos hM₁ hm₂).ne')).mp <|
      Submodule.subset_span <| hLβ_eq ▸ Submodule.mem_map.mpr ⟨((M₁ * m₂ : ℕ) : ℤ) • a, ?_,
        by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]⟩
    rw [show ((M₁ * m₂ : ℕ) : ℤ) • a = (M₁ : ℤ) • ((m₂ : ℤ) • a) by rw [← mul_smul, Nat.cast_mul, mul_comm]]; exact H1 _ (h2 a ha)⟩
  exact {}

private lemma card_nsmul_dualLattice_mem {V R : Type} [New.FinComplexSpace V] [CommRing R]
    [StarRing R] [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
    (hact : New.ThetaTori.IsHermitianAction L B F β) :
    Finite (CarayolDualTorsion B) ∧ ∀ a ∈ B.dualLattice, Nat.card (CarayolDualTorsion B) • a ∈ L := by
  have _ := hact.isAppellHumbert; have _ := New.isPosRiemann_of_re_pos hact.pos
  have _ : New.IsFullRankLattice B.dualLattice := New.IsAppellHumbert.isFullRankLattice_dualLattice
  have hfin : Finite (CarayolDualTorsion B) := (Submodule.finiteQuotient_iff (L.submoduleOf B.dualLattice)).mpr
    (by simp [ZLattice.rank ℝ, (Submodule.submoduleOfEquivOfLe hact.isAppellHumbert.le_dualLattice).finrank_eq])
  refine ⟨hfin, fun a ha ↦ ?_⟩
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B)
  have h0 : Nat.card (CarayolDualTorsion B) • (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B) = 0 := by
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

/-- **Uniform `IsHermitianAction` & fixed dual torsion across all signed Carayol frames `(f, z)`**:
for every `(f, z)`, `carayolHermitianPair` (with the fixed scale `N₀` and `sgn = -1`) and
`carayolCMActionFun (-1)` form a `New.ThetaTori.IsHermitianAction` on `Λ_{f, z}` whose
`CarayolDualTorsion` is canonically isomorphic to the fixed `carayolBaseDualQuot 𝒪 d P.α Q b N₀`. -/
theorem exists_carayolBeta_hermitianAction_and_dualEquiv {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d),
      (∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) →
      carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) P.α.val) ∈
        localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D (cmCompositum F d) w
        (carayolDiagEmbE D (cmCompositum F d) (P.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {N₀ : ℕ} (hN₀_pos : 0 < N₀)
    (hN₀ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₀ • v) = 1)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    let L := carayolBetaPeriodLattice 𝒪 d P.α Q b f z
    ∃ (B : New.ThetaTori.LatticeForm L)
      (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)),
      (∀ u v, B u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₀ z u v) ∧
      (∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) ∧
      Nonempty (New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d)) ∧
      Nonempty (CarayolDualTorsion B ≃+ carayolBaseDualQuot 𝒪 d P.α Q b N₀) := by
  let L := carayolBetaPeriodLattice 𝒪 d P.α Q b f z
  have _ : New.IsFullRankLattice L := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b f z
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have h0' : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef := by simpa [sgn] using h0
  have hram' : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ P.α.val).PosDef := fun τ hτ ↦ by simpa [sgn] using hram τ hτ
  obtain ⟨M, hM_pos, hM_int⟩ := exists_integral_scale_on_ratLattice 𝒪 d P.α 1
  obtain ⟨B₁, Fcm, hB₁, hFcm, ⟨hHA₁⟩⟩ := exists_carayol_hermitianAction hindef 𝒪 d e₀ P sgn hsgn h0' hram' 1 (N₀ * M)
    (mul_pos hN₀_pos hM_pos) (fun x hx y hy ↦ let ⟨m, hm⟩ := hM_int x hx y hy; ⟨(N₀ : ℤ) * m, by push_cast; rw [mul_assoc, hm]⟩) z
  let B : New.ThetaTori.LatticeForm L := ((M : ℝ)⁻¹ : ℝ) • (B₁ : New.RealComplexForm (carayolTangentSpace F))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hB_mul (u v : carayolTangentSpace F) : B u v = ((M : ℝ)⁻¹ : ℂ) * B₁ u v := by simp [B, Complex.real_smul]
  have hB : ∀ u v, B u v = carayolHermitianPair d e₀ P.α.val sgn N₀ z u v := fun u v ↦ by
    rw [hB_mul, hB₁, carayolHermitianPair, carayolHermitianPair, ← mul_assoc]; congr 1; push_cast; field_simp [hM_ne]
  let ΦQ := carayolBetaPeriodLin hindef d f z; let Φ := ΦQ.restrictScalars ℤ
  have hΦ_inj : Function.Injective Φ := carayolBetaPeriodMap_injective hindef d f z
  have hL_eq : L = (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x).map Φ := by
    dsimp only [L, carayolBetaPeriodLattice]; rw [show carayolBetaPeriodMap f z = ⇑Φ from rfl, ← Submodule.map_span, Submodule.span_eq]
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  have hriem_period (a₁ a₂ : carayolAlg D (cmCompositum F d)) :
      B.riemannForm (Φ a₁) (Φ a₂) = (N₀ : ℝ) * (carayolBetaForm P.α f.β.val a₁ a₂ : ℝ) := by
    have hArch := carayolArchRiemann_pos_and_J_inv d e₀ P.α.val sgn hsgn h0' hram' z
    have hJsymm (X Y) : carayolArchRiemann d e₀ P.α.val Y (carayolJ τ₀ sgn z X) = carayolArchRiemann d e₀ P.α.val X (carayolJ τ₀ sgn z Y) := by
      calc _ = carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y) (carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X)) := (hArch.2.1 _ _).symm
        _ = carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y) (-X) := by rw [(carayolJ_sq_and_left_mul τ₀ sgn hsgn z X 0).1]
        _ = -carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y) X := by
            simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul, Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]; ring
        _ = carayolArchRiemann d e₀ P.α.val X (carayolJ τ₀ sgn z Y) := by rw [hArch.1, neg_neg]
    have hB₁_riem : B₁.riemannForm (Φ a₁) (Φ a₂) = ((N₀ * M : ℕ) : ℝ) *
        carayolArchRiemann d e₀ P.α.val (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a₁ τ)))
          (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a₂ τ))) := by
      rw [New.riemannForm_def, hB₁, hB₁]; dsimp only [carayolHermitianPair]
      rw [hJsymm, hArch.1 (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a₁ τ)))]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]; field_simp [Real.pi_ne_zero]; ring
    have hB_riem : B.riemannForm (Φ a₁) (Φ a₂) = (M : ℝ)⁻¹ * B₁.riemannForm (Φ a₁) (Φ a₂) := by
      rw [New.riemannForm_def, New.riemannForm_def, hB_mul, hB_mul, ← mul_sub, ← Complex.ofReal_inv, Complex.im_ofReal_mul]; ring
    have hid (a : carayolAlg D (cmCompositum F d)) : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a τ)) =
        fun τ ↦ carayolRealEmb F d e₀ a τ * (carayolBetaRightMat f τ).val := htw.1 _
    rw [hB_riem, hB₁_riem, hid, hid, carayolArchRiemann_betaPeriodMap hindef d P.α f a₁ a₂, Nat.cast_mul]; field_simp [hM_ne]
  have hHA : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d) :=
    { map_mem := fun c l hl ↦ by
        rw [hL_eq] at hl ⊢; obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hl
        have hr : (⟨(c : cmCompositum F d), 0, 0, 0⟩ : carayolAlg D (cmCompositum F d)) ∈ carayolOrder 𝒪 d :=
          Subring.subset_closure (Or.inl ⟨c, rfl⟩)
        have hmul_c : (c : cmCompositum F d) • a = ⟨(c : cmCompositum F d), 0, 0, 0⟩ * a := by
          rcases a with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Algebra.smul_def]
        refine Submodule.mem_map.mpr ⟨(c : cmCompositum F d) • a,
          hmul_c ▸ carayolSelfDualFrameLat_left_stable 𝒪 d P.α_herm hα_unit f.x hr ha, ?_⟩
        ext τ i j; rw [hFcm]
        change carayolBetaPeriodMap f z ((c : cmCompositum F d) • a) τ i j =
          carayolCMActionFun τ₀ sgn d z c (carayolBetaPeriodMap f z a) τ i j
        have h_id : (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) = carayolTangentMap τ₀ sgn z
            (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val) := rfl
        simp only [carayolCMActionFun, h_id, htw.1, carayolBetaPeriodMap, carayolRealEmb_smul_cm, smul_mul_assoc, sgn]
      conj_symm := fun u v ↦ by rw [hB_mul u v, hB_mul v u, map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal, hHA₁.conj_symm]
      pos := fun u hu ↦ by rw [hB_mul u u, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM_pos)) (hHA₁.pos u hu)
      adjoint := fun c u v ↦ by rw [hB_mul (Fcm c u) v, hB_mul u (Fcm (star c) v), hHA₁.adjoint]
      riemannForm_integral := fun l hl m hm ↦ by
        rw [hL_eq] at hl hm; obtain ⟨a₁, ha₁, rfl⟩ := Submodule.mem_map.mp hl; obtain ⟨a₂, ha₂, rfl⟩ := Submodule.mem_map.mp hm
        rw [hriem_period]; obtain ⟨k, hk⟩ := carayolSignedFrame_uniform_integral 𝒪 d hN₀ f ha₂ a₁ ha₁
        exact ⟨k, by simpa using congrArg (algebraMap ℚ ℝ) hk⟩
      star_eq_one_sub := hHA₁.star_eq_one_sub }
  obtain ⟨hfin, hcard_mem⟩ := card_nsmul_dualLattice_mem hHA
  have hDual_eq : B.dualLattice = (carayolFrameDualLat 𝒪 d P.α Q b N₀ f).map Φ := by
    ext v; constructor
    · intro hv
      have _ := hfin; let N : ℕ := Nat.card (CarayolDualTorsion B)
      have hmemL : N • v ∈ (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x).map Φ := by rw [← hL_eq]; exact hcard_mem v hv
      obtain ⟨a, _, ha⟩ := Submodule.mem_map.mp hmemL
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      let y : carayolAlg D (cmCompositum F d) := (N : ℚ)⁻¹ • a
      have hy_eq : Φ y = v := smul_right_injective _ hN_ne <| by
        have hsmul : ΦQ y = (N : ℝ)⁻¹ • ΦQ a := by change ΦQ ((N : ℚ)⁻¹ • a) = _; rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ (N : ℚ)⁻¹]; simp
        change (N : ℝ) • ΦQ y = (N : ℝ) • v; rw [hsmul, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
        change Φ a = (N : ℝ) • v; rw [Nat.cast_smul_eq_nsmul]; exact ha
      refine Submodule.mem_map.mpr ⟨y, fun a₁ ha₁ ↦ ?_, hy_eq⟩
      obtain ⟨m, hm⟩ := hv (Φ a₁) (hL_eq ▸ Submodule.mem_map_of_mem ha₁)
      have hswap : B.riemannForm (Φ a₁) (Φ y) = ((-m : ℤ) : ℝ) := by rw [New.riemannForm_swap, hy_eq, hm]; push_cast; ring
      rw [hriem_period] at hswap; exact ⟨-m, by exact_mod_cast hswap⟩
    · intro hv; obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
      intro l hl; rw [hL_eq] at hl; obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hl; obtain ⟨m, hm⟩ := hy a ha; refine ⟨-m, ?_⟩
      rw [New.riemannForm_swap, hriem_period, show (N₀ : ℝ) * (carayolBetaForm P.α f.β.val a y : ℝ) = (m : ℝ) from by exact_mod_cast hm]; push_cast; ring
  let ψHom : carayolFrameDualLat 𝒪 d P.α Q b N₀ f →+ B.dualLattice :=
    { toFun x := ⟨Φ x.1, hDual_eq ▸ Submodule.mem_map_of_mem x.2⟩
      map_zero' := Subtype.ext (map_zero Φ), map_add' x y := Subtype.ext (map_add Φ x.1 y.1) }
  let ψ := AddEquiv.ofBijective ψHom
    ⟨fun _ _ h ↦ Subtype.ext (hΦ_inj (congrArg Subtype.val h)), fun ⟨_, hv⟩ ↦ by
      rw [hDual_eq] at hv; obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hv; exact ⟨⟨y, hy⟩, Subtype.ext hy_eq⟩⟩
  have hmap : ((carayolSelfDualFrameLat 𝒪 d P.α Q b f.x).comap
      (carayolFrameDualLat 𝒪 d P.α Q b N₀ f).subtype).toAddSubgroup.map ψ.toAddMonoidHom =
      (L.submoduleOf B.dualLattice).toAddSubgroup := by
    ext ⟨v, hv⟩
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype, hL_eq]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ Submodule.mem_map.mpr ⟨x.1, hx, congrArg Subtype.val hxv⟩, fun hvL ↦
      let ⟨a, ha, h⟩ := Submodule.mem_map.mp hvL; ⟨⟨a, carayolSignedFrame_uniform_integral 𝒪 d hN₀ f ha⟩, ha, Subtype.ext h⟩⟩
  obtain ⟨e₂⟩ := exists_carayolFrame_dualQuot_equiv 𝒪 d hN₀ f
  exact ⟨B, Fcm, hB, hFcm, ⟨hHA⟩, ⟨(QuotientAddGroup.congr _ _ ψ hmap).symm.trans e₂⟩⟩

end BetaPeriodProps

end Lib.HilbertGalois.Carayol
