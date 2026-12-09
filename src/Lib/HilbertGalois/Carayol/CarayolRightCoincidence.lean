module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
import Lib.HilbertGalois.Carayol.CarayolAdelicLattice
import Lib.HilbertGalois.Carayol.CarayolFiberLatticeIndex
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.FieldTheory.IsSepClosed

/-!
# Right-multiplication determinant formula, lattice index, and exact Woods Hole cancellation (`K5`)
* `carayol_det_fib_rightMul_eq`: `det_ℂ(1 - t • (β • R_γ))` via block diagonalization.
* `carayol_right_relIndex_one`: odd positive lattice index `det * star det` on `carayolPeriodLattice`.
* `carayol_right_coincidence_cancel`: `(∏ i, idx_i) * (P.coeff h / P.eval 1) = (carayolGeomLocalTerm τ₀ μ₁ μ₂ (2 * α)).coeff h`.
-/

@[expose] public section
noncomputable section
open NumberField Complex Matrix Polynomial Finset Submodule
open scoped Quaternion Matrix NumberField UpperHalfPlane
namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private def rightColSplitEquiv : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  { toFun := fun W ↦ (fun i ↦ W i 0, fun i ↦ W i 1), invFun := fun p i j ↦ if j = 0 then p.1 i else p.2 i
    left_inv := fun W ↦ by ext i j; fin_cases j <;> rfl, right_inv := fun p ↦ by ext i <;> rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def rightRowSplitEquiv : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  { toFun := fun W ↦ (fun j ↦ W 0 j, fun j ↦ W 1 j), invFun := fun p i j ↦ if i = 0 then p.1 j else p.2 j
    left_inv := fun W ↦ by ext i j; fin_cases i <;> rfl, right_inv := fun p ↦ by ext i <;> rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma det_one_sub_smul_two (M : Matrix (Fin 2) (Fin 2) ℂ) (c μ₁ μ₂ : ℂ)
    (htr : M.trace = μ₁ + μ₂) (hdet : M.det = μ₁ * μ₂) :
    (1 - c • M).det = (1 - c * μ₁) * (1 - c * μ₂) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul, zero_sub]
  have htr' : M 0 0 + M 1 1 = μ₁ + μ₂ := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = μ₁ * μ₂ := by simpa [Matrix.det_fin_two] using hdet
  linear_combination -(c * htr') + c ^ 2 * hdet'

private lemma carayolRealEmb_smul_cm_aux {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
    carayolRealEmb F d e₀ (c • x) = fun τ ↦ cmEmbAt F d τ c • carayolRealEmb F d e₀ x τ := by
  ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
  · simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma carayolRealEmb_mul_aux {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x y : carayolAlg D (cmCompositum F d)) (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ (x * y) τ = carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ := by
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y
  · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y

private lemma cmEmb_ram_real_tr_det {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (γ : D.Carrierˣ) {τ : InfinitePlace F} (hne : τ ≠ τ₀) :
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    star (ramQuatToMat F d τ q).trace = (ramQuatToMat F d τ q).trace ∧
    star (ramQuatToMat F d τ q).det = (ramQuatToMat F d τ q).det := by
  intro q
  have htr : (ramQuatToMat F d τ q).trace = cmEmbAt F d τ (quatTrd q) := (ramQuatToMat_hom_and_trace d (hindef.2 τ hne)).2.2.2 q
  have hdet : (ramQuatToMat F d τ q).det = cmEmbAt F d τ (quatNrd q) := ramQuatToMat_det d (hindef.2 τ hne) q
  have hq_tr : quatTrd q = algebraMap F (cmCompositum F d) (D.trd γ.val) := by simp [q, quatTrd, QuatAlg.trd, quatMap, map_ofNat]
  have hq_det : quatNrd q = algebraMap F (cmCompositum F d) (D.nrd γ.val) := by simp [q, quatNrd, QuatAlg.nrd, quatMap]
  rw [htr, hdet, hq_tr, hq_det, (cmEmbAt_spec d τ).1, (cmEmbAt_spec d τ).1, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  exact ⟨rfl, rfl⟩

/-- Exact complex determinant of `1 - t • (β • R_γ)` on `carayolTangentSpace F`. -/
theorem carayol_det_fib_rightMul_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (γ : D.Carrierˣ) {gℝ : GL (Fin 2) ℝ}
    (hg : 0 < gℝ.det.val) (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (β : 𝓞 (cmCompositum F d)) (μ₁ μ₂ : InfinitePlace F → ℂ)
    (hμ₁₀ : μ₁ τ₀ = UpperHalfPlane.denom gℝ (UpperHalfPlane.fixedPt gℝ hell))
    (hμ_ram : ∀ τ, τ ≠ τ₀ →
      μ₁ τ + μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).trace ∧
      μ₁ τ * μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).det) (t : ℂ) :
    let z₀ := UpperHalfPlane.fixedPt gℝ hell
    let hfix := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    let L := (carayolCMActionLin τ₀ d z₀ β).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)
    LinearMap.det ((1 : Module.End ℂ (carayolTangentSpace F)) - t • L) =
      ((1 - t * (cmEmbAt F d τ₀ (β : cmCompositum F d) * μ₁ τ₀)) ^ 2 *
        (1 - t * (star (cmEmbAt F d τ₀ (β : cmCompositum F d)) * μ₁ τ₀)) ^ 2) *
      ∏ τ ∈ Finset.univ.erase τ₀,
        ((1 - t * (star (cmEmbAt F d τ (β : cmCompositum F d)) * μ₁ τ)) *
          (1 - t * (star (cmEmbAt F d τ (β : cmCompositum F d)) * μ₂ τ))) ^ 2 := by
  intro z₀ hfix q L
  have hblk := carayolRightMulFun_blocks d e₀ hg hell q hq₀
  have hsgn_neg : ¬ (0 < (-1 : ℝ)) := by norm_num
  let blk (τ : InfinitePlace F) : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
    open scoped Classical in if τ = τ₀ then
      rightColSplitEquiv.symm.toLinearMap ∘ₗ
        LinearMap.prodMap ((cmEmbAt F d τ₀ (β : cmCompositum F d) * μ₁ τ₀) • (1 : Module.End ℂ _))
          ((star (cmEmbAt F d τ₀ (β : cmCompositum F d)) * μ₁ τ₀) • (1 : Module.End ℂ _)) ∘ₗ
        rightColSplitEquiv.toLinearMap
    else
      rightRowSplitEquiv.symm.toLinearMap ∘ₗ LinearMap.prodMap
        (star (cmEmbAt F d τ (β : cmCompositum F d)) • ((ramQuatToMat F d τ q).map star)ᵀ.toLin')
        (star (cmEmbAt F d τ (β : cmCompositum F d)) • ((ramQuatToMat F d τ q).map star)ᵀ.toLin') ∘ₗ
        rightRowSplitEquiv.toLinearMap
  have hL_pi : L = LinearMap.pi fun τ ↦ (blk τ).comp (LinearMap.proj τ) := by
    refine LinearMap.ext fun u ↦ funext fun τ ↦ ?_; ext i j
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    open scoped Classical in by_cases hτ : τ = τ₀
    · subst hτ
      have hcm := carayolTangentMap_cm_signature (F := F) τ (fun _ ↦ -1) d z₀ (β : cmCompositum F d)
        (carayolTangentInvMap τ (fun _ ↦ -1) z₀ (fun τ'' ↦ Matrix.of (carayolRightMulFun d e₀ z₀ q u τ'')))
      have hinv := (carayolTangentMap_intertwines τ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀).2.1
        (fun τ'' ↦ Matrix.of (carayolRightMulFun d e₀ z₀ q u τ''))
      have hu₀ := congrFun (congrFun (hblk u).1 i)
      fin_cases j
      · have hm := hcm.1 i; simp only [hsgn_neg, ↓reduceIte] at hm
        have h0 : L u τ i 0 = cmEmbAt F d τ (β : cmCompositum F d) * (μ₁ τ * u τ i 0) := by
          rw [show L u τ i 0 = carayolCMActionFun τ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i 0 from rfl,
            show carayolCMActionFun τ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i 0 =
              cmEmbAt F d τ (β : cmCompositum F d) * carayolRightMulFun d e₀ z₀ q u τ i 0 by simpa [carayolCMActionFun, hinv] using hm]
          rw [hu₀ 0, ← hμ₁₀]; rfl
        simpa [blk, rightColSplitEquiv, mul_assoc] using h0
      · have hm := hcm.2.1 i; simp only [hsgn_neg, ↓reduceIte] at hm
        have h1 : L u τ i 1 = star (cmEmbAt F d τ (β : cmCompositum F d)) * (μ₁ τ * u τ i 1) := by
          rw [show L u τ i 1 = carayolCMActionFun τ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i 1 from rfl,
            show carayolCMActionFun τ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i 1 =
              star (cmEmbAt F d τ (β : cmCompositum F d)) * carayolRightMulFun d e₀ z₀ q u τ i 1 by simpa [carayolCMActionFun, hinv] using hm]
          rw [hu₀ 1, ← hμ₁₀]; rfl
        simpa [blk, rightColSplitEquiv, mul_assoc] using h1
    · have hcm := (carayolTangentMap_cm_signature (F := F) τ₀ (fun _ ↦ -1) d z₀ (β : cmCompositum F d)
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) z₀ (fun τ'' ↦ Matrix.of (carayolRightMulFun d e₀ z₀ q u τ'')))).2.2 τ hτ i j
      have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀).2.1
        (fun τ'' ↦ Matrix.of (carayolRightMulFun d e₀ z₀ q u τ''))
      rw [show L u τ i j = carayolCMActionFun τ₀ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i j from rfl,
        show carayolCMActionFun τ₀ (fun _ ↦ -1) d z₀ β (carayolRightMulFun d e₀ z₀ q u) τ i j =
          star (cmEmbAt F d τ (β : cmCompositum F d)) * carayolRightMulFun d e₀ z₀ q u τ i j by simpa [carayolCMActionFun, hsgn_neg, hinv] using hcm,
        (hblk u).2 τ hτ i j]
      dsimp only [blk, rightRowSplitEquiv]; simp only [hτ, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply, mul_comm]
  have hpi' : (1 : Module.End ℂ (carayolTangentSpace F)) - t • LinearMap.pi (fun τ ↦ (blk τ).comp (LinearMap.proj τ)) =
      LinearMap.pi fun τ ↦ (1 - t • blk τ).comp (LinearMap.proj τ) := LinearMap.ext fun u ↦ funext fun τ ↦ by simp
  rw [hL_pi, hpi', LinearMap.det_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  have hb0 : LinearMap.det (1 - t • blk τ₀) =
      (1 - t * (cmEmbAt F d τ₀ (β : cmCompositum F d) * μ₁ τ₀)) ^ 2 * (1 - t * (star (cmEmbAt F d τ₀ (β : cmCompositum F d)) * μ₁ τ₀)) ^ 2 := by
    have hconj0 : (1 : Module.End ℂ _) - t • blk τ₀ = rightColSplitEquiv.symm.toLinearMap ∘ₗ
        LinearMap.prodMap ((1 - t * (cmEmbAt F d τ₀ (β : cmCompositum F d) * μ₁ τ₀)) • (1 : Module.End ℂ _))
          ((1 - t * (star (cmEmbAt F d τ₀ (β : cmCompositum F d)) * μ₁ τ₀)) • (1 : Module.End ℂ _)) ∘ₗ rightColSplitEquiv.toLinearMap := by
      refine LinearMap.ext fun W ↦ ?_; ext i j; fin_cases j <;> simp [blk, rightColSplitEquiv, sub_mul]; ring; ring
    rw [hconj0, show rightColSplitEquiv.toLinearMap = rightColSplitEquiv.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, map_one, mul_one, mul_one, Module.finrank_fin_fun]
  have hb_ram (τ : InfinitePlace F) (hτ : τ ∈ Finset.univ.erase τ₀) :
      LinearMap.det (1 - t • blk τ) =
        ((1 - t * (star (cmEmbAt F d τ (β : cmCompositum F d)) * μ₁ τ)) *
          (1 - t * (star (cmEmbAt F d τ (β : cmCompositum F d)) * μ₂ τ))) ^ 2 := by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    let M : Matrix (Fin 2) (Fin 2) ℂ := ((ramQuatToMat F d τ q).map star)ᵀ
    let c : ℂ := t * star (cmEmbAt F d τ (β : cmCompositum F d))
    have hconjτ : (1 : Module.End ℂ _) - t • blk τ =
        rightRowSplitEquiv.symm.toLinearMap ∘ₗ
          LinearMap.prodMap (1 - c • M.toLin') (1 - c • M.toLin') ∘ₗ rightRowSplitEquiv.toLinearMap := by
      refine LinearMap.ext fun W ↦ ?_; ext i j
      fin_cases i <;> fin_cases j <;> simp [blk, hne, rightRowSplitEquiv, M, c, mul_assoc] <;> rfl
    obtain ⟨hre_tr, hre_det⟩ := cmEmb_ram_real_tr_det hindef d γ hne
    have htr_eq : M.trace = μ₁ τ + μ₂ τ := by
      rw [show M.trace = star (ramQuatToMat F d τ q).trace by simp [M, Matrix.trace], hre_tr, (hμ_ram τ hne).1]
    have hdet_eq : M.det = μ₁ τ * μ₂ τ := by
      rw [show M.det = star (ramQuatToMat F d τ q).det by simp [M, Matrix.det_fin_two], hre_det, (hμ_ram τ hne).2]
    rw [hconjτ, show rightRowSplitEquiv.toLinearMap = rightRowSplitEquiv.symm.symm.toLinearMap from rfl,
      LinearMap.det_conj, LinearMap.det_prodMap, ← sq]
    congr 1
    rw [show (1 : Module.End ℂ (Fin 2 → ℂ)) - c • M.toLin' = (1 - c • M).toLin' by simp [Module.End.one_eq_id],
      LinearMap.det_toLin', det_one_sub_smul_two M c (μ₁ τ) (μ₂ τ) htr_eq hdet_eq]; simp [c, mul_assoc]
  rw [hb0, Finset.prod_congr rfl hb_ram]

private lemma det_one_add_two_smul_int {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : (1 + (-2 : ℤ) • A).det % 2 = 1 := by
  let red : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hmat : red.mapMatrix (1 + (-2 : ℤ) • A) = 1 := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, map_neg, show red 2 = 0 from rfl, neg_zero, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact (ZMod.intCast_eq_intCast_iff _ 1 2).mp (by simpa [red] using show red (1 + (-2 : ℤ) • A).det = 1 by rw [RingHom.map_det, hmat, Matrix.det_one])

/-- Single-factor lattice index theorem for `FB = 1 - (2 β) • R_γ` on `carayolPeriodLattice`. -/
theorem carayol_right_relIndex_one {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (γ : D.Carrierˣ) {gℝ : GL (Fin 2) ℝ}
    (hg : 0 < gℝ.det.val) (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (g₀ : D.QuatAdelic) (β : 𝓞 (cmCompositum F d))
    (hγ_stab : ∀ a ∈ carayolRatLattice 𝒪 d g₀, a * quatMap (algebraMap F (cmCompositum F d)) γ.val ∈ carayolRatLattice 𝒪 d g₀) :
    let z₀ := UpperHalfPlane.fixedPt gℝ hell
    let hfix := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    let L := carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z₀ g₀
    let FB := (1 : Module.End ℂ (carayolTangentSpace F)) -
      (carayolCMActionLin τ₀ d z₀ (2 * β)).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)
    L.toAddSubgroup ≤ L.toAddSubgroup.comap FB.toAddMonoidHom ∧ Function.Injective FB ∧ FB.det ≠ 0 ∧
    (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom) : ℂ) = FB.det * star FB.det ∧
    Odd (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom)) ∧
    0 < L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom) := by
  classical
  intro z₀ hfix q L FB
  have _ : New.IsFullRankLattice L := carayolPeriodLattice_isFullRank hindef 𝒪 d e₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀ g₀
  let FA := (carayolCMActionLin τ₀ d z₀ β).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀
  have hFA_L : ∀ u ∈ L, FA u ∈ L := fun u hu ↦ Submodule.span_induction (by
      rintro _ ⟨a, ha, rfl⟩
      have hR : carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀ (carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ a) =
          carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ (a * q) := by
        have hmul : (fun τ' ↦ carayolRealEmb F d e₀ a τ' * carayolRealEmb F d e₀ q τ') = carayolRealEmb F d e₀ (a * q) :=
          funext fun τ' ↦ (carayolRealEmb_mul_aux hindef d e₀ a q τ').symm
        ext τ i j; change carayolRightMulFun d e₀ z₀ q _ τ i j = _
        simp only [carayolRightMulFun, show (fun τ'' ↦ Matrix.of (carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ a τ'')) =
          carayolTangentMap τ₀ (fun _ ↦ -1) z₀ (carayolRealEmb F d e₀ a) from rfl, htw.1, hmul, carayolPeriodMap]
      have hCM (x : carayolAlg D (cmCompositum F d)) : carayolCMActionLin τ₀ d z₀ β (carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ x) =
          carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ ((β : cmCompositum F d) • x) := by
        ext τ i j; change carayolCMActionFun τ₀ (fun _ ↦ -1) d z₀ β _ τ i j = _
        simp only [carayolCMActionFun, show (fun τ'' ↦ Matrix.of (carayolPeriodMap d e₀ (fun _ ↦ -1) z₀ x τ'')) =
          carayolTangentMap τ₀ (fun _ ↦ -1) z₀ (carayolRealEmb F d e₀ x) from rfl, htw.1,
          ← carayolRealEmb_smul_cm_aux d e₀ (β : cmCompositum F d) x, carayolPeriodMap]
      change carayolCMActionLin τ₀ d z₀ β (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀ _) ∈ L
      rw [hR, hCM]; exact Submodule.subset_span ⟨_, (carayolRatLattice_left_stable 𝒪 d g₀).1 β _ (hγ_stab a ha), rfl⟩)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact L.add_mem hx hy) (fun k _ _ hx ↦ by rw [map_zsmul]; exact L.smul_mem k hx) hu
  have hFB_eq : FB = (1 : Module.End ℂ _) - (2 : ℂ) • FA := by
    have hcm2 : carayolCMActionLin τ₀ d z₀ (2 * β) = (2 : ℂ) • carayolCMActionLin τ₀ d z₀ β := by
      refine LinearMap.ext fun u ↦ ?_; ext τ i j
      have hc (τ' : InfinitePlace F) : cmEmbAt F d τ' ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          ((2 : ℝ) : ℂ) * cmEmbAt F d τ' (β : cmCompositum F d) := by
        rw [show ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) = 2 * (β : cmCompositum F d) from rfl, map_mul, map_ofNat]; norm_cast
      let X := carayolTangentInvMap τ₀ (fun _ ↦ -1) z₀ (fun τ'' ↦ Matrix.of (u τ''))
      have h2X : (fun τ' ↦ cmEmbAt F d τ' ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • X τ') =
          (2 : ℝ) • (fun τ' ↦ cmEmbAt F d τ' (β : cmCompositum F d) • X τ') := funext fun τ' ↦ by
        rw [hc τ', ← Complex.real_smul, smul_assoc]; rfl
      change carayolTangentMap τ₀ (fun _ ↦ -1) z₀ (fun τ' ↦ cmEmbAt F d τ' ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) • X τ') τ i j =
        (2 : ℂ) * carayolTangentMap τ₀ (fun _ ↦ -1) z₀ (fun τ' ↦ cmEmbAt F d τ' (β : cmCompositum F d) • X τ') τ i j
      rw [h2X, htw.2.2.2.1]; simp [Complex.real_smul]
    dsimp only [FB, FA]; rw [hcm2, LinearMap.smul_comp]
  let A_L : L →ₗ[ℤ] L := (FA.restrictScalars ℤ).restrict hFA_L; let G_L : L →ₗ[ℤ] L := 1 + (-2 : ℤ) • A_L
  have hFG (y : L) : FB y.1 = (G_L y).1 := by
    rw [hFB_eq]; change y.1 - (2 : ℂ) • FA y.1 = y.1 + ((-2 : ℤ) • A_L y).1
    rw [AddSubgroupClass.coe_zsmul, neg_smul, ← sub_eq_add_neg, two_smul, two_smul]; rfl
  have h_maps : L.toAddSubgroup ≤ L.toAddSubgroup.comap FB.toAddMonoidHom :=
    fun y hy ↦ by change FB y ∈ L; rw [hFG ⟨y, hy⟩]; exact (G_L ⟨y, hy⟩).2
  let c : Module.Basis (Fin (Module.finrank ℤ ↥L)) ℤ ↥L := Module.finBasis ℤ L
  have h_mat : LinearMap.toMatrix (c.ofZLatticeBasis ℝ L) (c.ofZLatticeBasis ℝ L) (FB.restrictScalars ℝ) =
      (G_L.toMatrix c c).map (algebraMap ℤ ℝ) := by
    ext i j; simp only [LinearMap.toMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [show (FB.restrictScalars ℝ) (c.ofZLatticeBasis ℝ L j) = ((G_L (c j) : L) : carayolTangentSpace F) by
      simpa [Module.Basis.ofZLatticeBasis_apply] using hFG (c j), c.ofZLatticeBasis_repr_apply ℝ L]
  have h_real : (FB.restrictScalars ℝ).det = (G_L.toMatrix c c).det := by
    rw [← LinearMap.det_toMatrix (c.ofZLatticeBasis ℝ L), h_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have h_det_odd : (G_L.toMatrix c c).det % 2 = 1 := by rw [map_add, LinearMap.toMatrix_one, map_smul, det_one_add_two_smul_int]
  have h_G_ne : (G_L.toMatrix c c).det ≠ 0 := fun h0 ↦ by simp [h0] at h_det_odd
  have h_real_ne : (FB.restrictScalars ℝ).det ≠ 0 := by rw [h_real]; exact Int.cast_ne_zero.mpr h_G_ne
  have h_inj : Function.Injective FB := (LinearMap.equivOfDetNeZero (FB.restrictScalars ℝ) h_real_ne).injective
  have h_det_ne : FB.det ≠ 0 := fun h0 ↦ h_real_ne (by simp [LinearMap.det_restrictScalars, h0])
  have h_rel := New.relIndex_comap_eq_det_mul_conj_det h_maps h_inj
  have h_idx_eq : L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom) = (G_L.toMatrix c c).det.natAbs := by
    have hre := congrArg Complex.re h_rel
    change (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom) : ℝ) = _ at hre
    rw [Complex.mul_conj, Complex.ofReal_re, ← Algebra.norm_complex_apply, ← LinearMap.det_restrictScalars, h_real] at hre
    have hz : (L.toAddSubgroup.relIndex (L.toAddSubgroup.comap FB.toAddMonoidHom) : ℤ) = (G_L.toMatrix c c).det :=
      Int.cast_injective (α := ℝ) (by rw [Int.cast_natCast]; exact hre)
    rw [← hz, Int.natAbs_natCast]
  exact ⟨h_maps, h_inj, h_det_ne, h_rel,
    by rw [h_idx_eq, Int.natAbs_odd]; exact Int.odd_iff.mpr h_det_odd, by rw [h_idx_eq]; exact Int.natAbs_pos.mpr h_G_ne⟩

private lemma right_fib_geom_eval_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (γ : D.Carrierˣ) {gℝ : GL (Fin 2) ℝ}
    (hg : 0 < gℝ.det.val) (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (β : 𝓞 (cmCompositum F d)) (μ₁ μ₂ : InfinitePlace F → ℂ)
    (hμ₁₀ : μ₁ τ₀ = UpperHalfPlane.denom gℝ (UpperHalfPlane.fixedPt gℝ hell)) (hμ₂₀ : μ₂ τ₀ = starRingEnd ℂ (μ₁ τ₀))
    (hμ_ram : ∀ τ, τ ≠ τ₀ → μ₁ τ + μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).trace ∧
      μ₁ τ * μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).det) (t : ℂ) :
    let z₀ := UpperHalfPlane.fixedPt gℝ hell; let hfix := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    let K := (carayolCMActionLin τ₀ d z₀ β).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)
    (carayolEndDetPoly K).eval t * star (LinearMap.det ((1 : Module.End ℂ _) - K)) =
      ∏ σ : cmCompositum F d →+* ℂ, ((carayolGeomLieRoots τ₀ μ₁ μ₂ σ).map fun r ↦ 1 - C (σ (β : cmCompositum F d)) * r).prod.eval t := by
  intro z₀ hfix q K
  let e (τ : InfinitePlace F) : ℂ := cmEmbAt F d τ (β : cmCompositum F d)
  let rhs (σ : cmCompositum F d →+* ℂ) : ℂ := ((carayolGeomLieRoots τ₀ μ₁ μ₂ σ).map fun r ↦ 1 - C (σ (β : cmCompositum F d)) * r).prod.eval t
  have hL_t := carayol_det_fib_rightMul_eq hindef d e₀ γ hg hell hq₀ β μ₁ μ₂ hμ₁₀ hμ_ram t
  have hL_1 := carayol_det_fib_rightMul_eq hindef d e₀ γ hg hell hq₀ β μ₁ μ₂ hμ₁₀ hμ_ram 1
  have hK1 : LinearMap.det ((1 : Module.End ℂ _) - K) = LinearMap.det ((1 : Module.End ℂ _) - (1 : ℂ) • K) := by rw [one_smul]
  rw [eval_carayolEndDetPoly, hL_t, hK1, hL_1]
  simp only [one_mul, star_mul', star_prod, star_pow, star_sub, star_one]
  rw [prod_cmEmbeddings_eq_prod_infPlaces d rhs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  have hproj (τ : InfinitePlace F) : InfinitePlace.mk ((cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d))) = τ := by
    rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
    simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply] using (cmEmbAt_spec (F := F) d τ).1 c
  have hproj' (τ : InfinitePlace F) : InfinitePlace.mk (((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d))) = τ := by
    have heq : ((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d)) =
        (cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d)) := by ext1 c; simp [(cmEmbAt_spec (F := F) d τ).1 c]
    rw [heq, hproj τ]
  have hne_emb (τ : InfinitePlace F) : (starRingEnd ℂ).comp (cmEmbAt F d τ) ≠ cmEmbAt F d τ := fun h ↦ by
    have hv := congrArg (fun f : cmCompositum F d →+* ℂ ↦ (f (sqrtNegDGen F d)).im) h
    have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega)))
    simp [(cmEmbAt_spec (F := F) d τ).2.1] at hv; linarith
  have hτ0 : ((1 - t * (e τ₀ * μ₁ τ₀)) ^ 2 * (1 - t * (star (e τ₀) * μ₁ τ₀)) ^ 2) *
      ((1 - star (e τ₀) * star (μ₁ τ₀)) ^ 2 * (1 - star (star (e τ₀)) * star (μ₁ τ₀)) ^ 2) =
      rhs (cmEmbAt F d τ₀) * rhs ((starRingEnd ℂ).comp (cmEmbAt F d τ₀)) := by
    have hr0 : carayolGeomLieRoots τ₀ μ₁ μ₂ (cmEmbAt F d τ₀) = Multiset.ofList [C (μ₁ τ₀) * X, C (μ₁ τ₀) * X, C (μ₂ τ₀), C (μ₂ τ₀)] := by
      unfold carayolGeomLieRoots; simp only [hproj τ₀, ↓reduceIte]
    have hr0' : carayolGeomLieRoots τ₀ μ₁ μ₂ ((starRingEnd ℂ).comp (cmEmbAt F d τ₀)) = Multiset.ofList [C (μ₁ τ₀) * X, C (μ₁ τ₀) * X, C (μ₂ τ₀), C (μ₂ τ₀)] := by
      unfold carayolGeomLieRoots; simp only [hproj' τ₀, ↓reduceIte]
    dsimp only [rhs]; rw [hr0, hr0']
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe, List.prod_cons, List.prod_nil,
      eval_mul, eval_one, eval_sub, eval_C, eval_X, mul_one, RingHom.comp_apply, e]
    have hμ₂' : μ₂ τ₀ = star (μ₁ τ₀) := hμ₂₀
    rw [← Complex.star_def, ← hμ₂', star_star]; ring
  have hram_eq (τ : InfinitePlace F) (hτ : τ ∈ Finset.univ.erase τ₀) :
      ((1 - t * (star (e τ) * μ₁ τ)) * (1 - t * (star (e τ) * μ₂ τ))) ^ 2 *
        ((1 - star (star (e τ)) * star (μ₁ τ)) * (1 - star (star (e τ)) * star (μ₂ τ))) ^ 2 =
      rhs (cmEmbAt F d τ) * rhs ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    obtain ⟨hre_tr, hre_det⟩ := cmEmb_ram_real_tr_det hindef d γ hne
    have hswap (z : ℂ) : (1 - z * star (μ₁ τ)) * (1 - z * star (μ₂ τ)) = (1 - z * μ₁ τ) * (1 - z * μ₂ τ) := by
      have h1 : star (μ₁ τ) + star (μ₂ τ) = μ₁ τ + μ₂ τ := by rw [← star_add, (hμ_ram τ hne).1, hre_tr]
      have h2 : star (μ₁ τ) * star (μ₂ τ) = μ₁ τ * μ₂ τ := by rw [← star_mul', (hμ_ram τ hne).2, hre_det]
      linear_combination -z * h1 + z ^ 2 * h2
    have hr1 : carayolGeomLieRoots τ₀ μ₁ μ₂ (cmEmbAt F d τ) = Multiset.ofList [C (μ₁ τ), C (μ₂ τ), C (μ₁ τ), C (μ₂ τ)] := by
      unfold carayolGeomLieRoots; simp only [hproj τ, hne, ↓reduceIte]
    have hr1' : carayolGeomLieRoots τ₀ μ₁ μ₂ ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = Multiset.ofList [C (μ₁ τ) * X, C (μ₂ τ) * X, C (μ₁ τ) * X, C (μ₂ τ) * X] := by
      unfold carayolGeomLieRoots; simp only [hproj' τ, hne, hne_emb τ, ↓reduceIte]
    dsimp only [rhs]; rw [hr1, hr1']
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe, List.prod_cons, List.prod_nil,
      eval_mul, eval_one, eval_sub, eval_C, eval_X, mul_one, RingHom.comp_apply, e]
    rw [← Complex.star_def, star_star, hswap (e τ)]; dsimp only [e]; ring
  have hprod_eq : (∏ τ ∈ Finset.univ.erase τ₀, ((1 - t * (star (e τ) * μ₁ τ)) * (1 - t * (star (e τ) * μ₂ τ))) ^ 2) *
      (∏ τ ∈ Finset.univ.erase τ₀, ((1 - star (star (e τ)) * star (μ₁ τ)) * (1 - star (star (e τ)) * star (μ₂ τ))) ^ 2) =
      ∏ τ ∈ Finset.univ.erase τ₀, rhs (cmEmbAt F d τ) * rhs ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl hram_eq
  rw [mul_mul_mul_comm, hτ0, hprod_eq]

/-- **Exact Woods Hole cancellation (`K5`)**: multiplying `∏ i, idx_i` against `P.coeff h / P.eval 1`
cancels `P_fib(1)` and leaves `(carayolGeomLocalTerm τ₀ μ₁ μ₂ (2 * α)).coeff h`. -/
theorem carayol_right_coincidence_cancel {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (γ : D.Carrierˣ) {gℝ : GL (Fin 2) ℝ}
    (hg : 0 < gℝ.det.val) (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (g₀ : D.QuatAdelic) {ν : ℕ} (α : Fin ν → 𝓞 (cmCompositum F d))
    (hγ_stab : ∀ a ∈ carayolRatLattice 𝒪 d g₀, a * quatMap (algebraMap F (cmCompositum F d)) γ.val ∈ carayolRatLattice 𝒪 d g₀)
    (μ₁ μ₂ : InfinitePlace F → ℂ) (hμ₁₀ : μ₁ τ₀ = UpperHalfPlane.denom gℝ (UpperHalfPlane.fixedPt gℝ hell))
    (hμ₂₀ : μ₂ τ₀ = starRingEnd ℂ (μ₁ τ₀))
    (hμ_ram : ∀ τ, τ ≠ τ₀ →
      μ₁ τ + μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).trace ∧
      μ₁ τ * μ₂ τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) γ.val)).det) (h : ℕ) :
    let z₀ := UpperHalfPlane.fixedPt gℝ hell
    let hfix := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl
    let q := quatMap (algebraMap F (cmCompositum F d)) γ.val
    let L := carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) z₀ g₀
    let FB (i : Fin ν) := (1 : Module.End ℂ (carayolTangentSpace F)) -
      (carayolCMActionLin τ₀ d z₀ (2 * α i)).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)
    let idx (i : Fin ν) := L.toAddSubgroup.relIndex (L.toAddSubgroup.comap (FB i).toAddMonoidHom)
    let P := carayolRightCoincidencePoly d e₀ z₀ (ellipticMultiplier gℝ z₀) q gℝ hg hfix hq₀ α
    P.eval 1 ≠ 0 ∧ 0 < ∏ i : Fin ν, idx i ∧ Odd (∏ i : Fin ν, idx i) ∧
    (∏ i : Fin ν, (idx i : ℂ)) * (P.coeff h / P.eval 1) = (carayolGeomLocalTerm τ₀ μ₁ μ₂ (2 * α)).coeff h := by
  intro z₀ hfix q L FB idx P
  have h_each (i : Fin ν) := carayol_right_relIndex_one hindef 𝒪 d e₀ γ hg hell hq₀ g₀ (α i) hγ_stab
  have hlam : ellipticMultiplier gℝ z₀ = μ₁ τ₀ / μ₂ τ₀ := by simp [ellipticMultiplier, z₀, hμ₁₀, hμ₂₀]
  have hlam_ne : ellipticMultiplier gℝ z₀ ≠ 1 := ellipticMultiplier_ne_one hell z₀
  have hμ_diff : μ₁ τ₀ ≠ μ₂ τ₀ := by rw [hμ₂₀, hμ₁₀]; exact (carayol_elliptic_trace_det_of_fixedPt hg hell).2.2.1
  have hμ₂_ne : μ₂ τ₀ ≠ 0 := by rw [hμ₂₀, hμ₁₀]; exact star_ne_zero.mpr (UpperHalfPlane.denom_ne_zero gℝ z₀)
  have hFB1 (i : Fin ν) : (carayolEndDetPoly ((carayolCMActionLin τ₀ d z₀ (2 * α i)).comp
      (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀))).eval 1 = (FB i).det := by rw [eval_carayolEndDetPoly, one_smul]
  have hP1 : P.eval 1 = (1 - ellipticMultiplier gℝ z₀) * ∏ i : Fin ν, (FB i).det := by
    simp only [P, carayolRightCoincidencePoly, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_one, eval_prod, hFB1]
  have hdet_ne : ∏ i : Fin ν, (FB i).det ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h_each i).2.2.1
  refine ⟨by rw [hP1]; exact mul_ne_zero (sub_ne_zero.mpr hlam_ne.symm) hdet_ne, Finset.prod_pos fun i _ ↦ (h_each i).2.2.2.2.2,
    Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun i _ ↦ (h_each i).2.2.2.2.1, ?_⟩
  let Q : Polynomial ℂ := C ((1 - ellipticMultiplier gℝ z₀)⁻¹) * (1 - C (ellipticMultiplier gℝ z₀) * X) *
    ∏ i : Fin ν, (carayolEndDetPoly ((carayolCMActionLin τ₀ d z₀ (2 * α i)).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀)) * C (star (FB i).det))
  have hQ_eq : Q = carayolGeomLocalTerm τ₀ μ₁ μ₂ (2 * α) := by
    refine Polynomial.funext fun t ↦ ?_
    have hbase : (C ((1 - ellipticMultiplier gℝ z₀)⁻¹) * (1 - C (ellipticMultiplier gℝ z₀) * X)).eval t =
        ((C (μ₁ τ₀) * X - C (μ₂ τ₀)) * C ((μ₁ τ₀ - μ₂ τ₀)⁻¹)).eval t := by
      rw [eval_mul, eval_C, eval_sub, eval_one, eval_mul, eval_C, eval_X, ← div_eq_inv_mul, hlam,
        mul_comm (μ₁ τ₀ / μ₂ τ₀) t, carayol_base_factor_eval_eq hμ_diff hμ₂_ne t]
    dsimp only [Q, carayolGeomLocalTerm]
    rw [eval_mul (p := C (1 - ellipticMultiplier gℝ z₀)⁻¹ * _), eval_prod, hbase,
      eval_mul (p := (C (μ₁ τ₀) * X - C (μ₂ τ₀)) * _), eval_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [eval_mul, eval_C, eval_prod]; exact right_fib_geom_eval_eq hindef d e₀ γ hg hell hq₀ (2 * α i) μ₁ μ₂ hμ₁₀ hμ₂₀ hμ_ram t
  have hQ_coeff : Q.coeff h = (∏ i : Fin ν, (idx i : ℂ)) * (P.coeff h / P.eval 1) := by
    have hidx : (∏ i : Fin ν, (idx i : ℂ)) = ∏ i : Fin ν, ((FB i).det * star (FB i).det) := Finset.prod_congr rfl fun i _ ↦ (h_each i).2.2.2.1
    have hQ_eq' : Q = C ((1 - ellipticMultiplier gℝ z₀)⁻¹ * ∏ i : Fin ν, star (FB i).det) * P := by
      dsimp only [Q, P, carayolRightCoincidencePoly]; rw [Finset.prod_mul_distrib, ← map_prod C (fun i ↦ star (FB i).det), map_mul C]; ring
    rw [hQ_eq', coeff_C_mul, hidx, Finset.prod_mul_distrib, hP1]; field_simp [sub_ne_zero.mpr hlam_ne.symm, hdet_ne]
  rw [← hQ_coeff, hQ_eq]

end Lib.HilbertGalois.Carayol
