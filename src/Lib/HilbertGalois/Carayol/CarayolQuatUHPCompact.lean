module

public import Lib.HilbertGalois.Carayol.CarayolQuatCosetFinite
public import Lib.HilbertGalois.Carayol.CarayolQuatRealGroup
import Lib.HilbertGalois.Carayol.CarayolQuatCompactness
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma

/-!
# A compact fundamental set in `ℍ` for the norm-one stabilizer of a quaternion lattice

Projecting `∏_τ D_τ¹ = Γ_L · C` to the split place `τ₀` (orbit map `h ↦ h_{τ₀} • i`) gives a compact
`K ⊆ ℍ` with `Γ_L · K = ℍ`. Here `Γ_L` acts through `D.toGL2Real τ₀ hsplit`.

* `quatUnitOfNrdOne`: an element of reduced norm `1` as a unit of `D`.
* `quatRealUnitAt`, `quatRealToUHP`: the orbit map of the real norm-one group.
* `quatRealToUHP_surjective`, `quatRealToUHP_mul`, `continuous_quatRealToUHP`.
* `exists_isCompact_uhp_quatLatticeStab`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatUHPCompact

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- An element of reduced norm `1`, viewed as a unit of `D` with inverse `star γ`. -/
def quatUnitOfNrdOne (D : QuatAlg F) (γ : D.Carrier) (hγ : D.nrd γ = 1) : D.Carrierˣ where
  val := γ
  inv := star γ
  val_inv := mul_star_eq_one_of_nrd_eq_one hγ
  inv_val := star_mul_eq_one_of_nrd_eq_one hγ

/-- The component at `τ` of an element of the real norm-one group, as a unit of `D_τ`. -/
def quatRealUnitAt (D : QuatAlg F) (τ : InfinitePlace F) (h : quatRealNormOne D) :
    (D.atInfPlace τ)ˣ where
  val := h.1 τ
  inv := star (h.1 τ)
  val_inv := congrFun (mul_star_of_mem_quatRealNormOne h.2).1 τ
  inv_val := congrFun (mul_star_of_mem_quatRealNormOne h.2).2 τ

/-- The orbit map `h ↦ h_{τ₀} • i` of the real norm-one group on `ℍ`, through the splitting chosen by
`D.toGL2Real τ₀ hsplit`. -/
def quatRealToUHP (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (h : quatRealNormOne D) : UpperHalfPlane :=
  (Units.map (Classical.choice hsplit).toMonoidHom (quatRealUnitAt D τ₀ h)) • UpperHalfPlane.I

private lemma algEquiv_det_eq_quatNrd {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : QuaternionAlgebra ℝ a 0 b) :
    (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨r, i, j, k⟩
    ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH
    simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : QuaternionAlgebra ℝ a 0 b) :=
      φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr]
    simp [quatNrd, pow_two]

/-- The orbit map is onto. -/
theorem quatRealToUHP_surjective {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) : Function.Surjective (quatRealToUHP D τ₀ hsplit) := by
  intro z
  let φ := Classical.choice hsplit
  let s : ℝ := Real.sqrt z.im
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  have hs2 : s ^ 2 = z.im := Real.sq_sqrt z.im_pos.le
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![s, z.re / s; 0, s⁻¹]
  have hMdet : M.det = 1 := by simp [M, Matrix.det_fin_two, hs]
  let q₀ : D.atInfPlace τ₀ := φ.symm M
  have hq₀ : quatNrd q₀ = 1 := by
    rw [← algEquiv_det_eq_quatNrd φ q₀]
    simpa [q₀] using hMdet
  let hfun : ∀ τ : InfinitePlace F, D.atInfPlace τ := Function.update (1 : ∀ τ, D.atInfPlace τ) τ₀ q₀
  have hh : hfun ∈ quatRealNormOne D := fun τ ↦ by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [hfun] using hq₀
    · simp [hfun, hτ]
  refine ⟨⟨hfun, hh⟩, UpperHalfPlane.ext ?_⟩
  let g : GL (Fin 2) ℝ := Units.map φ.toMonoidHom (quatRealUnitAt D τ₀ ⟨hfun, hh⟩)
  have hgval : (g : Matrix (Fin 2) (Fin 2) ℝ) = M := by
    simp [g, quatRealUnitAt, hfun, q₀]
  have hgdet : 0 < (g.det : ℝ) := by
    change 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [hgval, hMdet]
    exact one_pos
  change ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (z : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos hgdet]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hgval, M, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, UpperHalfPlane.coe_I, Complex.ofReal_zero,
    zero_mul, zero_add]
  have hz_eq : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im (z : ℂ)).symm
  rw [hz_eq, ← hs2]
  push_cast
  field_simp [hs]
  ring

/-- The orbit map is equivariant for left multiplication by global elements of reduced norm `1`. -/
theorem quatRealToUHP_mul {D : QuatAlg F} {τ₀ : InfinitePlace F} (hsplit : D.IsSplitAtInfPlace τ₀)
    {γ : D.Carrier} (hγ : D.nrd γ = 1) (h : quatRealNormOne D) :
    quatRealToUHP D τ₀ hsplit
        ⟨quatToReal D γ * h.1, mul_mem_quatRealNormOne (quatToReal_mem_quatRealNormOne hγ) h.2⟩ =
      D.toGL2Real τ₀ hsplit (quatUnitOfNrdOne D γ hγ) • quatRealToUHP D τ₀ hsplit h := by
  simp only [quatRealToUHP, ← mul_smul]
  refine congrArg (· • UpperHalfPlane.I) (Units.ext ?_)
  simp [QuatAlg.toGL2Real, quatRealUnitAt, quatUnitOfNrdOne, quatToReal]

/-- The orbit map is continuous. -/
theorem continuous_quatRealToUHP {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) : Continuous (quatRealToUHP D τ₀ hsplit) := by
  let φ := Classical.choice hsplit
  have hcomp : Continuous fun q : D.atInfPlace τ₀ ↦ φ q := by
    have hcoord (k : Fin 4) : Continuous fun q : D.atInfPlace τ₀ ↦
        QuaternionAlgebra.equivTuple (realEmb τ₀ D.a) 0 (realEmb τ₀ D.b) q k :=
      (continuous_apply k).comp continuous_induced_dom
    have hre : Continuous fun q : D.atInfPlace τ₀ ↦ q.re := hcoord 0
    have himI : Continuous fun q : D.atInfPlace τ₀ ↦ q.imI := hcoord 1
    have himJ : Continuous fun q : D.atInfPlace τ₀ ↦ q.imJ := hcoord 2
    have himK : Continuous fun q : D.atInfPlace τ₀ ↦ q.imK := hcoord 3
    have hmat : ∀ q : D.atInfPlace τ₀, φ q =
        q.re • φ 1 + q.imI • φ ⟨0, 1, 0, 0⟩ + q.imJ • φ ⟨0, 0, 1, 0⟩ + q.imK • φ ⟨0, 0, 0, 1⟩ := by
      intro q
      have hq : q = q.re • 1 + q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
        ext <;> simp
      conv_lhs => rw [hq]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rw [show (fun q : D.atInfPlace τ₀ ↦ φ q) = fun q ↦
        q.re • φ 1 + q.imI • φ ⟨0, 1, 0, 0⟩ + q.imJ • φ ⟨0, 0, 1, 0⟩ + q.imK • φ ⟨0, 0, 0, 1⟩ from
      funext hmat]
    exact (((hre.smul continuous_const).add (himI.smul continuous_const)).add
      (himJ.smul continuous_const)).add (himK.smul continuous_const)
  have hmat_cont : Continuous fun h : quatRealNormOne D ↦ φ (h.1 τ₀) :=
    hcomp.comp ((continuous_apply τ₀).comp continuous_subtypeVal)
  have hij (i j : Fin 2) : Continuous fun h : quatRealNormOne D ↦ (φ (h.1 τ₀) i j : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hmat_cont))
  rw [continuous_induced_rng]
  change Continuous fun h : quatRealNormOne D ↦ ((quatRealToUHP D τ₀ hsplit h : UpperHalfPlane) : ℂ)
  have hcoe : (fun h : quatRealNormOne D ↦ ((quatRealToUHP D τ₀ hsplit h : UpperHalfPlane) : ℂ)) =
      fun h : quatRealNormOne D ↦
        ((φ (h.1 τ₀) 0 0 : ℂ) * Complex.I + (φ (h.1 τ₀) 0 1 : ℂ)) /
          ((φ (h.1 τ₀) 1 0 : ℂ) * Complex.I + (φ (h.1 τ₀) 1 1 : ℂ)) := by
    ext h
    let g : GL (Fin 2) ℝ := Units.map φ.toMonoidHom (quatRealUnitAt D τ₀ h)
    have hgdet : 0 < (g.det : ℝ) := by
      change 0 < (φ (h.1 τ₀)).det
      rw [algEquiv_det_eq_quatNrd, h.2 τ₀]
      exact one_pos
    change ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos hgdet]
    rfl
  rw [hcoe]
  refine Continuous.div (((hij 0 0).mul continuous_const).add (hij 0 1))
    (((hij 1 0).mul continuous_const).add (hij 1 1)) fun h ↦ ?_
  let g : GL (Fin 2) ℝ := Units.map φ.toMonoidHom (quatRealUnitAt D τ₀ h)
  exact UpperHalfPlane.denom_ne_zero g UpperHalfPlane.I

/-- **Compact fundamental set in `ℍ`.** For an indefinite Shimura-curve quaternion algebra with
`[F : ℚ] ≥ 2` and a quaternion lattice `L`, some compact `K ⊆ ℍ` meets every orbit of the norm-one
stabilizer of `L` acting through `τ₀`. -/
theorem exists_isCompact_uhp_quatLatticeStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ K : Set UpperHalfPlane, IsCompact K ∧ ∀ z : UpperHalfPlane,
      ∃ γ : D.Carrier, ∃ hγ : γ ∈ quatLatticeStab D L,
        D.toGL2Real τ₀ hsplit (quatUnitOfNrdOne D γ hγ.1) • z ∈ K := by
  obtain ⟨C, hCc, hCsub, hCcov⟩ := exists_isCompact_quatRealNormOne_cover hF hindef hL
  let C' : Set (quatRealNormOne D) := Subtype.val ⁻¹' C
  have hC'c : IsCompact C' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      Set.image_preimage_eq_iff.mpr (by simpa using hCsub)]
    exact hCc
  refine ⟨quatRealToUHP D τ₀ hsplit '' C', hC'c.image (continuous_quatRealToUHP hsplit), fun z ↦ ?_⟩
  obtain ⟨h, hz⟩ := quatRealToUHP_surjective hsplit z
  obtain ⟨γ, hγ, c, hc, hEq⟩ := hCcov h.1 h.2
  have hγ' : star γ ∈ quatLatticeStab D L := star_mem_quatLatticeStab hγ
  refine ⟨star γ, hγ', ⟨⟨c, hCsub hc⟩, hc, ?_⟩⟩
  have hc_eq : quatToReal D (star γ) * h.1 = c := by
    have h1 : quatToReal D (star γ) * quatToReal D γ = 1 := by
      rw [← quatToReal_mul, star_mul_eq_one_of_nrd_eq_one hγ.1]
      funext τ; simp [quatToReal]
    rw [hEq, ← mul_assoc, h1, one_mul]
  have hmul := quatRealToUHP_mul hsplit hγ'.1 h
  rw [hz] at hmul
  rw [← hmul]
  congr 1
  exact Subtype.ext hc_eq.symm

end QuatUHPCompact

end Lib.HilbertGalois.Carayol
