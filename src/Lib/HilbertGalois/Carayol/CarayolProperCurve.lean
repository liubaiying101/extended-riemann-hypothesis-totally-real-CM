module

public import Lib.HilbertGalois.Carayol.CarayolModuliScheme
public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.PadicComparison.HodgeTate.GenericFibre
import Lib.PadicComparison.Primitive.ComparisonTheorem

/-!
# Division-algebra compactness and valuative properness of `M_{D, E_d}` (zero cusps)

Establishes the algebraic and geometric zero-cusps / properness criteria for Carayol's Shimura
curve `M_{D, E_d}`:
* Whenever `[F : ℚ] ≥ 2` and `D` is an indefinite Shimura-curve quaternion algebra
  (`D.IsIndefiniteCurveQuat τ₀`), `D` is ramified at least at one real place `τ ≠ τ₀`.
* At any ramified real place `τ`, both `τ(D.a) < 0` and `τ(D.b) < 0`, so `τ(D.nrd x) > 0` for
  every nonzero `x ∈ D`.
* Consequently `D` is a **division ring** (every nonzero `x ∈ D` is a unit, with no nonzero proper
  two-sided ideals), ruling out cuspidal degenerations of `B`-abelian varieties.
* On the geometric side, every projective Carayol curve `M_{D, E_d}` satisfies the `p`-adic
  valuative criterion of properness (`PadicTest.bijective_generic_points`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section DivisionAlgebra

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def quatRealSplitPosA (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    ℍ[ℝ, a, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt a
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
  have hs : s ≠ 0 := fun h ↦ ha.ne' (by rw [← hs2, h, zero_pow two_ne_zero])
  { toFun x := !![x.re + s * x.imI, b * (x.imJ + s * x.imK); x.imJ - s * x.imK, x.re - s * x.imI]
    invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
                 (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩
    left_inv x := by rcases x with ⟨_, _, _, _⟩; ext <;> dsimp <;> field_simp [hs, hb] <;> ring
    right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs, hb] <;> ring
    map_mul' x y := by
      rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [← hs2]; ring)
    map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }

private def quatRealSwap (a b : ℝ) : ℍ[ℝ, a, b] ≃ₐ[ℝ] ℍ[ℝ, b, a] where
  toFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
  invFun y := ⟨y.re, y.imJ, y.imI, -y.imK⟩
  left_inv x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp
  right_inv y := by rcases y with ⟨_, _, _, _⟩; ext <;> simp
  map_mul' x y := by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp [add_comm]
  commutes' _ := by ext <;> simp

/-- When `[F : ℚ] ≥ 2` and `D` is an indefinite Shimura-curve quaternion algebra split at `τ₀`,
there exists at least one real place `τ ≠ τ₀` at which `D` is ramified. -/
theorem exists_ramInfPlace_of_indefinite_ge_two {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) :
    ∃ τ : InfinitePlace F, τ ≠ τ₀ ∧ ¬ D.IsSplitAtInfPlace τ := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  obtain ⟨τ, hτ⟩ := Fintype.exists_ne_of_one_lt_card (by omega) τ₀
  exact ⟨τ, hτ, hindef.2 τ hτ⟩

/-- At any ramified real place `τ` of `D`, both quaternion parameters `D.a` and `D.b` are strictly
negative under `realEmb τ` (otherwise an explicit real splitting `D_τ ≃ₐ[ℝ] M₂(ℝ)` exists). -/
theorem realEmb_a_b_neg_of_not_split {D : QuatAlg F} {τ : InfinitePlace F}
    (hram : ¬ D.IsSplitAtInfPlace τ) :
    realEmb τ D.a < 0 ∧ realEmb τ D.b < 0 := by
  let _ := ‹NumberField F›
  have ha0 : realEmb τ D.a ≠ 0 := (map_ne_zero_iff _ (realEmb τ).injective).mpr D.ha
  have hb0 : realEmb τ D.b ≠ 0 := (map_ne_zero_iff _ (realEmb τ).injective).mpr D.hb
  refine ⟨lt_of_not_ge fun ha ↦ hram ⟨quatRealSplitPosA _ _ (lt_of_le_of_ne ha ha0.symm) hb0⟩,
    lt_of_not_ge fun hb ↦ hram ⟨(quatRealSwap _ _).trans
      (quatRealSplitPosA _ _ (lt_of_le_of_ne hb hb0.symm) ha0)⟩⟩

/-- At any ramified real place `τ`, the reduced norm `realEmb τ (D.nrd x)` is strictly positive
for every nonzero `x : D.Carrier`. -/
theorem realEmb_nrd_pos_of_not_split {D : QuatAlg F} {τ : InfinitePlace F}
    (hram : ¬ D.IsSplitAtInfPlace τ) {x : D.Carrier} (hx : x ≠ 0) :
    0 < realEmb τ (D.nrd x) := by
  obtain ⟨ha, hb⟩ := realEmb_a_b_neg_of_not_split hram
  rcases x with ⟨r, i, j, k⟩
  have hne : realEmb τ r ≠ 0 ∨ realEmb τ i ≠ 0 ∨ realEmb τ j ≠ 0 ∨ realEmb τ k ≠ 0 := by
    by_contra h
    push Not at h
    have hinj := (realEmb τ).injective
    apply hx
    ext <;> exact hinj (by simp [h])
  have hnrd : realEmb τ (D.nrd ⟨r, i, j, k⟩) =
      (realEmb τ r) ^ 2 + (-realEmb τ D.a) * (realEmb τ i) ^ 2 +
      (-realEmb τ D.b) * (realEmb τ j) ^ 2 +
      (-realEmb τ D.a) * (-realEmb τ D.b) * (realEmb τ k) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]
    ring
  rw [hnrd]
  have h0 : 0 ≤ (realEmb τ r) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (-realEmb τ D.a) * (realEmb τ i) ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h2 : 0 ≤ (-realEmb τ D.b) * (realEmb τ j) ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h3 : 0 ≤ (-realEmb τ D.a) * (-realEmb τ D.b) * (realEmb τ k) ^ 2 :=
    mul_nonneg (mul_nonneg (neg_pos.mpr ha).le (neg_pos.mpr hb).le) (sq_nonneg _)
  rcases hne with hr | hi | hj | hk
  · have : 0 < (realEmb τ r) ^ 2 := sq_pos_iff.mpr hr; linarith
  · have : 0 < (-realEmb τ D.a) * (realEmb τ i) ^ 2 :=
      mul_pos (neg_pos.mpr ha) (sq_pos_iff.mpr hi); linarith
  · have : 0 < (-realEmb τ D.b) * (realEmb τ j) ^ 2 :=
      mul_pos (neg_pos.mpr hb) (sq_pos_iff.mpr hj); linarith
  · have : 0 < (-realEmb τ D.a) * (-realEmb τ D.b) * (realEmb τ k) ^ 2 :=
      mul_pos (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)) (sq_pos_iff.mpr hk); linarith

/-- For `[F : ℚ] ≥ 2` and indefinite `D.IsIndefiniteCurveQuat τ₀`, the reduced norm of every
nonzero `x ∈ D` is nonzero. -/
theorem nrd_ne_zero_of_indefinite {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {x : D.Carrier} (hx : x ≠ 0) : D.nrd x ≠ 0 := by
  obtain ⟨τ, _, hram⟩ := exists_ramInfPlace_of_indefinite_ge_two hF hindef
  have hpos := realEmb_nrd_pos_of_not_split hram hx
  intro h0
  simp [h0] at hpos

/-- For `[F : ℚ] ≥ 2` and indefinite `D.IsIndefiniteCurveQuat τ₀`, `D.Carrier` is a division ring:
every nonzero element is a unit (`x⁻¹ = (D.nrd x)⁻¹ • star x`). -/
theorem isUnit_of_ne_zero_indefinite {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {x : D.Carrier} (hx : x ≠ 0) : IsUnit x := by
  have hn : D.nrd x ≠ 0 := nrd_ne_zero_of_indefinite hF hindef hx
  have hxy : x * ((D.nrd x)⁻¹ • star x) = 1 := by
    have hmul : x * star x = (D.nrd x : D.Carrier) := QuaternionAlgebra.mul_star_eq_coe x
    rw [mul_smul_comm, hmul]
    ext <;> simp [hn]
  have hyx : ((D.nrd x)⁻¹ • star x) * x = 1 := by
    have hstar : star x * x = (D.nrd x : D.Carrier) := by
      rcases x with ⟨_, _, _, _⟩
      ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    rw [smul_mul_assoc, hstar]
    ext <;> simp [hn]
  exact ⟨⟨x, (D.nrd x)⁻¹ • star x, hxy, hyx⟩, rfl⟩

/-- Every two-sided ideal of `D.Carrier` (for `[F : ℚ] ≥ 2`, `D.IsIndefiniteCurveQuat τ₀`) is
either `⊥` or `⊤` (no nonzero proper two-sided ideals). -/
theorem twoSidedIdeal_eq_bot_or_top_indefinite {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (I : TwoSidedIdeal D.Carrier) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (le_antisymm (fun x hx ↦ h x hx) bot_le)
    obtain ⟨u, rfl⟩ := isUnit_of_ne_zero_indefinite hF hindef hx0
    have h1 : (1 : D.Carrier) ∈ I := by
      simpa using I.mul_mem_left (u⁻¹ : D.Carrierˣ) (u : D.Carrier) hxI
    exact eq_top_iff.mpr fun y _ ↦ by simpa using I.mul_mem_left y 1 h1

end DivisionAlgebra

section ValuativeProperness

/-- Every Carayol moduli curve satisfies the `p`-adic valuative criterion of properness on
`New.Variety.PadicTest`: restriction from `c.ProdRing` to `c.GenericRing` is bijective. -/
theorem CarayolModuliCurveDatum.bijective_padicTest_generic {p : ℕ} [New.ThePrime p]
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
    (M : CarayolModuliCurveDatum E R) (c : New.Variety.PadicTest (p := p))
    {a : Spec (CommRingCat.of c.ProdRing) ⟶ Spec (CommRingCat.of R)}
    {b : Spec (CommRingCat.of c.GenericRing) ⟶ Spec (CommRingCat.of R)}
    {w : Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) ≫ a = b} :
    Function.Bijective
      ((CategoryTheory.uliftYoneda.{1}.obj M.curve).map
        (.op (X := Over.mk b) (Y := Over.mk a)
          (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing))) w))) := by
  exact New.Variety.PadicTest.bijective_generic_points c

end ValuativeProperness

end Lib.HilbertGalois.Carayol
