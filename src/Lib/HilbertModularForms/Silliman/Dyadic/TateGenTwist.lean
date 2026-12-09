module

public import Lib.HilbertModularForms.Silliman.Dyadic.TwoTorsionTwist
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
import Mathlib.Tactic.TypeStar

/-!
# The Tate Coefficients of `(E, P)` Lie in `K'(X(M' P))`

Let `E = E(a, c)` be a Tate normal form over a field `L ⊇ K'` (characteristic `0`) whose point
`P = (0, 0)` has exact order `2 M'` (`M' ≥ 5` odd), and suppose the Tate normal form of
`(E, 2 P)` has coefficients `(a', c')` coming from `K'` (forget-map compatibility). Then the Tate
coefficients `a, c` of `(E, P)` lie in `K'⟮X⟯`, where `X = twistXFour E (x(M' P))` is the
twisted `2`-division coordinate of the `2`-torsion point `M' P` (`tateCoeffs_mem_adjoin_twist`).

Indeed `P = ((M' + 1) / 2) • (2 P) + M' P`; after the change of variables to the model
`E(a', c')` over `K'`, `2 P` becomes `(0, 0)` (a `K'`-point), and `M' P` becomes a point with
coordinates in `K'⟮X⟯` (`twistXFour` is a change-of-variables invariant), so `P` becomes a point
over `K'⟮X⟯`, whose Tate coefficients are `(a, c)`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open WeierstrassCurve WeierstrassCurve.Affine IntermediateField TauCeti

section Helpers

variable {L : Type*} [Field L] [DecidableEq L]

/-- Transport of points along an equality of Weierstrass curves. -/
abbrev pointCast {W₁ W₂ : WeierstrassCurve L} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point) h

theorem pointCast_some {W₁ W₂ : WeierstrassCurve L} (h : W₁ = W₂) {x y : L}
    (hxy : W₁.toAffine.Nonsingular x y) :
    pointCast h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h; rfl

theorem pointCast_trans {W₁ W₂ W₃ : WeierstrassCurve L} (h₁ : W₁ = W₂) (h₂ : W₂ = W₃)
    (h : W₁ = W₃) (P : W₁.toAffine.Point) : pointCast h P = pointCast h₂ (pointCast h₁ P) := by
  subst h₁ h₂; rfl

theorem coeffs_pointCast {W₁ W₂ : WeierstrassCurve L} (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W₂, pointCast h P⟩ =
      PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W₁, P⟩ := by
  subst h; rfl

theorem pointCast_of_eq {X Y : PointedWeierstrassCurve L} (h : X = Y)
    (h' : X.curve = Y.curve) : pointCast h' X.point = Y.point := by
  subst h; rfl

variable {K' : Type*} [Field K'] [Algebra K' L]

/-- Naturality of `tateNormalFormCoeffs` under base change along `f : S →ₐ[K'] L`. -/
theorem tateNormalFormCoeffs_map {S : Type*} [Field S] [DecidableEq S] [Algebra K' S]
    [Algebra S L] [IsScalarTower K' S L] (W : WeierstrassCurve K') (f : S →ₐ[K'] L)
    (P : (W.baseChange S).toAffine.Point) :
    PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange L, Point.map f P⟩ =
      (f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange S, P⟩).1,
        f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange S, P⟩).2) := by
  rcases P with _ | ⟨x, y, h⟩
  · change PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange L, 0⟩ =
      (f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange S, 0⟩).1,
        f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W.baseChange S, 0⟩).2)
    simp only [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_zero, map_zero]
  · have e1 (p : Polynomial S) : Polynomial.eval₂ (↑f) (f x) p = f (p.eval x) :=
      Polynomial.eval₂_hom (f : S →+* L) x
    have e2 (p : Polynomial (Polynomial S)) :
        Polynomial.evalEval (f x) (f y) (Polynomial.map (Polynomial.mapRingHom ↑f) p) =
          f (p.evalEval x y) :=
      Polynomial.map_mapRingHom_evalEval (f := (f : S →+* L)) (p := p) x y
    rw [Point.map_some, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      ← WeierstrassCurve.map_baseChange W f, map_Ψ₃, map_ψ₂]
    simp only [Polynomial.eval_map, e1, e2, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄, map_mul, map_inv₀, map_pow, map_add, map_sub, map_ofNat,
      RingHom.coe_coe]

end Helpers

section Main

variable {K' L : Type*} [Field K'] [Field L] [CharZero L] [DecidableEq L] [Algebra K' L]

/-- **Tate coefficients lie in `K'⟮X(M' P)⟯`** under forget-map compatibility. -/
theorem tateCoeffs_mem_adjoin_twist {M' : ℕ} (hM'odd : Odd M') (hM'5 : 5 ≤ M')
    (a' c' : K') {a c : L} (hc : c ≠ 0)
    (hord : addOrderOf (Point.some 0 0 (nonsingular_tateNormalForm_zero a hc) :
      (WeierstrassCurve.tateNormalForm a c).toAffine.Point) = 2 * M')
    (hc4 : (WeierstrassCurve.tateNormalForm a c).c₄ ≠ 0)
    (hc6 : (WeierstrassCurve.tateNormalForm a c).c₆ ≠ 0)
    (hFC : PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨WeierstrassCurve.tateNormalForm a c,
        2 • Point.some 0 0 (nonsingular_tateNormalForm_zero a hc)⟩ =
      (algebraMap K' L a', algebraMap K' L c')) :
    ∃ (x y : L) (hxy : (WeierstrassCurve.tateNormalForm a c).toAffine.Nonsingular x y),
      M' • (Point.some 0 0 (nonsingular_tateNormalForm_zero a hc) :
        (WeierstrassCurve.tateNormalForm a c).toAffine.Point) = Point.some x y hxy ∧
      4 * x ^ 3 + (WeierstrassCurve.tateNormalForm a c).b₂ * x ^ 2 +
        2 * (WeierstrassCurve.tateNormalForm a c).b₄ * x +
        (WeierstrassCurve.tateNormalForm a c).b₆ = 0 ∧
      a ∈ K'⟮twistXFour (WeierstrassCurve.tateNormalForm a c) x⟯ ∧
      c ∈ K'⟮twistXFour (WeierstrassCurve.tateNormalForm a c) x⟯ := by
  classical
  set E := WeierstrassCurve.tateNormalForm a c with hE
  set P : E.toAffine.Point := Point.some 0 0 (nonsingular_tateNormalForm_zero a hc) with hP
  have hM'pos : 0 < M' := by omega
  have hdvd (n : ℕ) (hn : n • P = 0) : 2 * M' ∣ n := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hn
  have h2M : (2 * M') • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  have hT0 : M' • P ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd hM'pos (hdvd M' h); omega
  obtain ⟨x, y, hxy, hT⟩ : ∃ x y hxy, M' • P = Point.some x y hxy := by
    rcases hTe : M' • P with _ | ⟨x, y, hxy⟩
    · exact absurd hTe hT0
    · exact ⟨x, y, hxy, rfl⟩
  have hneg : M' • P = -(M' • P) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← two_nsmul, smul_smul, h2M]
  rw [hT, Point.neg_some, Point.some.injEq] at hneg
  have hy2 : 2 * y + E.a₁ * x + E.a₃ = 0 := by
    have h := hneg.2; rw [Affine.negY] at h; linear_combination h
  have hψ := twoTorsion_psi₂Sq hxy.1 hy2
  refine ⟨x, y, hxy, hT, hψ, ?_⟩
  set w := twistXFour E x with hw
  -- the change of variables to the model `E(a', c')` sending `2 P` to `(0, 0)`
  let X₂ : PointedWeierstrassCurve L := ⟨E, 2 • P⟩
  have h4 : 2 • X₂.point ≠ 0 := fun h ↦ by
    have h' : (4 : ℕ) • P = 0 := by rw [show (4 : ℕ) = 2 * 2 from rfl, ← smul_smul]; exact h
    have := Nat.le_of_dvd (by norm_num) (hdvd 4 h')
    omega
  have h6 : 3 • X₂.point ≠ 0 := fun h ↦ by
    have h' : (6 : ℕ) • P = 0 := by rw [show (6 : ℕ) = 3 * 2 from rfl, ← smul_smul]; exact h
    have := Nat.le_of_dvd (by norm_num) (hdvd 6 h')
    omega
  obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X₂ h4 h6
  rw [PointedWeierstrassCurve.tateNormalForm_def] at hC
  let W₀ : WeierstrassCurve K' := WeierstrassCurve.tateNormalForm a' c'
  let E'' : WeierstrassCurve L := W₀.baseChange L
  have hTNF : WeierstrassCurve.tateNormalForm X₂.tateNormalFormCoeffs.1
      X₂.tateNormalFormCoeffs.2 = E'' := by
    rw [hFC]; exact (map_tateNormalForm a' c' (algebraMap K' L)).symm
  have h₁ := congrArg PointedWeierstrassCurve.curve hC
  have hcur : C • E = E'' := h₁.trans hTNF
  let ψ : E.toAffine.Point ≃+ E''.toAffine.Point :=
    (Point.addEquivVariableChange E C).symm.trans (pointCast hcur)
  have hψ (Q : E.toAffine.Point) : ψ Q = pointCast hcur ((Point.equivVariableChange E C).symm Q) :=
    by simp only [ψ, AddEquiv.trans_apply, Point.coe_addEquivVariableChange_symm]
  -- `2 P ↦ (0, 0)`
  have hQ'' : E''.toAffine.Nonsingular 0 0 := by
    rw [← hTNF]; exact nonsingular_tateNormalForm_zero _ hb
  have hψQ : ψ (2 • P) = Point.some 0 0 hQ'' := by
    rw [hψ, pointCast_trans h₁ hTNF hcur]
    have := pointCast_of_eq hC h₁
    change pointCast h₁ ((Point.equivVariableChange E C).symm (2 • P)) = _ at this
    rw [this]
    exact pointCast_some hTNF _
  -- `M' P ↦ (x', y')` with `x', y' ∈ K'⟮w⟯`
  set x' : L := ((C⁻¹).u : L) ^ 2 * x + (C⁻¹).r with hx'
  set y' : L := ((C⁻¹).u : L) ^ 3 * y + ((C⁻¹).u : L) ^ 2 * (C⁻¹).s * x + (C⁻¹).t with hy'
  have hxy'' : E''.toAffine.Nonsingular x' y' := by
    rw [← hcur]
    exact (variableChange_nonsingular (C • E) C⁻¹ x y).mpr ((inv_smul_smul C E).symm ▸ hxy)
  have hψT : ψ (M' • P) = Point.some x' y' hxy'' := by
    rw [hψ, hT, Point.equivVariableChange_symm_some, pointCast_some]
  have hwx' : twistXFour E'' x' = w := by
    rw [← hcur, hw, ← twistXFour_variableChange E C x]
    congr 1
    change ((C.u⁻¹ : Lˣ) : L) ^ 2 * x + -C.r * ((C.u⁻¹ : Lˣ) : L) ^ 2 = _
    ring
  have hc4'' : E''.c₄ ≠ 0 := by
    rw [← hcur, variableChange_c₄]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hc4
  have hc6'' : E''.c₆ ≠ 0 := by
    rw [← hcur, variableChange_c₆]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hc6
  have hmemK (r : K') : algebraMap K' L r ∈ K'⟮w⟯ := IntermediateField.algebraMap_mem _ r
  have hwmem : w ∈ K'⟮w⟯ := mem_adjoin_simple_self K' w
  have hx'mem : x' ∈ K'⟮w⟯ := by
    have hsolve : x' = -(3 * E''.c₆ * w + E''.c₆ + E''.b₂ * E''.c₄) / (12 * E''.c₄) := by
      rw [← hwx']; unfold twistXFour; field_simp; ring
    rw [hsolve]
    have h3 : (3 : L) = algebraMap K' L 3 := (map_ofNat _ 3).symm
    have h12 : (12 : L) = algebraMap K' L 12 := (map_ofNat _ 12).symm
    have hc₄ : E''.c₄ = algebraMap K' L W₀.c₄ := map_c₄ _ _
    have hc₆ : E''.c₆ = algebraMap K' L W₀.c₆ := map_c₆ _ _
    have hb₂ : E''.b₂ = algebraMap K' L W₀.b₂ := map_b₂ _ _
    rw [h3, h12, hc₄, hc₆, hb₂]
    exact div_mem (neg_mem (add_mem (add_mem (mul_mem (mul_mem (hmemK _) (hmemK _)) hwmem)
      (hmemK _)) (mul_mem (hmemK _) (hmemK _)))) (mul_mem (hmemK _) (hmemK _))
  have h2T'' : (2 : ℕ) • (Point.some x' y' hxy'' : E''.toAffine.Point) = 0 := by
    rw [← hψT, ← map_nsmul, smul_smul, h2M, map_zero]
  have hy'mem : y' ∈ K'⟮w⟯ := by
    have hneg' : (Point.some x' y' hxy'' : E''.toAffine.Point) = -Point.some x' y' hxy'' :=
      eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact h2T'')
    rw [Point.neg_some, Point.some.injEq] at hneg'
    have hsolve : y' = -(E''.a₁ * x' + E''.a₃) / 2 := by
      have h := hneg'.2; rw [Affine.negY] at h; field_simp; linear_combination h
    rw [hsolve, show (2 : L) = algebraMap K' L 2 from (map_ofNat _ 2).symm,
      show E''.a₁ = algebraMap K' L W₀.a₁ from rfl, show E''.a₃ = algebraMap K' L W₀.a₃ from rfl]
    exact div_mem (neg_mem (add_mem (mul_mem (hmemK _) hx'mem) (hmemK _))) (hmemK _)
  -- points over `S = K'⟮w⟯`
  let S := K'⟮w⟯
  let f : S →ₐ[K'] L := S.val
  have hf : Function.Injective f := f.injective
  have hQS : (W₀.baseChange S).toAffine.Nonsingular 0 0 :=
    (W₀.toAffine.baseChange_nonsingular hf 0 0).mp (by rw [map_zero]; exact hQ'')
  have hTS : (W₀.baseChange S).toAffine.Nonsingular ⟨x', hx'mem⟩ ⟨y', hy'mem⟩ :=
    (W₀.toAffine.baseChange_nonsingular hf _ _).mp hxy''
  let QS : (W₀.baseChange S).toAffine.Point := Point.some 0 0 hQS
  let TS : (W₀.baseChange S).toAffine.Point := Point.some _ _ hTS
  let PS := ((M' + 1) / 2) • QS + TS
  have hmapQ : Point.map f QS = ψ (2 • P) := by
    rw [hψQ, Point.map_some]; simp [f]
  have hmapT : Point.map f TS = ψ (M' • P) := by
    rw [hψT, Point.map_some]; rfl
  have hPdec : ((M' + 1) / 2) • (2 • P) + M' • P = P := by
    have hodd : (M' + 1) / 2 * 2 = M' + 1 := Nat.div_mul_cancel (by
      obtain ⟨k, hk⟩ := hM'odd; exact ⟨k + 1, by omega⟩)
    rw [smul_smul, ← add_nsmul, hodd, show M' + 1 + M' = 2 * M' + 1 by ring, add_nsmul, h2M,
      zero_add, one_nsmul]
  have hmapP : Point.map f PS = ψ P := by
    rw [map_add, map_nsmul, hmapQ, hmapT, ← map_nsmul, ← map_add, hPdec]
  have hcoeffP : PointedWeierstrassCurve.tateNormalFormCoeffs ⟨E'', ψ P⟩ = (a, c) := by
    rw [hψ, coeffs_pointCast]
    change (C • (⟨E, P⟩ : PointedWeierstrassCurve L)).tateNormalFormCoeffs = _
    rw [PointedWeierstrassCurve.tateNormalFormCoeffs_smul,
      show (⟨E, P⟩ : PointedWeierstrassCurve L) = PointedWeierstrassCurve.tateNormalForm a hc from
        (PointedWeierstrassCurve.tateNormalForm_def a hc).symm]
    exact PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm a hc
  rw [← hmapP] at hcoeffP
  have hnat := tateNormalFormCoeffs_map W₀ f PS
  rw [hcoeffP, Prod.mk.injEq] at hnat
  refine ⟨?_, ?_⟩
  · rw [hnat.1]
    exact (PointedWeierstrassCurve.tateNormalFormCoeffs
      (⟨W₀.baseChange S, PS⟩ : PointedWeierstrassCurve S)).1.2
  · rw [hnat.2]
    exact (PointedWeierstrassCurve.tateNormalFormCoeffs
      (⟨W₀.baseChange S, PS⟩ : PointedWeierstrassCurve S)).2.2

end Main

end Lib.HilbertModularForms.Silliman.Dyadic
