module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison

/-!
# Finite Étale Forgetful Cover `Y₁(M')_B ⟶ Y₁(5)_B`

For `5 ∣ M'` and a base scheme `B` on which `M'` is invertible, constructs
`yOneForgetFive : (EllObj.yOne B M').base ⟶ (EllObj.yOne B 5).base` over `B`
(`P ↦ P ^ (M' / 5)`) and proves it is both `IsFinite` and `Etale` by realizing
`Y₁(M')_B` as a clopen subscheme inside the finite étale `M'`-exact-order locus
on the universal curve over `Y₁(5)_B`.

## Proof outline

Let `E` be the universal curve over `Y₁(5)_B`, with its point `R` of order `5`, and let `Z` be
the scheme of points of exact order `M'` of `E`, with its universal point `P`. It is finite étale
over `Y₁(5)_B`, and so is the equalizer `W` of the two `Z`-points `(M' / 5) • P` and `R` of `E`:
both have exact order `5`, so they agree on an open and closed subscheme of `Z`
(`isFinite_and_etale_equalizer_baseChangePointsEquiv`).

The pair of the universal curve and `P` over `W` is classified by an arrow to `Y₁(M')_B` lying
over `Y₁(5)_B` (`exists_hom_yOne_comp_yOneForgetFiveObj`). Conversely the universal point of
order `M'` over `Y₁(M')_B` defines a morphism `Y₁(M')_B ⟶ W`. The two are mutually inverse
(`left_comp_base_of_classifies` and `base_comp_left_of_classifies`), so `yOneForgetFive` is the
composite of an isomorphism and the finite étale morphism `W ⟶ Y₁(5)_B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-! ### Pullback of points along arrows of `Ell/B` -/

section Pullback

variable {B : Scheme.{0}}

/-- The group of points of the elliptic curve of an object `X = (E/S)` of `Ell/B`. -/
private abbrev Pt (X : EllObj B) : Type :=
  𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap

/-- Pullback of points of elliptic curves along an arrow `φ` of `Ell/B`. -/
private abbrev pullPoint {X Y : EllObj B} (φ : X ⟶ Y) : Pt Y →* Pt X :=
  EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total

/-- Pullback of points along a composite arrow of `Ell/B` is the composite of the pullbacks. -/
private lemma pullPoint_comp {X Y W : EllObj B} (φ : X ⟶ Y) (ψ : Y ⟶ W) (R : Pt W) :
    pullPoint (φ ≫ ψ) R = pullPoint φ (pullPoint ψ R) :=
  EllipticCurveGeom.pointsPullback_comp ψ.isPullback ψ.zero_total φ.isPullback φ.zero_total R

/-- For `N ≥ 4`, two arrows to `Y₁(N)_B` pulling its universal point back to the same point are
equal. -/
private lemma hom_yOne_ext {N : ℕ} [NeZero N] (h4 : 4 ≤ N) {Y : EllObj B}
    {f g : Y ⟶ EllObj.yOne B N}
    (h : pullPoint f EllObj.yOnePoint = pullPoint g EllObj.yOnePoint) : f = g := by
  refine (EllObj.existsUnique_hom_yOne h4 (isOfNaiveExactOrder_pointsPullback_self g.isPullback
    g.zero_total EllObj.isOfNaiveExactOrder_yOnePoint)).unique ?_ ?_
  · rw [pullPoint_comp, yOnePoint_def_eq h4, h]
  · rw [pullPoint_comp, yOnePoint_def_eq h4]

/-- A morphism `a : T ⟶ Z` over the base of `X = (E/S)` equalizes the `Z`-points `m • P` and `R`
of `E`, for a point `P` of `E_Z` and a point `R` of `E`, exactly when `m • a^* P` is the base
change of `R` to `T`. -/
private lemma comp_baseChangePointsEquiv_pow_eq_iff (X : EllObj B) {T Z : Over X.base}
    (a : T ⟶ Z) (P : Pt (X.baseChangeFunctor.obj Z)) (R : Pt X) (m : ℕ) :
    a ≫ X.baseChangePointsEquiv Z (P ^ m) =
        a ≫ X.baseChangePointsEquiv Z (pullPoint (X.baseChangeFunctorHom Z) R) ↔
      pullPoint (X.baseChangeFunctor.map a) P ^ m = pullPoint (X.baseChangeFunctorHom T) R := by
  rw [← EllObj.baseChangePointsEquiv_pointsPullback,
    ← EllObj.baseChangePointsEquiv_pointsPullback, EmbeddingLike.apply_eq_iff_eq, map_pow,
    ← pullPoint_comp, EllObj.baseChangeFunctor_map_baseChangeFunctorHom]

end Pullback

/-! ### Points of exact order `N` of a base change -/

section ExactOrder

variable {B : Scheme.{0}} (X : EllObj B) (T : Over X.base) (N : ℕ)

/-- For an object `X = (E/S)` of `Ell/B` and a scheme `T` over `S`, the `T`-points of exact order
`N` of the base change `E_T` are the morphisms from `T` to the exact-order scheme of `E`. -/
private def baseChangeExactOrderEquiv :
    {P : Pt (X.baseChangeFunctor.obj T) // (X.baseChangeFunctor.obj T).curve.IsOfExactOrder P N} ≃
      (T ⟶ X.curve.exactOrderScheme N) :=
  EllipticCurveGeom.exactOrderPointsEquivOfIsPullback (E' := X.curve.baseChange T.hom) N
    (X.curve.isPullback_baseChange T.hom)
    (by simp only [EllipticCurveGeom.zero_baseChangeIso_hom_assoc, pullbackSection_fst])

variable {X T N}

/-- The morphism to the exact-order scheme of a point `P` of exact order `N` of `E_T`, followed
by the inclusion in `E`, is `P` viewed as a `T`-point of `E`. -/
private lemma baseChangeExactOrderEquiv_apply_comp
    (P : {P : Pt (X.baseChangeFunctor.obj T) //
      (X.baseChangeFunctor.obj T).curve.IsOfExactOrder P N}) :
    baseChangeExactOrderEquiv X T N P ≫ X.curve.exactOrderSchemeι N =
      X.baseChangePointsEquiv T P.val := by
  ext1
  rw [Over.comp_left, EllipticCurveGeom.exactOrderSchemeι_left,
    EllObj.baseChangePointsEquiv_apply_left, EllObj.baseChangeFunctorHom_total]
  exact EllipticCurveGeom.exactOrderPointsEquivOfIsPullback_apply_left_comp _ _ P

/-- The point of exact order `N` of `E_T` attached to a morphism `y` from `T` to the exact-order
scheme is `y` followed by the inclusion in `E`, viewed as a `T`-point of `E`. -/
private lemma baseChangePointsEquiv_baseChangeExactOrderEquiv_symm
    (y : T ⟶ X.curve.exactOrderScheme N) :
    X.baseChangePointsEquiv T ((baseChangeExactOrderEquiv X T N).symm y).val =
      y ≫ X.curve.exactOrderSchemeι N := by
  rw [← baseChangeExactOrderEquiv_apply_comp, Equiv.apply_symm_apply]

end ExactOrder

/-! ### Equalizers of points of exact order `n` -/

/-- The equalizer of two morphisms over `S` that factor through a monomorphism from a scheme
étale over `S` is an open subscheme of their source: it is the equalizer of the two
factorisations, a base change of the diagonal of the étale scheme. -/
private lemma isOpenImmersion_equalizer_ι_left_of_factors_etale {S : Scheme.{0}}
    {Z E₅ Y : Over S} (f₁ f₂ : Z ⟶ Y) (q₁ q₂ : Z ⟶ E₅) (i : E₅ ⟶ Y)
    [Mono i] [Etale E₅.hom] (hq₁ : q₁ ≫ i = f₁) (hq₂ : q₂ ≫ i = f₂) :
    IsOpenImmersion (equalizer.ι f₁ f₂).left := by
  subst hq₁ hq₂
  -- as `i` is a monomorphism, the equalizer of `q₁ ≫ i` and `q₂ ≫ i` is that of `q₁` and `q₂`
  let e := (isEqualizerCompMono (equalizerIsEqualizer q₁ q₂) i).conePointUniqueUpToIso
    (equalizerIsEqualizer (q₁ ≫ i) (q₂ ≫ i))
  have he : e.hom ≫ equalizer.ι (q₁ ≫ i) (q₂ ≫ i) = equalizer.ι q₁ q₂ :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion e.hom.left,
    ← Over.comp_left, he]
  -- the equalizer of `q₁` and `q₂` is a base change of the diagonal of `E₅ ⟶ S`
  have : IsOpenImmersion (pullback.diagonal E₅.hom) :=
    FormallyUnramified.isOpenImmersion_diagonal E₅.hom
  refine MorphismProperty.of_isPullback
    ((isPullback_equalizer_prod q₁ q₂).map (Over.forget _)).flip ?_
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
    (Over.prodLeftIsoPullback E₅ E₅).hom]
  convert! (inferInstance : IsOpenImmersion (pullback.diagonal E₅.hom))
  ext1 <;> simp only [Over.forget_obj, Over.forget_map, Category.assoc, ← Over.comp_left,
    Over.prodLeftIsoPullback_hom_fst, Over.prodLeftIsoPullback_hom_snd, limit.lift_π,
    BinaryFan.mk_pt, BinaryFan.mk_fst, BinaryFan.mk_snd, Over.id_left, pullback.diagonal_fst,
    pullback.diagonal_snd]

/-- Let `X = (E/S)` be an object of `Ell/B` with `n` invertible on `S`, and let `Z` be finite
étale over `S`. Two points of exact order `n` of `E_Z` agree on an open and closed subscheme of
`Z`: their equalizer, as `Z`-points of `E`, is finite étale over `S`. -/
private lemma isFinite_and_etale_equalizer_baseChangePointsEquiv {B : Scheme.{0}} (X : EllObj B)
    {Z : Over X.base} [IsFinite Z.hom] [Etale Z.hom] {n : ℕ}
    (hn : ∀ s : X.base, ((n : ℕ) : X.base.residueField s) ≠ 0)
    {Q₁ Q₂ : Pt (X.baseChangeFunctor.obj Z)}
    (hQ₁ : (X.baseChangeFunctor.obj Z).curve.IsOfExactOrder Q₁ n)
    (hQ₂ : (X.baseChangeFunctor.obj Z).curve.IsOfExactOrder Q₂ n) :
    IsFinite (equalizer (X.baseChangePointsEquiv Z Q₁) (X.baseChangePointsEquiv Z Q₂)).hom ∧
      Etale (equalizer (X.baseChangePointsEquiv Z Q₁) (X.baseChangePointsEquiv Z Q₂)).hom := by
  have : Etale (X.curve.exactOrderScheme n).hom := X.curve.etale_exactOrderScheme_hom n hn
  have : IsSeparated (Over.mk X.curve.structureMap).hom :=
    inferInstanceAs (IsSeparated X.curve.structureMap)
  have := isOpenImmersion_equalizer_ι_left_of_factors_etale _ _ _ _ (X.curve.exactOrderSchemeι n)
    (baseChangeExactOrderEquiv_apply_comp ⟨Q₁, hQ₁⟩)
    (baseChangeExactOrderEquiv_apply_comp ⟨Q₂, hQ₂⟩)
  have := isClosedImmersion_equalizer_ι_left (X.baseChangePointsEquiv Z Q₁)
    (X.baseChangePointsEquiv Z Q₂)
  rw [← Over.w (equalizer.ι (X.baseChangePointsEquiv Z Q₁) (X.baseChangePointsEquiv Z Q₂))]
  exact ⟨inferInstance, inferInstance⟩

/-! ### The forgetful morphism -/

lemma isOfNaiveExactOrder_pow_div_five {S : Scheme.{0}} {E : EllipticCurveGeom S}
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M')
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfNaiveExactOrder P M') :
    E.IsOfNaiveExactOrder (P ^ (M' / 5)) 5 := by
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hP ⊢
  refine ⟨?_, fun k hk0 hk5 ↦ ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel h5M, hP.1]
  · rw [← pow_mul]
    have hm_pos : 0 < M' / 5 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') h5M) (by omega)
    have hmul_lt : (M' / 5) * k < M' := by
      have : (M' / 5) * k < (M' / 5) * 5 := Nat.mul_lt_mul_of_pos_left hk5 hm_pos
      rwa [Nat.div_mul_cancel h5M] at this
    exact hP.2 ((M' / 5) * k) (Nat.mul_pos hm_pos hk0) hmul_lt

lemma existsUnique_yOneForgetFiveObj (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    ∃! k : EllObj.yOne B M' ⟶ EllObj.yOne B 5,
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B 5).isPullback
        (k ≫ EllObj.yOneι B 5).zero_total (EllObj.universalTatePoint B) =
        (EllObj.yOnePoint (B := B) (N := M')) ^ (M' / 5) :=
  EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
    (isOfNaiveExactOrder_pow_div_five h5M EllObj.isOfNaiveExactOrder_yOnePoint)

/-- Canonical forgetful morphism `Y₁(M')_B ⟶ Y₁(5)_B` sending `P ↦ P ^ (M' / 5)` when `5 ∣ M'`. -/
def yOneForgetFiveObj (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    EllObj.yOne B M' ⟶ EllObj.yOne B 5 :=
  Classical.choose (existsUnique_yOneForgetFiveObj B h5M)

lemma yOneForgetFiveObj_pullback (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    EllipticCurveGeom.pointsPullback (yOneForgetFiveObj B h5M ≫ EllObj.yOneι B 5).isPullback
      (yOneForgetFiveObj B h5M ≫ EllObj.yOneι B 5).zero_total (EllObj.universalTatePoint B) =
      (EllObj.yOnePoint (B := B) (N := M')) ^ (M' / 5) :=
  (Classical.choose_spec (existsUnique_yOneForgetFiveObj B h5M)).1

/-- Underlying base morphism `Y₁(M')_B ⟶ Y₁(5)_B`. -/
abbrev yOneForgetFive (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    (EllObj.yOne B M').base ⟶ (EllObj.yOne B 5).base :=
  (yOneForgetFiveObj B h5M).base

/-! ### `Y₁(M')_B` as a scheme of points of exact order `M'` over `Y₁(5)_B` -/

section Inverse

variable {B : Scheme.{0}} {M' : ℕ} [NeZero M']

/-- The forgetful arrow pulls the universal point of order `5` back to `M' / 5` times the
universal point of order `M'`. -/
private lemma pullPoint_yOneForgetFiveObj (h5M : 5 ∣ M') :
    pullPoint (yOneForgetFiveObj B h5M) EllObj.yOnePoint =
      (EllObj.yOnePoint (B := B) (N := M')) ^ (M' / 5) := by
  rw [← yOneForgetFiveObj_pullback B h5M, pullPoint_comp, yOnePoint_def_eq (by omega)]

/-- **The modular interpretation of `Y₁(M')_B` over `Y₁(5)_B`.** Let `T` be a scheme over
`Y₁(5)_B` and `P` a point of naive exact order `M'` of the base change `E_T` of the universal
curve such that `(M' / 5) • P` is the base change of the universal point of order `5`. Then
`(E_T, P)` is classified by an arrow to `Y₁(M')_B` lying over `Y₁(5)_B`. -/
private lemma exists_hom_yOne_comp_yOneForgetFiveObj (h5M : 5 ∣ M')
    {T : Over (EllObj.yOne B 5).base} {P : Pt ((EllObj.yOne B 5).baseChangeFunctor.obj T)}
    (hP : ((EllObj.yOne B 5).baseChangeFunctor.obj T).curve.IsOfNaiveExactOrder P M')
    (hP5 : P ^ (M' / 5) =
      pullPoint ((EllObj.yOne B 5).baseChangeFunctorHom T) EllObj.yOnePoint) :
    ∃ k : (EllObj.yOne B 5).baseChangeFunctor.obj T ⟶ EllObj.yOne B M',
      pullPoint k EllObj.yOnePoint = P ∧
        k ≫ yOneForgetFiveObj B h5M = (EllObj.yOne B 5).baseChangeFunctorHom T := by
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  obtain ⟨k, hk, -⟩ := EllObj.existsUnique_hom_yOne (B := B) hM'4 hP
  rw [pullPoint_comp, yOnePoint_def_eq hM'4] at hk
  refine ⟨k, hk, hom_yOne_ext (by omega) ?_⟩
  rw [pullPoint_comp, pullPoint_yOneForgetFiveObj, map_pow, hk, hP5]

/-- Let `k₅ : Y₁(N)_B ⟶ X₅` be an arrow of `Ell/B`, and let `j : W ⟶ Z` be a morphism of schemes
over the base of `X₅ = (E/S)`, with a point `P` of `E_Z`. If the arrow `k` classifies the point
`j^* P` of `E_W` and the morphism `t : Y₁(N)_B ⟶ W` pulls `j^* P` back to the universal point,
then `k` after `t` is the identity of `Y₁(N)_B`: it classifies the universal point. -/
private lemma left_comp_base_of_classifies {N : ℕ} [NeZero N] (h4 : 4 ≤ N) {X₅ : EllObj B}
    (k₅ : EllObj.yOne B N ⟶ X₅) {Z W : Over X₅.base} (P : Pt (X₅.baseChangeFunctor.obj Z))
    (j : W ⟶ Z) (k : X₅.baseChangeFunctor.obj W ⟶ EllObj.yOne B N)
    (hk_pt : pullPoint k EllObj.yOnePoint = pullPoint (X₅.baseChangeFunctor.map j) P)
    (t : Over.mk k₅.base ⟶ W)
    (ht : pullPoint (X₅.baseChangeFunctor.map (t ≫ j)) P =
      pullPoint (EllObj.isoBaseChange k₅).inv EllObj.yOnePoint) :
    t.left ≫ k.base = 𝟙 (EllObj.yOne B N).base := by
  have hg : (EllObj.isoBaseChange k₅).hom ≫ X₅.baseChangeFunctor.map t ≫ k = 𝟙 _ := by
    refine hom_yOne_ext h4 ?_
    rw [pullPoint_comp, pullPoint_comp, hk_pt, ← pullPoint_comp (X₅.baseChangeFunctor.map t),
      ← Functor.map_comp, ht, ← pullPoint_comp, Iso.hom_inv_id]
  have hb := congrArg EllObj.Hom.base hg
  rw [EllObj.comp_base, EllObj.comp_base, EllObj.isoBaseChange_hom_base,
    EllObj.baseChangeFunctor_map_base, EllObj.id_base] at hb
  exact (Category.id_comp _).symm.trans hb

/-- In the situation of `left_comp_base_of_classifies`, if moreover `k` lies over `X₅` and
`j^* P` determines the points of `W`, in that `j` followed by `P`, as a `Z`-point of `E`, is a
monomorphism, then `t` after `k` is the identity of `W`. -/
private lemma base_comp_left_of_classifies {N : ℕ} [NeZero N] {X₅ : EllObj B}
    (k₅ : EllObj.yOne B N ⟶ X₅) {Z W : Over X₅.base} (P : Pt (X₅.baseChangeFunctor.obj Z))
    (j : W ⟶ Z) [Mono (j ≫ X₅.baseChangePointsEquiv Z P)]
    (k : X₅.baseChangeFunctor.obj W ⟶ EllObj.yOne B N)
    (hk_pt : pullPoint k EllObj.yOnePoint = pullPoint (X₅.baseChangeFunctor.map j) P)
    (hk : k ≫ k₅ = X₅.baseChangeFunctorHom W) (t : Over.mk k₅.base ⟶ W)
    (ht : pullPoint (X₅.baseChangeFunctor.map (t ≫ j)) P =
      pullPoint (EllObj.isoBaseChange k₅).inv EllObj.yOnePoint) :
    k.base ≫ t.left = 𝟙 W.left := by
  -- `k` is the base change of its morphism of bases, a morphism `kO` over the base of `X₅`
  have hkb : k.base ≫ k₅.base = W.hom := by
    rw [← EllObj.comp_base, hk, EllObj.baseChangeFunctorHom_base]
  obtain ⟨kO, hkO_left⟩ : ∃ kO : W ⟶ Over.mk k₅.base, kO.left = k.base :=
    ⟨Over.homMk k.base hkb, rfl⟩
  have hkO : X₅.baseChangeFunctor.map kO ≫ (EllObj.isoBaseChange k₅).inv = k := by
    rw [Iso.comp_inv_eq]
    refine EllObj.hom_ext_of_comp (X₅.baseChangeFunctorHom _) ?_ ?_
    · rw [EllObj.baseChangeFunctor_map_baseChangeFunctorHom, Category.assoc,
        EllObj.isoBaseChange_hom_comp, hk]
    · rw [EllObj.baseChangeFunctor_map_base, hkO_left, EllObj.comp_base,
        EllObj.isoBaseChange_hom_base]
      exact (Category.comp_id _).symm
  -- so `kO ≫ t` and the identity of `W` pull `j^* P` back to the same point
  have h : kO ≫ t = 𝟙 W := by
    rw [← cancel_mono (j ≫ X₅.baseChangePointsEquiv Z P), Category.id_comp]
    calc (kO ≫ t) ≫ j ≫ X₅.baseChangePointsEquiv Z P
      _ = kO ≫ X₅.baseChangePointsEquiv (Over.mk k₅.base)
            (pullPoint (X₅.baseChangeFunctor.map (t ≫ j)) P) := by
        rw [EllObj.baseChangePointsEquiv_pointsPullback, Category.assoc, Category.assoc]
      _ = X₅.baseChangePointsEquiv W (pullPoint
            (X₅.baseChangeFunctor.map kO ≫ (EllObj.isoBaseChange k₅).inv) EllObj.yOnePoint) := by
        rw [ht, ← EllObj.baseChangePointsEquiv_pointsPullback, ← pullPoint_comp]
      _ = j ≫ X₅.baseChangePointsEquiv Z P := by
        rw [hkO, hk_pt, EllObj.baseChangePointsEquiv_pointsPullback]
  have hl := congrArg Over.Hom.left h
  rwa [Over.comp_left, hkO_left, Over.id_left] at hl

end Inverse

/-- `yOneForgetFive B h5M` is finite and étale whenever `M'` is invertible on `B`. -/
theorem isFinite_and_etale_yOneForgetFive (B : Scheme.{0}) {M' : ℕ} [NeZero M']
    (h5M : 5 ∣ M') (hM' : ∀ b : B, ((M' : ℕ) : B.residueField b) ≠ 0) :
    IsFinite (yOneForgetFive B h5M) ∧ Etale (yOneForgetFive B h5M) := by
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  have h5 := residueField_five_ne_zero h5M hM'
  let X₅ := EllObj.yOne B 5
  let k₅ := yOneForgetFiveObj B h5M
  have hres {n : ℕ} (hn : ∀ b : B, ((n : ℕ) : B.residueField b) ≠ 0) (T : Over X₅.base) :=
    residueField_nat_ne_zero_of_hom (X₅.baseChangeFunctor.obj T).structureMap hn
  -- The scheme `Z` of points of exact order `M'` of the universal curve over `Y₁(5)_B`, with
  -- its universal point `P`.
  let Z : Over X₅.base := X₅.curve.exactOrderScheme M'
  have : Etale Z.hom := X₅.curve.etale_exactOrderScheme_hom M'
    (residueField_nat_ne_zero_of_hom X₅.structureMap hM')
  let P := (baseChangeExactOrderEquiv X₅ Z M').symm (𝟙 Z)
  have hP : X₅.baseChangePointsEquiv Z P.val = X₅.curve.exactOrderSchemeι M' := by
    rw [baseChangePointsEquiv_baseChangeExactOrderEquiv_symm, Category.id_comp]
  have hP_ord := isOfExactOrder_to_naive (hres hM' Z) P.property
  -- The subscheme `W` of `Z` on which `(M' / 5) • P` is the universal point of order `5` is
  -- finite étale over `Y₁(5)_B`.
  let f₁ := X₅.baseChangePointsEquiv Z (P.val ^ (M' / 5))
  let f₂ := X₅.baseChangePointsEquiv Z (pullPoint (X₅.baseChangeFunctorHom Z) EllObj.yOnePoint)
  obtain ⟨hW_fin, hW_et⟩ : IsFinite (equalizer f₁ f₂).hom ∧ Etale (equalizer f₁ f₂).hom :=
    isFinite_and_etale_equalizer_baseChangePointsEquiv X₅
      (residueField_nat_ne_zero_of_hom X₅.structureMap h5)
      ((isOfNaiveExactOrder_pow_div_five h5M hP_ord).isOfExactOrder (hres h5 Z))
      ((isOfNaiveExactOrder_pointsPullback_self _ _
        EllObj.isOfNaiveExactOrder_yOnePoint).isOfExactOrder (hres h5 Z))
  -- Over `W`, the point `P` is classified by an arrow `k` to `Y₁(M')_B` lying over `Y₁(5)_B`.
  obtain ⟨k, hk_pt, hk⟩ := exists_hom_yOne_comp_yOneForgetFiveObj h5M
    (isOfNaiveExactOrder_pointsPullback_self _ _ hP_ord)
    ((comp_baseChangePointsEquiv_pow_eq_iff X₅ (equalizer.ι f₁ f₂) P.val EllObj.yOnePoint _).mp
      (equalizer.condition f₁ f₂))
  -- Conversely the universal point `Q` of order `M'` over `Y₁(M')_B`, a scheme over `Y₁(5)_B`
  -- through `k₅`, defines a morphism `a : Y₁(M')_B ⟶ Z`, which factors through `W`.
  let Q := pullPoint (EllObj.isoBaseChange k₅).inv EllObj.yOnePoint
  have hQ_ord : (X₅.baseChangeFunctor.obj (Over.mk k₅.base)).curve.IsOfNaiveExactOrder Q M' :=
    isOfNaiveExactOrder_pointsPullback_self _ _ EllObj.isOfNaiveExactOrder_yOnePoint
  have hQ5 : Q ^ (M' / 5) =
      pullPoint (X₅.baseChangeFunctorHom (Over.mk k₅.base)) EllObj.yOnePoint := by
    rw [← map_pow, ← pullPoint_yOneForgetFiveObj h5M, ← pullPoint_comp,
      EllObj.isoBaseChange_inv_comp]
  let a : Over.mk k₅.base ⟶ Z :=
    baseChangeExactOrderEquiv X₅ _ M' ⟨Q, hQ_ord.isOfExactOrder (hres hM' _)⟩
  have ha : pullPoint (X₅.baseChangeFunctor.map a) P.val = Q := by
    apply (X₅.baseChangePointsEquiv _).injective
    rw [EllObj.baseChangePointsEquiv_pointsPullback, hP, baseChangeExactOrderEquiv_apply_comp]
  let t : Over.mk k₅.base ⟶ equalizer f₁ f₂ := equalizer.lift a
    ((comp_baseChangePointsEquiv_pow_eq_iff X₅ a P.val EllObj.yOnePoint _).mpr (by rw [ha, hQ5]))
  have ht : pullPoint (X₅.baseChangeFunctor.map (t ≫ equalizer.ι f₁ f₂)) P.val = Q := by
    rw [equalizer.lift_ι, ha]
  -- The morphisms of bases of `k` and `t` are mutually inverse, so `yOneForgetFive` is the
  -- isomorphism `Y₁(M')_B ⟶ W` followed by the finite étale morphism `W ⟶ Y₁(5)_B`.
  have : Mono (equalizer.ι f₁ f₂ ≫ X₅.baseChangePointsEquiv Z P.val) := by
    rw [hP]
    infer_instance
  have : IsIso t.left := ⟨k.base, left_comp_base_of_classifies hM'4 k₅ P.val _ k hk_pt t ht,
    base_comp_left_of_classifies k₅ P.val _ k hk_pt hk t ht⟩
  have hfac : yOneForgetFive B h5M = t.left ≫ (equalizer f₁ f₂).hom := (Over.w t).symm
  rw [hfac]
  exact ⟨inferInstance, inferInstance⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
