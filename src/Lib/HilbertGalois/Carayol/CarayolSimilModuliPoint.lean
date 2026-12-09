module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolModuliPoint
public import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke
public import Lib.HilbertGalois.Carayol.ExistsCarayolHeckeRelation
import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# `G'(𝔸_f)`-indexed Carayol Kuga–Sato moduli points & split-place Hecke elements

Bridges `CarayolSplitSimilHecke` (`G'(𝔸_f)`) with `CarayolGoodReductionDatum` (`A^ν → Spec R`):
* `CarayolSimilModuliPoint F D d ν`: `(z, g, marked) ∈ ℍ × G'(𝔸_f) × V_ℂ^ν` with right
  `G'(𝔸_f)`-action `act`, `actMarked`, and `𝓞 E_d`-scalar action `actCM` (`2 * α` multipliers).
* `carayolSplitUnitElem` (`x` at `w`, `star x⁻¹` at `star w`), `carayolSimilCosetElem` (`T_v`),
  `carayolSimilS` (`S_v`), `carayolSimilIwahoriU` (`U_t`), and `carayolSimilLegToElem`.
* Isomorphism `(Over.map G.base.hom).obj (X.fibrePower (Fin ν)) ≅ kugaSato ν` and
  `carayolSimilDatumPt`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

section SimilModuliPoints

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Complex Carayol Kuga–Sato moduli point indexed by `G'(𝔸_f)`. -/
structure CarayolSimilModuliPoint (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (D : QuatAlg F)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (ν : ℕ) where
  z : UpperHalfPlane
  g : carayolSimilAdelic D d
  marked : Fin ν → carayolTangentSpace F

/-- Right `G'(𝔸_f)`-translation of a `CarayolSimilModuliPoint`. -/
def CarayolSimilModuliPoint.act {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ν : ℕ}
    (a : CarayolSimilModuliPoint F D d ν) (h : carayolSimilAdelic D d) :
    CarayolSimilModuliPoint F D d ν := ⟨a.z, a.g * h, a.marked⟩

/-- Right `G'(𝔸_f)`-translation paired with `ℂ`-linear endomorphisms `M i` on marked vectors. -/
def CarayolSimilModuliPoint.actMarked {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ν : ℕ}
    (a : CarayolSimilModuliPoint F D d ν) (h : carayolSimilAdelic D d)
    (M : Fin ν → carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F) :
    CarayolSimilModuliPoint F D d ν := ⟨a.z, a.g * h, fun i ↦ M i (a.marked i)⟩

@[simp] theorem CarayolSimilModuliPoint.act_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ν : ℕ} (a : CarayolSimilModuliPoint F D d ν) :
    a.act 1 = a := by cases a; simp [CarayolSimilModuliPoint.act]

@[simp] theorem CarayolSimilModuliPoint.act_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ν : ℕ} (a : CarayolSimilModuliPoint F D d ν)
    (h₁ h₂ : carayolSimilAdelic D d) :
    (a.act h₁).act h₂ = a.act (h₁ * h₂) := by cases a; simp [CarayolSimilModuliPoint.act, mul_assoc]

private def cmWeightNeg (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (c : cmCompositum F d) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
  open scoped Classical in
  if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
  else star (cmEmbAt F d τ c)

private lemma carayolCMActionFun_neg_eq (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u τ i j =
      cmWeightNeg τ₀ d (c : cmCompositum F d) τ j * u τ i j := by
  have hsgn : ∀ τ', (fun _ : InfinitePlace F ↦ (-1 : ℝ)) τ' = 1 ∨
      (fun _ : InfinitePlace F ↦ (-1 : ℝ)) τ' = -1 := fun _ ↦ Or.inr rfl
  have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z (c : cmCompositum F d)
    (carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')))
  have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) hsgn z).2.1
    (fun τ'' ↦ Matrix.of (u τ''))
  have hneg : ¬((0 : ℝ) < -1) := by norm_num
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ; fin_cases j
    · simpa [carayolCMActionFun, cmWeightNeg, hinv, hneg] using hsig.1 i
    · simpa [carayolCMActionFun, cmWeightNeg, hinv, hneg] using hsig.2.1 i
  · simpa [carayolCMActionFun, cmWeightNeg, hτ, hinv, hneg] using hsig.2.2 τ hτ i j

/-- `ℂ`-linear CM endomorphism `u ↦ carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u`. -/
def carayolCMActionLin (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) :
    carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F where
  toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z c
  map_add' u v := by ext τ i j; simp only [carayolCMActionFun_neg_eq, Pi.add_apply, mul_add]
  map_smul' r u := by
    ext τ i j; simp only [carayolCMActionFun_neg_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Right `G'(𝔸_f)`-translation coupled with `2 * α i` CM multiplication on marked vectors. -/
def CarayolSimilModuliPoint.actCM {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {ν : ℕ}
    (a : CarayolSimilModuliPoint F D d ν) (τ₀ : InfinitePlace F)
    (h : carayolSimilAdelic D d) (α : Fin ν → 𝓞 (cmCompositum F d)) :
    CarayolSimilModuliPoint F D d ν :=
  a.actMarked h (fun i ↦ carayolCMActionLin τ₀ d a.z (2 * α i))

end SimilModuliPoints

section CastHelpers
variable {F : Type} [Field F] [NumberField F] {D : QuatAlg F} {u₁ u₂ : New.FinPlace F}

private def locCast (h : u₁ = u₂) : New.LocField u₂ →+* New.LocField u₁ :=
  { toFun x := h ▸ x, map_one' := by subst h; rfl, map_mul' _ _ := by subst h; rfl,
    map_zero' := by subst h; rfl, map_add' _ _ := by subst h; rfl }
private lemma continuous_locCast (h : u₁ = u₂) :
    Continuous (locCast h : New.LocField u₂ → New.LocField u₁) := by subst h; exact continuous_id
private lemma locCast_algebraMap (h : u₁ = u₂) (c : F) :
    locCast h (algebraMap F (New.LocField u₂) c) = algebraMap F (New.LocField u₁) c := by subst h; rfl
private def quatCast (h : u₁ = u₂) : D.atFinPlace u₂ →+* D.atFinPlace u₁ :=
  { toFun x := h ▸ x, map_one' := by subst h; rfl, map_mul' _ _ := by subst h; rfl,
    map_zero' := by subst h; rfl, map_add' _ _ := by subst h; rfl }
private lemma quatCast_comps (h : u₁ = u₂) (y : D.atFinPlace u₂) :
    (quatCast h y).re = locCast h y.re ∧ (quatCast h y).imI = locCast h y.imI ∧
    (quatCast h y).imJ = locCast h y.imJ ∧ (quatCast h y).imK = locCast h y.imK := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma quatCast_star (h : u₁ = u₂) (y : D.atFinPlace u₂) :
    quatCast h (star y) = star (quatCast h y) := by subst h; rfl
private lemma quatCast_symm (h : u₁ = u₂) (y : D.atFinPlace u₂) :
    quatCast h.symm (quatCast h y) = y := by subst h; rfl
private lemma val_cast_units (h : u₁ = u₂) (y : (D.atFinPlace u₂)ˣ) :
    ((h ▸ y : (D.atFinPlace u₁)ˣ) : D.atFinPlace u₁) = quatCast h y.val := by subst h; rfl

end CastHelpers

section SplitSimilCosets

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

private lemma conjLoc_incl {w₁ w₂ : New.FinPlace (cmCompositum F d)}
    (h12 : star w₁ = w₂) (hb : w₂.below F = w₁.below F) (x : New.LocField (w₁.below F)) :
    New.conjLoc h12 (carayolLocFieldIncl d w₁ x) = carayolLocFieldIncl d w₂ (locCast hb x) := by
  let E := cmCompositum F d
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap
    (R := 𝓞 F) (K := F) (v := w₁.below F)).eq (fun c : F ↦ ?_)
    ((New.continuous_locMap _ _).comp (New.continuous_locMap _ _))
    ((New.continuous_locMap _ _).comp (continuous_locCast hb)) x
  change New.conjLoc h12 (carayolLocFieldIncl d w₁ (algebraMap F _ c)) =
    carayolLocFieldIncl d w₂ (locCast hb (algebraMap F _ c))
  rw [locCast_algebraMap,
    show carayolLocFieldIncl d w₁ (algebraMap F _ c) =
      algebraMap E (New.LocField w₁) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    show New.conjLoc h12 (algebraMap E (New.LocField w₁) (algebraMap F E c)) =
      algebraMap E (New.LocField w₂) (star (algebraMap F E c)) from New.locMap_algebraMap _ _ _,
    show carayolLocFieldIncl d w₂ (algebraMap F _ c) =
      algebraMap E (New.LocField w₂) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    cmCompositum_star_algebraMap]

private lemma localConj_incl {w₁ w₂ : New.FinPlace (cmCompositum F d)}
    (h12 : star w₁ = w₂) (hb : w₂.below F = w₁.below F) (y : D.atFinPlace (w₁.below F)) :
    (⟨New.conjLoc h12 (carayolLocalQuatIncl D d w₁ y).re,
      -New.conjLoc h12 (carayolLocalQuatIncl D d w₁ y).imI,
      -New.conjLoc h12 (carayolLocalQuatIncl D d w₁ y).imJ,
      -New.conjLoc h12 (carayolLocalQuatIncl D d w₁ y).imK⟩ : carayolLocalAlg D (cmCompositum F d) w₂) =
      carayolLocalQuatIncl D d w₂ (quatCast hb (star y)) := by
  have hq := quatCast_comps hb (star y)
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change New.conjLoc h12 (carayolLocFieldIncl d w₁ y.re) = carayolLocFieldIncl d w₂ ((quatCast hb (star y)).re)
    rw [hq.1, conjLoc_incl h12 hb]; simp
  · change -New.conjLoc h12 (carayolLocFieldIncl d w₁ y.imI) = carayolLocFieldIncl d w₂ ((quatCast hb (star y)).imI)
    rw [hq.2.1]; simp [conjLoc_incl h12 hb, ← map_neg]
  · change -New.conjLoc h12 (carayolLocFieldIncl d w₁ y.imJ) = carayolLocFieldIncl d w₂ ((quatCast hb (star y)).imJ)
    rw [hq.2.2.1]; simp [conjLoc_incl h12 hb, ← map_neg]
  · change -New.conjLoc h12 (carayolLocFieldIncl d w₁ y.imK) = carayolLocFieldIncl d w₂ ((quatCast hb (star y)).imK)
    rw [hq.2.2.2]; simp [conjLoc_incl h12 hb, ← map_neg]

/-- Raw split-place similitude element in `B(𝔸_f)ˣ` placing `x : D_vˣ` at `w` and `star x⁻¹` at `star w`. -/
def carayolSplitUnitRaw (w : New.FinPlace (cmCompositum F d)) (x : (D.atFinPlace (w.below F))ˣ) :
    carayolAdelicUnits D (cmCompositum F d) :=
  let x_st : (D.atFinPlace (w.below F))ˣ :=
    ⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
      by rw [← star_mul, x.inv_mul, star_one]⟩
  carayolSingleAtE D d w (Units.map (carayolLocalQuatIncl D d w).toMonoidHom x) *
    carayolSingleAtE D d (star w) (Units.map (carayolLocalQuatIncl D d (star w)).toMonoidHom
      (star_place_below_eq w ▸ x_st))

theorem carayolSplitUnitRaw_mul_star (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    (carayolSplitUnitRaw w x).val * carayolStarAdelic (carayolSplitUnitRaw w x).val = 1 := by
  let E := cmCompositum F d; let x₂ : D.atFinPlace (w.below F) := star x⁻¹.val
  have hs (u : New.FinPlace E) (y : (carayolLocalAlg D E u)ˣ) :
      carayolEvalAtE D E u (carayolSingleAtE D d u y).val = y.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
      (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
      (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
      (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)
  have hne {u₁ u₂ : New.FinPlace E} (h : u₁ ≠ u₂) (y : (carayolLocalAlg D E u₂)ˣ) :
      carayolEvalAtE D E u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
    QuaternionAlgebra.ext
      (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])
  have hev_w : carayolEvalAtE D E w (carayolSplitUnitRaw w x).val = carayolLocalQuatIncl D d w x.val := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hs, hne hstar.symm, mul_one]; rfl
  have hev_star : carayolEvalAtE D E (star w) (carayolSplitUnitRaw w x).val =
      carayolLocalQuatIncl D d (star w) (quatCast (star_place_below_eq w) x₂) := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne hstar, hs, one_mul]
    show carayolLocalQuatIncl D d (star w) ((star_place_below_eq w ▸
      (⟨star x⁻¹.val, star x.val, _, _⟩ : (D.atFinPlace (w.below F))ˣ)).val) = _
    rw [val_cast_units]
  have hev_ne {v : New.FinPlace E} (hvw : v ≠ w) (hvsw : v ≠ star w) :
      carayolEvalAtE D E v (carayolSplitUnitRaw w x).val = 1 := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne hvw, hne hvsw, mul_one]
  have hev_sa {u v : New.FinPlace E} (huv : star u = v) (z : carayolAdelicAlg D E) :
      carayolEvalAtE D E v (carayolStarAdelic z) =
        ⟨New.conjLoc huv (carayolEvalAtE D E u z).re, -New.conjLoc huv (carayolEvalAtE D E u z).imI,
          -New.conjLoc huv (carayolEvalAtE D E u z).imJ, -New.conjLoc huv (carayolEvalAtE D E u z).imK⟩ := by
    have hst (a : New.𝔸f E) : (star a) v = New.conjLoc huv (a u) :=
      (New.star_eq_adeleMap a).symm ▸ New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp huv) a
    refine QuaternionAlgebra.ext (hst z.re) ?_ ?_ ?_
    · change (-star z.imI) v = -New.conjLoc huv (z.imI u); rw [New.finAdele_neg_apply, hst]
    · change (-star z.imJ) v = -New.conjLoc huv (z.imJ u); rw [New.finAdele_neg_apply, hst]
    · change (-star z.imK) v = -New.conjLoc huv (z.imK u); rw [New.finAdele_neg_apply, hst]
  refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul, map_one]
  by_cases hvw : v = w
  · rcases hvw with rfl; rw [hev_sa (star_star v), hev_w, hev_star,
      localConj_incl (star_star v) (star_place_below_eq v).symm (quatCast (star_place_below_eq v) x₂),
      ← quatCast_star, quatCast_symm, ← map_mul,
      show x.val * star x₂ = 1 by simp [x₂, star_star, Units.mul_inv], map_one]
  · by_cases hvsw : v = star w
    · rcases hvsw with rfl; rw [hev_sa (rfl : star w = star w), hev_w, hev_star,
        localConj_incl (rfl : star w = star w) (star_place_below_eq w) x.val,
        ← map_mul, ← map_mul, show x₂ * star x.val = 1 by simp [x₂, ← star_mul], map_one, map_one]
    · have h1 : (⟨New.conjLoc (star_star v) (1 : carayolLocalAlg D E (star v)).re,
          -New.conjLoc (star_star v) (1 : carayolLocalAlg D E (star v)).imI,
          -New.conjLoc (star_star v) (1 : carayolLocalAlg D E (star v)).imJ,
          -New.conjLoc (star_star v) (1 : carayolLocalAlg D E (star v)).imK⟩ :
          carayolLocalAlg D E v) = 1 := QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
      rw [hev_sa (star_star v), hev_ne hvw hvsw,
        hev_ne (fun h ↦ hvsw (by rw [← h, star_star])) (fun h ↦ hvw (star_injective h)), h1, mul_one]

/-- Split-place similitude unit in `G'(𝔸_f)` associated to any local unit `x : D_{w.below F}ˣ`. -/
def carayolSplitUnitElem (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) : carayolSimilAdelic D d :=
  ⟨carayolSplitUnitRaw w x, ⟨1, 1, one_pos, by simpa using carayolSplitUnitRaw_mul_star w hstar x⟩⟩

section SplitCosetApps
variable (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
  (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
    Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))

/-- Split-place `G'(𝔸_f)` coset representative for `L : CarayolDim1Subspace (w.below F)` (`T_v`). -/
def carayolSimilCosetElem (L : CarayolDim1Subspace (w.below F)) : carayolSimilAdelic D d :=
  carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1)))

/-- Split-place `S_v` element in `G'(𝔸_f)` (`diag(ϖ, ϖ)` at `w`, `diag(ϖ⁻¹, ϖ⁻¹)` at `star w`). -/
def carayolSimilS : carayolSimilAdelic D d :=
  carayolSplitHeckeElem w hstar φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))

/-- Split-place pro-`p` Iwahori element `U_t` in `G'(𝔸_f)` (`diag(ϖ, ϖ⁻¹)` at `w` and `star w`). -/
def carayolSimilIwahoriU : carayolSimilAdelic D d :=
  carayolSplitHeckeElem w hstar φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))⁻¹

/-- Degree-2 Hecke leg tuple in `G'(𝔸_f)` indexed by `CarayolLegIdx (CarayolDim1Subspace v) Unit`. -/
def carayolSimilLegToElem :
    CarayolLegIdx (CarayolDim1Subspace (w.below F)) Unit → carayolSimilAdelic D d
  | .inl () => 1
  | .inr (.inl L) => carayolSimilCosetElem w hstar φ_v L
  | .inr (.inr ()) => carayolSimilS w hstar φ_v

end SplitCosetApps
end SplitSimilCosets

section KugaSatoDatumPt

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}

/-- Canonical isomorphism between the `Fin ν` categorical fibre power and `kugaSatoFiberPower`. -/
def carayolFibrePowerIso (S : Scheme.{0}) {A B : Over S} (hAB : A = B) (ν : ℕ) :
    Limits.piObj (fun _ : Fin ν ↦ A) ≅ kugaSatoFiberPower S B ν := by
  subst hAB; induction ν with
  | zero => exact ⟨toUnit _, Limits.Pi.lift fun i ↦ Fin.elim0 i,
      Limits.Pi.hom_ext _ _ fun i ↦ Fin.elim0 i, toUnit_unique _ _⟩
  | succ ν ih =>
    let e_split : Limits.piObj (fun _ : Fin (ν + 1) ↦ A) ≅
        Limits.piObj (fun _ : Fin ν ↦ A) ⊗ A :=
      { hom := lift (Limits.Pi.lift fun i : Fin ν ↦ Limits.Pi.π _ i.castSucc)
          (Limits.Pi.π _ (Fin.last ν))
        inv := Limits.Pi.lift (Fin.lastCases (snd _ _) fun i ↦ fst _ _ ≫ Limits.Pi.π _ i)
        hom_inv_id := Limits.Pi.hom_ext _ _ (Fin.lastCases (by simp) (by simp))
        inv_hom_id := hom_ext _ _ (by
          rw [Category.assoc, lift_fst, Category.id_comp]
          exact Limits.Pi.hom_ext _ _ fun i ↦ by simp) (by simp) }
    exact e_split.trans (ih ⊗ᵢ Iso.refl A)

/-- Canonical `Spec R`-isomorphism `(Over.map G.base.hom).obj (X.fibrePower (Fin ν)) ≅ kugaSato ν`. -/
def carayolKugaSatoIso (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH G.base.left
      (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (hX : X.total = G.univAb) (ν : ℕ) :
    (Over.map G.base.hom).obj (X.fibrePower (Fin ν)) ≅
      G.toUniversalData.toIntegralCurve.kugaSato ν :=
  (Over.map G.base.hom).mapIso (carayolFibrePowerIso G.base.left hX ν)

/-- Complex Kuga–Sato point `New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν`
attached to `a : CarayolSimilModuliPoint F D d ν`. -/
def carayolSimilDatumPt {τ₀ : InfinitePlace F} [Algebra R ℂ]
    (hR_alg : algebraMap R ℂ = (cmEmbAt F d τ₀).comp R.val)
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    (hκ : G.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane))
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH G.base.left
      (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (hX : X.total = G.univAb)
    (h_over : ∀ n : G.PtIdx, G.complexPts n ≫ G.base.hom =
      Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.val)))
    (e : ∀ n : G.PtIdx, carayolTangentSpace F →+ (Over.mk (G.complexPts n) ⟶ X.total))
    {ν : ℕ} (a : CarayolSimilModuliPoint F D d ν) :
    New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν :=
  let φ : Over.mk (G.complexPts (hκ.symm.mp (a.g, a.z))) ⟶ X.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i ↦ e (hκ.symm.mp (a.g, a.z)) (a.marked i)
  Over.homMk (φ.left ≫ (carayolKugaSatoIso G X hX ν).hom.left) (by
    rw [Category.assoc, (carayolKugaSatoIso G X hX ν).hom.w]
    dsimp [Over.map]
    rw [← Category.assoc, φ.w]
    dsimp
    rw [h_over, hR_alg])

/-- Endomorphism of `G.toUniversalData.toIntegralCurve.kugaSato ν` acting by `(2 * α i)` on
the `i`-th abelian factor `X.total`. -/
def carayolSimilKugaSatoMulMap (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH G.base.left
      (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (hX : X.total = G.univAb) {ν : ℕ} (α : Fin ν → 𝓞 (cmCompositum F d)) :
    G.toUniversalData.toIntegralCurve.kugaSato ν ⟶
      G.toUniversalData.toIntegralCurve.kugaSato ν :=
  let ψ : X.fibrePower (Fin ν) ⟶ X.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i ↦ Limits.Pi.π _ i ≫ ((2 * α i) • 𝟙 X.total)
  (carayolKugaSatoIso G X hX ν).inv ≫ (Over.map G.base.hom).map ψ ≫
    (carayolKugaSatoIso G X hX ν).hom

/-- Compatibility of `carayolSimilDatumPt` with `actCM` (`2 * α i` multipliers) and
`carayolSimilKugaSatoMulMap`. -/
theorem carayolSimilDatumPt_actCM {τ₀ : InfinitePlace F} [Algebra R ℂ]
    (hR_alg : algebraMap R ℂ = (cmEmbAt F d τ₀).comp R.val)
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    (hκ : G.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane))
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH G.base.left
      (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (hX : X.total = G.univAb)
    (h_over : ∀ n : G.PtIdx, G.complexPts n ≫ G.base.hom =
      Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.val)))
    (e : ∀ n : G.PtIdx, carayolTangentSpace F →+ (Over.mk (G.complexPts n) ⟶ X.total))
    (he_smul : ∀ n c u, c • e n u = e n (carayolCMActionFun τ₀ (fun _ ↦ -1) d (hκ.mp n).2 c u))
    {ν : ℕ} (a : CarayolSimilModuliPoint F D d ν) (α : Fin ν → 𝓞 (cmCompositum F d)) :
    carayolSimilDatumPt hR_alg G hκ X hX h_over e (a.actCM τ₀ 1 α) =
      carayolSimilDatumPt hR_alg G hκ X hX h_over e a ≫
        carayolSimilKugaSatoMulMap G X hX α := by
  have hact : a.actCM τ₀ 1 α = ⟨a.z, a.g, fun i ↦ carayolCMActionLin τ₀ d a.z (2 * α i) (a.marked i)⟩ := by
    cases a; simp [CarayolSimilModuliPoint.actCM, CarayolSimilModuliPoint.actMarked]
  rw [hact]; ext1
  dsimp only [carayolSimilDatumPt, carayolSimilKugaSatoMulMap]
  simp only [Over.homMk_left, Over.comp_left, Over.map_map_left, Category.assoc]
  have h_inv : (carayolKugaSatoIso G X hX ν).hom.left ≫
      (carayolKugaSatoIso G X hX ν).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  rw [← Category.assoc ((carayolKugaSatoIso G X hX ν).hom.left), h_inv, Category.id_comp,
    ← Category.assoc _ _ ((carayolKugaSatoIso G X hX ν).hom.left), ← Over.comp_left]
  refine congrArg (· ≫ (carayolKugaSatoIso G X hX ν).hom.left)
    (congrArg Over.Hom.left (Limits.Pi.hom_ext _ _ fun i ↦ ?_))
  rw [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.lift_comp_π, ← Category.assoc,
    Limits.Pi.lift_comp_π, New.ModuleObj.comp_smul, Category.comp_id, he_smul,
    show hκ.mp (hκ.symm.mp (a.g, a.z)) = (a.g, a.z) by simp]
  rfl

end KugaSatoDatumPt

end Lib.HilbertGalois.Carayol
