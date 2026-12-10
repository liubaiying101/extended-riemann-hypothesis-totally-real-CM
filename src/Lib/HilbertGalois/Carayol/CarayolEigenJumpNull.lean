module

public import Lib.HilbertGalois.Carayol.CarayolEichlerShimura
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.ClassField.Places.TameInertia
import Lib.Cohomology.WoodsHole
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.PadicComparison.CrystallineFrobenius
import Lib.PadicComparison.HodgeTate.PeriodMap
import Lib.PadicComparison.Primitive.ComparisonTheorem
import Lib.Shimura.CongruenceRelation.EichlerShimura
import Lib.Shimura.IntegralModel.TowerExistence
import TauCeti.FieldTheory.IsSepClosed

/-!
# Carayol Eigenquotients, Unramified/Crystalline Local Clauses & Woods Hole Jump-Vanishing (`K5`)

Bridges `New.Variety.IsEigenQuotient` + `New.Variety.ellAdicCohom.woods_hole` on smooth proper
charted Carayol Kuga–Sato varieties `Y = A^ν → Spec R`:
1. `carayol_exists_isEigenQuotient_sum`, `carayol_eigenQuotient_away_and_at_ell`, and
   `carayol_exists_isEigenQuotient_bundled`: existence, continuity, unramifiedness & `aeval` away
   from `ℓ`, and crystalline `IsGoodAt` + `PolyKillsAt` at `wE ∣ u ∣ ℓ`.
2. `carayol_isNullFamily_of_jump_eq_zero` & `carayol_kugaSato_isNullFamily_of_jump_eq_zero`:
   if `h ≤ d_Y` is NOT a Hodge–Tate jump of `r` at `(A, γ)`, produces `∑ c_L • (word L)` with
   `∑ c_L * θ(L) = 1` making every compatible `b ∘ P` on a projective `W' → Y` `h`-null.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial ModuleCat.Algebra Finset
open scoped NumberField Matrix TensorProduct

namespace Lib.HilbertGalois.Carayol

section EigenQuotientExistence

variable {F : Type} [Field F] {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
  {E : Type} [Field E] [NumberField E] [Algebra E New.Ω] {R : Subalgebra (𝓞 E) E}

/-- Existence and continuity of the largest quotient `(r, Fmap)` of `⨁_{i : ι} H^{deg i}(Y_Ω, ℚ_ℓ)`
on which commuting Hecke operators `(T_op, S_op)` act by `New.ιℓ ∘ (a_T, a_S)`. -/
theorem carayol_exists_isEigenQuotient_sum {Y : Over (Spec (CommRingCat.of R))}
    [IsProper Y.hom] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {ι : Type*} [Fintype ι] (deg : ι → ℕ)
    (T_op S_op : ∀ i : ι, New.FinPlace F → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y)))
    (hcomm : ∀ (i : ι) (v : New.FinPlace F) (g : Gal(New.Ω/E)),
      Commute (T_op i v) (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) g) ∧
      Commute (S_op i v) (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) g))
    (a_T a_S : New.FinPlace F → ℂ) :
    ∃ (N : ℕ) (r : New.GalRep ℓ E (Fin N))
      (Fmap : ∀ i : ι, (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y) →ₗ[ℚ_[ℓ]]
        Fin N → PadicAlgCl ℓ),
      New.Variety.IsEigenQuotient
        (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i))
        (fun i (vs : New.FinPlace F × CarayolHeckeSlot) ↦ carayolSlotOp (T_op i vs.1) (S_op i vs.1) vs.2)
        (fun vs : New.FinPlace F × CarayolHeckeSlot ↦ carayolSlotVal (New.ιℓ (a_T vs.1)) (New.ιℓ (a_S vs.1)) vs.2)
        r Fmap ∧ Continuous r := by
  refine New.Variety.exists_isEigenQuotient _ ?_ (fun i x _ l ↦
    New.Variety.ellAdicCohom.continuous_galoisAction (deg i) E x l)
  rintro i ⟨v, slot⟩ g; cases slot <;> [exact Commute.one_left _; exact (hcomm i v g).1; exact (hcomm i v g).2]

omit [New.PadicIso ℓ] [NumberField E] in
/-- Restriction of an `IsEigenQuotient` from `Gal(New.Ω/E)` to `New.decompGroup Gal(New.Ω/E) A`. -/
lemma carayol_isEigenQuotient_decomp {Y : Over (Spec (CommRingCat.of R))} {ι σ : Type*} (deg : ι → ℕ)
    {T : ∀ i : ι, σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y))}
    {θ : σ → PadicAlgCl ℓ} {N : ℕ} {r : New.GalRep ℓ E (Fin N)}
    {Fmap : ∀ i : ι, (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i))
      T θ r Fmap) (A : New.ClosurePlace) :
    New.Variety.IsEigenQuotient
      (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) Y (deg i))
      T θ (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) Fmap :=
  { h_eig with map_equivariant := fun i g x ↦ h_eig.map_equivariant i g.1 x }

omit [New.PadicIso ℓ] [NumberField E] in
private lemma carayol_isCrystalline_decomp [IsNoetherianRing R]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) (n : ℕ) :
    New.Period.IsCrystalline (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ)
      (CommRingCat.of R) New.Ω (New.decompGroup Gal(New.Ω/E) A) Y n) :=
  (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n (W := Y) (ι := Empty)
    Empty.elim Empty.elim Empty.elim Empty.elim (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun i ↦ Empty.elim i)).1

/-- Local away-from-`ℓ` and at-`ℓ` clauses for ANY `IsEigenQuotient` `(r, Fmap)` on
`⨁_{i : ι} H^{deg i}(Y_Ω, ℚ_ℓ)`: unramifiedness & `aeval` away from `ℓ`, and crystalline
`IsGoodAt` + `PolyKillsAt` at `wE ∣ u ∣ ℓ`. -/
theorem carayol_eigenQuotient_away_and_at_ell [NumberField F] [Algebra F E] [Algebra F New.Ω]
    [IsScalarTower F E New.Ω] [IsNoetherianRing R]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {ι : Type*} (deg : ι → ℕ)
    {T_op S_op : ∀ i : ι, New.FinPlace F → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y))}
    {a_T a_S : New.FinPlace F → ℂ} {N : ℕ} {r : New.GalRep ℓ E (Fin N)}
    {Fmap : ∀ i : ι, (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i))
      (fun i (vs : New.FinPlace F × CarayolHeckeSlot) ↦ carayolSlotOp (T_op i vs.1) (S_op i vs.1) vs.2)
      (fun vs : New.FinPlace F × CarayolHeckeSlot ↦ carayolSlotVal (New.ιℓ (a_T vs.1)) (New.ιℓ (a_S vs.1)) vs.2)
      r Fmap) :
    (∀ (p : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
      (∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) →
      IsUnit (ℓ : A) → A.valuation p < 1 → ∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, r g = 1) ∧
    (∀ (v : New.FinPlace F) (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
      (∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) →
      IsUnit (ℓ : A) → A.valuation p < 1 → v.q = p ^ f →
      (∀ (i : ι) (s : Gal(New.Ω/E)), New.IsFrob A (p ^ f) s⁻¹ → ∀ x,
        New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) (s ^ 2) x -
          T_op i v (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x) +
          ((v.q : ℕ) : ℚ_[ℓ]) • S_op i v x = 0) →
      ∀ s : Gal(New.Ω/E), New.IsFrob A v.q s⁻¹ →
        Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
          (carayolHeckePoly v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v))) = 0) ∧
    (∀ (u : New.FinPlace F), (ℓ : 𝓞 F) ∈ u.asIdeal →
      ∀ (wE : New.FinPlace E), wE.below F = u → wE.q = u.q →
      ∀ (A : New.ClosurePlace), New.IsPlaceOver A wE →
      (∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) →
      New.GaloisRep.IsGoodAt r A ∧
      ∀ {W_u : Over (Spec (CommRingCat.of R))} [IsProper W_u.hom] [New.Variety.IsCharted W_u (CommRingCat.of New.Ω)]
        {ιT ιS : Type} [Fintype ιT] [Fintype ιS] (π₁ : W_u ⟶ Y) (uT : ιT → (W_u ⟶ Y)) (uS : ιS → (W_u ⟶ Y)),
        (∀ i : ι, Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).map π₁.op).hom) →
        (∀ i : ι, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i) π₁ uT (T_op i u)) →
        (∀ i : ι, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i) π₁ uS (S_op i u)) →
        (∀ f : ℕ, wE.q = ℓ ^ f → New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
          {r' : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r') < 1}
          ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)) →
        ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
          New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) := by
  refine ⟨fun p _ A hR hℓ hp g hg ↦ ?_, fun v p f _ A hR hℓ hp hvq h_rel s hs ↦ ?_,
    fun u hu_ell wE hwE_below hwE_q A hA hR ↦ ?_⟩
  · refine Units.ext (Matrix.toLinAlgEquiv'.injective (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_))
    have h_act := New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia
      (ℓ := ℓ) (R := CommRingCat.of R) (Γ := Gal(New.Ω/E)) (Y := Y) (n := deg i) hR hℓ hp hg
    change Matrix.toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x) =
      Matrix.toLinAlgEquiv' ((1 : GL (Fin N) (PadicAlgCl ℓ)) : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x)
    have h1 : Matrix.toLinAlgEquiv' ((1 : GL (Fin N) (PadicAlgCl ℓ)) : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x) =
        Fmap i x := by rw [Units.val_one, map_one, Module.End.one_eq_id, LinearMap.id_apply]
    rw [h1]
    exact (h_eig.map_equivariant i g x).trans (by rw [h_act, Module.End.one_eq_id, LinearMap.id_apply])
  · refine Matrix.toLinAlgEquiv'.injective (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_)
    have h_rep (g : Gal(New.Ω/E)) :
        Matrix.toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) = New.Period.matrixRep r g := rfl
    rw [carayolHeckePoly]
    simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, AlgEquiv.commutes, map_pow, h_rep s,
      LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
      map_zero, LinearMap.zero_apply]
    rw [← map_pow (New.Period.matrixRep r) s 2, h_eig.map_equivariant, h_eig.map_equivariant]
    have hT_eq : New.ιℓ (a_T v) •
        Fmap i (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x) =
        Fmap i (T_op i v (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x)) := by
      simpa [carayolSlotOp, carayolSlotVal] using
        (h_eig.map_T_eq_smul i (v, .heckeT)
          (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x)).symm
    have hS_eq : ((v.q : ℕ) : PadicAlgCl ℓ) • New.ιℓ (a_S v) • Fmap i x = Fmap i (((v.q : ℕ) : ℚ_[ℓ]) • S_op i v x) := by
      have hS0 : New.ιℓ (a_S v) • Fmap i x = Fmap i (S_op i v x) := by
        simpa [carayolSlotOp, carayolSlotVal] using (h_eig.map_T_eq_smul i (v, .heckeS) x).symm
      rw [hS0, Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ) v.q, Nat.cast_smul_eq_nsmul ℚ_[ℓ] v.q, map_nsmul]
    rw [hT_eq, hS_eq, ← map_sub, ← map_add, h_rel i s (hvq ▸ hs) x, map_zero]
  · have hℓ_lt : A.valuation ℓ < 1 := (hwE_below ▸ hA.isPlaceOver_below).valuation_natCast_lt_one_iff.mpr hu_ell
    have h_cut := carayol_isEigenQuotient_decomp deg h_eig A
    refine ⟨⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun [New.GaloisRep.PadicPlaceEmbedding E A ℓ] ↦
        h_cut.isCrystalline fun i ↦ carayol_isCrystalline_decomp (Y := Y) hR (deg i)⟩,
      fun {W_u} _ _ {ιT ιS} _ _ π₁ uT uS h_inj hTu hSu h_cong s hs ↦
        ⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun {L hs' f} h_weil ↦ ?_⟩⟩
    have hf : wE.q = ℓ ^ f := h_weil.eq_pow_of_isFrob (by rw [← map_inv]; exact L.isFrob_iff.mpr hs)
    let m : ℕ → ℤ := fun k ↦ match k with | 0 => (u.q : ℤ) | 1 => -1 | _ => 1
    let t_slot : ℕ → New.FinPlace F × CarayolHeckeSlot :=
      fun k ↦ match k with | 0 => (u, .heckeS) | 1 => (u, .heckeT) | _ => (u, .one)
    have h_poly :
        carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)) =
          ∑ k ∈ Finset.range 3, Polynomial.C (m k * carayolSlotVal (New.ιℓ (a_T (t_slot k).1))
            (New.ιℓ (a_S (t_slot k).1)) (t_slot k).2) * Polynomial.X ^ k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [carayolHeckePoly, m, t_slot, carayolSlotVal]; ring
    rw [h_poly]
    change New.Period.IsKilledBy (New.Period.matrixRep (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype)) ⟨s, hs'⟩ f _
    refine h_cut.isKilledBy t_slot (fun i ↦ carayol_isCrystalline_decomp (Y := Y) hR (deg i)) h_weil fun i y ↦ ?_
    have h_es := carayol_eichler_shimura_at_ell E hR π₁ uT uS (deg i) (h_inj i) (T_op i u) (S_op i u) (hTu i) (hSu i) (h_cong f hf) h_weil y
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, m, t_slot, carayolSlotOp, pow_zero, zero_mul, pow_one, one_mul, one_smul,
      neg_smul, Module.End.one_eq_id, LinearMap.restrictScalars_id, LinearMap.baseChange_id, LinearMap.id_apply]
    rw [← hwE_q, hf, ← h_es]; abel

/-- Bundled `New.Variety.exists_isEigenQuotient` on `⨁_{n : Fin (d_Y + 1)} H^n(Y_Ω, ℚ_ℓ)`
with continuity, unramifiedness away from `ℓ`, and crystallinity (`IsGoodAt`) at `ℓ`. -/
theorem carayol_exists_isEigenQuotient_bundled [NumberField F] [Algebra F E] [Algebra F New.Ω]
    [IsScalarTower F E New.Ω] [IsNoetherianRing R] (d_Y : ℕ)
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    (T_op S_op : ∀ n : Fin (d_Y + 1), New.FinPlace F → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y)))
    (hcomm : ∀ n v g,
      Commute (T_op n v) (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n.1 g) ∧
      Commute (S_op n v) (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n.1 g))
    (a_T a_S : New.FinPlace F → ℂ) :
    ∃ (N : ℕ) (r : New.GalRep ℓ E (Fin N))
      (Fmap : ∀ n : Fin (d_Y + 1), (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y) →ₗ[ℚ_[ℓ]]
        Fin N → PadicAlgCl ℓ),
      New.Variety.IsEigenQuotient
        (fun n : Fin (d_Y + 1) ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n.1)
        (fun n (vs : New.FinPlace F × CarayolHeckeSlot) ↦ carayolSlotOp (T_op n vs.1) (S_op n vs.1) vs.2)
        (fun vs : New.FinPlace F × CarayolHeckeSlot ↦ carayolSlotVal (New.ιℓ (a_T vs.1)) (New.ιℓ (a_S vs.1)) vs.2)
        r Fmap ∧ Continuous r ∧
      (∀ (p : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
        (∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) →
        IsUnit (ℓ : A) → A.valuation p < 1 → ∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, r g = 1) ∧
      (∀ (u : New.FinPlace F), (ℓ : 𝓞 F) ∈ u.asIdeal → ∀ (wE : New.FinPlace E), wE.below F = u → wE.q = u.q →
        ∀ (A : New.ClosurePlace), New.IsPlaceOver A wE →
        (∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) → New.GaloisRep.IsGoodAt r A) := by
  obtain ⟨N, r, Fmap, h_eig, hr_cont⟩ := carayol_exists_isEigenQuotient_sum Fin.val T_op S_op hcomm a_T a_S
  obtain ⟨h_unram, -, h_ell⟩ := carayol_eigenQuotient_away_and_at_ell Fin.val h_eig
  exact ⟨N, r, Fmap, h_eig, hr_cont, h_unram, fun u hu wE hwb hwq A hA hR ↦ (h_ell u hu wE hwb hwq A hA hR).1⟩

end EigenQuotientExistence

section WoodsHoleFromJump

/-- Any proper reduced Galois cover `π₀ : W' ⟶ Y` over a domain `R ⊆ ℂ` (`Y` separated, smooth
of relative dimension `d_Y`) carries an atlas of dimension `d_Y` on complex points. -/
theorem carayol_galoisCover_hasAtlas_complex {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} [Algebra E ℂ] {W' Y : Over (Spec (CommRingCat.of R))}
    [IsProper W'.hom] [AlgebraicGeometry.IsReduced W'.left] [IsSeparated Y.hom]
    (d_Y : ℕ) [SmoothOfRelativeDimension d_Y Y.hom]
    {Δ : FiniteGrp.{0}} {deck : Δ.toGrp →* CategoryTheory.End W'} {π₀ : W' ⟶ Y}
    (hG : New.Variety.IsGaloisCovering π₀ deck) :
    New.Variety.HasAtlas d_Y (New.Variety.algPointsOf ℂ (CommRingCat.of R) W') := by
  have : FaithfulSMul (CommRingCat.of R) ℂ :=
    (faithfulSMul_iff_algebraMap_injective (CommRingCat.of R) ℂ).mpr
      (New.Variety.injective_of_subalgebra_of_charZero R ℂ (algebraMap R ℂ))
  have _ : SmoothOfRelativeDimension d_Y
      (Limits.pullback.snd W'.hom (New.specMap (algebraMap (CommRingCat.of R) ℂ))) :=
    hG.smoothOfRelativeDimension_baseChange d_Y ℂ
  exact New.Variety.hasAtlas_algPointsOf d_Y

/-- **Master Eigenquotient Jump-to-WoodsHole Theorem (`K5`)**:
if `h` is NOT a Hodge–Tate jump of `(r, A)` at `γ`, produces `(S_words, c_w)` with
`∑ L ∈ S_words, c_w L * (L.map θ).prod = 1` such that every compatible auxiliary correspondence
`(u, β)` factoring through `c_w` on a proper projective cover `W' → Y` satisfies
`New.Variety.IsNullFamily u β d_Y h`. -/
theorem carayol_isNullFamily_of_jump_eq_zero {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω] [Algebra E ℂ]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]
    {d_Y : ℕ} {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [SmoothOfRelativeDimension d_Y Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {σ : Type*} (T : ∀ n : Fin (2 * d_Y + 1), σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y)))
    (hT_gal : ∀ n s (g : Gal(New.Ω/E)), Commute (T n s)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n.1 g))
    (hTT : ∀ n s t, Commute (T n s) (T n t)) {θ : σ → ℂ} {A : New.ClosurePlace}
    [place : New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A)
    {N : ℕ} {r : New.GalRep ℓ E (Fin N)}
    {Fmap : ∀ n : Fin (2 * d_Y + 1),
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun n ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω (New.decompGroup Gal(New.Ω/E) A) Y n.1)
      T (New.ιℓ ∘ θ) (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) Fmap)
    {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {a : New.Gp ℓ} (ha : ∀ x, γ x = a x)
    (h_emb : ∀ y : E, a (New.ιℓ (algebraMap E ℂ y)) = place.e (algebraMap E New.Ω y))
    {h : ℕ} (h_jump : New.Period.jump (New.GaloisRep.decompRep r A) γ (h : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), (∑ L ∈ S_words, c_w L * (L.map θ).prod = 1) ∧
      ∀ {W' : Over (Spec (CommRingCat.of R))} [IsProper W'.hom]
        (_hW'_atlas : New.Variety.HasAtlas d_Y (New.Variety.algPointsOf ℂ (CommRingCat.of R) W'))
        (_hW'_proj : New.Variety.HasProjEmbedding W'.hom)
        {I J : Type} (u : I → (W' ⟶ Y)) (β : I →₀ ℂ) (u_b : J → (W' ⟶ Y)) (β_b : J →₀ ℂ)
        (β_L : List σ → I →₀ ℂ), β = ∑ L ∈ S_words, c_w L • β_L L →
        (∀ (n : Fin (2 * d_Y + 1)) (L : List σ), L ∈ S_words → ∀ {M : Type 2} [AddCommGroup M] [Module ℂ M]
            (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y) →ₗ[ℚ_[ℓ]]
              (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op W')) →+ M),
            (∑ i ∈ (β_L L).support, β_L L i • Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u i).op).hom) =
            ∑ j ∈ β_b.support, β_b j • Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u_b j).op).hom ∘ₗ
              (L.map (T n)).prod)) →
        New.Variety.IsNullFamily u β d_Y h := by
  have h_crys (n : Fin (2 * d_Y + 1)) := carayol_isCrystalline_decomp (Y := Y) hR n.1
  obtain ⟨c, hc_one, hc_kill⟩ := New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero
    h_eig h_crys ha (fun n s g ↦ hT_gal n s g.1) hTT h_jump
  let ε : ℂ ≃+* PadicAlgCl ℓ := New.ιℓ.trans a.toRingEquiv
  have hε (y : E) : ε (algebraMap E ℂ y) = place.e (algebraMap E New.Ω y) := h_emb y
  have hc_one' : ∑ L ∈ c.support, ε.symm (c L) * (L.map θ).prod = 1 := by
    apply ε.injective; simpa [ε, map_list_prod, Finsupp.sum] using hc_one
  refine ⟨c.support, fun L ↦ ε.symm (c L), hc_one', ?_⟩
  intro W' _ hW'_atlas hW'_proj I J u β u_b β_b β_L hβ_decomp hT_pull
  let emb : New.Variety.EmbeddedInQpBar ℓ ℂ := { ε.toRingHom.toAlgebra with }
  have hY_atlas : New.Variety.HasAtlas d_Y (New.Variety.algPointsOf E (CommRingCat.of R) Y) := by
    have : FaithfulSMul (CommRingCat.of R) E := (faithfulSMul_iff_algebraMap_injective (CommRingCat.of R) E).mpr
      (New.Variety.injective_of_subalgebra_of_charZero R E (algebraMap R E))
    exact New.Variety.hasAtlas_algPointsOf d_Y
  refine New.Variety.ellAdicCohom.woods_hole hY_atlas hW'_atlas hW'_proj fun hh q hq x ↦ ?_
  let n : Fin (2 * d_Y + 1) := ⟨q + h, by omega⟩
  obtain ⟨v, Θ, hv_weight, hΘ⟩ := New.Variety.exists_hasHodgeTateWeight hR hε d_Y ε.symm ε.right_inv (h := h) (W := W') x
  let Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op Y) →ₗ[ℚ_[ℓ]]
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op W')) →+
      New.Variety.PairH (New.Variety.restrictAlg E ℂ ⋙ New.Variety.freeAb.obj (New.Variety.algPointsOf E (CommRingCat.of R) W')) :=
    AddMonoidHom.mk' (fun f ↦ Θ ((f.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ] v)) (by simp)
  have h_sum_eq :
      (β.linearCombination ℂ fun i : I ↦ New.Variety.hodgeTateMap h (x.map (New.Variety.freeAb.map
        ((New.Variety.algPoints E (CommRingCat.of R)).map (u i)))).baseChange) =
      ∑ L ∈ c.support, ε.symm (c L) • ∑ i ∈ (β_L L).support, β_L L i • Ψ
        ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u i).op).hom := by
    rw [Finsupp.linearCombination_apply]
    have hΘ' (f : W' ⟶ Y) : New.Variety.hodgeTateMap h (x.map (New.Variety.freeAb.map
        ((New.Variety.algPoints E (CommRingCat.of R)).map f))).baseChange =
        Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map f.op).hom := hΘ f
    simp_rw [hΘ']
    rw [← Finsupp.linearCombination_apply, hβ_decomp, map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [LinearMap.map_smul, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  rw [h_sum_eq]
  have h_swap :
      (∑ L ∈ c.support, ε.symm (c L) • ∑ i ∈ (β_L L).support, β_L L i • Ψ
        ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u i).op).hom) =
      ∑ j ∈ β_b.support, β_b j • Θ ((((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map
        (u_b j).op).hom.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]
          ((c.sum fun L z ↦ z • ((L.map (T n)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) v)) := by
    simp_rw [Finset.sum_congr rfl fun L hL ↦ congrArg (ε.symm (c L) • ·) (hT_pull n L hL Ψ)]
    simp only [Ψ, AddMonoidHom.mk'_apply, LinearMap.restrictScalars_comp, LinearMap.baseChange_comp,
      LinearMap.coe_comp, Function.comp_apply, Finset.smul_sum, smul_comm (ε.symm _), c.support.sum_comm,
      Finsupp.sum, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum,
      LinearMap.map_smul_of_tower, LinearMap.map_smulₛₗ]
    rfl
  rw [h_swap, hc_kill n v hv_weight]
  simp only [map_zero, smul_zero, Finset.sum_const_zero]

/-- Specialization to concrete Carayol Kuga–Sato `Y = G.toUniversalData.toIntegralCurve.kugaSato ν`
of dimension `d_Y = ν * carayolAbelianDim F + 1` and any projective Galois cover `W' → Y`. -/
theorem carayol_kugaSato_isNullFamily_of_jump_eq_zero {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [Algebra (cmCompositum F d) ℂ] (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν : ℕ)
    {σ : Type*} (T : ∀ n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1), σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op (G.toUniversalData.toIntegralCurve.kugaSato ν))))
    (hT_gal : ∀ n s (g : Gal(New.Ω / cmCompositum F d)), Commute (T n s)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω / cmCompositum F d) (G.toUniversalData.toIntegralCurve.kugaSato ν) n.1 g))
    (hTT : ∀ n s t, Commute (T n s) (T n t)) {θ : σ → ℂ} {A : New.ClosurePlace}
    [place : New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A)
    {N : ℕ} {r : New.GalRep ℓ (cmCompositum F d) (Fin N)}
    {Fmap : ∀ n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1),
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)) →ₗ[ℚ_[ℓ]]
        Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun n ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω / cmCompositum F d) A) (G.toUniversalData.toIntegralCurve.kugaSato ν) n.1)
      T (New.ιℓ ∘ θ) (r.comp (New.decompGroup Gal(New.Ω / cmCompositum F d) A).subtype) Fmap)
    {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {a : New.Gp ℓ} (ha : ∀ x, γ x = a x)
    (h_emb : ∀ y, a (New.ιℓ (algebraMap (cmCompositum F d) ℂ y)) = place.e (algebraMap (cmCompositum F d) New.Ω y))
    {h : ℕ} (h_jump : New.Period.jump (New.GaloisRep.decompRep r A) γ (h : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), (∑ L ∈ S_words, c_w L * (L.map θ).prod = 1) ∧
      ∀ {W' : Over (Spec (CommRingCat.of R))} [IsProper W'.hom] [AlgebraicGeometry.IsReduced W'.left]
        (_hW'_proj : New.Variety.HasProjEmbedding W'.hom) {Δ : FiniteGrp.{0}}
        {deck : Δ.toGrp →* CategoryTheory.End W'} {π₀ : W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν}
        (_hG : New.Variety.IsGaloisCovering π₀ deck)
        {I J : Type} (u : I → (W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν)) (β : I →₀ ℂ)
        (u_b : J → (W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν)) (β_b : J →₀ ℂ)
        (β_L : List σ → I →₀ ℂ), β = ∑ L ∈ S_words, c_w L • β_L L →
        (∀ (n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1)) (L : List σ), L ∈ S_words →
            ∀ {M : Type 2} [AddCommGroup M] [Module ℂ M]
            (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
              (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)) →ₗ[ℚ_[ℓ]]
              (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op W')) →+ M),
            (∑ i ∈ (β_L L).support, β_L L i •
              Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u i).op).hom) =
            ∑ j ∈ β_b.support, β_b j •
              Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u_b j).op).hom ∘ₗ
                (L.map (T n)).prod)) →
        New.Variety.IsNullFamily u β (ν * carayolAbelianDim F + 1) h := by
  obtain ⟨hsmooth, hprop, hchR, hchΩ⟩ := carayol_kugaSato_smoothOfRelativeDimension_and_charted G ν
  obtain ⟨S_words, c_w, h_one, h_null⟩ :=
    @carayol_isNullFamily_of_jump_eq_zero ℓ _ _ (cmCompositum F d) _ _ _ _ R _
      (ν * carayolAbelianDim F + 1) (G.toUniversalData.toIntegralCurve.kugaSato ν)
      hprop hsmooth hchR hchΩ σ T hT_gal hTT θ A place hR N r Fmap h_eig γ a ha h_emb h h_jump
  refine ⟨S_words, c_w, h_one, fun {W'} _ _ hW'_proj {Δ} {deck π₀} hG {I J} u β u_b β_b β_L hβ h_pull ↦ ?_⟩
  let _ := hprop
  let _ := hsmooth
  exact h_null (carayol_galoisCover_hasAtlas_complex (ν * carayolAbelianDim F + 1) hG)
    hW'_proj u β u_b β_b β_L hβ h_pull

end WoodsHoleFromJump

end Lib.HilbertGalois.Carayol
