module

public import Lib.General.Geometry.EtaleCharts
public import Lib.HilbertGalois.Carayol.HeckeCorrespondence
public import Lib.Shimura.Eigenspace
import Lib.PadicComparison.CrystallineFrobenius
import Lib.Shimura.CongruenceRelation.EichlerShimura

/-!
# Eichler–Shimura congruence relation for Carayol Shimura curves and Kuga–Sato varieties

Proves the degree-2 Eichler–Shimura relation on `H^n(Y_Ω, ℚ_ℓ)` BOTH away from `ℓ` (via
`New.Variety.ellAdicCohom.congruence_relation`) AND at a good spherical place above `ℓ` (via
`New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`), and transfers `PolyKillsAt` and
`IsGoodAt` to any `New.Variety.IsEigenQuotient` for `(T_w, S_w)` — completely independent of
`HasPrimitiveRoot5040` and `Model (Fin a)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- Combined index type for the three leg families `(π₁, uT, uS)` in the degree-2 Carayol
Eichler–Shimura congruence relation `[Frob^{2f} π₁] - ∑ [Frob^f uT_i] + q ∑ [uS_j] = 0`. -/
abbrev CarayolLegIdx (ιT ιS : Type) : Type := Unit ⊕ ιT ⊕ ιS

/-- Morphism selector `W ⟶ Y` on `CarayolLegIdx ιT ιS`. -/
def carayolLegMap {S : Scheme} {W Y : Over S} {ιT ιS : Type}
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y)) :
    CarayolLegIdx ιT ιS → (W ⟶ Y)
  | .inl () => π₁
  | .inr (.inl i) => uT i
  | .inr (.inr j) => uS j

/-- Frobenius degree exponent (`2` on `π₁`, `1` on `uT`, `0` on `uS`). -/
def carayolLegExp {ιT ιS : Type} : CarayolLegIdx ιT ιS → ℕ
  | .inl () => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

/-- Integer multiplicity (`1` on `π₁`, `-1` on `uT`, `q` on `uS`). -/
def carayolLegMult {ιT ιS : Type} (q : ℕ) : CarayolLegIdx ιT ιS → ℤ
  | .inl () => 1
  | .inr (.inl _) => -1
  | .inr (.inr _) => (q : ℤ)

/-- Operator labels for the three quadratic Hecke terms `(1, T_w, S_w)` used in
`New.Variety.IsEigenQuotient.isKilledBy`. -/
inductive CarayolHeckeSlot : Type
  | one
  | heckeT
  | heckeS
  deriving DecidableEq

/-- Operator family `(id, T_w, S_w)` indexed by `CarayolHeckeSlot`. -/
def carayolSlotOp {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T_w S_w : Module.End K V) : CarayolHeckeSlot → Module.End K V
  | .one => 1
  | .heckeT => T_w
  | .heckeS => S_w

/-- Eigenvalue family `(1, aT, aS)` indexed by `CarayolHeckeSlot`. -/
def carayolSlotVal {K : Type*} [CommRing K] (aT aS : K) : CarayolHeckeSlot → K
  | .one => 1
  | .heckeT => aT
  | .heckeS => aS

section EichlerShimuraRelations

/-- **Eichler–Shimura away from `ℓ`**: from the degree-2 congruence relation on a proper cover
`W ⟶ Y` (with injective `π₁^*` and correspondence operators `T_w`, `S_w`), every geometric
Frobenius `s` (`New.IsFrob A (p ^ f) s⁻¹`) away from `ℓ` satisfies
`s² x - T_w (s x) + q · S_w x = 0` on `H^n(Y_Ω, ℚ_ℓ)`. -/
theorem carayol_eichler_shimura_away {ℓ p f : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    {R : CommRingCat} [Algebra R New.Ω]
    {Γ : Type*} [Group Γ] [MulSemiringAction Γ New.Ω] [SMulCommClass Γ R New.Ω]
    {A : New.ClosurePlace}
    (hR : ∀ r : R, algebraMap R New.Ω r ∈ A) (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1)
    {W Y : Over (Spec R)} [New.Variety.IsCharted Y R] [IsProper Y.hom] [IsProper W.hom]
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y)) (n : ℕ)
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₁.op).hom)
    (T_w S_w : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)))
    (hT : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ uT T_w)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ uS S_w)
    (h_cong : New.Variety.CongruenceRelation (carayolLegMult (p ^ f))
      (algebraMap R New.Ω ⁻¹' A.nonunits) p (fun idx ↦ carayolLegExp idx * f)
      (carayolLegMap π₁ uT uS))
    {s : Γ} (hs : New.IsFrob A (p ^ f) s⁻¹)
    (x : (New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)) :
    New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R New.Ω Γ Y n (s ^ 2) x -
      T_w (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R New.Ω Γ Y n s x) +
      ((p ^ f : ℕ) : ℚ_[ℓ]) • S_w x = 0 := by
  apply h_inj
  have h_cong_rel := New.Variety.ellAdicCohom.congruence_relation hR hℓ hp hs
    (carayolLegMap π₁ uT uS) carayolLegExp (carayolLegMult (p ^ f)) h_cong x
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    carayolLegMult, carayolLegExp, carayolLegMap, inv_inv, pow_zero, pow_one, one_smul, neg_smul,
    map_one, one_apply_eq_self] at h_cong_rel
  have hT_x := congrArg
    (fun L ↦ L (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R New.Ω Γ Y n s x)) hT
  have hS_x := congrArg (fun L ↦ L x) hS
  simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hT_x hS_x
  simp only [natCast_zsmul] at h_cong_rel
  change (ModuleCat.Hom.hom ((New.Variety.ellAdicCohom R New.Ω n).map π₁.op))
        (((New.Variety.ellAdicCohom.galoisAction R New.Ω Γ Y n) (s ^ 2)) x) +
      (∑ x_1,
          -(ModuleCat.Hom.hom ((New.Variety.ellAdicCohom R New.Ω n).map (uT x_1).op))
              (((New.Variety.ellAdicCohom.galoisAction R New.Ω Γ Y n) s) x) +
        ∑ x_1, p ^ f •
          (ModuleCat.Hom.hom ((New.Variety.ellAdicCohom R New.Ω n).map (uS x_1).op)) x) =
    0 at h_cong_rel
  simp only [map_add, map_sub, map_smul, map_zero, hT_x, hS_x, Finset.smul_sum]
  simp only [Nat.cast_smul_eq_nsmul]
  rw [← h_cong_rel, sub_eq_add_neg, Finset.sum_neg_distrib]
  abel

/-- **Eichler–Shimura at `ℓ` (crystalline Frobenius)**: from the degree-2 congruence relation at
a good place `A` above `ℓ` (`q = ℓ ^ f`), the crystalline Frobenius `linearFrob` on
`Bmax ⊗ H^n(Y_Ω, ℚ_ℓ)` satisfies `β(s^2, 2f) - T_w ∘ β(s, f) + q · S_w ∘ β(1, 0) = 0`. -/
theorem carayol_eichler_shimura_at_ell {ℓ f : ℕ} [New.ThePrime ℓ]
    {R : CommRingCat} [IsNoetherianRing R]
    (K : Type) [Field K] [Algebra R New.Ω] [Algebra K New.Ω] [Algebra R K] [IsScalarTower R K New.Ω]
    {A : New.ClosurePlace} [I : New.GaloisRep.PadicPlaceEmbedding K A ℓ]
    (hR : ∀ r : R, algebraMap R New.Ω r ∈ A)
    {W Y : Over (Spec R)} [New.Variety.IsCharted Y R] [New.Variety.IsCharted Y New.Ω]
    [IsProper Y.hom] [IsProper W.hom] [New.Variety.IsCharted W New.Ω]
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y)) (n : ℕ)
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₁.op).hom)
    (T_w S_w : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)))
    (hT : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ uT T_w)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ uS S_w)
    (h_cong : New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
      {r : R | A.valuation (algebraMap R New.Ω r) < 1} ℓ (fun idx ↦ carayolLegExp idx * f)
      (carayolLegMap π₁ uT uS))
    {s : New.decompGroup Gal(New.Ω/K) A} (hW : New.Period.IsWeilPair (I.toGp s) f)
    (y : TensorProduct ℤ_[ℓ] New.Period.Bmax
      ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))) :
    let ρ := New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R New.Ω
      (New.decompGroup Gal(New.Ω/K) A) Y n
    New.Period.linearFrob ρ (s ^ 2) (2 * f) y -
      (T_w.restrictScalars ℤ_[ℓ]).baseChange New.Period.Bmax (New.Period.linearFrob ρ s f y) +
      ((ℓ ^ f : ℕ) : ℤ) • (S_w.restrictScalars ℤ_[ℓ]).baseChange New.Period.Bmax
        (New.Period.linearFrob ρ 1 0 y) = 0 := by
  intro ρ
  apply Module.Flat.lTensor_preserves_injective_linearMap
    (((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₁.op).hom.restrictScalars ℤ_[ℓ])
    h_inj
  have h_rel := (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel K hR n
    (carayolLegMap π₁ uT uS) (fun idx ↦ carayolLegExp idx * f)
    (fun idx ↦ s ^ carayolLegExp idx) (carayolLegMult (ℓ ^ f)) h_cong
    (fun idx ↦ by
      rw [New.Period.IsWeilPair, map_pow, ← inv_pow, mul_comm _ f, pow_mul]
      exact hW.pow (carayolLegExp idx))).2
  have h_rel_y := LinearMap.congr_fun h_rel y
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    carayolLegMult, carayolLegExp, carayolLegMap, pow_zero, pow_one, zero_mul, one_mul, one_smul,
    neg_smul, LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, Finset.sum_apply, Pi.smul_apply, LinearMap.zero_apply] at h_rel_y
  have h_bc {ι : Type} [Fintype ι] {u : ι → (W ⟶ Y)}
      {T : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))}
      (h : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ u T)
      (z : TensorProduct ℤ_[ℓ] New.Period.Bmax
        ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))) :
      (((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₁.op).hom.restrictScalars
          ℤ_[ℓ]).baseChange New.Period.Bmax
          ((T.restrictScalars ℤ_[ℓ]).baseChange New.Period.Bmax z) =
        ∑ i : ι, (((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map (u i).op).hom.restrictScalars
          ℤ_[ℓ]).baseChange New.Period.Bmax z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb, Finset.sum_add_distrib]
    | tmul b v =>
      have hv := congrArg (fun L ↦ L v) h
      simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hv
      simp [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_sum]
  simp only [map_add, map_sub, map_zsmul, map_zero, ← LinearMap.baseChange_eq_lTensor,
    h_bc hT, h_bc hS, Finset.smul_sum]
  rw [← h_rel_y, sub_eq_add_neg, Finset.sum_neg_distrib]
  abel

/-- On any `New.Variety.IsEigenQuotient` `(r, F)` for `(1, T_w, S_w)` with eigenvalues
`(1, aT, aS)`, the cohomological relation `s² - T_w s + q S_w = 0` forces
`carayolHeckePoly q aT aS` to annihilate `r s`. -/
theorem aeval_carayolHeckePoly_of_isEigenQuotient {ℓ : ℕ} [New.ThePrime ℓ]
    {Γ ι : Type*} [Group Γ] {V : ι → ModuleCat ℚ_[ℓ]}
    {ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)}
    {T_w S_w : ∀ i : ι, Module.End ℚ_[ℓ] (V i)} {q : ℕ} {aT aS : PadicAlgCl ℓ}
    {N : ℕ} {r : Γ →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient ρ (fun i ↦ carayolSlotOp (T_w i) (S_w i))
      (carayolSlotVal aT aS) r F)
    {s : Γ}
    (h_rel : ∀ (i : ι) (x : V i),
      ρ i (s ^ 2) x - T_w i (ρ i s x) + (q : ℚ_[ℓ]) • S_w i x = 0) :
    Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
      (carayolHeckePoly q aT aS) = 0 := by
  refine Matrix.toLinAlgEquiv'.injective
    (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_)
  have h_rep (g : Γ) :
      Matrix.toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) =
        New.Period.matrixRep r g := rfl
  have h_lhs :
      Matrix.toLinAlgEquiv'
          (Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
            (carayolHeckePoly q aT aS)) (F i x) =
        F i (ρ i (s ^ 2) x - T_w i (ρ i s x) + (q : ℚ_[ℓ]) • S_w i x) := by
    rw [carayolHeckePoly]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, AlgEquiv.commutes,
      h_rep s, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
    rw [← map_pow (New.Period.matrixRep r), ← map_pow (ρ i), h_eig.map_equivariant,
      h_eig.map_equivariant]
    have hT_eq : aT • F i (ρ i s x) = F i (T_w i (ρ i s x)) := by
      simpa [carayolSlotOp, carayolSlotVal] using
        (h_eig.map_T_eq_smul i .heckeT (ρ i s x)).symm
    have hS_eq : (q : PadicAlgCl ℓ) • aS • F i x = F i ((q : ℚ_[ℓ]) • S_w i x) := by
      have hS0 : aS • F i x = F i (S_w i x) := by
        simpa [carayolSlotOp, carayolSlotVal] using (h_eig.map_T_eq_smul i .heckeS x).symm
      rw [hS0, Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ) q,
        Nat.cast_smul_eq_nsmul ℚ_[ℓ] q, map_nsmul]
    rw [hT_eq, hS_eq, ← map_sub, ← map_add]
  rw [h_lhs, h_rel i x, map_zero, map_zero, LinearMap.zero_apply]

/-- At a place above `ℓ`, on a crystalline `New.Variety.IsEigenQuotient` `(r, F)` for
`(1, T_w, S_w)` with eigenvalues `(1, aT, aS)`, the crystalline Eichler–Shimura relation implies
`New.Period.IsKilledBy (matrixRep r) s f (carayolHeckePoly q aT aS)`. -/
theorem isKilledBy_carayolHeckePoly_of_isEigenQuotient {ℓ : ℕ} [New.ThePrime ℓ]
    {Γ ι : Type*} [Group Γ] [New.Period.OverGp Γ ℓ] {V : ι → ModuleCat ℚ_[ℓ]}
    {ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)}
    {T_w S_w : ∀ i : ι, Module.End ℚ_[ℓ] (V i)} {q f : ℕ} {aT aS : PadicAlgCl ℓ}
    {N : ℕ} {r : Γ →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient ρ (fun i ↦ carayolSlotOp (T_w i) (S_w i))
      (carayolSlotVal aT aS) r F)
    (h_crys : ∀ i : ι, New.Period.IsCrystalline (ρ i))
    {s : Γ} (hs : New.Period.IsWeilPair (New.Period.OverGp.toGp s) f)
    (h_rel : ∀ (i : ι) (y : TensorProduct ℤ_[ℓ] New.Period.Bmax (V i)),
      New.Period.linearFrob (ρ i) (s ^ 2) (2 * f) y -
        ((T_w i).restrictScalars ℤ_[ℓ]).baseChange New.Period.Bmax
          (New.Period.linearFrob (ρ i) s f y) +
        (q : ℤ) • ((S_w i).restrictScalars ℤ_[ℓ]).baseChange New.Period.Bmax
          (New.Period.linearFrob (ρ i) 1 0 y) = 0) :
    New.Period.IsKilledBy (New.Period.matrixRep r) s f (carayolHeckePoly q aT aS) := by
  let m : ℕ → ℤ := fun k ↦ match k with | 0 => (q : ℤ) | 1 => -1 | _ => 1
  let d : ℕ → ℕ := id
  let t : ℕ → CarayolHeckeSlot :=
    fun k ↦ match k with | 0 => .heckeS | 1 => .heckeT | _ => .one
  have h_poly :
      carayolHeckePoly q aT aS =
        ∑ k ∈ Finset.range 3,
          Polynomial.C (m k * carayolSlotVal aT aS (t k)) * Polynomial.X ^ d k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp [carayolHeckePoly, m, d, t, carayolSlotVal]
    ring
  rw [h_poly]
  refine h_eig.isKilledBy t h_crys hs fun i y ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [zero_add, m, d, t, id_eq, carayolSlotOp, pow_zero, zero_mul, pow_one, one_mul,
    one_smul, neg_smul, Module.End.one_eq_id, LinearMap.restrictScalars_id,
    LinearMap.baseChange_id, LinearMap.id_apply]
  rw [← h_rel i y]
  abel

end EichlerShimuraRelations

end Lib.HilbertGalois.Carayol
