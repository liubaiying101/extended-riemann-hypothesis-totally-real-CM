module

public import Lib.HilbertGalois.Carayol.CarayolEichlerShimura
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.ExistsCarayolEndToEnd
import Lib.Shimura.CongruenceRelation.EichlerShimura

/-!
# Kuga–Sato Hecke tower and Eichler–Shimura eigensystems

Packages the smooth proper charted Kuga–Sato variety `Y = A^ν → Spec R` together with
its Galois Hecke graph-closure covers `W_v ⇉ Y` at good split places `v`, canonical correspondence
operators `T_v, S_v` on `H^n(Y_Ω, ℚ_ℓ)`, Galois commutativity, unramifiedness, degree-2
Eichler–Shimura annihilation away from `ℓ`, and crystalline `IsGoodAt` and `PolyKillsAt` at `u ∣ ℓ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section HeckeTowerAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Bundled Wave `3C-3` Kuga–Sato Hecke tower over `Spec R` (`R ⊆ E` Noetherian):
holds the proper charted Kuga–Sato variety `Y = A^ν`, Hecke correspondence operators `T_op, S_op`
on `H^n(Y_Ω, ℚ_ℓ)`, and degree-2 Eichler–Shimura relations away from `ℓ` and at `u ∣ ℓ`. -/
structure CarayolKugaSatoHeckeTower (ℓ : ℕ) [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    (R : Subalgebra (𝓞 E) E) [IsNoetherianRing R] (n : ℕ) where
  Y : Over (Spec (CommRingCat.of R))
  [isProperY : IsProper Y.hom]
  [isChartedR : New.Variety.IsCharted Y (CommRingCat.of R)]
  [isChartedΩ : New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
  T_op : New.FinPlace F → Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))
  S_op : New.FinPlace F → Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))
  comm_galois : ∀ (v : New.FinPlace F) (g : Gal(New.Ω/E)),
    Commute (T_op v)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n g) ∧
    Commute (S_op v)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n g)
  es_away : ∀ (v : New.FinPlace F) (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    IsUnit (ℓ : A) → A.valuation p < 1 → v.q = p ^ f →
    ∀ s : Gal(New.Ω/E), New.IsFrob A (p ^ f) s⁻¹ →
    ∀ x, New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y n (s ^ 2) x -
      T_op v (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y n s x) +
      ((v.q : ℕ) : ℚ_[ℓ]) • S_op v x = 0

attribute [instance] CarayolKugaSatoHeckeTower.isProperY
  CarayolKugaSatoHeckeTower.isChartedR CarayolKugaSatoHeckeTower.isChartedΩ

/-- Away from `ℓ`, inertia at any good place `A` (`R ⊆ A`, `ℓ` unit, `A.valuation p < 1`) acts
trivially on `H^n(Y_Ω, ℚ_ℓ)`, and every Galois-cover correspondence operator `(T_v, S_v)` commutes
with the full `Gal(New.Ω/E)` action. -/
theorem carayol_heckeTower_unramified_and_comm_galois {ℓ p : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]
    {W Y : Over (Spec (CommRingCat.of R))}
    [IsProper W.hom] [IsProper Y.hom] [New.Variety.IsCharted Y (CommRingCat.of R)]
    {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y))
    (hG : New.Variety.IsGaloisCovering π₁ a) (n : ℕ)
    {T_v S_v : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))}
    (hT : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uT T_v)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uS S_v)
    {A : New.ClosurePlace}
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1) :
    (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A,
      New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y n g = 1) ∧
    (∀ g : Gal(New.Ω/E),
      Commute T_v
        (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          Gal(New.Ω/E) Y n g) ∧
      Commute S_v
        (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          Gal(New.Ω/E) Y n g)) := by
  let _ := ‹NumberField F›
  let _ := ‹NumberField.IsTotallyReal F›
  have h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) hG n
  refine ⟨fun g hg ↦ New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia hR hℓ hp hg,
    fun g ↦ ⟨isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/E) n
      π₁ uT h_inj hT g,
      isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/E) n
        π₁ uS h_inj hS g⟩⟩

/-- **Away-from-`ℓ` Eichler–Shimura on an `IsEigenQuotient` of `CarayolKugaSatoHeckeTower`**:
at any good place `A` (`R ⊆ A`, `ℓ` unit, `A.valuation p < 1`, `v.q = p ^ f`), inertia acts
trivially on `r` and every Frobenius `s` (`New.IsFrob A v.q s⁻¹`) is annihilated by
`carayolHeckePoly v.q aT aS`. -/
theorem carayol_heckeTower_eigenQuotient_away {ℓ p f : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R] {n : ℕ}
    (H : CarayolKugaSatoHeckeTower (F := F) ℓ E R n)
    (v : New.FinPlace F) (hvq : v.q = p ^ f)
    {A : New.ClosurePlace}
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1)
    {N : ℕ} {r : New.GalRep ℓ E (Fin N)} {aT aS : PadicAlgCl ℓ}
    {Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op H.Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) H.Y n)
      (fun _ : Unit ↦ carayolSlotOp (H.T_op v) (H.S_op v))
      (carayolSlotVal aT aS) r (fun _ : Unit ↦ Fmap)) :
    (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, r g = 1) ∧
    ∀ s : Gal(New.Ω/E), New.IsFrob A v.q s⁻¹ →
      Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
        (carayolHeckePoly v.q aT aS) = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine ⟨fun g hg ↦ Units.ext ?_, fun s hs ↦ ?_⟩
  · refine Matrix.toLinAlgEquiv'.injective
      (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_)
    have h_act :
        New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          Gal(New.Ω/E) H.Y n g = 1 :=
      New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia hR hℓ hp hg
    dsimp only
    rw [Units.val_one, map_one, one_apply_eq_self]
    change New.Period.matrixRep r g (Fmap x) = Fmap x
    rw [h_eig.map_equivariant i g x, h_act]
    simp
  · exact aeval_carayolHeckePoly_of_isEigenQuotient h_eig
      fun _ x ↦ H.es_away v p f A hR hℓ hp hvq s (hvq ▸ hs) x

/-- **Crystalline `IsGoodAt` & `PolyKillsAt` at `wE ∣ u ∣ ℓ` from a Galois Hecke cover**:
packages `carayol_kugaSato_eichler_shimura_away_and_at_ell` directly for Wave `3C-4`/`3C-5`. -/
theorem carayol_heckeTower_eigenQuotient_at_ell {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]
    {u : New.FinPlace F} (hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal)
    {wE : New.FinPlace E} (hwE_below : wE.below F = u) (hwE_q : wE.q = u.q)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE)
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    {W Y : Over (Spec (CommRingCat.of R))}
    [IsProper W.hom] [AlgebraicGeometry.IsReduced W.left]
    [IsProper Y.hom] [New.Variety.IsCharted Y (CommRingCat.of R)]
    [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {d : ℕ} [SmoothOfRelativeDimension d Y.hom]
    {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y))
    (hG : New.Variety.IsGaloisCovering π₁ a) (n : ℕ)
    (T_u S_u : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y)))
    (hT : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uT T_u)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uS S_u)
    (h_cong : ∀ f : ℕ, wE.q = ℓ ^ f →
      New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
        {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
        ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS))
    {N : ℕ} {r : New.GalRep ℓ E (Fin N)} {aT aS : PadicAlgCl ℓ}
    {Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) Y n)
      (fun _ : Unit ↦ carayolSlotOp T_u S_u) (carayolSlotVal aT aS)
      (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) (fun _ : Unit ↦ Fmap)) :
    New.GaloisRep.IsGoodAt r A ∧
    ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
      New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q aT aS) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) hG n
  have : New.Variety.IsCharted W (CommRingCat.of New.Ω) :=
    (carayol_galoisCover_charted_over_Omega (d := d) hG).2
  exact carayol_good_and_polyKillsAt_of_eigenQuotient_at_ell hu_ell hwE_below hwE_q hA hR
    π₁ uT uS n h_inj T_u S_u hT hS h_cong h_eig

end HeckeTowerAssembly

end Lib.HilbertGalois.Carayol
