module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Affinoid.LaurentFraction.Basic
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Affinoid.Subdomain.Laurent
import TauCeti.RingTheory.Affinoid.Subdomain.Regular
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Regular
import TauCeti.RingTheory.RegularLocalRing.Maximal

/-!
# Regularity and Reducedness of the Unit Polyannulus and its Subdomains

Identifies the unit polyannulus `Polyannulus K g (PolyannulusRadii.unit g)` as the Laurent
fraction algebra `K⟨X₁, …, X_g⟩⟨X₁⁻¹, …, X_g⁻¹⟩` over the regular Tate algebra `K⟨X₁, …, X_g⟩`,
and deduces that `Polyannulus K g (PolyannulusRadii.unit g)` and every affinoid subdomain of it
are regular noetherian reduced rings.
-/

@[expose] public section
noncomputable section
open Filter TauCeti
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

section Regular

universe u
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (g : ℕ)

/-- The unit Tate algebra `K⟨X₁, …, X_g⟩`. -/
abbrev UnitTateAlg := _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ (1 : ℝ))

/-- The `i`-th coordinate variable in `UnitTateAlg K g`. -/
def unitTateX (i : Fin g) : UnitTateAlg K g :=
  ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩

lemma norm_unitPoly_monomial_one (m : Fin g → ℤ) :
    ‖Polyannulus.monomial (K := K) (PolyannulusRadii.unit g) m 1‖ ≤ 1 := by
  rw [Polyannulus.norm_monomial, norm_one, one_mul]
  change polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) m ≤ 1
  rw [polyannulusWeight_one]

/-- Canonical `K`-algebra map `K⟨X₁, …, X_g⟩ →ₐ[K] Polyannulus K g (unit g)`. -/
def unitTateToUnitPoly : UnitTateAlg K g →ₐ[K] Polyannulus K g (PolyannulusRadii.unit g) where
  toRingHom := _root_.MvPowerSeries.restrictedEval₂
    (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g)))
    (fun i ↦ Polyannulus.monomial (PolyannulusRadii.unit g) (Pi.single i 1) 1)
    (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial])
    (fun i ↦ norm_unitPoly_monomial_one K g (Pi.single i 1))
  commutes' c := _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c

@[simp] private lemma unitTateToUnitPoly_X (i : Fin g) :
    unitTateToUnitPoly K g (unitTateX K g i) =
      Polyannulus.monomial (PolyannulusRadii.unit g) (Pi.single i 1) 1 :=
  _root_.MvPowerSeries.restrictedEval₂_X _ _ _ _ i

lemma isPowerBounded_of_norm_le_one {A : Type u} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] (hA : IsAffinoidAlgebra K A) {a : A} (ha : ‖a‖ ≤ 1) :
    Huber.IsPowerBounded a :=
  hA.isPowerBounded_iff_supSeminorm_le_one.mpr <|
    (hA.supSeminorm_le_iff (zero_le_one)).mpr fun x ↦ (hA.pointNorm_le_norm x a).trans ha

/-- Canonical `K`-algebra map `K⟨X₁, …, X_g⟩⟨X₁⁻¹, …, X_g⁻¹⟩ →ₐ[K] Polyannulus K g (unit g)`. -/
def laurentToUnitPoly :
    LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g) →ₐ[K]
      Polyannulus K g (PolyannulusRadii.unit g) :=
  let hA : IsAffinoidAlgebra K (UnitTateAlg K g) := isAffinoidAlgebra_tate
  let hB : IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g)) :=
    isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  LaurentFraction.lift hA hB (unitTateToUnitPoly K g) (fun i ↦ i.elim0)
    (fun j ↦ isPowerBounded_of_norm_le_one K hB (norm_unitPoly_monomial_one K g (Pi.single j (-1))))
    (fun j ↦ by
      rw [unitTateToUnitPoly_X, Polyannulus.monomial_mul, ← Pi.single_add, add_neg_cancel,
        Pi.single_zero, mul_one, Polyannulus.monomial_zero_one])

lemma pointNorm_unitTateX_le_one
    (x : MaximalSpectrum (LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)))
    (i : Fin g) :
    let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
    let : Fact (IsAffinoidAlgebra K (UnitTateAlg K g)) := ⟨isAffinoidAlgebra_tate⟩
    let hL : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra isAffinoidAlgebra_tate _ _
    let : Fact (IsAffinoidAlgebra K L) := ⟨hL⟩
    pointNorm K x (algebraMap (UnitTateAlg K g) L (unitTateX K g i)) ≤ 1 := by
  let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
  let hL : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra isAffinoidAlgebra_tate _ _
  let y := hL.maximalSpectrumComap (IsScalarTower.toAlgHom K (UnitTateAlg K g) L) x
  change pointNorm K x ((IsScalarTower.toAlgHom K (UnitTateAlg K g) L) (unitTateX K g i)) ≤ 1
  rw [← hL.pointNorm_maximalSpectrumComap (IsScalarTower.toAlgHom K (UnitTateAlg K g) L) x]
  change pointNorm K y (unitTateX K g i) ≤ 1
  exact ((isAffinoidAlgebra_tate (K := K)).pointNorm_le_supSeminorm y _).trans
    (isAffinoidAlgebra_tate.isPowerBounded_iff_supSeminorm_le_one.mp
      (TauCeti.MvPowerSeries.isPowerBounded_X i))

private def LWrap (α : Type u) : Type u := α

private instance (α : Type u) [CommRing α] : CommRing (LWrap α) := inferInstanceAs (CommRing α)

private instance (α : Type u) [CommRing α] [Algebra K α] : Algebra K (LWrap α) :=
  inferInstanceAs (Algebra K α)

lemma laurentToUnitPoly_surjective :
    Function.Surjective (laurentToUnitPoly K g) := by
  let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
  let hA : IsAffinoidAlgebra K (UnitTateAlg K g) := isAffinoidAlgebra_tate
  let : Fact (IsAffinoidAlgebra K (UnitTateAlg K g)) := ⟨hA⟩
  let hL : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra hA _ _
  let : Fact (IsAffinoidAlgebra K L) := ⟨hL⟩
  let hPoly : IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g)) :=
    isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  let W := LWrap L; let eW : W ≃ₐ[K] L := AlgEquiv.refl; let hW_aff : IsAffinoidAlgebra K W := hL
  let : NormedCommRing W := hW_aff.residueNormedCommRing
  let : NormedAlgebra K W := hW_aff.residueNormedAlgebra
  have : IsUltrametricDist W := hW_aff.isUltrametricDist_residueNormedCommRing
  have : CompleteSpace W := hW_aff.completeSpace_residueNormedCommRing
  have : IsNoetherianRing W := hW_aff.isNoetherianRing
  let bL : Fin (g + g) → W := Fin.append
    (fun i ↦ eW.symm (algebraMap (UnitTateAlg K g) L (unitTateX K g i)))
    (fun j ↦ eW.symm (Ring.inverse (algebraMap (UnitTateAlg K g) L (unitTateX K g j))))
  have hbL : ∀ k : Fin (g + g), Huber.IsPowerBounded (bL k) := Fin.addCases
    (fun i ↦ hW_aff.isPowerBounded_iff_forall_pointNorm_le_one.mpr fun (x : MaximalSpectrum W) ↦ by
      simp only [bL, Fin.append_left]
      exact pointNorm_unitTateX_le_one K g ⟨x.asIdeal, x.isMaximal⟩ i)
    (fun j ↦ hW_aff.isPowerBounded_iff_forall_pointNorm_le_one.mpr fun (x : MaximalSpectrum W) ↦ by
      simp only [bL, Fin.append_right]
      let x' : MaximalSpectrum L := ⟨x.asIdeal, x.isMaximal⟩
      have h1 : (1 : ℝ) ≤ pointNorm K x' (algebraMap (UnitTateAlg K g) L (unitTateX K g j)) :=
        LaurentFraction.one_le_pointNorm_algebraMap hA x' j
      have hmul := congrArg (pointNorm K x')
        (LaurentFraction.algebraMap_mul_inverse_algebraMap (f := Fin.elim0) (g := unitTateX K g) j)
      rw [hL.pointNorm_mul, pointNorm_one] at hmul
      exact (le_mul_of_one_le_left (pointNorm_nonneg _) h1).trans_eq hmul)
  let ψW : UnitTateAlg K (g + g) →ₐ[K] W :=
    { toRingHom := TauCeti.MvPowerSeries.restrictedLift (continuous_algebraMap K W) hbL
      commutes' c := TauCeti.MvPowerSeries.restrictedLift_algebraMap _ _ c }
  let ψ : UnitTateAlg K (g + g) →ₐ[K] L := eW.toAlgHom.comp ψW
  let gen : Fin (g + g) → Polyannulus K g (PolyannulusRadii.unit g) := Fin.append
    (fun i ↦ Polyannulus.monomial (PolyannulusRadii.unit g) (Pi.single i 1) 1)
    (fun i ↦ Polyannulus.monomial (PolyannulusRadii.unit g) (Pi.single i (-1)) 1)
  have hgen : ∀ k, ‖gen k‖ ≤ 1 := Fin.addCases
    (fun i ↦ by simp only [gen, Fin.append_left]; exact norm_unitPoly_monomial_one K g _)
    (fun i ↦ by simp only [gen, Fin.append_right]; exact norm_unitPoly_monomial_one K g _)
  let π : UnitTateAlg K (g + g) →ₐ[K] Polyannulus K g (PolyannulusRadii.unit g) :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂
        (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) gen
        (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen
      commutes' c := _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c }
  have hcomp : (laurentToUnitPoly K g).comp ψ = π := by
    apply AlgHom.toRingHom_injective
    have hpb : ∀ k : Fin (g + g), Huber.IsPowerBounded (gen k) := Fin.addCases
      (fun i ↦ by
        simp only [gen, Fin.append_left]
        exact isPowerBounded_of_norm_le_one K hPoly (norm_unitPoly_monomial_one K g _))
      (fun i ↦ by
        simp only [gen, Fin.append_right]
        exact isPowerBounded_of_norm_le_one K hPoly (norm_unitPoly_monomial_one K g _))
    have h1 : (((laurentToUnitPoly K g).comp eW.toAlgHom).comp ψW).toRingHom =
        TauCeti.MvPowerSeries.restrictedLift (continuous_algebraMap K _) hpb := by
      apply TauCeti.MvPowerSeries.restrictedLift_unique
      · exact (hPoly.continuous_algHom ((laurentToUnitPoly K g).comp eW.toAlgHom)).comp
          (TauCeti.MvPowerSeries.continuous_restrictedLift _ _)
      · intro c; simp [ψW, eW]
      · intro k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · change (laurentToUnitPoly K g) (eW (ψW ⟨_root_.MvPowerSeries.X (Fin.castAdd g i), _⟩)) = _
          rw [show ψW ⟨_root_.MvPowerSeries.X (Fin.castAdd g i), _⟩ = bL (Fin.castAdd g i)
            from TauCeti.MvPowerSeries.restrictedLift_X _ _ _,
            show bL (Fin.castAdd g i) = eW.symm (algebraMap (UnitTateAlg K g) L (unitTateX K g i))
              from Fin.append_left _ _ i,
            eW.apply_symm_apply, laurentToUnitPoly, LaurentFraction.lift_algebraMap,
            unitTateToUnitPoly_X]; dsimp [gen]; rw [Fin.append_left]
        · change (laurentToUnitPoly K g) (eW (ψW ⟨_root_.MvPowerSeries.X (Fin.natAdd g j), _⟩)) = _
          rw [show ψW ⟨_root_.MvPowerSeries.X (Fin.natAdd g j), _⟩ = bL (Fin.natAdd g j)
            from TauCeti.MvPowerSeries.restrictedLift_X _ _ _,
            show bL (Fin.natAdd g j) =
              eW.symm (Ring.inverse (algebraMap (UnitTateAlg K g) L (unitTateX K g j)))
              from Fin.append_right _ _ j,
            eW.apply_symm_apply, laurentToUnitPoly, LaurentFraction.lift_inverse_algebraMap]
          dsimp [gen]; rw [Fin.append_right]
    have h2 : π.toRingHom = TauCeti.MvPowerSeries.restrictedLift (continuous_algebraMap K _) hpb := by
      apply TauCeti.MvPowerSeries.restrictedLift_unique
      · exact hPoly.continuous_algHom π
      · intro c; simp [π]
      · intro k; simp [π, _root_.MvPowerSeries.restrictedEval₂_X]
    exact h1.trans h2.symm
  intro f
  let toExp (m : Fin g → ℤ) : Fin (g + g) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.append (fun i ↦ (m i).toNat) (fun i ↦ (-m i).toNat))
  let fromExp (t : Fin (g + g) →₀ ℕ) : Fin g → ℤ :=
    fun i ↦ (t (Fin.castAdd g i) : ℤ) - (t (Fin.natAdd g i) : ℤ)
  let isRed (t : Fin (g + g) →₀ ℕ) : Prop := ∀ i : Fin g, t (Fin.castAdd g i) = 0 ∨ t (Fin.natAdd g i) = 0
  have hfrom (m : Fin g → ℤ) : fromExp (toExp m) = m := by
    ext i; dsimp [fromExp, toExp]; rw [Fin.append_left, Fin.append_right]; omega
  have hred_m (m : Fin g → ℤ) : isRed (toExp m) := fun i ↦ by
    dsimp [toExp]; rw [Fin.append_left, Fin.append_right]; omega
  have hto_from {t : Fin (g + g) →₀ ℕ} (ht : isRed t) : toExp (fromExp t) = t := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
    · dsimp [toExp, fromExp]; first | rw [Fin.append_left] | rw [Fin.append_right]
      rcases ht i with h | h <;> simp only [h, Nat.cast_zero, sub_zero, zero_sub] <;> omega
  let F : _root_.MvPowerSeries (Fin (g + g)) K := fun t ↦ if isRed t then f.coeff (fromExp t) else 0
  have hF : _root_.MvPowerSeries.IsRestricted (fun _ : Fin (g + g) ↦ (1 : ℝ)) F := by
    rw [_root_.MvPowerSeries.IsRestricted, Metric.tendsto_nhds]; intro ε hε
    have hf := f.tendsto_zero.eventually (gt_mem_nhds hε); rw [eventually_cofinite] at hf ⊢
    refine (hf.image toExp).subset fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt, dist_zero_right, norm_norm, Finsupp.prod,
      one_pow, Finset.prod_const_one, mul_one] at ht
    by_cases hred : isRed t
    · refine ⟨fromExp t, ?_, hto_from hred⟩
      have hc : _root_.MvPowerSeries.coeff t F = f.coeff (fromExp t) := by
        change (if isRed t then f.coeff (fromExp t) else 0) = _; simp [hred]
      change ¬(‖f.coeff (fromExp t)‖ * polyannulusWeight (fun _ ↦ 1) (fun _ ↦ 1) (fromExp t) < ε)
      rw [polyannulusWeight_one, mul_one]; exact not_lt.mpr (hc ▸ ht)
    · have h0 : _root_.MvPowerSeries.coeff t F = 0 := by
        change (if isRed t then f.coeff (fromExp t) else 0) = 0; simp [hred]
      rw [h0, norm_zero] at ht; exact absurd hε (not_lt.mpr ht)
  refine ⟨ψ (⟨F, hF⟩ : UnitTateAlg K (g + g)), Polyannulus.ext fun n ↦ ?_⟩
  rw [← AlgHom.comp_apply (laurentToUnitPoly K g) ψ, hcomp]
  let coeffHom : Polyannulus K g (PolyannulusRadii.unit g) →+ K :=
    { toFun := (·.coeff n), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous coeffHom := AddMonoidHomClass.continuous_of_bound coeffHom 1 fun p ↦ by
    change ‖p.coeff n‖ ≤ 1 * ‖p‖
    have := Polyannulus.norm_coeff_mul_weight_le p n
    rw [show polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R n = 1
      from polyannulusWeight_one n, mul_one] at this; linarith
  have hsum := (_root_.MvPowerSeries.hasSum_restrictedEval₂
    (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) gen
    (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen ⟨F, hF⟩).map coeffHom hcont
  have hpow (m : Fin g → ℤ) (i : Fin g) :
      gen (Fin.castAdd g i) ^ (toExp m (Fin.castAdd g i)) *
        gen (Fin.natAdd g i) ^ (toExp m (Fin.natAdd g i)) =
      Polyannulus.monomial (PolyannulusRadii.unit g) (Pi.single i (m i)) 1 := by
    have hp (a : Fin g → ℤ) (k : ℕ) :
        Polyannulus.monomial (K := K) (PolyannulusRadii.unit g) a 1 ^ k =
          Polyannulus.monomial (PolyannulusRadii.unit g) (k • a) 1 := by
      induction k with
      | zero => simp [Polyannulus.monomial_zero_one]
      | succ k ih => rw [pow_succ, ih, Polyannulus.monomial_mul, succ_nsmul, one_mul]
    rw [show toExp m (Fin.castAdd g i) = (m i).toNat from by dsimp [toExp]; exact Fin.append_left _ _ i,
      show toExp m (Fin.natAdd g i) = (-m i).toNat from by dsimp [toExp]; exact Fin.append_right _ _ i]
    simp only [gen, Fin.append_left, Fin.append_right, hp, Polyannulus.monomial_mul, one_mul]
    congr 1; ext j; by_cases hj : j = i <;> simp [hj]; omega
  have hterm (m : Fin g → ℤ) :
      TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g)))
        gen F (toExp m) = Polyannulus.monomial (PolyannulusRadii.unit g) m (f.coeff m) := by
    have hc : _root_.MvPowerSeries.coeff (toExp m) F = f.coeff m := by
      change (if isRed (toExp m) then f.coeff (fromExp (toExp m)) else 0) = f.coeff m
      simp only [hred_m m, ↓reduceIte, hfrom]
    rw [TauCeti.Huber.weightedEvalTerm_def, hc, Polyannulus.algebraMap_eq_monomial,
      Fin.prod_univ_add, ← Finset.prod_mul_distrib]
    simp_rw [hpow]
    have hprod (s : Finset (Fin g)) : ∏ i ∈ s, Polyannulus.monomial (K := K) (PolyannulusRadii.unit g)
        (Pi.single i (m i)) 1 = Polyannulus.monomial (PolyannulusRadii.unit g) (∑ i ∈ s, Pi.single i (m i)) 1 := by
      induction s using Finset.induction_on with
      | empty => simp [Polyannulus.monomial_zero_one]
      | insert a s ha ih => rw [Finset.prod_insert ha, ih, Polyannulus.monomial_mul, Finset.sum_insert ha, one_mul]
    rw [hprod Finset.univ, show (∑ i : Fin g, Pi.single i (m i)) = m from funext fun j ↦ by simp,
      Polyannulus.monomial_mul, zero_add, mul_one]
  have hres := hsum.unique (hasSum_single (toExp n) fun t ht ↦ by
    change coeffHom (TauCeti.Huber.weightedEvalTerm _ gen F t) = 0
    by_cases hred : isRed t
    · have hne : fromExp t ≠ n := fun h ↦ ht (by rw [← h, hto_from hred])
      rw [← hto_from hred, hterm]; simp [coeffHom, hne.symm]
    · have h0 : _root_.MvPowerSeries.coeff t F = 0 := by
        change (if isRed t then f.coeff (fromExp t) else 0) = 0; simp [hred]
      rw [TauCeti.Huber.weightedEvalTerm_def, h0, map_zero, zero_mul, map_zero])
  change (π (⟨F, hF⟩ : UnitTateAlg K (g + g))).coeff n =
    (TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g (PolyannulusRadii.unit g)))
      gen F (toExp n)).coeff n at hres
  rw [hterm n] at hres; simpa [Polyannulus.monomial_coeff] using hres

private lemma isRegularRing_laurentUnitTate :
    IsRegularRing (LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)) := by
  let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
  let hA : IsAffinoidAlgebra K (UnitTateAlg K g) := isAffinoidAlgebra_tate
  have hsub := LaurentFraction.isAffinoidSubdomainMap hA
    (f := (Fin.elim0 : Fin 0 → UnitTateAlg K g)) (g := unitTateX K g)
  have : IsNoetherianRing L := (LaurentFraction.isAffinoidAlgebra hA _ _).isNoetherianRing
  exact (isRegularRing_iff_localization_maximal L).mpr fun m hm ↦
    (hsub.isRegularLocalRing_iff hA (y := ⟨m, hm⟩)).mpr inferInstance
private lemma pointNorm_zero_of_laurentMap_zero {g : ℕ}
    {z : LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)}
    (hz : laurentToUnitPoly K g z = 0)
    (x : MaximalSpectrum (LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)))
    {F : Type u} [Field F] [Algebra K F] [Module.Finite K F]
    (q : LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g) →ₐ[K] F)
    (hqker : x.asIdeal ≤ RingHom.ker q.toRingHom) (hqsurj : Function.Surjective q) :
    pointNorm K x z = 0 := by
  let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
  let hA : IsAffinoidAlgebra K (UnitTateAlg K g) := isAffinoidAlgebra_tate
  have hF : IsAffinoidAlgebra K F := (LaurentFraction.isAffinoidAlgebra hA _ _).of_surjective q hqsurj
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  let : NormedField F := spectralNorm.normedField K F
  let : NormedAlgebra K F := spectralNorm.normedAlgebra K F
  have : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun a b ↦ isNonarchimedean_spectralNorm a b
  have : CompleteSpace F := FiniteDimensional.completeSpace K F
  let u : Fin g → L := fun i ↦ algebraMap (UnitTateAlg K g) L (unitTateX K g i)
  let c : Fin g → Fˣ := fun i ↦ ((LaurentFraction.isUnit_algebraMap i).map q.toRingHom).unit
  have hc_le : ∀ i, ‖(c i).val‖ ≤ 1 := fun i ↦
    (pointNorm_eq_spectralNorm (x := x) (ψ := q) hqker (u i)).symm.trans_le
      (pointNorm_unitTateX_le_one K g x i)
  have hc_ge : ∀ i, 1 ≤ ‖(c i).val‖ := fun i ↦
    (LaurentFraction.one_le_pointNorm_algebraMap hA x i).trans_eq
      (pointNorm_eq_spectralNorm (x := x) (ψ := q) hqker (u i))
  let ev : Polyannulus K g (PolyannulusRadii.unit g) →ₐ[K] F :=
    Polyannulus.eval (PolyannulusRadii.unit g) c fun i ↦ ⟨show _ ≤ _ from hc_ge i, show _ ≤ _ from hc_le i⟩
  have hq : ev.comp (laurentToUnitPoly K g) = q := by
    apply LaurentFraction.algHom_ext isAffinoidAlgebra_tate hF
    intro a; change (ev.comp ((laurentToUnitPoly K g).comp (IsScalarTower.toAlgHom K (UnitTateAlg K g) L))) a =
      (q.comp (IsScalarTower.toAlgHom K (UnitTateAlg K g) L)) a
    congr 1; apply AlgHom.toRingHom_injective
    have hpb : ∀ i : Fin g, Huber.IsPowerBounded ((c i).val) := fun i ↦ isPowerBounded_of_norm_le_one K hF (hc_le i)
    have h1 : (ev.comp ((laurentToUnitPoly K g).comp
        (IsScalarTower.toAlgHom K (UnitTateAlg K g) L))).toRingHom =
        TauCeti.MvPowerSeries.restrictedLift (continuous_algebraMap K F) hpb := by
      apply TauCeti.MvPowerSeries.restrictedLift_unique
      · exact hF.continuous_algHom _
      · intro r; simp
      · intro i
        change ev ((laurentToUnitPoly K g) (algebraMap (UnitTateAlg K g) L (unitTateX K g i))) = _
        rw [laurentToUnitPoly, LaurentFraction.lift_algebraMap, unitTateToUnitPoly_X]
        dsimp only [ev]; rw [Polyannulus.eval_monomial, map_one, one_mul, evalChar,
          Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [c]
    have h2 : (q.comp (IsScalarTower.toAlgHom K (UnitTateAlg K g) L)).toRingHom =
        TauCeti.MvPowerSeries.restrictedLift (continuous_algebraMap K F) hpb := by
      apply TauCeti.MvPowerSeries.restrictedLift_unique
      · exact hF.continuous_algHom _
      · intro r; simp
      · intro i; rfl
    exact h1.trans h2.symm
  have hqz : q z = 0 := by rw [← hq, AlgHom.comp_apply, hz, map_zero]
  rw [pointNorm_eq_spectralNorm (x := x) (ψ := q) hqker, hqz, spectralNorm_zero]

lemma laurentToUnitPoly_injective :
    Function.Injective (laurentToUnitPoly K g) := by
  let L := LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g)
  let hL : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra isAffinoidAlgebra_tate _ _
  have hreg : IsRegularRing L := isRegularRing_laurentUnitTate K g
  have hred : IsReduced L := IsRegularRing.isReduced
  rw [injective_iff_map_eq_zero]; intro z hz
  refine (hL.isReduced_iff_supSeminorm_eq_zero.mp hred z) ?_
  refine le_antisymm ((hL.supSeminorm_le_iff le_rfl).mpr fun x ↦ le_of_eq ?_) (supSeminorm_nonneg z)
  have : x.asIdeal.radical.IsMaximal := by rw [x.isMaximal.isPrime.radical]; exact x.isMaximal
  have : Module.Finite K (L ⧸ x.asIdeal) := hL.finite_quotient_of_isMaximal_radical x.asIdeal
  let := Ideal.Quotient.field x.asIdeal
  exact pointNorm_zero_of_laurentMap_zero K hz x (Ideal.Quotient.mkₐ K x.asIdeal)
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha) (Ideal.Quotient.mkₐ_surjective K x.asIdeal)

/-- `K⟨X₁, …, X_g⟩⟨X₁⁻¹, …, X_g⁻¹⟩ ≃ₐ[K] Polyannulus K g (PolyannulusRadii.unit g)`. -/
def laurentEquivUnitPoly :
    LaurentFraction (Fin.elim0 : Fin 0 → UnitTateAlg K g) (unitTateX K g) ≃ₐ[K]
      Polyannulus K g (PolyannulusRadii.unit g) :=
  AlgEquiv.ofBijective (laurentToUnitPoly K g)
    ⟨laurentToUnitPoly_injective K g, laurentToUnitPoly_surjective K g⟩

theorem isNoetherianRing_unitPoly :
    IsNoetherianRing (Polyannulus K g (PolyannulusRadii.unit g)) :=
  (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isNoetherianRing

theorem isRegularRing_unitPoly :
    IsRegularRing (Polyannulus K g (PolyannulusRadii.unit g)) := by
  have := isRegularRing_laurentUnitTate K g
  exact IsRegularRing.of_ringEquiv (laurentEquivUnitPoly K g).toRingEquiv

theorem isRegularRing_of_isAffinoidSubdomainMap_unitPoly
    {B : Type u} [CommRing B] [Algebra K B]
    {U : Set (MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g)))}
    {φ : Polyannulus K g (PolyannulusRadii.unit g) →ₐ[K] B}
    (hφ : IsAffinoidSubdomainMap φ U) : IsRegularRing B := by
  have : IsNoetherianRing B := hφ.isAffinoidAlgebra.isNoetherianRing
  have : IsRegularRing (Polyannulus K g (PolyannulusRadii.unit g)) := isRegularRing_unitPoly K g
  exact (isRegularRing_iff_localization_maximal B).mpr fun m hm ↦
    (hφ.isRegularLocalRing_iff (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g))
      (y := ⟨m, hm⟩)).mpr inferInstance

theorem isReduced_of_isAffinoidSubdomainMap_unitPoly
    {B : Type u} [CommRing B] [Algebra K B]
    {U : Set (MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g)))}
    {φ : Polyannulus K g (PolyannulusRadii.unit g) →ₐ[K] B}
    (hφ : IsAffinoidSubdomainMap φ U) : IsReduced B :=
  have := isRegularRing_of_isAffinoidSubdomainMap_unitPoly K g hφ; IsRegularRing.isReduced
end Regular
end Lib.AlgebraicGeometry.Degeneration
