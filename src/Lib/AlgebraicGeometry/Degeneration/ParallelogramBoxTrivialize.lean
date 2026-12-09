module

public import Lib.AlgebraicGeometry.Degeneration.BoxGridGlue
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusBoxGlue
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Parallelogram-Law Box Trivialization and Projective Assembly to `EntireLaurent`

1. `picClass_eq_zero_of_forall_isHomogeneousCoords`: global homogeneous coordinates on `Spec R`
   trivialize `(L.pull φ).picClass`.
2. `exists_isHomogeneousCoords_of_picClass_eq_zero`: triviality of `(L.pull φ).picClass` for a
   linear system `L` extracts global unit-ideal homogeneous coordinates on `Spec R`.
3. `picClass_pull_translate_eq_zero_of_parallelogram`: the multiplicative parallelogram law
   propagates `L.picClass` triviality from `{0, 1}^g` to all `ℤ^g`.
4. `exists_entireLaurent_of_parallelogram_box`: assembles global `EntireLaurent K g` homogeneous
   coordinates from `{0, 1}^g`-box triviality and the parallelogram law.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

section AffineLineBundleCoords

/-- If `G : κ → R` evaluates to homogeneous coordinates for `L` at every `B`-point `Spec B → Spec R → X`,
then `(L.pull φ).picClass = 0`. -/
theorem picClass_eq_zero_of_forall_isHomogeneousCoords
    {R κ : Type} [CommRing R] {X : Scheme} {L : New.LineBundle X κ}
    (φ : Spec (CommRingCat.of R) ⟶ X) (G : κ → R)
    (hG : ∀ (B : Type) [CommRing B] (ψ : R →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ φ) (ψ ∘ G)) :
    (L.pull φ).picClass = 0 := by
  let s : κ → Unit → New.PointFn (Spec (CommRingCat.of R)) := fun j _ ↦ New.PointFn.ofSection ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (G j))
  have hs : ∀ j : κ, (New.LineBundle.one : New.LineBundle (Spec (CommRingCat.of R)) Unit).IsSection (s j) :=
    fun j ↦ ⟨fun _ ↦ New.PointFn.isRegularOn_ofSection _, fun _ _ _ _ _ _ ↦ by simp [s]⟩
  have hcoords : ∀ (i : Unit) (A : CommRingCat) (t : Spec A ⟶ Spec (CommRingCat.of R)),
      New.LandsIn t (New.LineBundle.one.opens i) → (L.pull φ).IsHomogeneousCoords t (fun j : κ ↦ s j i A t) := fun _ A t _ ↦ by
    have hval : (fun j : κ ↦ s j () A t) = (Spec.preimage t).hom ∘ G := funext fun j ↦ by
      dsimp only [s, Function.comp_apply]; conv_lhs => rw [← Spec.map_preimage t]
      exact New.PointFn.ofSection_ΓSpecIso_inv (Spec.preimage t) (G j)
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, hval]
    have h := hG A (Spec.preimage t).hom
    rwa [show Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t from Spec.map_preimage t] at h
  exact (New.LineBundle.picClass_eq_of_isHomogeneousCoords hs hcoords).symm

/-- If `L` is a linear system and `(L.pull φ).picClass = 0` on `Spec R`, there exists a unit-ideal
generating tuple `G : κ → R` giving homogeneous coordinates for every `B`-point factoring through `φ`. -/
theorem exists_isHomogeneousCoords_of_picClass_eq_zero
    {R κ : Type} [CommRing R] {X : Scheme} {L : New.LineBundle X κ}
    (hL : L.IsLinearSystem) (φ : Spec (CommRingCat.of R) ⟶ X)
    (h0 : (L.pull φ).picClass = 0) :
    ∃ G : κ → R, Ideal.span (Set.range G) = ⊤ ∧
      ∀ (B : Type) [CommRing B] (ψ : R →+* B),
        L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ φ) (ψ ∘ G) := by
  obtain ⟨u, hu⟩ := New.LineBundle.exists_isFrame_of_picClass_eq_zero h0
  choose c hc using fun j : κ ↦ hu.exists_eq_mul ((hL.pull φ).isSection j)
  let G : κ → R := fun j ↦ (Scheme.ΓSpecIso (CommRingCat.of R)).hom (c j)
  have hofSec (A : CommRingCat) (χ : CommRingCat.of R ⟶ A) (j : κ) : New.PointFn.ofSection (c j) A (Spec.map χ) = χ (G j) := by
    rw [show c j = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (G j) by simp [G]]; exact New.PointFn.ofSection_ΓSpecIso_inv χ (G j)
  have htrans_eq {A : CommRingCat} (χ : CommRingCat.of R ⟶ A) {i : κ} (hi : New.LandsIn (Spec.map χ ≫ φ) (L.opens i)) (j : κ) :
      L.transition i j A (Spec.map χ ≫ φ) = χ (G j) * u i A (Spec.map χ) := by
    simpa [Pi.mul_apply, hofSec A χ j] using hc j i A (Spec.map χ) hi
  have hcoords : ∀ (B : Type) [CommRing B] (ψ : R →+* B), L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ φ) (ψ ∘ G) := by
    intro B _ ψ; let χ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom ψ
    have hlands_imp (i : κ) (hi : New.LandsIn (Spec.map χ ≫ φ) (L.opens i)) : IsUnit (ψ (G i)) :=
      IsUnit.of_mul_eq_one _ ((htrans_eq χ hi i).symm.trans (L.transition_self i (CommRingCat.of B) (Spec.map χ ≫ φ) hi))
    have hunit_imp (i : κ) (hi_unit : IsUnit (ψ (G i))) : New.LandsIn (Spec.map χ ≫ φ) (L.opens i) := by
      intro x _; let fx := (Spec (CommRingCat.of B)).fromSpecResidueField x
      obtain ⟨j, hj⟩ := L.exists_landsIn (fx ≫ Spec.map χ ≫ φ)
      let χx : CommRingCat.of R ⟶ (Spec (CommRingCat.of B)).residueField x := χ ≫ Spec.preimage fx
      have hfx_comp : fx ≫ Spec.map χ = Spec.map χx := by rw [Spec.map_comp, Spec.map_preimage]
      have hj' : New.LandsIn (Spec.map χx ≫ φ) (L.opens j) := by simpa only [← hfx_comp, Category.assoc] using hj
      have htr : L.transition j i _ (fx ≫ Spec.map χ ≫ φ) = (Spec.preimage fx) (ψ (G i)) * u j _ (Spec.map χx) := by
        have h := htrans_eq χx hj' i; rwa [show Spec.map χx ≫ φ = fx ≫ Spec.map χ ≫ φ by rw [← hfx_comp, Category.assoc]] at h
      have htr_unit : IsUnit (L.transition j i _ (fx ≫ Spec.map χ ≫ φ)) := by
        rw [htr]; exact (hi_unit.map (Spec.preimage fx).hom).mul (hu.2 j _ (Spec.map χx) hj')
      simpa [fx] using (((hL.isHomogeneousCoords_transition hj).landsIn_iff_isUnit i).2 htr_unit) (x := default) trivial
    refine New.LineBundle.IsHomogeneousCoords.intro (fun i ↦ ⟨hlands_imp i, hunit_imp i⟩) fun i k hi_unit ↦ ?_
    have hi : New.LandsIn (Spec.map χ ≫ φ) (L.opens i) := hunit_imp i hi_unit
    have h1 : ψ (G i) * u i (CommRingCat.of B) (Spec.map χ) = 1 :=
      (htrans_eq χ hi i).symm.trans (L.transition_self i (CommRingCat.of B) (Spec.map χ ≫ φ) hi)
    refine (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hi_unit).2 ?_; rw [htrans_eq χ hi k]
    change ψ (G k) * u i (CommRingCat.of B) (Spec.map χ) * ψ (G i) = ψ (G k)
    rw [mul_assoc, mul_comm (u i (CommRingCat.of B) (Spec.map χ)) (ψ (G i)), h1, mul_one]
  refine ⟨G, ?_, hcoords⟩; by_contra hne
  obtain ⟨M, hM, hGle⟩ := Ideal.exists_le_maximal _ hne; let := Ideal.Quotient.field M
  obtain ⟨i, hi⟩ := L.exists_landsIn (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk M)) ≫ φ)
  have hunit : IsUnit (Ideal.Quotient.mk M (G i)) := ((hcoords (R ⧸ M) (Ideal.Quotient.mk M)).landsIn_iff_isUnit i).1 hi
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hGle (Ideal.subset_span ⟨i, rfl⟩))] at hunit; exact not_isUnit_zero hunit
end AffineLineBundleCoords

section ParallelogramPropagation

private lemma eq_zero_of_parallelogram_int {G : Type*} [AddCommGroup G] (f : ℤ → G)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hrec : ∀ n : ℤ, f (n + 1) + f (n - 1) = 2 • f n) : ∀ n : ℤ, f n = 0 := by
  have hpos : ∀ n : ℕ, f (n : ℤ) = 0 ∧ f ((n : ℤ) + 1) = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨hf0, by simpa using hf1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩; have h := hrec ((n : ℤ) + 1); have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
      rw [hsub, ih.1, ih.2, add_zero, smul_zero] at h; simpa [Nat.cast_add, Nat.cast_one] using h
  have hneg : ∀ n : ℕ, f (-(n : ℤ)) = 0 ∧ f (1 - (n : ℤ)) = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨by simpa using hf0, by simpa using hf1⟩
    | succ n ih =>
      refine ⟨?_, by simpa [Nat.cast_add, Nat.cast_one] using ih.1⟩
      have h := hrec (-(n : ℤ)); have hadd : -(n : ℤ) + 1 = 1 - (n : ℤ) := by ring
      have hsub : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hadd, hsub, ih.1, ih.2, zero_add, smul_zero] at h; exact h
  intro z; rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩; exact (hpos n).1; exact (hneg n).1

/-- The multiplicative parallelogram law propagates triviality of `L.picClass` along translations
`∏ i, e i ^ k i` from `{0, 1}^g` to all `k : Fin g → ℤ`. -/
theorem picClass_pull_translate_eq_zero_of_parallelogram
    {K κ : Type} [Field K] {g : ℕ}
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    (L : New.LineBundle A.left κ)
    (hpar : ∀ ⦃T : Over (Spec (CommRingCat.of K))⦄ (x y : T ⟶ A),
      L.picClass.pull (x * y).left + L.picClass.pull (x * y⁻¹).left +
        2 • L.picClass.pull (1 : T ⟶ A).left =
      2 • (L.picClass.pull x.left + L.picClass.pull y.left))
    {T : Over (Spec (CommRingCat.of K))} (u₀ : T ⟶ A) (e : Fin g → (T ⟶ A))
    (he_zero : ∀ i : Fin g, L.picClass.pull (e i).left = 0)
    (h1_zero : L.picClass.pull (1 : T ⟶ A).left = 0)
    (h01 : ∀ k : Fin g → ℤ, (∀ i, k i = 0 ∨ k i = 1) →
      L.picClass.pull ((∏ i : Fin g, e i ^ k i) * u₀).left = 0) :
    ∀ k : Fin g → ℤ, L.picClass.pull ((∏ i : Fin g, e i ^ k i) * u₀).left = 0 := by
  have hind : ∀ (m : ℕ) (_ : m ≤ g) (k : Fin g → ℤ),
      (∀ i : Fin g, m ≤ i.1 → k i = 0 ∨ k i = 1) →
      L.picClass.pull ((∏ i : Fin g, e i ^ k i) * u₀).left = 0 := by
    intro m; induction m with
    | zero => exact fun _ k hk ↦ h01 k fun i ↦ hk i (Nat.zero_le _)
    | succ m ih =>
      intro hm k hk
      let j : Fin g := ⟨m, hm⟩
      let f : ℤ → New.Pic T.left := fun n ↦
        L.picClass.pull ((∏ i : Fin g, e i ^ Function.update k j n i) * u₀).left
      have hupd (v : ℤ) (hv : v = 0 ∨ v = 1) : f v = 0 :=
        ih (Nat.le_of_succ_le hm) (Function.update k j v) fun i hi ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simpa [Function.update_self] using hv
          · rw [Function.update_of_ne hij]
            exact hk i (by have : i.1 ≠ m := fun h ↦ hij (Fin.ext h); omega)
      have hprod_step (n d : ℤ) :
          (∏ i : Fin g, e i ^ Function.update k j n i) * e j ^ d =
            ∏ i : Fin g, e i ^ Function.update k j (n + d) i := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have herase : ∏ i ∈ Finset.univ.erase j, e i ^ Function.update k j n i =
            ∏ i ∈ Finset.univ.erase j, e i ^ Function.update k j (n + d) i :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hij := Finset.ne_of_mem_erase hi
            rw [Function.update_of_ne hij, Function.update_of_ne hij]
        rw [herase, mul_right_comm, ← zpow_add]
      have hrec (n : ℤ) : f (n + 1) + f (n - 1) = 2 • f n := by
        let x : T ⟶ A := (∏ i : Fin g, e i ^ Function.update k j n i) * u₀
        have hxy : x * e j = (∏ i : Fin g, e i ^ Function.update k j (n + 1) i) * u₀ := by
          dsimp only [x]; rw [mul_right_comm, ← zpow_one (e j), hprod_step n 1]
        have hxy' : x * (e j)⁻¹ = (∏ i : Fin g, e i ^ Function.update k j (n - 1) i) * u₀ := by
          dsimp only [x]; rw [mul_right_comm, ← zpow_neg_one (e j), hprod_step n (-1), ← sub_eq_add_neg]
        have hp := hpar x (e j)
        rw [hxy, hxy', h1_zero, he_zero j, smul_zero, add_zero, add_zero] at hp
        exact hp
      have hfn := eq_zero_of_parallelogram_int f (hupd 0 (Or.inl rfl)) (hupd 1 (Or.inr rfl)) hrec (k j)
      simpa only [f, Function.update_eq_self] using hfn
  exact fun k ↦ hind g le_rfl k fun i hi ↦ absurd hi (not_le.mpr i.2)

end ParallelogramPropagation

section ParallelogramBoxAssembly

private def overPrecompHom {S : Scheme} {X Y A : Over S} [GrpObj A] (f : X ⟶ Y) :
    (Y ⟶ A) →* (X ⟶ A) where
  toFun p := f ≫ p
  map_mul' p q := by
    change f ≫ (CartesianMonoidalCategory.lift p q ≫ μ[A]) =
      CartesianMonoidalCategory.lift (f ≫ p) (f ≫ q) ≫ μ[A]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  map_one' := by
    have hmul : ∀ p q : Y ⟶ A, f ≫ (p * q) = (f ≫ p) * (f ≫ q) := fun p q ↦ by
      change f ≫ (CartesianMonoidalCategory.lift p q ≫ μ[A]) =
        CartesianMonoidalCategory.lift (f ≫ p) (f ≫ q) ≫ μ[A]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    exact mul_left_cancel (a := f ≫ 1) (by rw [← hmul, one_mul, mul_one])

private lemma exists_unitBox_mem' {K : Type*} [NormedField K] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {g : ℕ} (x : Fin g → Kˣ) :
    ∃ k : Fin g → ℤ, ∀ i, (unitBox q hq0 hq1 k).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (unitBox q hq0 hq1 k).R i := by
  refine ⟨fun i ↦ ⌊Real.log ‖(x i : K)‖ / Real.log q⌋, fun i ↦ ?_⟩
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hxi : 0 < ‖(x i : K)‖ := norm_pos_iff.mpr (x i).ne_zero
  set k : ℤ := ⌊Real.log ‖(x i : K)‖ / Real.log q⌋; refine ⟨?_, ?_⟩
  · change q ^ (k + 1) ≤ ‖(x i : K)‖
    rw [← Real.log_le_log_iff (zpow_pos hq0 _) hxi, Real.log_zpow, Int.cast_add, Int.cast_one]
    exact le_of_lt ((mul_lt_mul_of_neg_right (Int.lt_floor_add_one _) hlogq).trans_eq (div_mul_cancel₀ _ hlogq.ne))
  · change ‖(x i : K)‖ ≤ q ^ k
    rw [← Real.log_le_log_iff hxi (zpow_pos hq0 _), Real.log_zpow]
    exact (div_mul_cancel₀ _ hlogq.ne).symm.trans_le (mul_le_mul_of_nonpos_right (Int.floor_le _) hlogq.le)

private lemma unitBox_zero_scale_eq' {K : Type*} [NormedField K] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {g : ℕ} {π₁ : Kˣ} (hπ₁ : ‖(π₁ : K)‖ = q) (k : Fin g → ℤ) :
    (unitBox q hq0 hq1 (0 : Fin g → ℤ)).scaleUnits (fun i ↦ π₁ ^ k i) = unitBox q hq0 hq1 k := by
  ext i <;> simp [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale, unitBox, boxRadii,
    Units.val_zpow_eq_zpow_val, norm_zpow, hπ₁, zpow_add_one₀ hq0.ne']

private lemma eval_entireLaurent_translate {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} (y x : Fin g → Kˣ) (f : EntireLaurent K g) :
    EntireLaurent.eval x (EntireLaurent.translate y f) = EntireLaurent.eval (y * x) f := by
  rw [EntireLaurent.eval_apply, EntireLaurent.eval_apply]
  refine tsum_congr fun m ↦ ?_
  simp only [EntireLaurent.translate_coeff, Algebra.algebraMap_self_apply, evalChar_mul, Units.val_mul, mul_assoc]

/-- **Parallelogram-law box assembly to `EntireLaurent K g`**: given a box morphism `u_box` on
`unitBox q 0` whose `{0, 1}^g`-translates trivialize `L.picClass`, and assuming the multiplicative
parallelogram law on `L.picClass`, assembles global homogeneous coordinates `F : κ → EntireLaurent K g`
spanning `⊤` on every `symmBox` and cross-multiplying under translation by `u.ker`. -/
theorem exists_entireLaurent_of_parallelogram_box
    {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype κ]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (π₁ : Kˣ) (hπ₁ : ‖(π₁ : K)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)))
    {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    (L : New.LineBundle A.left κ) (hL : L.IsLinearSystem)
    (hpar : ∀ ⦃T : Over (Spec (CommRingCat.of K))⦄ (x y : T ⟶ A),
      L.picClass.pull (x * y).left + L.picClass.pull (x * y⁻¹).left +
        2 • L.picClass.pull (1 : T ⟶ A).left =
      2 • (L.picClass.pull x.left + L.picClass.pull y.left))
    (u : (Fin g → Kˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A))
    (u_box : Over.mk (Spec.algebraMap K (Polyannulus K g (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ)))
      (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0))) ⟶ A)
    (hu_box_eval : ∀ (x : Fin g → Kˣ)
      (hx : ∀ i, (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
        (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).ρ i ≤ ‖(x i : K)‖ ∧
        ‖(x i : K)‖ ≤ (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
          (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).R i),
      Spec.map (CommRingCat.ofHom (Polyannulus.eval _ x hx).toRingHom) ≫ u_box.left = (u x).left)
    (h01 : ∀ k : Fin g → ℤ, (∀ i, k i = 0 ∨ k i = 1) →
      L.picClass.pull ((Over.homMk (Spec.algebraMap K _) (Category.comp_id _) ≫ u (fun i ↦ π₁ ^ k i)) * u_box).left = 0) :
    let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _
    have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
    ∃ F : κ → EntireLaurent K g,
      (∀ N_box : ℕ, 1 ≤ N_box →
        Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (symmBox q hq0 hq1 g N_box)) = ⊤) ∧
      (∀ x : Fin g → Kˣ, L.IsHomogeneousCoords (u x).left (fun j ↦ EntireLaurent.eval x (F j))) ∧
      (∀ y : u.ker, ∀ j₁ j₂ : κ,
        EntireLaurent.translate y.1 (F j₁) * F j₂ = EntireLaurent.translate y.1 (F j₂) * F j₁) := by
  let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
  have hπ₁' : ‖(π₁ : K)‖ = q := hπ₁
  let r₀ := unitBox q hq0 hq1 (0 : Fin g → ℤ)
  let T : Over (Spec (CommRingCat.of K)) := Over.mk (Spec.algebraMap K (Polyannulus K g r₀))
  let c : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
    Over.homMk (Spec.algebraMap K (Polyannulus K g r₀)) (Category.comp_id _)
  let φc : (Fin g → Kˣ) →* (T ⟶ A) := (overPrecompHom c).comp u
  let e : Fin g → (T ⟶ A) := fun i ↦ φc (Function.update 1 i π₁)
  have hprod_e (k : Fin g → ℤ) : ∏ i : Fin g, e i ^ k i = c ≫ u (fun i ↦ π₁ ^ k i) := by
    have harg : (∏ i : Fin g, (Function.update (1 : Fin g → Kˣ) i π₁) ^ k i) = fun i ↦ π₁ ^ k i := funext fun j ↦ by
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc ∏ i : Fin g, e i ^ k i
        = ∏ i : Fin g, φc ((Function.update (1 : Fin g → Kˣ) i π₁) ^ k i) :=
          Finset.prod_congr rfl fun i _ ↦ (map_zpow φc _ _).symm
      _ = φc (∏ i : Fin g, (Function.update (1 : Fin g → Kˣ) i π₁) ^ k i) := (map_prod φc _ _).symm
      _ = c ≫ u (fun i ↦ π₁ ^ k i) := by rw [harg]; rfl
  have hpic_const (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) : L.picClass.pull (c ≫ p).left = 0 := by
    rw [Over.comp_left, New.Pic.pull_comp, New.Pic.eq_zero_of_isLocalRing (L.picClass.pull p.left), map_zero]
  have h1_zero : L.picClass.pull (1 : T ⟶ A).left = 0 := by
    rw [← (overPrecompHom c).map_one]; exact hpic_const 1
  have hall_zero : ∀ k : Fin g → ℤ, L.picClass.pull ((c ≫ u (fun i ↦ π₁ ^ k i)) * u_box).left = 0 := fun k ↦ by
    simpa only [hprod_e k] using picClass_pull_translate_eq_zero_of_parallelogram A L hpar u_box e
      (fun i ↦ hpic_const _) h1_zero (fun k' hk' ↦ by simpa only [hprod_e k'] using h01 k' hk') k
  choose G hG_span hG_univ using fun k : Fin g → ℤ ↦
    exists_isHomogeneousCoords_of_picClass_eq_zero hL ((c ≫ u (fun i ↦ π₁ ^ k i)) * u_box).left (hall_zero k)
  have hG_eval (k : Fin g → ℤ) (y : Fin g → Kˣ)
      (hy : ∀ i, r₀.ρ i ≤ ‖(y i : K)‖ ∧ ‖(y i : K)‖ ≤ r₀.R i) :
      L.IsHomogeneousCoords (u (fun i ↦ π₁ ^ k i) * u y).left (fun j ↦ Polyannulus.eval r₀ y hy (G k j)) := by
    have hev_w : Spec.map (CommRingCat.ofHom (Polyannulus.eval r₀ y hy).toRingHom) ≫ T.hom = 𝟙 (Spec (CommRingCat.of K)) := by
      change Spec.map (CommRingCat.ofHom (Polyannulus.eval r₀ y hy).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (Polyannulus K g r₀))) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
        Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    let ev : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T := Over.homMk _ hev_w
    have hev_c : ev ≫ c = 𝟙 _ := Over.OverMorphism.ext hev_w
    have hev_box : ev ≫ u_box = u y := Over.OverMorphism.ext (hu_box_eval y hy)
    have hpt : Spec.map (CommRingCat.ofHom (Polyannulus.eval r₀ y hy).toRingHom) ≫
        ((c ≫ u (fun i ↦ π₁ ^ k i)) * u_box).left = (u (fun i ↦ π₁ ^ k i) * u y).left := by
      have hm : overPrecompHom ev ((c ≫ u (fun i ↦ π₁ ^ k i)) * u_box) = u (fun i ↦ π₁ ^ k i) * u y := by
        rw [map_mul]; change (ev ≫ c ≫ u _) * (ev ≫ u_box) = _
        rw [← Category.assoc, hev_c, Category.id_comp, hev_box]
      exact congrArg CommaMorphism.left hm
    have h := hG_univ k K (Polyannulus.eval r₀ y hy).toRingHom
    rw [hpt] at h
    exact h
  let F_box (k : Fin g → ℤ) (j : κ) : Polyannulus K g (unitBox q hq0 hq1 k) :=
    Polyannulus.restrict (unitBox_zero_scale_eq' hq0 hq1 hπ₁' k).ge
      (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i) r₀ (G k j))
  have hF_span (k : Fin g → ℤ) : Ideal.span (Set.range (F_box k)) = ⊤ := by
    change Ideal.span (Set.range (⇑(Polyannulus.restrict _) ∘ fun j ↦ Polyannulus.scaleEquiv _ r₀ (G k j))) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, Polyannulus.ideal_span_scaleEquiv_eq_top _ _ _ (hG_span k), Ideal.map_top]
  have hF_coords (k : Fin g → ℤ) (x : Fin g → Kˣ)
      (hx : ∀ i, (unitBox q hq0 hq1 k).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (unitBox q hq0 hq1 k).R i) :
      L.IsHomogeneousCoords (u x).left (fun j ↦ Polyannulus.eval (unitBox q hq0 hq1 k) x hx (F_box k j)) := by
    let a : Fin g → Kˣ := fun i ↦ π₁ ^ k i
    let hle := (unitBox_zero_scale_eq' hq0 hq1 hπ₁' k).ge
    let y : Fin g → Kˣ := a⁻¹ * x
    have hy : ∀ i, r₀.ρ i ≤ ‖(y i : K)‖ ∧ ‖(y i : K)‖ ≤ r₀.R i := fun i ↦ by
      have hai : 0 < ‖(a i : K)‖ := norm_pos_iff.mpr (a i).ne_zero
      have hsc : (r₀.scaleUnits a).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (r₀.scaleUnits a).R i :=
        ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩
      simpa [y, PolyannulusRadii.scaleUnits, PolyannulusRadii.scale, Units.val_mul, Units.val_inv_eq_inv_val,
        norm_mul, norm_inv, inv_mul_le_iff₀ hai, le_inv_mul_iff₀ hai] using hsc
    have hpt : u a * u y = u x := by rw [← map_mul, mul_inv_cancel_left]
    have hfix : (fun i ↦ Units.map (algebraMap K K : K →* K) (a i) * y i) = x :=
      funext fun i ↦ by simp [y, Algebra.algebraMap_self]
    have hev : (fun j ↦ Polyannulus.eval (unitBox q hq0 hq1 k) x hx (F_box k j)) =
        fun j ↦ Polyannulus.eval r₀ y hy (G k j) := funext fun j ↦ by
      rw [Polyannulus.eval_restrict]
      have h1 := Polyannulus.eval_translate (L := K) a r₀ y hy (Polyannulus.scaleEquiv a r₀ (G k j))
      rw [show Polyannulus.translate a r₀ (Polyannulus.scaleEquiv a r₀ (G k j)) = G k j from
        (Polyannulus.translate a r₀).apply_symm_apply _] at h1
      have hcongr (x₁ x₂ : Fin g → Kˣ) (hx₁ : _) (hx₂ : _) (h : x₁ = x₂) :
          Polyannulus.eval (r₀.scaleUnits a) x₁ hx₁ (Polyannulus.scaleEquiv a r₀ (G k j)) =
            Polyannulus.eval (r₀.scaleUnits a) x₂ hx₂ (Polyannulus.scaleEquiv a r₀ (G k j)) := by subst h; rfl
      exact (hcongr _ _ _ _ hfix.symm).trans h1.symm
    rw [hev, ← hpt]; exact hG_eval k y hy
  obtain ⟨F, hF_box, hF_symm⟩ := exists_entireLaurent_of_box_grid ϖ hϖ0 hϖ1 hm_rat F_box hF_span fun k i j₁ j₂ ↦ by
    let h_adj := unitBox_adj_h (hq0 := hq0) (hq1 := hq1) k i
    let h_neq := unitBox_adj_hneq (hq0 := hq0) (hq1 := hq1) k i
    have ha_ov : ∀ l : Fin g, (PolyannulusRadii.glueOverlap h_adj h_neq).ρ l ≤ ‖((π₁ ^ k l : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l : Kˣ) : K)‖ ≤ (PolyannulusRadii.glueOverlap h_adj h_neq).R l := fun l ↦ by
      change (unitBox q hq0 hq1 (Function.update k i (k i - 1))).ρ l ≤ ‖((π₁ ^ k l : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l : Kˣ) : K)‖ ≤ (unitBox q hq0 hq1 k).R l
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, hπ₁']
      rcases eq_or_ne l i with rfl | hl
      · simp [unitBox, boxRadii]
      · simp only [unitBox, boxRadii, Function.update_of_ne hl]
        exact ⟨zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (le_add_of_nonneg_right zero_le_one), le_rfl⟩
    refine sub_eq_zero.mp (polyannulus_eq_zero_of_eval_sphere_seq_zero ϖ hϖ0 hϖ1 (fun l ↦ π₁ ^ k l) ha_ov _ fun n ↦ ?_)
    have hL_le := PolyannulusRadii.glueOverlap_le_left h_adj h_neq
    have hR_le := PolyannulusRadii.glueOverlap_le_right h_adj h_neq
    have hx_ov (l : Fin g) : (PolyannulusRadii.glueOverlap h_adj h_neq).ρ l ≤ ‖((π₁ ^ k l * unitSeq ϖ hϖ0 hϖ1 (n l) : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l * unitSeq ϖ hϖ0 hϖ1 (n l) : Kˣ) : K)‖ ≤ (PolyannulusRadii.glueOverlap h_adj h_neq).R l := by
      rw [Units.val_mul, norm_mul, norm_unitSeq, mul_one]; exact ha_ov l
    rw [map_sub, map_mul, map_mul, Polyannulus.eval_restrict, Polyannulus.eval_restrict,
      Polyannulus.eval_restrict, Polyannulus.eval_restrict, sub_eq_zero]
    exact isHomogeneousCoords_cross_mul_eq
      (hF_coords k _ fun l ↦ ⟨(hL_le l).1.trans (hx_ov l).1, (hx_ov l).2.trans (hL_le l).2⟩)
      (hF_coords (Function.update k i (k i - 1)) _ fun l ↦ ⟨(hR_le l).1.trans (hx_ov l).1, (hx_ov l).2.trans (hR_le l).2⟩) j₁ j₂
  have hF_entire (x : Fin g → Kˣ) :
      L.IsHomogeneousCoords (u x).left (fun j ↦ EntireLaurent.eval x (F j)) := by
    obtain ⟨k, hx⟩ := exists_unitBox_mem' hq0 hq1 x
    obtain ⟨u_k, hu_k⟩ := hF_box k
    let c_val : K := Polyannulus.eval (unitBox q hq0 hq1 k) x hx (u_k : Polyannulus K g _)
    have hev : (fun j ↦ EntireLaurent.eval x (F j)) =
        c_val • fun j ↦ Polyannulus.eval (unitBox q hq0 hq1 k) x hx (F_box k j) := funext fun j ↦ by
      have hsph : PolyannulusRadii.sphere (fun i ↦ ‖(x i : K)‖) (fun i ↦ norm_pos_iff.mpr (x i).ne_zero) ≤ unitBox q hq0 hq1 k := hx
      change Polyannulus.eval _ x (fun _ ↦ ⟨le_rfl, le_rfl⟩) (Polyannulus.restrict hsph ((F j).toPolyannulus _)) = _
      rw [Polyannulus.eval_restrict, hu_k j, map_mul]; rfl
    rw [hev]
    exact (hF_coords k x hx).smul (u_k.isUnit.map (Polyannulus.eval (unitBox q hq0 hq1 k) x hx))
  refine ⟨F, hF_symm, hF_entire, fun y j₁ j₂ ↦ ?_⟩
  refine sub_eq_zero.mp (EntireLaurent.toPolyannulus_injective (PolyannulusRadii.unit g) ?_)
  rw [map_zero]
  refine polyannulus_eq_zero_of_eval_unit_seq_zero ϖ hϖ0 hϖ1 _ fun n ↦ ?_
  let x : Fin g → Kˣ := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)
  have hpt_eq : u (y.1 * x) = u x := by rw [map_mul, MonoidHom.mem_ker.mp y.2, one_mul]
  have h1 : L.IsHomogeneousCoords (u x).left (fun j ↦ EntireLaurent.eval (y.1 * x) (F j)) :=
    hpt_eq ▸ hF_entire (y.1 * x)
  rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, sub_eq_zero]
  change EntireLaurent.eval x (EntireLaurent.translate y.1 (F j₁)) * EntireLaurent.eval x (F j₂) =
    EntireLaurent.eval x (EntireLaurent.translate y.1 (F j₂)) * EntireLaurent.eval x (F j₁)
  rw [eval_entireLaurent_translate, eval_entireLaurent_translate]
  exact isHomogeneousCoords_cross_mul_eq h1 (hF_entire x) j₁ j₂

end ParallelogramBoxAssembly

end Lib.AlgebraicGeometry.Degeneration
