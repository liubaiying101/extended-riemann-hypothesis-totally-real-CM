module

public import Lib.Shimura.ThetaGroup
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Algebraic Theta-Group Commutator Pairing on `m`-Torsion Points

Constructs `thetaCommutator` on `m`-torsion points of a commutative group scheme `A` over a field `K`
with a linear system `L` obeying the parallelogram law and constant global functions on fibres, with
uniqueness, bilinearity, skew-symmetry, `m`-th root of unity, base-change functoriality, Galois
equivariance, and complex comparison with `(m • B).riemannPhase`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Over
open New New.Variety New.LineBundle

namespace Lib.NumberTheory.SemistableReduction

/-! ### 1. Linear system powers, coordinate sections, and translation lifts -/

section Helpers
lemma isLinearSystem_pow {X : Scheme} {ι : Type} {L : LineBundle X ι}
    (hL : L.IsLinearSystem) (m : ℕ) : (L.pow m).IsLinearSystem := IsLinearSystem.pi fun _ ↦ hL
lemma pull_pow {X Y : Scheme} {ι : Type} (L : LineBundle X ι) (m : ℕ) (p : Y ⟶ X) :
    (L.pow m).pull p = (L.pull p).pow m := pull_pi p

/-- Every `m`-torsion point over a local ring admits a translation lift on `L^m` under `ParallelogramLaw`. -/
lemma exists_isTranslationLift_pow_of_nsmul_eq_zero {R : Type} [CommRing R] [IsLocalRing R]
    {A : Over (Spec (.of R))} [AddObj A] {ι : Type} {L : LineBundle A.left ι}
    (hpar : L.picClass.ParallelogramLaw) {m : ℕ} {x : 𝟙_ (Over (Spec (.of R))) ⟶ A} (hx : m • x = 0) :
    ∃ Φ : Module.End R ((L.pow m).H0 R), IsTranslationLift (L.pow m) x Φ := by
  rw [exists_isTranslationLift_iff, picClass_pow, hpar.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, hx, comp_zero]
  simp [Pic.pairing]

/-- A linear system on a `K`-scheme with a `K`-point has a nonzero coordinate section. -/
lemma exists_coordSection_ne_zero {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type}
    {L : LineBundle X.left ι} (hL : L.IsLinearSystem) (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    ∃ j : ι, coordSection hL j ≠ 0 := by
  obtain ⟨j, hj⟩ := L.exists_landsIn x₀.left
  refine ⟨j, fun h0 ↦ one_ne_zero (α := K) ?_⟩
  simpa [coordSection, L.transition_self j (.of K) x₀.left hj] using
    congrArg (fun s : L.H0 K ↦ s.val j (.of K) x₀.left) h0

lemma exists_coordSection_pow_ne_zero {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A]
    {ι : Type} {L : LineBundle A.left ι} (hL : L.IsLinearSystem) (m : ℕ) :
    ∃ j : Fin m → ι, coordSection (isLinearSystem_pow hL m) j ≠ 0 :=
  exists_coordSection_ne_zero (isLinearSystem_pow hL m) 0

/-- Scalars agreeing on `Φ (Ψ s)` for all coordinate sections `s` of `L^m` are equal. -/
lemma eq_of_smul_translationLift_eq {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A]
    {ι : Type} {L : LineBundle A.left ι} (hL : L.IsLinearSystem) {m : ℕ}
    {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} {Φ Ψ : Module.End K ((L.pow m).H0 K)}
    (hΦ : IsTranslationLift (L.pow m) x Φ) (hΨ : IsTranslationLift (L.pow m) y Ψ) {c₁ c₂ : K}
    (h : ∀ i : Fin m → ι, c₁ • Φ (Ψ (coordSection (isLinearSystem_pow hL m) i)) =
      c₂ • Φ (Ψ (coordSection (isLinearSystem_pow hL m) i))) : c₁ = c₂ := by
  obtain ⟨j, hj⟩ := exists_coordSection_pow_ne_zero hL m
  exact smul_left_injective K (by rw [map_ne_zero_iff Φ hΦ.injective, map_ne_zero_iff Ψ hΨ.injective]; exact hj) (h j)

/-- The parallelogram law pulls back along a group base change. -/
lemma parallelogramLaw_pull_of_isGroupBaseChange {S S' : Scheme} {b : S' ⟶ S} {O : Type}
    [CommRing O] {A : Over S} {A' : Over S'} [AddObj A] [AddObj A'] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map b).obj A' ⟶ A} (hbc : IsGroupBaseChange (R := O) b p) {ι : Type}
    {L : LineBundle A.left ι} (hpar : L.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := A') (L.pull (Y := A'.left) p.left).picClass := fun _ x y ↦ by
  simpa [hbc.atPoint_picClass_pull, map_add, map_sub, map_zero] using hpar (hbc.pointEquiv x) (hbc.pointEquiv y)
end Helpers

/-! ### 2. The algebraic theta-group commutator `thetaCommutator` -/

section ThetaCommutator
/-- Existence and uniqueness of the commutator scalar for translation lifts of `x, y` on `L^m`. -/
lemma existsUnique_commutator_scalar {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A]
    {ι : Type} (L : LineBundle A.left ι) (hL : L.IsLinearSystem) (hpar : L.picClass.ParallelogramLaw)
    (hconst : HasConstFunctions A.hom) (m : ℕ) (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A)
    (hx : m • x = 0) (hy : m • y = 0) :
    ∃! c : K, ∀ (Φ Ψ : Module.End K ((L.pow m).H0 K)), IsTranslationLift (L.pow m) x Φ →
      IsTranslationLift (L.pow m) y Ψ → ∀ s : (L.pow m).H0 K, Φ (Ψ s) = c • Ψ (Φ s) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hy
  obtain ⟨c, hc⟩ := (hΦ₀.mul hΨ₀).exists_eq_smul hconst (by simpa [add_comm] using hΨ₀.mul hΦ₀)
  refine ⟨c, fun Φ Ψ hΦ hΨ s ↦ ?_, fun c' hc' ↦ eq_of_smul_translationLift_eq hL hΨ₀ hΦ₀ fun i ↦
    (hc' Φ₀ Ψ₀ hΦ₀ hΨ₀ _).symm.trans (hc _)⟩
  obtain ⟨a, ha⟩ := hΦ.exists_eq_smul hconst hΦ₀; obtain ⟨b, hb⟩ := hΨ.exists_eq_smul hconst hΨ₀
  calc Φ (Ψ s) = a • Φ₀ (b • Ψ₀ s) := by rw [ha, hb]
    _ = (a * b * c) • Ψ₀ (Φ₀ s) := by rw [map_smul, smul_smul, show Φ₀ (Ψ₀ s) = c • Ψ₀ (Φ₀ s) from hc s, smul_smul]
    _ = c • (b • Ψ₀ (a • Φ₀ s)) := by rw [map_smul, smul_smul, smul_smul]; congr 1; ring
    _ = c • Ψ (Φ s) := by rw [ha, hb]

/-- The algebraic theta-group commutator `c ∈ K` for `m`-torsion points `x, y` of `A`, satisfying
`Φ (Ψ s) = c • Ψ (Φ s)` for all translation lifts `Φ, Ψ` of `x, y` on `L^m`. -/
def thetaCommutator {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A] {ι : Type}
    (L : LineBundle A.left ι) (hL : L.IsLinearSystem) (hpar : L.picClass.ParallelogramLaw)
    (hconst : HasConstFunctions A.hom) (m : ℕ) (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A)
    (hx : m • x = 0) (hy : m • y = 0) : K :=
  (existsUnique_commutator_scalar L hL hpar hconst m x y hx hy).choose

variable {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A] {ι : Type}
  (L : LineBundle A.left ι) (hL : L.IsLinearSystem) (hpar : L.picClass.ParallelogramLaw)
  (hconst : HasConstFunctions A.hom) (m : ℕ)

/-- For any translation lifts `Φ, Ψ` of `x, y` on `L^m`, `Φ (Ψ s) = thetaCommutator ... • Ψ (Φ s)`. -/
lemma thetaCommutator_spec {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} {hx : m • x = 0} {hy : m • y = 0}
    {Φ Ψ : Module.End K ((L.pow m).H0 K)} (hΦ : IsTranslationLift (L.pow m) x Φ)
    (hΨ : IsTranslationLift (L.pow m) y Ψ) (s : (L.pow m).H0 K) :
    Φ (Ψ s) = thetaCommutator L hL hpar hconst m x y hx hy • Ψ (Φ s) :=
  (existsUnique_commutator_scalar L hL hpar hconst m x y hx hy).choose_spec.1 Φ Ψ hΦ hΨ s

/-- A scalar matching `Φ (Ψ s) = c • Ψ (Φ s)` on coordinate sections of `L^m` equals `thetaCommutator`. -/
lemma thetaCommutator_eq_of_coordSection {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} {hx : m • x = 0}
    {hy : m • y = 0} {c : K} {Φ Ψ : Module.End K ((L.pow m).H0 K)}
    (hΦ : IsTranslationLift (L.pow m) x Φ) (hΨ : IsTranslationLift (L.pow m) y Ψ)
    (hc : ∀ i : Fin m → ι, Φ (Ψ (coordSection (isLinearSystem_pow hL m) i)) =
      c • Ψ (Φ (coordSection (isLinearSystem_pow hL m) i))) :
    thetaCommutator L hL hpar hconst m x y hx hy = c :=
  eq_of_smul_translationLift_eq hL hΨ hΦ fun i ↦ (thetaCommutator_spec L hL hpar hconst m hΦ hΨ _).symm.trans (hc i)

/-- Uniqueness of `thetaCommutator` from translation lifts acting with scalar `c` on coordinates. -/
lemma thetaCommutator_unique {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} {hx : m • x = 0} {hy : m • y = 0} {c : K}
    (h : ∃ (Φ Ψ : Module.End K ((L.pow m).H0 K)), IsTranslationLift (L.pow m) x Φ ∧
      IsTranslationLift (L.pow m) y Ψ ∧ ∀ i : Fin m → ι,
        Φ (Ψ (coordSection (isLinearSystem_pow hL m) i)) = c • Ψ (Φ (coordSection (isLinearSystem_pow hL m) i))) :
    thetaCommutator L hL hpar hconst m x y hx hy = c :=
  let ⟨_, _, hΦ, hΨ, hc⟩ := h; thetaCommutator_eq_of_coordSection L hL hpar hconst m hΦ hΨ hc

lemma thetaCommutator_self (x : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hx : m • x = 0) :
    thetaCommutator L hL hpar hconst m x x hx hx = 1 :=
  let ⟨_, hΦ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx
  thetaCommutator_eq_of_coordSection L hL hpar hconst m hΦ hΦ fun _ ↦ (one_smul K _).symm
lemma thetaCommutator_zero_left (y : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m 0 y (smul_zero m) hy = 1 :=
  let ⟨_, hΨ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hy
  thetaCommutator_eq_of_coordSection L hL hpar hconst m (Φ := 1) (by simpa using hΨ.pow 0) hΨ fun _ ↦ (one_smul K _).symm
lemma thetaCommutator_mul_swap (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hx : m • x = 0) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m x y hx hy * thetaCommutator L hL hpar hconst m y x hy hx = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx; obtain ⟨Ψ, hΨ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hy
  refine eq_of_smul_translationLift_eq hL hΦ hΨ fun i ↦ ?_
  rw [mul_smul, ← thetaCommutator_spec L hL hpar hconst m hΨ hΦ, ← thetaCommutator_spec L hL hpar hconst m hΦ hΨ, one_smul]
lemma thetaCommutator_ne_zero (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hx : m • x = 0) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m x y hx hy ≠ 0 :=
  left_ne_zero_of_mul_eq_one (thetaCommutator_mul_swap L hL hpar hconst m x y hx hy)
lemma thetaCommutator_swap (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hx : m • x = 0) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m y x hy hx = (thetaCommutator L hL hpar hconst m x y hx hy)⁻¹ :=
  eq_inv_of_mul_eq_one_right (thetaCommutator_mul_swap L hL hpar hconst m x y hx hy)
lemma thetaCommutator_add_left {x₁ x₂ y : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx₁ : m • x₁ = 0)
    (hx₂ : m • x₂ = 0) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m (x₁ + x₂) y (by rw [smul_add, hx₁, hx₂, add_zero]) hy =
      thetaCommutator L hL hpar hconst m x₁ y hx₁ hy * thetaCommutator L hL hpar hconst m x₂ y hx₂ hy := by
  obtain ⟨Φ₁, hΦ₁⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx₁; obtain ⟨Φ₂, hΦ₂⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx₂
  obtain ⟨Ψ, hΨ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hy
  refine thetaCommutator_eq_of_coordSection L hL hpar hconst m (hΦ₁.mul hΦ₂) hΨ fun i ↦ ?_
  change Φ₁ (Φ₂ (Ψ _)) = _ • Ψ (Φ₁ (Φ₂ _))
  rw [thetaCommutator_spec L hL hpar hconst m hΦ₂ hΨ, map_smul, thetaCommutator_spec L hL hpar hconst m hΦ₁ hΨ, smul_smul, mul_comm]
lemma thetaCommutator_add_right {x y₁ y₂ : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx : m • x = 0)
    (hy₁ : m • y₁ = 0) (hy₂ : m • y₂ = 0) :
    thetaCommutator L hL hpar hconst m x (y₁ + y₂) hx (by rw [smul_add, hy₁, hy₂, add_zero]) =
      thetaCommutator L hL hpar hconst m x y₁ hx hy₁ * thetaCommutator L hL hpar hconst m x y₂ hx hy₂ := by
  rw [← inv_inj, ← thetaCommutator_swap, thetaCommutator_add_left L hL hpar hconst m hy₁ hy₂ hx,
    thetaCommutator_swap L hL hpar hconst m x y₁, thetaCommutator_swap L hL hpar hconst m x y₂, mul_inv, mul_comm]
lemma thetaCommutator_pow_eq_one (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A) (hx : m • x = 0) (hy : m • y = 0) :
    thetaCommutator L hL hpar hconst m x y hx hy ^ m = 1 := by
  have hnsmul (k : ℕ) : thetaCommutator L hL hpar hconst m (k • x) y (by rw [smul_comm, hx, smul_zero]) hy =
      thetaCommutator L hL hpar hconst m x y hx hy ^ k := by
    induction k with
    | zero => simpa using thetaCommutator_zero_left L hL hpar hconst m y hy
    | succ k ih => simpa [succ_nsmul, pow_succ, ih] using thetaCommutator_add_left L hL hpar hconst m (x₁ := k • x) (by rw [smul_comm, hx, smul_zero]) hx hy
  rw [← hnsmul m]; simpa [hx] using thetaCommutator_zero_left L hL hpar hconst m y hy
end ThetaCommutator

/-! ### 3. Base-change functoriality and Galois equivariance -/

section BaseChange
section FieldBaseChange
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
  {A : Over (Spec (.of K))} {A' : Over (Spec (.of K'))} [AddObj A] [AddObj A']

private lemma exists_pullSections_intertwine {f : A'.left ⟶ A.left} (hf : f ≫ A.hom = A'.hom ≫ specMap φ)
    {ι : Type} {L : LineBundle A.left ι} (hL : L.IsLinearSystem) (hconst' : HasConstFunctions A'.hom)
    {m : ℕ} {x : 𝟙_ (Over (Spec (.of K))) ⟶ A} {x' : 𝟙_ (Over (Spec (.of K'))) ⟶ A'}
    (htx : (translation x').left ≫ f = f ≫ (translation x).left) {Φ : Module.End K ((L.pow m).H0 K)}
    {Φ' : Module.End K' (((L.pull f).pow m).H0 K')} (hΦ : IsTranslationLift (L.pow m) x Φ)
    (hΦ' : IsTranslationLift ((L.pull f).pow m) x' Φ') :
    let P := pullSections φ hf (pull_pow L m f).symm
    ∃ α : K', α ≠ 0 ∧ ∀ s : (L.pow m).H0 K, P (Φ s) = α • Φ' (P s) := by
  intro P; have hP := isSectionLift_pullSections (L := L.pow m) φ hf (pull_pow L m f).symm
  have h1 := hP.comp hΦ; have h2 : IsSectionLift ((L.pull f).pow m) (L.pow m) (f ≫ (translation x).left) (Φ' ∘ P) := by
    simpa only [htx] using hΦ'.comp hP
  obtain ⟨α, hα⟩ := h1.exists_eq_smul hconst' h2; obtain ⟨α', hα'⟩ := h2.exists_eq_smul hconst' h1
  dsimp only [Function.comp_apply] at hα hα'; obtain ⟨j, hj⟩ := exists_coordSection_pow_ne_zero (hL.pull f) m
  let s₀ : (L.pow m).H0 K := coordSection (isLinearSystem_pow hL m) j
  have hne : Φ' (P s₀) ≠ 0 := by rw [map_ne_zero_iff Φ' hΦ'.injective, pullSections_coordSection]; exact hj
  exact ⟨α, right_ne_zero_of_mul_eq_one (smul_left_injective K' hne <| by dsimp only; rw [mul_smul, ← hα s₀, ← hα' s₀, one_smul]), hα⟩

/-- Base-change functoriality of `thetaCommutator` along `f : A' ⟶ A` over `φ : K →+* K'`. -/
lemma map_thetaCommutator_of_hom {f : A'.left ⟶ A.left} (hf : f ≫ A.hom = A'.hom ≫ specMap φ)
    {ι : Type} (L : LineBundle A.left ι) (hL : L.IsLinearSystem) (hpar : L.picClass.ParallelogramLaw)
    (hconst : HasConstFunctions A.hom) (hpar' : (L.pull f).picClass.ParallelogramLaw)
    (hconst' : HasConstFunctions A'.hom) (m : ℕ) {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx : m • x = 0)
    (hy : m • y = 0) {x' y' : 𝟙_ (Over (Spec (.of K'))) ⟶ A'} (hx' : m • x' = 0) (hy' : m • y' = 0)
    (htx : (translation x').left ≫ f = f ≫ (translation x).left)
    (hty : (translation y').left ≫ f = f ≫ (translation y).left) :
    φ (thetaCommutator L hL hpar hconst m x y hx hy) =
      thetaCommutator (L.pull f) (hL.pull f) hpar' hconst' m x' y' hx' hy' := by
  let P := pullSections φ hf (pull_pow L m f).symm
  obtain ⟨Φ, hΦ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hx; obtain ⟨Ψ, hΨ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hy
  obtain ⟨Φ', hΦ'⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar' hx'; obtain ⟨Ψ', hΨ'⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar' hy'
  obtain ⟨α, hα0, hα⟩ := exists_pullSections_intertwine φ hf hL hconst' htx hΦ hΦ'; obtain ⟨β, hβ0, hβ⟩ := exists_pullSections_intertwine φ hf hL hconst' hty hΨ hΨ'
  obtain ⟨j, hj⟩ := exists_coordSection_pow_ne_zero (hL.pull f) m; let s₀ : (L.pow m).H0 K := coordSection (isLinearSystem_pow hL m) j
  have hne : Ψ' (Φ' (P s₀)) ≠ 0 := by rw [map_ne_zero_iff Ψ' hΨ'.injective, map_ne_zero_iff Φ' hΦ'.injective, pullSections_coordSection]; exact hj
  have h1 : P (Φ (Ψ s₀)) = (φ (thetaCommutator L hL hpar hconst m x y hx hy) * β * α) • Ψ' (Φ' (P s₀)) := by
    rw [thetaCommutator_spec L hL hpar hconst m (hx := hx) (hy := hy) hΦ hΨ s₀, map_smulₛₗ, hβ, hα, map_smul, smul_smul, smul_smul, mul_assoc]
  have h2 : P (Φ (Ψ s₀)) = (α * β * thetaCommutator (L.pull f) (hL.pull f) hpar' hconst' m x' y' hx' hy') • Ψ' (Φ' (P s₀)) := by
    rw [hα, hβ, map_smul, thetaCommutator_spec (L.pull f) (hL.pull f) hpar' hconst' m (hx := hx') (hy := hy') hΦ' hΨ', smul_smul, smul_smul, mul_assoc]
  exact mul_left_cancel₀ (mul_ne_zero hα0 hβ0) (by linear_combination smul_left_injective K' hne (h1.symm.trans h2))

lemma eq_pullSection_of_comp {S S' : Scheme} {b : S' ⟶ S} {O : Type} [CommRing O] {A : Over S}
    {A' : Over S'} [AddObj A] [AddObj A'] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map b).obj A' ⟶ A} (hbc : IsGroupBaseChange (R := O) b p) {x : 𝟙_ (Over S) ⟶ A}
    {x' : 𝟙_ (Over S') ⟶ A'} (hx : x'.left ≫ p.left = b ≫ x.left) : x' = hbc.pullSection x :=
  OverMorphism.ext <| hbc.isPullback.hom_ext (hx.trans (hbc.pullSection_comp x).symm)
    ((Over.w x').trans (Over.w (hbc.pullSection x)).symm)

/-- Base-change functoriality of `thetaCommutator` along an `IsGroupBaseChange` over `φ : K →+* K'`. -/
lemma map_thetaCommutator_of_baseChange {O : Type} [CommRing O] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map (specMap φ)).obj A' ⟶ A} (hbc : IsGroupBaseChange (R := O) (specMap φ) p)
    {ι : Type} (L : LineBundle A.left ι) (hL : L.IsLinearSystem) (hpar : L.picClass.ParallelogramLaw)
    (hconst : HasConstFunctions A.hom) (hconst' : HasConstFunctions A'.hom) (m : ℕ)
    {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx : m • x = 0) (hy : m • y = 0)
    {x' y' : 𝟙_ (Over (Spec (.of K'))) ⟶ A'} (hx' : m • x' = 0) (hy' : m • y' = 0)
    (hlift_x : x'.left ≫ p.left = specMap φ ≫ x.left) (hlift_y : y'.left ≫ p.left = specMap φ ≫ y.left) :
    φ (thetaCommutator L hL hpar hconst m x y hx hy) =
      thetaCommutator (L.pull (Y := A'.left) p.left) (hL.pull (Y := A'.left) p.left)
        (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar) hconst' m x' y' hx' hy' :=
  map_thetaCommutator_of_hom φ (Over.w p) L hL hpar hconst
    (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar) hconst' m hx hy hx' hy'
    (eq_pullSection_of_comp hbc hlift_x ▸ hbc.translation_comp x)
    (eq_pullSection_of_comp hbc hlift_y ▸ hbc.translation_comp y)
end FieldBaseChange

section Galois
variable {k K : Type} [Field k] [Field K] [Algebra k K] {O : Type} [CommRing O]
  {A₀ : Over (Spec (.of k))} {A : Over (Spec (.of K))} [AddObj A₀] [AddObj A]
  [ModuleObj O A₀] [ModuleObj O A] {p : (Over.map (specMap (algebraMap k K))).obj A ⟶ A₀}
  (hbc : IsGroupBaseChange (R := O) (specMap (algebraMap k K)) p)

private lemma specMap_algEquiv_comp (σ : K ≃ₐ[k] K) :
    specMap σ.toRingHom ≫ specMap (algebraMap k K) = specMap (algebraMap k K) := by
  rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) σ.toAlgHom.comp_algebraMap

/-- Induced semilinear automorphism `(Over.map (specMap σ)).obj A ⟶ A` fixing `p : A ⟶ A₀`. -/
def galoisBaseChangeMap (σ : K ≃ₐ[k] K) : (Over.map (specMap σ.toRingHom)).obj A ⟶ A :=
  Over.homMk (hbc.isPullback.lift p.left (A.hom ≫ specMap σ.toRingHom)
    (by rw [Category.assoc, specMap_algEquiv_comp, Over.w p]; rfl)) (hbc.isPullback.lift_snd _ _ _)
lemma galoisBaseChangeMap_comp_left (σ : K ≃ₐ[k] K) :
    (galoisBaseChangeMap hbc σ).left ≫ p.left = p.left := hbc.isPullback.lift_fst _ _ _
lemma isGroupBaseChange_galoisBaseChangeMap (σ : K ≃ₐ[k] K) :
    IsGroupBaseChange (R := O) (specMap σ.toRingHom) (galoisBaseChangeMap hbc σ) where
  isPullback := IsPullback.of_right
    (by simpa only [galoisBaseChangeMap_comp_left, specMap_algEquiv_comp] using hbc.isPullback)
    (Over.w (galoisBaseChangeMap hbc σ)) hbc.isPullback
  linear {U} := by
    let b := specMap (algebraMap k K); let s := specMap σ.toRingHom
    let eU : (Over.map b).obj ((Over.map s).obj U) ⟶ (Over.map b).obj U := Over.homMk (𝟙 U.left)
      (by change 𝟙 U.left ≫ U.hom ≫ b = (U.hom ≫ s) ≫ b; rw [Category.id_comp, Category.assoc, specMap_algEquiv_comp])
    have hpt (u : U ⟶ A) : hbc.pointEquiv ((Over.map s).map u ≫ galoisBaseChangeMap hbc σ) = eU ≫ hbc.pointEquiv u :=
      OverMorphism.ext (by simp [eU, IsGroupBaseChange.pointEquiv_apply, galoisBaseChangeMap_comp_left])
    exact ⟨fun u v ↦ hbc.pointEquiv.injective (by rw [map_add, hpt, hpt, hpt, map_add, comp_add]),
      fun c u ↦ hbc.pointEquiv.injective (by rw [map_smul, hpt, hpt, map_smul, ModuleObj.comp_smul])⟩

/-- The `O`-linear Galois action of `σ : K ≃ₐ[k] K` on `K`-points of `A`. -/
def galoisPointAct (σ : K ≃ₐ[k] K) :
    (𝟙_ (Over (Spec (.of K))) ⟶ A) →ₗ[O] (𝟙_ (Over (Spec (.of K))) ⟶ A) :=
  (isGroupBaseChange_galoisBaseChangeMap hbc σ).pullSection
lemma galoisPointAct_comp_left (σ : K ≃ₐ[k] K) (x : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    (galoisPointAct hbc σ x).left ≫ p.left = specMap σ.toRingHom ≫ x.left ≫ p.left := by
  unfold galoisPointAct; conv_lhs => rw [← galoisBaseChangeMap_comp_left hbc σ]
  rw [← Category.assoc, (isGroupBaseChange_galoisBaseChangeMap hbc σ).pullSection_comp, Category.assoc]
lemma galoisPointAct_eq_of_comp (σ : K ≃ₐ[k] K) {x x' : 𝟙_ (Over (Spec (.of K))) ⟶ A}
    (h : x'.left ≫ p.left = specMap σ.toRingHom ≫ x.left ≫ p.left) : x' = galoisPointAct hbc σ x :=
  OverMorphism.ext <| hbc.isPullback.hom_ext (h.trans (galoisPointAct_comp_left hbc σ x).symm)
    ((Over.w x').trans (Over.w (galoisPointAct hbc σ x)).symm)
lemma galoisPointAct_one (x : 𝟙_ (Over (Spec (.of K))) ⟶ A) : galoisPointAct hbc 1 x = x :=
  (galoisPointAct_eq_of_comp hbc 1 (by rw [show specMap (1 : K ≃ₐ[k] K).toRingHom = 𝟙 _ from Spec.map_id _, Category.id_comp])).symm
lemma galoisPointAct_mul (σ₁ σ₂ : K ≃ₐ[k] K) (x : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    galoisPointAct hbc (σ₁ * σ₂) x = galoisPointAct hbc σ₁ (galoisPointAct hbc σ₂ x) :=
  (galoisPointAct_eq_of_comp hbc (σ₁ * σ₂) (by
    rw [galoisPointAct_comp_left, galoisPointAct_comp_left, ← Category.assoc,
      show specMap σ₁.toRingHom ≫ specMap σ₂.toRingHom = specMap (σ₁ * σ₂).toRingHom by
        rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl])).symm

/-- Galois equivariance of `thetaCommutator` for a line bundle `L₀` descended to `k`. -/
lemma map_thetaCommutator_galois {ι : Type} (L₀ : LineBundle A₀.left ι) (hL₀ : L₀.IsLinearSystem)
    (hpar₀ : L₀.picClass.ParallelogramLaw) (hconst : HasConstFunctions A.hom) (m : ℕ) (σ : K ≃ₐ[k] K)
    {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx : m • x = 0) (hy : m • y = 0) :
    σ (thetaCommutator (L₀.pull (Y := A.left) p.left) (hL₀.pull (Y := A.left) p.left)
        (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar₀) hconst m x y hx hy) =
      thetaCommutator (L₀.pull (Y := A.left) p.left) (hL₀.pull (Y := A.left) p.left)
        (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar₀) hconst m
        (galoisPointAct hbc σ x) (galoisPointAct hbc σ y)
        (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hy, map_zero]) := by
  have hL_pull : (L₀.pull (Y := A.left) p.left).pull (Y := A.left) (galoisBaseChangeMap hbc σ).left =
      L₀.pull (Y := A.left) p.left := by rw [← pull_comp, galoisBaseChangeMap_comp_left]
  let hbc_σ := isGroupBaseChange_galoisBaseChangeMap hbc σ
  have hbase := map_thetaCommutator_of_baseChange σ.toRingHom hbc_σ (L₀.pull (Y := A.left) p.left)
    (hL₀.pull (Y := A.left) p.left) (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar₀) hconst hconst m
    hx hy (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hy, map_zero])
    (hbc_σ.pullSection_comp x) (hbc_σ.pullSection_comp y)
  simp only [hL_pull] at hbase; exact hbase
end Galois
end BaseChange

/-! ### 4. Complex comparison with the Riemann phase -/

section ComplexComparison
/-- A complex abelian scheme with a uniformisation has constant global functions on fibres. -/
lemma hasConstFunctions_of_uniformisation {A : Over (Spec (.of ℂ))} [IsAbelianScheme A]
    {V : Type} [FinComplexSpace V] (u : Uniformisation A V) : HasConstFunctions A.hom := by
  intro f R x y hxy
  let g : V → ℂ := fun z ↦ PointFn.ofSection f (.of ℂ) (atGeneric u.expMap z)
  let B₀ : ThetaTori.LatticeForm u.lattice := 0
  have hB₀ : IsAppellHumbert B₀ 1 := ⟨fun _ _ ↦ by simp [B₀], fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp [B₀]⟩
  have hg_mem : g ∈ B₀.thetaSpace 1 :=
    ⟨fun z ↦ (u.holomorphicAt z (PointFn.isRegularOn_ofSection f) landsIn_top).2.differentiableAt,
      fun l hl z ↦ by
        have hper : g (z + l) = g z := congrArg (PointFn.ofSection f (.of ℂ)) (u.atGeneric_add_of_mem l hl z)
        simpa [B₀] using hper⟩
  have hg_const (z : V) : g z = g 0 := by simpa [B₀] using hB₀.apply_smul_of_nonpos hg_mem z (by simp [B₀]) 1
  let cfn : PointFn A.left := fun B t ↦ (Spec.preimage (t ≫ A.hom)).hom (g 0)
  have hcfn_reg : cfn.IsRegularOn ⊤ := fun _ _ ψ t _ ↦ by
    have hpre : Spec.preimage ((Spec.map ψ ≫ t) ≫ A.hom) = Spec.preimage (t ≫ A.hom) ≫ ψ :=
      Spec.map_inj.mp (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc])
    change (Spec.preimage ((Spec.map ψ ≫ t) ≫ A.hom)).hom (g 0) = _; rw [hpre]; rfl
  have heq (B : CommRingCat) (t : Spec B ⟶ A.left) : PointFn.ofSection f B t = cfn B t :=
    (isSeparatingFamily_atGeneric_of_surjective u.surjective).pointFn_ext (PointFn.isRegularOn_ofSection f)
      hcfn_reg (fun z _ ↦ by simpa [cfn, show atGeneric u.expMap z ≫ A.hom = 𝟙 _ from Over.w (u.expMap z), g] using hg_const z) B t landsIn_top
  rw [heq R x, heq R y]; simp [cfn, hxy]

/-- Over `ℂ`, `thetaCommutator` for a bundle with theta coordinates equals `(m • B).riemannPhase`. -/
lemma thetaCommutator_eq_riemannPhase {A : Over (Spec (.of ℂ))} [IsAbelianScheme A] {ι V : Type}
    [FinComplexSpace V] (u : Uniformisation A V) {L : LineBundle A.left ι}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (hθ : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ) (hpar : L.picClass.ParallelogramLaw)
    (m : ℕ) {a b : V} (ha : m • u.expMap a = 0) (hb : m • u.expMap b = 0) :
    thetaCommutator L hθ.isLinearSystem hpar (hasConstFunctions_of_uniformisation u) m
        (u.expMap a) (u.expMap b) ha hb = (m • B).riemannPhase a b := by
  obtain ⟨Φ, hΦ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar ha; obtain ⟨Ψ, hΨ⟩ := exists_isTranslationLift_pow_of_nsmul_eq_zero hpar hb
  simpa using (lift_commutator_iff_weil_pairing u hθ hΦ hΨ).mp fun l i ↦
    thetaCommutator_spec L hθ.isLinearSystem hpar (hasConstFunctions_of_uniformisation u) m hΦ hΨ (coordSection l i)

/-- Complex comparison: for `ιℂ : K →+* ℂ` and a uniformisation `u` of `A_ℂ` with theta coordinates
for `L.pull p.left`, `ιℂ (thetaCommutator ... x y) = (m • B).riemannPhase a b`. -/
lemma map_thetaCommutator_eq_riemannPhase {K : Type} [Field K] (ιℂ : K →+* ℂ) {O : Type} [CommRing O]
    {A : Over (Spec (.of K))} {A_ℂ : Over (Spec (.of ℂ))} [AddObj A] [IsAbelianScheme A_ℂ]
    [ModuleObj O A] [ModuleObj O A_ℂ] {p : (Over.map (specMap ιℂ)).obj A_ℂ ⟶ A}
    (hbc : IsGroupBaseChange (R := O) (specMap ιℂ) p) {ι V : Type} [FinComplexSpace V]
    (u : Uniformisation A_ℂ V) (L : LineBundle A.left ι) (hL : L.IsLinearSystem)
    (hpar : L.picClass.ParallelogramLaw) (hconst : HasConstFunctions A.hom)
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (hθ : HasThetaCoords u.lattice (atGeneric u.expMap) (L.pull (Y := A_ℂ.left) p.left) B χ θ)
    (m : ℕ) {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A} (hx : m • x = 0) (hy : m • y = 0) {a b : V}
    (hax : (u.expMap a).left ≫ p.left = specMap ιℂ ≫ x.left)
    (hby : (u.expMap b).left ≫ p.left = specMap ιℂ ≫ y.left) :
    ιℂ (thetaCommutator L hL hpar hconst m x y hx hy) = (m • B).riemannPhase a b := by
  have ha : m • u.expMap a = 0 := by rw [eq_pullSection_of_comp hbc hax, ← map_nsmul, hx, map_zero]
  have hb : m • u.expMap b = 0 := by rw [eq_pullSection_of_comp hbc hby, ← map_nsmul, hy, map_zero]
  rw [map_thetaCommutator_of_baseChange ιℂ hbc L hL hpar hconst (hasConstFunctions_of_uniformisation u) m hx hy ha hb hax hby]
  exact thetaCommutator_eq_riemannPhase u hθ (parallelogramLaw_pull_of_isGroupBaseChange hbc hpar) m ha hb
end ComplexComparison

end Lib.NumberTheory.SemistableReduction
