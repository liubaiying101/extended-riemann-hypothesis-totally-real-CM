module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeShift
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Auxiliary Infrastructure for Case 1 of Brion's Lemma 4.3.1 (`NewtonSlopeCase1Aux`) -/
public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open scoped Classical TensorProduct CategoryTheory.MonObj
namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
section AGmAndTaylor
/-- Coordinate ring `K[X, X⁻¹]` of `𝔾_m` over `K`. -/
abbrev A_Gm (K : Type) [Field K] : Type := Localization.Away (Polynomial.X : Polynomial K)
instance (K : Type) [Field K] : IsDomain (A_Gm K) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (Polynomial.X : Polynomial K)) fun _ ⟨n, hn⟩ ↦
    hn ▸ mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
/-- The canonical coordinate unit `X ∈ (A_Gm K)ˣ`. -/
@[expose] def uX (K : Type) [Field K] : (A_Gm K)ˣ :=
  (IsLocalization.map_units (A_Gm K) (⟨Polynomial.X, Submonoid.mem_powers _⟩ : Submonoid.powers (Polynomial.X : Polynomial K))).unit
@[simp] lemma uX_val (K : Type) [Field K] : (uX K : A_Gm K) = algebraMap (Polynomial K) (A_Gm K) Polynomial.X := IsUnit.unit_spec _
/-- Evaluation `A_Gm K →ₐ[K] E` sending `X ↦ c` for a unit `c : Eˣ`. -/
@[expose] def evUnit {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) : A_Gm K →ₐ[K] E :=
  IsLocalization.Away.liftAlgHom (S := A_Gm K) (Polynomial.X : Polynomial K) (f := Polynomial.aeval (c : E)) (by simp [c.isUnit])
@[simp] lemma evUnit_uX {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) : evUnit c (uX K : A_Gm K) = (c : E) := by
  change IsLocalization.Away.liftAlgHom (S := A_Gm K) Polynomial.X _ (algebraMap (Polynomial K) (A_Gm K) Polynomial.X) = _
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq (S := A_Gm K)]; simp
lemma evUnit_uX_zpow {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) (n : ℤ) :
    evUnit c ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) = ((c ^ n : Eˣ) : E) := by
  have hu : Units.map (evUnit c).toMonoidHom (uX K) = c := Units.ext (evUnit_uX c)
  change ((Units.map (evUnit c).toMonoidHom (uX K ^ n) : Eˣ) : E) = _; rw [map_zpow, hu]
/-- Evaluation `A_Gm K →ₐ[K] K` at `λ : Kˣ`. -/
abbrev evLam {K : Type} [Field K] (lam : Kˣ) : A_Gm K →ₐ[K] K := evUnit lam
/-- Unit `1 + a ∈ (PowerSeries K)ˣ`. -/
@[expose] def u1X (K : Type) [Field K] : (PowerSeries K)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (1 + PowerSeries.X : PowerSeries K).constantCoeff)).unit
lemma u1X_val (K : Type) [Field K] : (u1X K : PowerSeries K) = 1 + PowerSeries.X := IsUnit.unit_spec _
/-- Taylor expansion `A_Gm K →ₐ[K] PowerSeries K` sending `X ↦ 1 + a`. -/
abbrev taylorOne (K : Type) [Field K] : A_Gm K →ₐ[K] PowerSeries K := evUnit (u1X K)
lemma taylorOne_injective (K : Type) [Field K] : Function.Injective (taylorOne K) := by
  have hpoly : Function.Injective (Polynomial.aeval (u1X K : PowerSeries K) : Polynomial K →ₐ[K] PowerSeries K) := by
    let τ : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.X + 1)
    let τinv : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.X - 1)
    have hτ : τinv.comp τ = AlgHom.id K (Polynomial K) := Polynomial.algHom_ext (by simp [τ, τinv])
    have hcoe : (Polynomial.aeval (u1X K : PowerSeries K) : Polynomial K →ₐ[K] PowerSeries K) =
        (Polynomial.coeToPowerSeries.algHom K).comp τ := Polynomial.algHom_ext (by simp [τ, u1X_val, add_comm])
    intro p q hpq; rw [hcoe] at hpq
    have hpq' : τ p = τ q := by ext n; simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpq
    exact (AlgHom.congr_fun hτ p).symm.trans ((congrArg τinv hpq').trans (AlgHom.congr_fun hτ q))
  rw [injective_iff_map_eq_zero]; intro z hz
  have hsurj := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) z
  have hps := congrArg (taylorOne K) hsurj.choose_spec
  rw [map_mul, hz, zero_mul] at hps
  have hp : hsurj.choose.1 = 0 := hpoly <| by
    rw [map_zero]
    calc (Polynomial.aeval (u1X K : PowerSeries K) hsurj.choose.1 : PowerSeries K)
        = taylorOne K (algebraMap (Polynomial K) (A_Gm K) hsurj.choose.1) := by
          change (Polynomial.aeval (u1X K : PowerSeries K)).toRingHom hsurj.choose.1 =
            IsLocalization.Away.liftAlgHom (S := A_Gm K) Polynomial.X _ (algebraMap _ _ hsurj.choose.1)
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq (S := A_Gm K)]
      _ = 0 := hps.symm
  have h0 := hsurj.choose_spec; rw [hp, map_zero] at h0
  exact (IsLocalization.map_units (A_Gm K) hsurj.choose.2).mul_left_eq_zero.mp h0
private lemma u1X_zpow_eq_binomialSeries (K : Type) [Field K] (β : ℤ) :
    ((u1X K ^ β : (PowerSeries K)ˣ) : PowerSeries K) = PowerSeries.binomialSeries K β := by
  have hnat (d : ℕ) : ((u1X K ^ d : (PowerSeries K)ˣ) : PowerSeries K) = PowerSeries.binomialSeries K (d : ℤ) := by
    rw [Units.val_pow_eq_pow_val, u1X_val]; exact (PowerSeries.binomialSeries_nat d).symm
  rcases β with d | d
  · simpa using hnat d
  · rw [Int.negSucc_eq, zpow_neg]
    have hprod := PowerSeries.binomialSeries_add (A := K) (-((d : ℤ) + 1)) ((d : ℤ) + 1)
    rw [neg_add_cancel, PowerSeries.binomialSeries_zero,
      show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega, ← hnat (d + 1), ← zpow_natCast] at hprod
    have hm := congrArg (· * (((u1X K ^ ((d + 1 : ℕ) : ℤ))⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)) hprod
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] at hm
    rw [show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by omega]; exact hm
end AGmAndTaylor
section ScaleGenericAndCompare
private lemma hahn_coeff_mul_Icc_ring {R : Type*} [CommRing R] {f g : LaurentSeries R} {A B : ℤ}
    (hf : ∀ i < A, f.coeff i = 0) (hg : ∀ j < B, g.coeff j = 0) (n : ℤ) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc A (n - B), f.coeff i * g.coeff (n - i) := by
  rw [HahnSeries.coeff_mul, ← Finset.sum_image (f := fun ij ↦ f.coeff ij.1 * g.coeff ij.2) (g := fun i ↦ (i, n - i))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  refine Finset.sum_subset (fun ij hij ↦ ?_) fun ij hmem hnot ↦ ?_
  · obtain ⟨h1, h2, _⟩ := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_image.mpr ⟨ij.1, Finset.mem_Icc.mpr ⟨not_lt.mp fun h ↦ h1 (hf _ h),
      by have := not_lt.mp fun h ↦ h2 (hg _ h); omega⟩, Prod.ext rfl (by omega)⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, add_sub_cancel, and_true, not_and_or, not_not] at hnot
    rcases hnot with h | h <;> simp [h]
/-- Pushforward of Laurent series along a `K`-algebra hom `φ : A →ₐ[K] B`. -/
@[expose] def mapLaurentSeries {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) : LaurentSeries A →ₐ[K] LaurentSeries B where
  toFun f := ⟨fun n ↦ φ (f.coeff n), f.isPWO_support'.mono fun _ hn h ↦ hn (by simp [h])⟩
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' f g := by
    ext n
    rw [hahn_coeff_mul_Icc_ring (A := f.order) (B := g.order)
      (fun _ h ↦ by change φ (f.coeff _) = 0; rw [HahnSeries.coeff_eq_zero_of_lt_order h, map_zero])
      (fun _ h ↦ by change φ (g.coeff _) = 0; rw [HahnSeries.coeff_eq_zero_of_lt_order h, map_zero]) n]
    change φ ((f * g).coeff n) = _
    rw [hahn_coeff_mul_Icc_ring (A := f.order) (B := g.order)
      (fun _ h ↦ HahnSeries.coeff_eq_zero_of_lt_order h) (fun _ h ↦ HahnSeries.coeff_eq_zero_of_lt_order h) n, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul φ _ _
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
  commutes' c := by
    ext n; change φ ((algebraMap K (HahnSeries ℤ A) c).coeff n) = (algebraMap K (HahnSeries ℤ B) c).coeff n
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single]; by_cases hn : n = 0 <;> simp [hn]
@[simp] lemma mapLaurentSeries_coeff {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (f : LaurentSeries A) (n : ℤ) : (mapLaurentSeries φ f).coeff n = φ (f.coeff n) := rfl
/-- Generic scaling `t ↦ X * t` as `LaurentSeries K →ₐ[K] LaurentSeries (A_Gm K)`. -/
@[expose] def scaleGeneric (K : Type) [Field K] : LaurentSeries K →ₐ[K] LaurentSeries (A_Gm K) where
  toFun f := ⟨fun n ↦ ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) (f.coeff n),
    f.isPWO_support'.mono fun _ hn h ↦ hn (by simp [h])⟩
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' f g := by
    ext n
    rw [hahn_coeff_mul_Icc_ring (A := f.order) (B := g.order)
      (fun _ h ↦ by change ((uX K ^ _ : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) (f.coeff _) = 0; rw [HahnSeries.coeff_eq_zero_of_lt_order h, map_zero, mul_zero])
      (fun _ h ↦ by change ((uX K ^ _ : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) (g.coeff _) = 0; rw [HahnSeries.coeff_eq_zero_of_lt_order h, map_zero, mul_zero]) n]
    change ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) ((f * g).coeff n) = _
    rw [hahn_coeff_mul_Icc_ring (A := f.order) (B := g.order)
      (fun _ h ↦ HahnSeries.coeff_eq_zero_of_lt_order h) (fun _ h ↦ HahnSeries.coeff_eq_zero_of_lt_order h) n, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) (f.coeff i * g.coeff (n - i)) = _
    rw [show n = i + (n - i) from (add_sub_cancel i n).symm, zpow_add, Units.val_mul, map_mul, add_sub_cancel]; ring
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]
  commutes' c := by
    ext n; change ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) ((algebraMap K (HahnSeries ℤ K) c).coeff n) =
      (algebraMap K (HahnSeries ℤ (A_Gm K)) c).coeff n
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single]; by_cases hn : n = 0 <;> simp [hn]
@[simp] lemma scaleGeneric_coeff (K : Type) [Field K] (f : LaurentSeries K) (n : ℤ) :
    (scaleGeneric K f).coeff n = ((uX K ^ n : (A_Gm K)ˣ) : A_Gm K) * algebraMap K (A_Gm K) (f.coeff n) := rfl
/-- Rescaling `t ↦ c * t` as `LaurentSeries K →ₐ[K] LaurentSeries E` for `c : Eˣ`. -/
@[expose] def scaleLaurentE {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) : LaurentSeries K →ₐ[K] LaurentSeries E :=
  (mapLaurentSeries (evUnit c)).comp (scaleGeneric K)
@[simp] lemma scaleLaurentE_coeff {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) (f : LaurentSeries K) (n : ℤ) :
    (scaleLaurentE c f).coeff n = ((c ^ n : Eˣ) : E) * algebraMap K E (f.coeff n) := by simp [scaleLaurentE, evUnit_uX_zpow]
lemma scaleLaurentE_eq_scaleLaurentSeries {K : Type} [Field K] (lam : Kˣ) :
    scaleLaurentE (K := K) (E := K) lam = scaleLaurentSeries lam := by ext f n; simp
/-- Compatibility between `w : LaurentSeries (A_Gm K)` and `v : BivBounded K` via `taylorOne`. -/
def BivGmCompat {K : Type} [Field K] (w : LaurentSeries (A_Gm K)) (v : BivBounded K) : Prop :=
  ∀ β : ℤ, taylorOne K (w.coeff β) = PowerSeries.mk fun α : ℕ ↦ (v.1.coeff α).coeff β
lemma BivGmCompat.add {K : Type} [Field K] {w₁ w₂ : LaurentSeries (A_Gm K)} {v₁ v₂ : BivBounded K}
    (h₁ : BivGmCompat w₁ v₁) (h₂ : BivGmCompat w₂ v₂) : BivGmCompat (w₁ + w₂) (v₁ + v₂) := fun β ↦ by
  ext α; simp only [HahnSeries.coeff_add, map_add, Subalgebra.coe_add, PowerSeries.coeff_mk]
  have e₁ := congrArg (PowerSeries.coeff α) (h₁ β); have e₂ := congrArg (PowerSeries.coeff α) (h₂ β)
  simp only [PowerSeries.coeff_mk] at e₁ e₂; rw [e₁, e₂]
lemma BivGmCompat.mul {K : Type} [Field K] {w₁ w₂ : LaurentSeries (A_Gm K)} {v₁ v₂ : BivBounded K}
    (h₁ : BivGmCompat w₁ v₁) (h₂ : BivGmCompat w₂ v₂) : BivGmCompat (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨B₁, hB₁⟩ := v₁.2; obtain ⟨B₂, hB₂⟩ := v₂.2
  let A := min w₁.order B₁; let B := min w₂.order B₂
  intro β; ext α
  rw [hahn_coeff_mul_Icc_ring (A := A) (B := B)
    (fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi (min_le_left _ _)))
    (fun j hj ↦ HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj (min_le_left _ _))) β,
    map_sum, map_sum]
  simp only [PowerSeries.coeff_mk, Subalgebra.coe_mul, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have hRHS : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal α,
      (v₁.1.coeff ab.1 * v₂.1.coeff ab.2).coeff β =
        ∑ i ∈ Finset.Icc A (β - B), (v₁.1.coeff ab.1).coeff i * (v₂.1.coeff ab.2).coeff (β - i) := fun ab _ ↦
    hahn_coeff_mul_Icc_ring (A := A) (B := B)
      (fun i hi ↦ hB₁ ab.1 i (lt_of_lt_of_le hi (min_le_right _ _)))
      (fun j hj ↦ hB₂ ab.2 j (lt_of_lt_of_le hj (min_le_right _ _))) β
  rw [Finset.sum_congr rfl hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have e₁ := congrArg (PowerSeries.coeff ab.1) (h₁ i); have e₂ := congrArg (PowerSeries.coeff ab.2) (h₂ (β - i))
  simp only [PowerSeries.coeff_mk] at e₁ e₂; rw [e₁, e₂]
lemma bivGmCompat_scaleGeneric {K : Type} [Field K] (x : LaurentSeries K) :
    BivGmCompat (scaleGeneric K x) (laurentShiftBounded K x) := fun β ↦ by
  ext α
  rw [scaleGeneric_coeff, map_mul, evUnit_uX_zpow, u1X_zpow_eq_binomialSeries,
    show taylorOne K (algebraMap K (A_Gm K) (x.coeff β)) = PowerSeries.C (x.coeff β) from by simp,
    PowerSeries.coeff_mul_C, PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one, PowerSeries.coeff_mk]
  change ((Ring.choose β α : ℤ) : K) * x.coeff β = ((laurentShift K x).coeff α).coeff β
  rw [laurentShift_coeff]
lemma bivGmCompat_C {K : Type} [Field K] (y : LaurentSeries K) :
    BivGmCompat (mapLaurentSeries (Algebra.ofId K (A_Gm K)) y) (laurentCBounded K y) := fun β ↦ by
  ext α; rw [mapLaurentSeries_coeff, PowerSeries.coeff_mk]
  change (taylorOne K (algebraMap K (A_Gm K) (y.coeff β))).coeff α = ((laurentCBounded K y).1.coeff α).coeff β
  simp only [AlgHom.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    laurentCBounded, PowerSeries.coeff_C]
  rcases α with _ | α <;> simp
lemma bivGmCompat_coeff_eq_zero_iff {K : Type} [Field K] {w : LaurentSeries (A_Gm K)} {v : BivBounded K}
    (h : BivGmCompat w v) (β : ℤ) : w.coeff β = 0 ↔ ∀ α : ℕ, (v.1.coeff α).coeff β = 0 := by
  rw [← (taylorOne_injective K).eq_iff, map_zero, h β]
  exact ⟨fun hp α ↦ by simpa using congrArg (PowerSeries.coeff α) hp, fun hp ↦ by ext α; simp [hp α]⟩
/-- Tensor-product universal algebra hom avoiding `HahnSeries` scalar-tower synthesis depth issues. -/
@[expose] def tensorLiftAlgHom {K R C : Type} [Field K] [CommRing R] [CommRing C] [Algebra K R] [Algebra K C]
    (f g : R →ₐ[K] C) (hcomm : ∀ a b, Commute (f a) (g b)) : R ⊗[K] R →ₐ[K] C :=
  let B : R →ₗ[K] R →ₗ[K] C := LinearMap.mk₂ K (fun a b ↦ f a * g b)
    (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun c a b ↦ by simp [map_smul f])
    (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun c a b ↦ by simp [map_smul g])
  AlgHom.ofLinearMap (TensorProduct.lift B) (by simp [Algebra.TensorProduct.one_def, B]) fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Algebra.TensorProduct.tmul_mul_tmul, map_mul, B]
        rw [mul_assoc (f a₁), ← mul_assoc (f a₂), (hcomm a₂ b₁).eq, mul_assoc (g b₁), ← mul_assoc (f a₁), ← mul_assoc]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
@[simp] lemma tensorLiftAlgHom_tmul {K R C : Type} [Field K] [CommRing R] [CommRing C] [Algebra K R] [Algebra K C]
    (f g : R →ₐ[K] C) (hcomm : ∀ a b, Commute (f a) (g b)) (a b : R) : tensorLiftAlgHom f g hcomm (a ⊗ₜ[K] b) = f a * g b := rfl
/-- Pair map into `BivBounded K` on `R_V ⊗[K] R_V`. -/
@[expose] def bivPair {K R_V : Type} [Field K] [CommRing R_V] [Algebra K R_V]
    (γ_V : R_V →ₐ[K] LaurentSeries K) : R_V ⊗[K] R_V →ₐ[K] BivBounded K :=
  Algebra.TensorProduct.lift ((laurentShiftBounded K).comp γ_V) ((laurentCBounded K).comp γ_V) (fun _ _ ↦ Commute.all _ _)
/-- Generic-`𝔾_m` pair map into `LaurentSeries (A_Gm K)` on `R_V ⊗[K] R_V`. -/
@[expose] def gmPair {K R_V : Type} [Field K] [CommRing R_V] [Algebra K R_V]
    (γ_V : R_V →ₐ[K] LaurentSeries K) : R_V ⊗[K] R_V →ₐ[K] LaurentSeries (A_Gm K) :=
  tensorLiftAlgHom ((scaleGeneric K).comp γ_V) ((mapLaurentSeries (Algebra.ofId K (A_Gm K))).comp γ_V) (fun _ _ ↦ Commute.all _ _)
lemma bivGmCompat_pair {K R_V : Type} [Field K] [CommRing R_V] [Algebra K R_V]
    (γ_V : R_V →ₐ[K] LaurentSeries K) (z : R_V ⊗[K] R_V) : BivGmCompat (gmPair γ_V z) (bivPair γ_V z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [gmPair, bivPair, tensorLiftAlgHom_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
    exact (bivGmCompat_scaleGeneric (γ_V a)).mul (bivGmCompat_C (γ_V b))
  | add z₁ z₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
theorem mapLaurentSeries_evUnit_gmPair {K E R_V : Type} [Field K] [CommRing E] [Algebra K E]
    [CommRing R_V] [Algebra K R_V] (c : Eˣ) (γ_V : R_V →ₐ[K] LaurentSeries K) (z : R_V ⊗[K] R_V) :
    mapLaurentSeries (evUnit c) (gmPair γ_V z) =
      tensorLiftAlgHom ((scaleLaurentE (K := K) c).comp γ_V)
        ((mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V) (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [gmPair, tensorLiftAlgHom_tmul, AlgHom.comp_apply, map_mul, scaleLaurentE]
    rw [show (mapLaurentSeries (evUnit c)) ((mapLaurentSeries (Algebra.ofId K (A_Gm K))) (γ_V b)) =
      (mapLaurentSeries (IsScalarTower.toAlgHom K K E)) (γ_V b) from by ext n; simp]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
end ScaleGenericAndCompare
section GmChartBasic
private lemma ulift_mul_inv_one (a : ℤ) :
    (ULift.up (Multiplicative.ofAdd a) : TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup) *
      ULift.up (Multiplicative.ofAdd (-a)) = 1 :=
  ULift.ext (by change Multiplicative.ofAdd a * Multiplicative.ofAdd (-a) = 1; rw [← ofAdd_add, add_neg_cancel, ofAdd_zero])
@[expose] def gmAlgebraEquiv (K : Type) [Field K] :
    MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup ≃ₐ[K] A_Gm K :=
  let g1 : TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup := ULift.up (Multiplicative.ofAdd 1)
  let ug1 : (MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup)ˣ :=
    ⟨MonoidAlgebra.single g1 1, MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (-1))) 1,
      by rw [MonoidAlgebra.single_mul_single, one_mul, ulift_mul_inv_one]; exact MonoidAlgebra.one_def.symm,
      by rw [MonoidAlgebra.single_mul_single, one_mul, show ULift.up (Multiplicative.ofAdd (-1 : ℤ)) * g1 = 1 from by
          rw [mul_comm]; exact ulift_mul_inv_one 1]; exact MonoidAlgebra.one_def.symm⟩
  let toAGm : MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup →ₐ[K] A_Gm K :=
    TauCeti.DiagonalizableGroup.point (R := K) (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv (A_Gm K)ˣ (uX K))
  let toMA : A_Gm K →ₐ[K] MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup :=
    IsLocalization.Away.liftAlgHom (S := A_Gm K) Polynomial.X (f := Polynomial.aeval (ug1 : MonoidAlgebra K _)) (by simp [ug1.isUnit])
  AlgEquiv.ofAlgHom toAGm toMA
    (IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial K)) <| Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change toAGm (toMA (algebraMap (Polynomial K) (A_Gm K) Polynomial.X)) = _
      dsimp only [toMA]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq (S := A_Gm K)]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      change toAGm (MonoidAlgebra.single g1 1) = _; dsimp only [toAGm]
      rw [TauCeti.DiagonalizableGroup.point_single_one, TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]; simp; rfl)
    ((MonoidAlgebra.lift K (A := MonoidAlgebra K _) TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm.injective <|
      MonoidHom.ext fun ⟨g⟩ ↦ by
      change toMA (toAGm (MonoidAlgebra.single (ULift.up g) 1)) = MonoidAlgebra.single (ULift.up g) 1
      rw [show toAGm (MonoidAlgebra.single (ULift.up g) 1) = ((uX K ^ g.toAdd : (A_Gm K)ˣ) : A_Gm K) from by
        dsimp only [toAGm]; rw [TauCeti.DiagonalizableGroup.point_single_one, TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]]
      have htoMA : toMA (uX K : A_Gm K) = (ug1 : MonoidAlgebra K _) := by
        change IsLocalization.Away.liftAlgHom (S := A_Gm K) Polynomial.X _ (algebraMap _ _ Polynomial.X) = _
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq (S := A_Gm K)]; simp
      have hu : Units.map toMA.toMonoidHom (uX K) = ug1 := Units.ext htoMA
      have hpow (m : ℕ) : ((ug1 ^ m : (MonoidAlgebra K _)ˣ) : MonoidAlgebra K _) =
          MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (m : ℤ))) 1 := by
        simp only [Units.val_pow_eq_pow_val, ug1, g1, MonoidAlgebra.single_pow, one_pow]
        congr 1; apply ULift.ext; change Multiplicative.ofAdd (1 : ℤ) ^ m = _
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      calc toMA ((uX K ^ g.toAdd : (A_Gm K)ˣ) : A_Gm K)
          = ((Units.map toMA.toMonoidHom (uX K ^ g.toAdd) : _) : MonoidAlgebra K _) := rfl
        _ = ((ug1 ^ g.toAdd : _) : MonoidAlgebra K _) := by rw [map_zpow, hu]
        _ = MonoidAlgebra.single (ULift.up g) 1 := by
          rcases hgt : g.toAdd with n | n
          · have hg : g = Multiplicative.ofAdd (n : ℤ) := by rw [← ofAdd_toAdd g, hgt]; rfl
            subst hg; exact hpow n
          · have hg : g = Multiplicative.ofAdd (Int.negSucc n) := by rw [← ofAdd_toAdd g, hgt]
            subst hg; rw [Int.negSucc_eq, zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
            have hmul : ((ug1 ^ (n + 1) : (MonoidAlgebra K _)ˣ) : MonoidAlgebra K _) *
                MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (Int.negSucc n))) 1 = 1 := by
              rw [hpow (n + 1), MonoidAlgebra.single_mul_single, one_mul, show (ULift.up (Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ)) * _ : _) = 1 from by
                apply ULift.ext; change Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ) * Multiplicative.ofAdd (Int.negSucc n) = 1
                rw [← ofAdd_add, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, ofAdd_zero]]
              exact MonoidAlgebra.one_def.symm
            calc (↑((ug1 ^ (n + 1))⁻¹) : MonoidAlgebra K _)
                = ↑((ug1 ^ (n + 1))⁻¹) * (↑(ug1 ^ (n + 1) : (MonoidAlgebra K _)ˣ) * MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (Int.negSucc n))) 1) := by rw [hmul, mul_one]
              _ = MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (Int.negSucc n))) 1 := by
                rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
@[expose] def gmIso (K : Type) [Field K] : (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.left ≅ Spec (CommRingCat.of (A_Gm K)) :=
  eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left K _) ≪≫ Scheme.Spec.mapIso (gmAlgebraEquiv K).symm.toRingEquiv.toCommRingCatIso.op
lemma gmIso_over (K : Type) [Field K] :
    (gmIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A_Gm K))) = (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom := by
  have hX : (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left K _) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup))) := by
    have hw := Over.w (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_def K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup)).hom.hom
    rw [TauCeti.hopfSpec_obj_X_hom] at hw; dsimp only [TauCeti.DiagonalizableGroup.multiplicativeGroupScheme]
    change _ ≫ eqToHom _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K _))) =
      (TauCeti.DiagonalizableGroup.groupScheme K _).X.hom at hw
    rw [← hw, ← Category.assoc]; congr 1
    exact (congrArg (· ≫ _) (TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left _)).trans (eqToHom_trans _ _)
  rw [hX, gmIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
    Category.assoc, ← Spec.map_comp, eqToHom_comp_iff]
  rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
  congr 1; apply CommRingCat.hom_ext; exact RingHom.ext fun c ↦ (gmAlgebraEquiv K).symm.commutes c
@[expose] def gmBasicOpen (K : Type) [Field K] (H_lead_X : A_Gm K) :
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.left.Opens :=
  (gmIso K).hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (R := CommRingCat.of (A_Gm K)) H_lead_X)
lemma gmBasicOpen_nonempty {K : Type} [Field K] {H_lead_X : A_Gm K} (hH : H_lead_X ≠ 0) : Nonempty (gmBasicOpen K H_lead_X) := by
  let x0 : Spec (CommRingCat.of (A_Gm K)) := (⊥ : PrimeSpectrum (CommRingCat.of (A_Gm K)))
  refine ⟨⟨(gmIso K).inv x0, ?_⟩⟩
  change (gmIso K).hom ((gmIso K).inv x0) ∈ PrimeSpectrum.basicOpen (R := CommRingCat.of (A_Gm K)) H_lead_X
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; change H_lead_X ∉ (⊥ : PrimeSpectrum (CommRingCat.of (A_Gm K))).asIdeal; simpa using hH
private def gmBasicOpenSchemeIso (K : Type) [Field K] (H_lead_X : A_Gm K) :
    (gmBasicOpen K H_lead_X).toScheme ≅ Spec (CommRingCat.of (Localization.Away H_lead_X)) :=
  let U : (Spec (CommRingCat.of (A_Gm K))).Opens := PrimeSpectrum.basicOpen (R := CommRingCat.of (A_Gm K)) H_lead_X
  IsOpenImmersion.isoOfRangeEq ((gmBasicOpen K H_lead_X).ι ≫ (gmIso K).hom) U.ι (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    change (gmIso K).hom '' ((gmIso K).hom ⁻¹' U.1) = U.1; exact (gmIso K).hom.homeomorph.image_preimage U.1) ≪≫
    basicOpenIsoSpecAway (R := CommRingCat.of (A_Gm K)) H_lead_X
private lemma gmBasicOpenSchemeIso_hom_fac (K : Type) [Field K] (H_lead_X : A_Gm K) :
    (gmBasicOpenSchemeIso K H_lead_X).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (A_Gm K) (Localization.Away H_lead_X))) =
      (gmBasicOpen K H_lead_X).ι ≫ (gmIso K).hom := by
  dsimp only [gmBasicOpenSchemeIso]; rw [Iso.trans_hom, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  let U : (Spec (CommRingCat.of (A_Gm K))).Opens := PrimeSpectrum.basicOpen (R := CommRingCat.of (A_Gm K)) H_lead_X
  exact IsOpenImmersion.isoOfRangeEq_hom_fac ((gmBasicOpen K H_lead_X).ι ≫ (gmIso K).hom) U.ι _
def gmBasicOpenIso (K : Type) [Field K] (H_lead_X : A_Gm K) :
    Over.mk ((gmBasicOpen K H_lead_X).ι ≫ (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X)))) :=
  Over.isoMk (gmBasicOpenSchemeIso K H_lead_X) <| by
    change (gmBasicOpenSchemeIso K H_lead_X).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X))) = (gmBasicOpen K H_lead_X).ι ≫ _
    rw [IsScalarTower.algebraMap_eq K (A_Gm K) (Localization.Away H_lead_X), CommRingCat.ofHom_comp,
      Spec.map_comp, reassoc_of% (gmBasicOpenSchemeIso_hom_fac K H_lead_X), gmIso_over]
private lemma gmBasicOpenIso_inv_ι (K : Type) [Field K] (H_lead_X : A_Gm K) :
    (gmBasicOpenIso K H_lead_X).inv.left ≫ (gmBasicOpen K H_lead_X).ι ≫ (gmIso K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (A_Gm K) (Localization.Away H_lead_X))) := by
  have hid : (gmBasicOpenIso K H_lead_X).inv.left ≫ (gmBasicOpenSchemeIso K H_lead_X).hom = 𝟙 _ := congrArg Over.Hom.left (gmBasicOpenIso K H_lead_X).inv_hom_id
  exact (congrArg ((gmBasicOpenIso K H_lead_X).inv.left ≫ ·) (gmBasicOpenSchemeIso_hom_fac K H_lead_X)).symm.trans (by rw [← Category.assoc, hid, Category.id_comp])
lemma gmPoint_comp_gmIso {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : Eˣ) :
    ((TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := K) (A := E)).symm c).left ≫ (gmIso K).hom =
      Spec.map (CommRingCat.ofHom (evUnit c).toRingHom) := by
  have hsymm_def : (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := K) (A := E)).symm c =
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := K) (A := E) _).symm ((TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv Eˣ) c) := by
    symm; rw [MulEquiv.eq_symm_apply, TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_apply,
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := K) (A := E) _).apply_symm_apply]
    exact (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply Eˣ c (Multiplicative.ofAdd 1)).trans (zpow_one c)
  rw [hsymm_def, TauCeti.DiagonalizableGroup.schemePointsMulEquiv_symm_apply,
    TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left, gmIso]
  change (Spec.map _ ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left K _).symm) ≫
    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left K _) ≫ Spec.map _ = _
  rw [← Category.assoc _ (eqToHom _), Category.assoc _ (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl, Category.comp_id, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  have hsymm : (gmAlgebraEquiv K).symm (algebraMap (Polynomial K) (A_Gm K) Polynomial.X) =
      MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (1 : ℤ))) 1 := by
    rw [AlgEquiv.symm_apply_eq]; dsimp only [gmAlgebraEquiv]
    change _ = TauCeti.DiagonalizableGroup.point _ _
    rw [TauCeti.DiagonalizableGroup.point_single_one, TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]; simp
  exact congrArg AlgHom.toRingHom (IsLocalization.algHom_ext (L := A_Gm K) (Submonoid.powers (Polynomial.X : Polynomial K))
    (Polynomial.algHom_ext <| by
      change ((TauCeti.DiagonalizableGroup.pointsMulEquiv (R := K) (A := E)).symm ((TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv Eˣ) c)).ofConv
        ((gmAlgebraEquiv K).symm (algebraMap (Polynomial K) (A_Gm K) Polynomial.X)) = evUnit c (uX K : A_Gm K)
      rw [hsymm, evUnit_uX]
      simp [TauCeti.DiagonalizableGroup.pointsMulEquiv_symm_apply, TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply]) :
    (((TauCeti.DiagonalizableGroup.pointsMulEquiv (R := K) (A := E)).symm ((TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv Eˣ) c)).ofConv.comp (gmAlgebraEquiv K).symm.toAlgHom) = evUnit c)
def gmPointOfEval {K E : Type} [Field K] [CommRing E] [Algebra K E] (H_lead_X : A_Gm K) (c : Eˣ) (hc : IsUnit (evUnit c H_lead_X)) :
    (Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K)) ⟶ Over.mk ((gmBasicOpen K H_lead_X).ι ≫ (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom) :=
  @Over.homMk _ _ _ ((Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K))) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X)))))
    (Spec.map (CommRingCat.ofHom (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X hc : Localization.Away H_lead_X →+* E))) (Spec.map_algHom_comp_map_algebraMap _) ≫ (gmBasicOpenIso K H_lead_X).inv
lemma gmPointOfEval_comp_gmBasicOpenIso {K E : Type} [Field K] [CommRing E] [Algebra K E] (H_lead_X : A_Gm K) (c : Eˣ) (hc : IsUnit (evUnit c H_lead_X)) :
    gmPointOfEval H_lead_X c hc ≫ (gmBasicOpenIso K H_lead_X).hom =
      @Over.homMk _ _ _ ((Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K)))
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X)))))
        (Spec.map (CommRingCat.ofHom (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X hc : Localization.Away H_lead_X →+* E)))
        (Spec.map_algHom_comp_map_algebraMap _) := by simp only [gmPointOfEval, Category.assoc, Iso.inv_hom_id, Category.comp_id]
lemma gmPointOfEval_comp_openι {K E : Type} [Field K] [CommRing E] [Algebra K E] (H_lead_X : A_Gm K) (c : Eˣ) (hc : IsUnit (evUnit c H_lead_X)) :
    gmPointOfEval H_lead_X c hc ≫ openι (gmBasicOpen K H_lead_X) = (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := K) (A := E)).symm c := by
  ext1; rw [← cancel_mono (gmIso K).hom, gmPoint_comp_gmIso]
  change (Spec.map _ ≫ (gmBasicOpenIso K H_lead_X).inv.left) ≫ (gmBasicOpen K H_lead_X).ι ≫ (gmIso K).hom = _
  rw [Category.assoc, gmBasicOpenIso_inv_ι, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun p ↦ IsLocalization.Away.lift_eq (S := Localization.Away H_lead_X) H_lead_X hc p
end GmChartBasic
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
