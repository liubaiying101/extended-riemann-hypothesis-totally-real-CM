module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFD
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Ideal Reduction for `(DualMod A T)_𝔮`

Embeds `LocalizedModule 𝔮.primeCompl (DualMod A T)` into `DualMod K L ≃ₗ[L] L`, clears
denominators, and extracts a nonzero ideal `J ≤ Q := Localization.AtPrime 𝔮` not contained in
any height-1 prime of `Q`, together with the element `y : DualMod K L` characterizing `J`.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

noncomputable section

private lemma clear_denom_finset_to_range {T Q L : Type*}
    [CommRing T] [IsDomain T] [CommRing Q] [IsDomain Q] [Algebra T Q]
    [Field L] [Algebra T L] [IsFractionRing T L] [Algebra Q L] [IsScalarTower T Q L]
    (hinj_TQ : Function.Injective (algebraMap T Q)) (s : Finset L) :
    ∃ q₀ : Q, q₀ ≠ 0 ∧ ∀ w ∈ s, ∃ a : Q, algebraMap Q L q₀ * w = algebraMap Q L a := by
  classical
  choose p hp using fun w : L ↦ IsLocalization.mk'_surjective (nonZeroDivisors T) w
  let num : L → T := fun w ↦ (p w).1
  let den : L → nonZeroDivisors T := fun w ↦ (p w).2
  let D : T := ∏ w ∈ s, (den w : T)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ nonZeroDivisors.ne_zero (den w).2
  refine ⟨algebraMap T Q D, fun h ↦ hD0 (hinj_TQ (h.trans (map_zero _).symm)), fun w hw ↦ ?_⟩
  let D' : T := ∏ u ∈ s.erase w, (den u : T)
  refine ⟨algebraMap T Q (D' * num w), ?_⟩
  have hD_split : D = D' * (den w : T) := by
    rw [Finset.prod_erase_mul s (fun u ↦ (den u : T)) hw]
  have hw_spec : algebraMap T L (den w : T) * w = algebraMap T L (num w) := by
    dsimp only [num, den]
    have hpw : IsLocalization.mk' L (p w).1 (p w).2 = w := hp w
    have hw_spec' := IsLocalization.mk'_spec' L (p w).1 (p w).2
    rw [hpw] at hw_spec'
    exact hw_spec'
  calc algebraMap Q L (algebraMap T Q D) * w
      = algebraMap T L D * w := by rw [IsScalarTower.algebraMap_apply T Q L]
    _ = algebraMap T L D' * (algebraMap T L (den w : T) * w) := by
        rw [hD_split, map_mul, mul_assoc]
    _ = algebraMap T L (D' * num w) := by rw [hw_spec, map_mul]
    _ = algebraMap Q L (algebraMap T Q (D' * num w)) := by
        rw [IsScalarTower.algebraMap_apply T Q L]

/-- Map `DualMod A T →ₗ[T] DualMod K L` induced by an `A`-basis `b : Fin r → T` and the lifted
`K`-basis `bL := basisFractionRing b`. -/
def dualModToField {A T K L : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    [Module T (DualMod K L)] [IsScalarTower T L (DualMod K L)]
    {r : ℕ} (b : Module.Basis (Fin r) A T) : DualMod A T →ₗ[T] DualMod K L :=
  let bL := basisFractionRing (K := K) (L := L) b
  let toFun (φ : DualMod A T) : DualMod K L :=
    ⟨bL.constr ℕ fun i ↦ algebraMap A K (φ.toFun (b i))⟩
  have heval (φ : DualMod A T) (t : T) :
      (toFun φ).toFun (algebraMap T L t) = algebraMap A K (φ.toFun t) := by
    conv_lhs => rw [← b.sum_repr t, map_sum, map_sum]
    conv_rhs => rw [← b.sum_repr t, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAKL : algebraMap K L (algebraMap A K (b.repr t i)) =
        algebraMap T L (algebraMap A T (b.repr t i)) := by
      rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A T L]
    conv_lhs =>
      rw [Algebra.smul_def, map_mul, ← hAKL, ← Algebra.smul_def, LinearMap.map_smul,
        ← basisFractionRing_apply (K := K) (L := L) b i,
        show (toFun φ).toFun (bL i) = algebraMap A K (φ.toFun (b i)) from bL.constr_basis ℕ _ i]
    conv_rhs => rw [φ.toFun.map_smul, smul_eq_mul, map_mul]
    rw [smul_eq_mul]
  { toFun := toFun
    map_add' := fun φ ψ ↦ by ext : 1; apply bL.ext; intro i; simp [toFun]
    map_smul' := fun t φ ↦ by
      ext : 1
      apply bL.ext
      intro i
      rw [basisFractionRing_apply (K := K) (L := L) b i]
      change (toFun (t • φ)).toFun (algebraMap T L (b i)) =
        (t • toFun φ).toFun (algebraMap T L (b i))
      have ht_smul : t • toFun φ = (algebraMap T L t) • toFun φ := by
        rw [← algebraMap_smul L t]
      rw [ht_smul, DualMod.smul_toFun, ← map_mul, heval, heval, DualMod.smul_toFun] }

lemma dualModToField_eval {A T K L : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    [Module T (DualMod K L)] [IsScalarTower T L (DualMod K L)]
    {r : ℕ} (b : Module.Basis (Fin r) A T) (φ : DualMod A T) (t : T) :
    (dualModToField (K := K) (L := L) b φ).toFun (algebraMap T L t) =
      algebraMap A K (φ.toFun t) := by
  conv_lhs => rw [← b.sum_repr t, map_sum, map_sum]
  conv_rhs => rw [← b.sum_repr t, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAKL : algebraMap K L (algebraMap A K (b.repr t i)) =
      algebraMap T L (algebraMap A T (b.repr t i)) := by
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A T L]
  conv_lhs =>
    rw [Algebra.smul_def, map_mul, ← hAKL, ← Algebra.smul_def, LinearMap.map_smul,
      ← basisFractionRing_apply (K := K) (L := L) b i,
      show (dualModToField (K := K) (L := L) b φ).toFun
        (basisFractionRing (K := K) (L := L) b i) = algebraMap A K (φ.toFun (b i)) from
        (basisFractionRing (K := K) (L := L) b).constr_basis ℕ _ i]
  conv_rhs => rw [φ.toFun.map_smul, smul_eq_mul, map_mul]
  rw [smul_eq_mul]

lemma dualModToField_injective {A T K L : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    [Module T (DualMod K L)] [IsScalarTower T L (DualMod K L)]
    {r : ℕ} (b : Module.Basis (Fin r) A T) :
    Function.Injective (dualModToField (K := K) (L := L) b) := fun φ₁ φ₂ h ↦ by
  ext : 1
  apply b.ext
  intro i
  apply IsFractionRing.injective A K
  rw [← dualModToField_eval (K := K) (L := L) b φ₁,
    ← dualModToField_eval (K := K) (L := L) b φ₂, h]

/-- Constructs the localized map `toFieldLoc : (DualMod A T)_𝔮 →ₗ[Q] DualMod K L`, proves its
injectivity, and exhibits an ideal `J ≤ Q` with `(DualMod A T)_𝔮 ≃ₗ[Q] J`, avoiding all
height-1 primes of `Q`, characterized by an element `y : DualMod K L`. -/
lemma dualMod_ideal_reduction {A T K L Q : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    [CommRing Q] [IsDomain Q] [Algebra T Q] [Algebra Q L] [IsScalarTower T Q L]
    [Module T (DualMod K L)] [IsScalarTower T L (DualMod K L)]
    [Module Q (DualMod K L)] [IsScalarTower Q L (DualMod K L)]
    (𝔮 : Ideal T) [𝔮.IsPrime]
    [Module Q (LocalizedModule 𝔮.primeCompl (DualMod A T))]
    [IsScalarTower T Q (LocalizedModule 𝔮.primeCompl (DualMod A T))]
    (hQ : IsLocalization.AtPrime Q 𝔮)
    [IsNoetherianRing Q] [UniqueFactorizationMonoid Q]
    (hinj_TQ : Function.Injective (algebraMap T Q))
    (hinj_QL : Function.Injective (algebraMap Q L))
    [Module.Finite A T] {r : ℕ} (hr : 0 < r) (b : Module.Basis (Fin r) A T)
    (toFieldLoc : LocalizedModule 𝔮.primeCompl (DualMod A T) →ₗ[Q] DualMod K L)
    (htoFieldLoc_inj : Function.Injective toFieldLoc)
    (_htoFieldLoc_mk : ∀ φ : DualMod A T,
      toFieldLoc (LocalizedModule.mk φ 1) = dualModToField (K := K) (L := L) b φ) :
    ∃ (J : Ideal Q) (y : DualMod K L),
      Nonempty (LocalizedModule 𝔮.primeCompl (DualMod A T) ≃ₗ[Q] J) ∧
      (∀ q : Ideal Q, q.IsPrime → q.height = 1 → ¬ J ≤ q) ∧
      (∀ x : Q, x ∈ J ↔ (algebraMap Q L x) • y ∈ LinearMap.range toFieldLoc) := by
  classical
  let bL := basisFractionRing (K := K) (L := L) b
  let eField : DualMod K L ≃ₗ[L] L := dualModFieldEquiv hr bL
  have hinj_TL : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have : Module.Finite T (DualMod A T) := dualMod_finite_over_S A T
  let : IsLocalization 𝔮.primeCompl Q := hQ
  have : Module.Finite Q (LocalizedModule 𝔮.primeCompl (DualMod A T)) :=
    finite_of_isLocalizedModule 𝔮.primeCompl
      (LocalizedModule.mkLinearMap 𝔮.primeCompl (DualMod A T)) inferInstance
  let F_W₀ : LocalizedModule 𝔮.primeCompl (DualMod A T) →ₗ[Q] L :=
    (eField.toLinearMap.restrictScalars Q).comp toFieldLoc
  let W₀ : Submodule Q L := LinearMap.range F_W₀
  obtain ⟨sM, hsM⟩ := Module.Finite.fg_top (R := Q)
    (M := LocalizedModule 𝔮.primeCompl (DualMod A T))
  let sW : Finset L := sM.image F_W₀
  have hsW : Submodule.span Q (sW : Set L) = W₀ := by
    rw [Finset.coe_image, ← Submodule.map_span, hsM, Submodule.map_top]
  obtain ⟨q₀, hq₀_ne, hq₀_clear⟩ := clear_denom_finset_to_range (L := L) hinj_TQ sW
  have hq₀_mem : ∀ w ∈ W₀, ∃ a : Q, algebraMap Q L q₀ * w = algebraMap Q L a := by
    intro w hw
    rw [← hsW] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hq₀_clear x hx
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ h1 h2 =>
      obtain ⟨a₁, ha₁⟩ := h1; obtain ⟨a₂, ha₂⟩ := h2
      exact ⟨a₁ + a₂, by rw [mul_add, ha₁, ha₂, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [Algebra.smul_def, mul_left_comm, ha, ← map_mul]⟩
  let I : Ideal Q :=
    Submodule.comap (Algebra.linearMap Q L) (W₀.map (LinearMap.lsmul Q L q₀))
  have hq₀L : algebraMap Q L q₀ ≠ 0 := fun h ↦ hq₀_ne (hinj_QL (h.trans (map_zero _).symm))
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    let φ₀ : DualMod A T := ⟨b.coord ⟨0, hr⟩⟩
    have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ one_ne_zero (α := A) <|
      calc (1 : A) = φ₀.toFun (b ⟨0, hr⟩) := by simp [φ₀]
        _ = 0 := by rw [h]; rfl
    let w₀ : L := eField (toFieldLoc (LocalizedModule.mk φ₀ 1))
    have hw₀_mem : w₀ ∈ W₀ := ⟨LocalizedModule.mk φ₀ 1, rfl⟩
    obtain ⟨a, ha⟩ := hq₀_mem w₀ hw₀_mem
    have ha_I : a ∈ I := by
      change algebraMap Q L a ∈ W₀.map (LinearMap.lsmul Q L q₀)
      rw [← ha]
      exact ⟨w₀, hw₀_mem, by rw [LinearMap.lsmul_apply, Algebra.smul_def]⟩
    rw [hbot, Ideal.mem_bot] at ha_I
    rw [ha_I, map_zero, mul_eq_zero] at ha
    have hw₀0 : w₀ = 0 := ha.resolve_left hq₀L
    have hloc0 : toFieldLoc (LocalizedModule.mk φ₀ 1) = 0 := eField.map_eq_zero_iff.mp hw₀0
    have hm0 : LocalizedModule.mk φ₀ (1 : 𝔮.primeCompl) = 0 :=
      htoFieldLoc_inj (hloc0.trans (map_zero _).symm)
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hm0
    obtain ⟨s, hs⟩ := hm0
    have hs' : s.1 • φ₀ = 0 := by
      simpa only [OneMemClass.coe_one, one_smul, smul_zero, Submonoid.smul_def] using hs
    have hsL : algebraMap T L s.1 ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero (𝔮.primeCompl_le_nonZeroDivisors s.2)
        (hinj_TL (h.trans (map_zero _).symm))
    have hto0 : (algebraMap T L s.1) • dualModToField (K := K) (L := L) b φ₀ = 0 := by
      rw [algebraMap_smul L s.1, ← (dualModToField (K := K) (L := L) b).map_smul, hs', map_zero]
    have hφ₀0 : dualModToField (K := K) (L := L) b φ₀ = 0 := by
      have : (algebraMap T L s.1)⁻¹ • ((algebraMap T L s.1) •
          dualModToField (K := K) (L := L) b φ₀) = 0 := by rw [hto0, smul_zero]
      rwa [smul_smul, inv_mul_cancel₀ hsL, one_smul] at this
    exact hφ₀_ne (dualModToField_injective b (hφ₀0.trans (map_zero _).symm))
  let : GCDMonoid Q := UniqueFactorizationMonoid.toGCDMonoid Q
  obtain ⟨sI, hsI⟩ := IsNoetherian.noetherian I
  let d : Q := sI.toList.foldr GCDMonoid.gcd 0
  have hd_dvd : ∀ a ∈ I, d ∣ a := by
    have hd_mem : ∀ x ∈ sI.toList, d ∣ x := by
      change ∀ x ∈ sI.toList, sI.toList.foldr GCDMonoid.gcd 0 ∣ x
      induction sI.toList with
      | nil => intro x hx; simp at hx
      | cons y ys ih =>
        intro x hx
        rw [List.foldr_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact GCDMonoid.gcd_dvd_left _ _
        · exact dvd_trans (GCDMonoid.gcd_dvd_right _ _) (ih x hx')
    intro a ha
    rw [← hsI] at ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact hd_mem x (Finset.mem_toList.mpr hx)
    | zero => exact dvd_zero d
    | add x y _ _ h1 h2 => exact dvd_add h1 h2
    | smul c x _ hx => exact dvd_mul_of_dvd_right hx c
  have hd_all_dvd : ∀ c : Q, (∀ x ∈ sI, c ∣ x) → c ∣ d := fun c hc ↦ by
    have hfold : ∀ l : List Q, (∀ x ∈ l, c ∣ x) → c ∣ l.foldr GCDMonoid.gcd 0 := fun l ↦ by
      induction l with
      | nil => intro _; exact dvd_zero c
      | cons y ys ih =>
        intro hl
        rw [List.foldr_cons]
        exact GCDMonoid.dvd_gcd (hl y List.mem_cons_self)
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    exact hfold sI.toList fun x hx ↦ hc x (Finset.mem_toList.mp hx)
  have hd0 : d ≠ 0 := by
    intro h0
    apply hI_ne
    rw [eq_bot_iff]
    intro a ha
    have := hd_dvd a ha
    rw [h0, zero_dvd_iff] at this
    simp [this]
  let J : Ideal Q := Submodule.comap (LinearMap.mulLeft Q d) I
  have hJ_no_prime : ∀ π : Q, Prime π → ¬ J ≤ Ideal.span {π} := fun π hπ hle ↦ by
    have hd_all : ∀ x ∈ sI, d * π ∣ x := fun x hx ↦ by
      have hxI : x ∈ I := by rw [← hsI]; exact Submodule.subset_span hx
      obtain ⟨y, hy⟩ := hd_dvd x hxI
      have hyJ : y ∈ J := by change d * y ∈ I; rw [← hy]; exact hxI
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hle hyJ)
      exact ⟨z, by rw [hy, hz]; ring⟩
    obtain ⟨u, hu⟩ := hd_all_dvd (d * π) hd_all
    have hπu : π * u = 1 := mul_left_cancel₀ hd0 <| by
      rw [mul_one, ← mul_assoc]
      exact hu.symm
    exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, hπu⟩)
  have hJ_no_ht1 : ∀ q : Ideal Q, q.IsPrime → q.height = 1 → ¬ J ≤ q := fun q hq hh ↦ by
    obtain ⟨π, hπ_eq⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
    have hπ_prime : Prime π := by
      have hne0 : π ≠ 0 := fun h0 ↦
        Ideal.ne_bot_of_height_eq_one hh (by rw [hπ_eq, h0, Ideal.span_singleton_eq_bot])
      have hsp : (Ideal.span {π}).IsPrime := by simpa [← hπ_eq] using hq
      exact (Ideal.span_singleton_prime hne0).mp hsp
    rw [hπ_eq]
    exact hJ_no_prime π hπ_prime
  let eMW : LocalizedModule 𝔮.primeCompl (DualMod A T) ≃ₗ[Q] W₀ :=
    LinearEquiv.ofInjective ((eField.toLinearMap.restrictScalars Q).comp toFieldLoc)
      (eField.injective.comp htoFieldLoc_inj)
  let eWI_inv_fun (a : I) : W₀ :=
    ⟨(algebraMap Q L q₀)⁻¹ * algebraMap Q L a.1, by
      obtain ⟨w, hw, hqw⟩ := Submodule.mem_map.mp (a.2 : algebraMap Q L a.1 ∈ W₀.map (LinearMap.lsmul Q L q₀))
      rw [LinearMap.lsmul_apply, Algebra.smul_def, Algebra.linearMap_apply] at hqw
      have hw' : w = (algebraMap Q L q₀)⁻¹ * algebraMap Q L a.1 := by
        rw [← hqw, ← mul_assoc, inv_mul_cancel₀ hq₀L, one_mul]
      exact hw' ▸ hw⟩
  let eWI_inv : I →ₗ[Q] W₀ :=
    { toFun := eWI_inv_fun
      map_add' := fun a b ↦ by
        ext; simp only [eWI_inv_fun, Submodule.coe_add, map_add, mul_add]
      map_smul' := fun c a ↦ by
        ext; dsimp only [RingHom.id_apply, eWI_inv_fun]
        simp only [SetLike.val_smul, smul_eq_mul, Algebra.smul_def, map_mul]; ring }
  have heWI_inj : Function.Injective eWI_inv := fun a b h ↦ by
    ext; apply hinj_QL; apply mul_left_cancel₀ (inv_ne_zero hq₀L)
    exact congrArg Subtype.val h
  have heWI_surj : Function.Surjective eWI_inv := fun w ↦ by
    obtain ⟨a, ha⟩ := hq₀_mem w.1 w.2
    have haI : a ∈ I := by
      change algebraMap Q L a ∈ W₀.map (LinearMap.lsmul Q L q₀)
      rw [← ha]
      exact Submodule.mem_map.mpr ⟨w.1, w.2, by rw [LinearMap.lsmul_apply, Algebra.smul_def]⟩
    refine ⟨⟨a, haI⟩, Subtype.ext ?_⟩
    dsimp only [eWI_inv, LinearMap.coe_mk, AddHom.coe_mk, eWI_inv_fun]
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ hq₀L, one_mul]
  let eWI : W₀ ≃ₗ[Q] I := (LinearEquiv.ofBijective eWI_inv ⟨heWI_inj, heWI_surj⟩).symm
  let eJI_to : J →ₗ[Q] I :=
    { toFun := fun x ↦ ⟨d * x.1, x.2⟩
      map_add' := fun x₁ x₂ ↦ by ext; simp [mul_add]
      map_smul' := fun c x ↦ by ext; simp [mul_left_comm] }
  let eJI : J ≃ₗ[Q] I := LinearEquiv.ofBijective eJI_to
    ⟨fun x₁ x₂ h ↦ Subtype.ext (mul_left_cancel₀ hd0 (congrArg Subtype.val h)),
     fun a ↦ ⟨⟨(hd_dvd a.1 a.2).choose, by
        change d * (hd_dvd a.1 a.2).choose ∈ I
        rw [← (hd_dvd a.1 a.2).choose_spec]; exact a.2⟩,
      Subtype.ext ((hd_dvd a.1 a.2).choose_spec).symm⟩⟩
  let y : DualMod K L := eField.symm (algebraMap Q L d * (algebraMap Q L q₀)⁻¹)
  refine ⟨J, y, ⟨(eMW.trans eWI).trans eJI.symm⟩, hJ_no_ht1, fun x ↦ ?_⟩
  constructor
  · intro hxJ
    obtain ⟨w, ⟨m, hm⟩, hqw⟩ := (hxJ : d * x ∈ I)
    refine ⟨m, ?_⟩
    apply eField.injective
    rw [eField.map_smul, smul_eq_mul]
    apply mul_left_cancel₀ hq₀L
    change algebraMap Q L q₀ * eField (toFieldLoc m) =
      algebraMap Q L q₀ * (algebraMap Q L x * eField y)
    rw [show eField (toFieldLoc m) = w from hm]
    rw [LinearMap.lsmul_apply, Algebra.smul_def, Algebra.linearMap_apply,
      LinearMap.mulLeft_apply] at hqw
    have h1 : algebraMap Q L q₀ * w = algebraMap Q L d * algebraMap Q L x := by
      simpa [← map_mul] using hqw
    rw [h1, eField.apply_symm_apply]
    calc algebraMap Q L d * algebraMap Q L x
        = (algebraMap Q L d * algebraMap Q L x) * (algebraMap Q L q₀ * (algebraMap Q L q₀)⁻¹) := by
          rw [mul_inv_cancel₀ hq₀L, mul_one]
      _ = algebraMap Q L q₀ * (algebraMap Q L x * (algebraMap Q L d * (algebraMap Q L q₀)⁻¹)) := by
          ring
  · intro ⟨m, hm⟩
    change d * x ∈ I
    change algebraMap Q L (d * x) ∈ W₀.map (LinearMap.lsmul Q L q₀)
    refine ⟨eField (toFieldLoc m), ⟨m, rfl⟩, ?_⟩
    rw [LinearMap.lsmul_apply, Algebra.smul_def]
    have hm' := congrArg eField hm
    rw [eField.map_smul, smul_eq_mul, eField.apply_symm_apply] at hm'
    rw [hm', map_mul]
    calc algebraMap Q L q₀ * (algebraMap Q L x * (algebraMap Q L d * (algebraMap Q L q₀)⁻¹))
        = (algebraMap Q L d * algebraMap Q L x) * (algebraMap Q L q₀ * (algebraMap Q L q₀)⁻¹) := by
          ring
      _ = algebraMap Q L d * algebraMap Q L x := by rw [mul_inv_cancel₀ hq₀L, mul_one]

end

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
