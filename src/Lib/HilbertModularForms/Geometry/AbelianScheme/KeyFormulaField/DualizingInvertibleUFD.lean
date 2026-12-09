module

public import Mathlib.RingTheory.Ideal.Height
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Helpers for Dualizing Sheaf Invertibility

Defines `DualMod R S` (the `S`-module `Hom_R(S, R)` with `(s • φ)(t) = φ(s * t)`),
height-1 prime helpers over local UFDs, and the `L`-linear equivalence `L ≃ₗ[L] DualMod K L`
for finite fraction field extensions.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

section DualModDef

/-- Wrapper around `S →ₗ[R] R` carrying the `S`-module structure `(s • φ)(t) = φ(s * t)`. -/
@[ext]
structure DualMod (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] where
  toFun : S →ₗ[R] R

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

instance : Zero (DualMod R S) := ⟨⟨0⟩⟩
instance : Add (DualMod R S) := ⟨fun a b ↦ ⟨a.toFun + b.toFun⟩⟩
instance : Neg (DualMod R S) := ⟨fun a ↦ ⟨-a.toFun⟩⟩

@[simp]
lemma DualMod.add_toFun (φ ψ : DualMod R S) (t : S) :
    (φ + ψ).toFun t = φ.toFun t + ψ.toFun t := rfl

@[simp]
lemma DualMod.zero_toFun (t : S) : (0 : DualMod R S).toFun t = 0 := rfl

@[simp]
lemma DualMod.neg_toFun (φ : DualMod R S) (t : S) :
    (-φ).toFun t = -φ.toFun t := rfl

instance : AddCommGroup (DualMod R S) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]

instance : SMul S (DualMod R S) where
  smul s φ := ⟨φ.toFun.comp (LinearMap.mulLeft R s)⟩

@[simp]
lemma DualMod.smul_toFun (s : S) (φ : DualMod R S) (t : S) :
    (s • φ).toFun t = φ.toFun (s * t) := rfl

instance : Module S (DualMod R S) where
  one_smul φ := by ext x; simp
  mul_smul s u φ := by ext t; simp [mul_assoc, mul_left_comm]
  smul_zero s := by ext x; simp
  smul_add s φ ψ := by ext x; simp
  add_smul s u φ := by ext t; simp [add_mul]
  zero_smul φ := by ext x; simp

/-- The `S`-module `DualMod R S` is finite over `R` (hence over `S`) when `R` is Noetherian
and `S` is finite over `R`. -/
lemma dualMod_finite_over_S (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Module.Finite R S] :
    Module.Finite S (DualMod R S) := by
  classical
  have : Module.Finite R (S →ₗ[R] R) := inferInstance
  obtain ⟨s, hs⟩ := Module.finite_def.mp this
  refine Module.finite_def.mpr ⟨s.image DualMod.mk, eq_top_iff.mpr fun φ _ ↦ ?_⟩
  have hgen : ∀ g : S →ₗ[R] R, g ∈ Submodule.span R (s : Set (S →ₗ[R] R)) →
      (⟨g⟩ : DualMod R S) ∈ Submodule.span S ((s.image DualMod.mk : Finset (DualMod R S)) : Set _) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hf))
    | zero =>
      change (0 : DualMod R S) ∈ _
      exact zero_mem _
    | add f₁ f₂ _ _ hf₁ hf₂ =>
      change (⟨f₁⟩ : DualMod R S) + ⟨f₂⟩ ∈ _
      exact add_mem hf₁ hf₂
    | smul r f _ hf =>
      have hsm : (⟨r • f⟩ : DualMod R S) = (algebraMap R S r) • (⟨f⟩ : DualMod R S) := by
        ext x
        change r * f x = f (algebraMap R S r * x)
        rw [← Algebra.smul_def, f.map_smul, smul_eq_mul]
      rw [hsm]
      exact Submodule.smul_mem _ _ hf
  exact hgen φ.toFun (by rw [hs]; trivial)

/-- Any localization of a finite `R`-module at `[IsLocalization S T]` is finite over `T`. -/
lemma finite_of_isLocalizedModule {R M T N : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module T N]
    [IsScalarTower R T N] (S : Submonoid R) [IsLocalization S T] (f : M →ₗ[R] N)
    (hf : IsLocalizedModule S f) [Module.Finite R M] : Module.Finite T N := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hfm : ∀ m : M, f m ∈ Submodule.span T ((s.image f : Finset N) : Set N) := fun m ↦ by
    have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx))
    | zero => rw [map_zero]; exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul c x _ hx =>
      rw [f.map_smul, ← algebraMap_smul T c]
      exact Submodule.smul_mem _ _ hx
  refine Module.finite_def.mpr ⟨s.image f, eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨⟨m, u⟩, hu⟩ := hf.surj y
  have hu' : u.1 • y = f m := hu
  have hy : y = IsLocalization.mk' T 1 u • f m := by
    obtain ⟨g, hg⟩ := (hf.map_units u).exists_left_inv
    have hz : u.1 • (y - IsLocalization.mk' T 1 u • f m) = 0 := by
      rw [smul_sub, hu', ← algebraMap_smul T u.1, smul_smul, IsLocalization.mk'_spec', map_one,
        one_smul, sub_self]
    have hgz := congrArg g hz
    rw [map_zero] at hgz
    change (g * algebraMap R (Module.End R N) u.1) (y - IsLocalization.mk' T 1 u • f m) = 0 at hgz
    rwa [hg, one_apply_eq_self, sub_eq_zero] at hgz
  rw [hy]
  exact Submodule.smul_mem _ _ (hfm m)

end DualModDef

section UFDHelpers

noncomputable section

lemma exists_prime_factor_of_not_isUnit {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a : A} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ∃ ϖ : A, Prime ϖ ∧ ϖ ∣ a := by
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hau ha0
  exact ⟨p, UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr, hp_dvd⟩

lemma prime_dvd_vec_of_mul {A : Type*} [CommRing A] [IsDomain A]
    {r : ℕ} {c ϖ : A} (hϖ : Prime ϖ) (hc : ¬ ϖ ∣ c) {u v : Fin r → A}
    (h : ∀ i, c * u i = ϖ * v i) : ∃ w : Fin r → A, ∀ i, u i = ϖ * w i := by
  have h1 : ∀ i, ϖ ∣ u i := fun i ↦ by
    have hd : ϖ ∣ c * u i := ⟨v i, h i⟩
    exact (hϖ.dvd_or_dvd hd).resolve_left hc
  choose w hw using h1
  exact ⟨w, hw⟩

lemma height_eq_one_of_comap_prime {A T Q : Type*}
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing T] [IsDomain T] [Algebra A T] [Algebra.IsIntegral A T]
    (hinj : Function.Injective (algebraMap A T))
    [CommRing Q] [IsDomain Q] [Algebra T Q]
    (𝔮 : Ideal T) [𝔮.IsPrime] (hQ : IsLocalization.AtPrime Q 𝔮)
    {ϖ : A} (hϖ : Prime ϖ) (𝔮'' : Ideal T) [𝔮''.IsPrime]
    (hcomap : 𝔮''.comap (algebraMap A T) = Ideal.span {ϖ})
    (hle : 𝔮'' ≤ 𝔮) :
    (𝔮''.map (algebraMap T Q)).height = 1 := by
  have hdisj : Disjoint (𝔮.primeCompl : Set T) 𝔮'' :=
    Set.disjoint_left.mpr fun t ht htq ↦ ht (hle htq)
  have hϖ_mem : algebraMap A T ϖ ∈ 𝔮'' :=
    Ideal.mem_comap.mp (hcomap.symm ▸ Ideal.subset_span rfl)
  have hne_bot : 𝔮'' ≠ ⊥ := fun h ↦ by
    rw [h] at hϖ_mem
    exact hϖ.ne_zero (hinj ((hϖ_mem : algebraMap A T ϖ = 0).trans (map_zero _).symm))
  have hht1 : 𝔮''.height = 1 := by
    apply le_antisymm
    · rw [show (1 : ℕ∞) = (1 : ℕ) from rfl, Ideal.height_le_iff]
      intro 𝔮₀ h𝔮₀ hlt
      suffices 𝔮₀ = ⊥ by simp [this]
      by_contra hbot
      classical
      have hltA : 𝔮₀.under A < 𝔮''.under A := Ideal.IsIntegral.under_lt_under hlt
      have hneA : 𝔮₀.under A ≠ ⊥ := fun he ↦
        hbot (Ideal.eq_bot_of_under_eq_bot (R := A) (I := 𝔮₀) he)
      have hleA : 𝔮₀.under A < Ideal.span {ϖ} := by
        rwa [Ideal.under_def A 𝔮'', hcomap] at hltA
      have hϖ_nmem : ϖ ∉ 𝔮₀.under A := fun hw ↦
        hleA.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
      have hzero : ∀ x : A, x ∈ 𝔮₀.under A → x = 0 := fun x ↦ by
        refine UniqueFactorizationMonoid.induction_on_prime x (fun _ ↦ rfl)
          (fun u hu hx ↦ absurd (Ideal.eq_top_of_isUnit_mem _ hx hu) Ideal.IsPrime.ne_top')
          (fun b p hb0 hp ih hx ↦ ?_)
        rcases (inferInstance : (𝔮₀.under A).IsPrime).mem_or_mem hx with hpmem | hb
        · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hleA.le hpmem)
          have hu_unit : IsUnit u := (hp.irreducible.isUnit_or_isUnit hu).resolve_left hϖ.not_isUnit
          have hϖ_mem' : ϖ ∈ 𝔮₀.under A := by
            rw [show ϖ = (hu_unit.unit⁻¹ : Aˣ).1 * p by
              rw [hu, mul_comm ϖ u, ← mul_assoc, IsUnit.val_inv_mul, one_mul]]
            exact (𝔮₀.under A).mul_mem_left _ hpmem
          exact absurd hϖ_mem' hϖ_nmem
        · exact absurd (ih hb) hb0
      obtain ⟨⟨a, ha⟩, ha0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hneA)
      exact ha0 (Subtype.ext (hzero a ha))
    · by_contra hlt1
      have h0 : 𝔮''.height = 0 := Order.lt_one_iff.mp (lt_of_not_ge hlt1)
      exact hne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  rw [IsLocalization.height_map_of_disjoint (S := Q) 𝔮.primeCompl 𝔮'' hdisj, hht1]

lemma exists_prime_le_of_disjoint_submonoid {T : Type*} [CommRing T]
    (I : Ideal T) (S : Submonoid T) (hdisj : Disjoint (S : Set T) I) :
    ∃ 𝔓 : Ideal T, 𝔓.IsPrime ∧ I ≤ 𝔓 ∧ Disjoint (S : Set T) 𝔓 := by
  let L := Localization S
  have hne_top : I.map (algebraMap T L) ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, IsLocalization.mem_map_algebraMap_iff S L] at htop
    obtain ⟨⟨a, s⟩, hs⟩ := htop
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S L).mp
      (show algebraMap T L (s.1 * 1) = algebraMap T L a by
        simpa [Algebra.smul_def, map_mul, mul_one] using hs)
    have hmem : c.1 * s.1 ∈ I := by
      have : c.1 * (s.1 * 1) = c.1 * a := hc
      rw [mul_one] at this
      rw [this]
      exact I.mul_mem_left c.1 a.2
    exact hdisj.le_bot ⟨mul_mem c.2 s.2, hmem⟩
  obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal (I.map (algebraMap T L)) hne_top
  refine ⟨𝔪.comap (algebraMap T L), inferInstance, Ideal.le_comap_of_map_le hle, ?_⟩
  rw [Set.disjoint_left]
  intro s hs hmem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 (Ideal.mem_comap.mp hmem)
    (IsLocalization.map_units L ⟨s, hs⟩))

/-- Given an `A`-basis `b : Fin r → T` of an extension of domains `A ↪ T`, `algebraMap T L ∘ b`
is a `K`-basis of `L = FractionRing T` over `K = FractionRing A`. -/
def basisFractionRing {A T K L : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    {r : ℕ} (b : Module.Basis (Fin r) A T) : Module.Basis (Fin r) K L :=
  have hinj_TL : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have hinj_AK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hAKL : ∀ a : A, algebraMap K L (algebraMap A K a) = algebraMap T L (algebraMap A T a) :=
    fun a ↦ by rw [← IsScalarTower.algebraMap_apply A K L a, IsScalarTower.algebraMap_apply A T L a]
  have hbL_lin : LinearIndependent K (fun i : Fin r ↦ algebraMap T L (b i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    choose p hmk using fun j : Fin r ↦ IsLocalization.mk'_surjective (nonZeroDivisors A) (g j)
    let num : Fin r → A := fun j ↦ (p j).1
    let den : Fin r → nonZeroDivisors A := fun j ↦ (p j).2
    let D : A := ∏ j ∈ s, (den j : A)
    have hD'0 : (∏ j ∈ s.erase i, (den j : A)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (den j).2
    have hsum0 : ∑ j ∈ s, ((∏ k ∈ s.erase j, (den k : A)) * num j) • b j = 0 := by
      apply hinj_TL
      rw [map_zero, map_sum]
      calc ∑ j ∈ s, algebraMap T L (((∏ k ∈ s.erase j, (den k : A)) * num j) • b j)
          = ∑ j ∈ s, (algebraMap A K D * g j) • algebraMap T L (b j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hD_split : algebraMap A K D = algebraMap A K (∏ k ∈ s.erase j, (den k : A)) *
                algebraMap A K (den j : A) := by
              rw [← map_mul, mul_comm (∏ k ∈ s.erase j, (den k : A)),
                Finset.mul_prod_erase s (fun k ↦ (den k : A)) hj]
            have hg_j : algebraMap A K (den j : A) * g j = algebraMap A K (num j) := by
              dsimp only [num, den]
              rw [← hmk j]
              exact IsLocalization.mk'_spec' K (p j).1 (p j).2
            calc algebraMap T L (((∏ k ∈ s.erase j, (den k : A)) * num j) • b j)
                = algebraMap K L (algebraMap A K ((∏ k ∈ s.erase j, (den k : A)) * num j)) *
                    algebraMap T L (b j) := by
                  rw [Algebra.smul_def, map_mul, hAKL]
              _ = (algebraMap K L (algebraMap A K D * g j)) * algebraMap T L (b j) := by
                  rw [hD_split, mul_assoc, hg_j, ← map_mul]
              _ = (algebraMap A K D * g j) • algebraMap T L (b j) := by
                  rw [Algebra.smul_def]
        _ = (algebraMap A K D) • ∑ j ∈ s, g j • algebraMap T L (b j) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
        _ = 0 := by rw [hg, smul_zero]
    have hcoord := linearIndependent_iff'.mp b.linearIndependent s _ hsum0 i hi
    have hnum0 : num i = 0 := (mul_eq_zero.mp hcoord).resolve_left hD'0
    rw [← hmk i]
    change IsLocalization.mk' K (num i) (den i) = 0
    rw [hnum0, IsLocalization.mk'_zero]
  have hbL_span : Submodule.span K (Set.range fun i : Fin r ↦ algebraMap T L (b i)) = ⊤ := by
    let V : Submodule K L := Submodule.span K (Set.range fun i : Fin r ↦ algebraMap T L (b i))
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    have hmem_T : ∀ t : T, algebraMap T L t ∈ V := fun t ↦ by
      rw [← b.sum_repr t, map_sum]
      refine Submodule.sum_mem V fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, ← hAKL, ← Algebra.smul_def]
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨t₁, t₂⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors T) x
    have ht₂0 : t₂.1 ≠ 0 := nonZeroDivisors.ne_zero t₂.2
    have hmul_mem : ∀ v ∈ V, algebraMap T L t₂.1 * v ∈ V := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ hy => obtain ⟨i, rfl⟩ := hy; rw [← map_mul]; exact hmem_T _
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact V.add_mem h1 h2
      | smul c v _ hv => rw [mul_smul_comm]; exact V.smul_mem c hv
    let mulT : V →ₗ[K] V :=
      { toFun := fun v ↦ ⟨algebraMap T L t₂.1 * v.1, hmul_mem v.1 v.2⟩
        map_add' := fun u v ↦ by ext; simp [mul_add]
        map_smul' := fun c v ↦ by ext; simp }
    have hmulT_inj : Function.Injective mulT := fun u v huv ↦ by
      ext
      have h' : algebraMap T L t₂.1 * u.1 = algebraMap T L t₂.1 * v.1 := congrArg Subtype.val huv
      have hne : algebraMap T L t₂.1 ≠ 0 := fun h ↦ ht₂0 (hinj_TL (h.trans (map_zero _).symm))
      exact mul_left_cancel₀ hne h'
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := mulT)).mp hmulT_inj
      ⟨1, by rw [← map_one (algebraMap T L)]; exact hmem_T 1⟩
    have hv_eq : algebraMap T L t₂.1 * v.1 = 1 := congrArg Subtype.val hv
    have hdiv : x = algebraMap T L t₁ * v.1 := by
      have hspec := IsLocalization.mk'_spec' L (1 : T) t₂
      rw [map_one] at hspec
      have h1 : IsLocalization.mk' L (1 : T) t₂ = (algebraMap T L t₂.1)⁻¹ :=
        eq_inv_of_mul_eq_one_right hspec
      have h2 : v.1 = (algebraMap T L t₂.1)⁻¹ :=
        eq_inv_of_mul_eq_one_right hv_eq
      rw [← hx]
      change IsLocalization.mk' L t₁ t₂ = _
      rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm, h1, h2, mul_comm]
    rw [hdiv]
    obtain ⟨w, hw⟩ : ∃ w : V, w.1 = algebraMap T L t₁ * v.1 := by
      have hv_in : v.1 ∈ V := v.2
      generalize hvx : v.1 = y at hv_in
      clear hvx
      induction hv_in using Submodule.span_induction with
      | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, by rw [← map_mul]; exact hmem_T _⟩, rfl⟩
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ h1 h2 =>
        obtain ⟨w1, hw1⟩ := h1; obtain ⟨w2, hw2⟩ := h2
        exact ⟨w1 + w2, by simp [mul_add, hw1, hw2]⟩
      | smul c a _ ha =>
        obtain ⟨w, hw⟩ := ha; exact ⟨c • w, by simp [hw]⟩
    exact hw ▸ w.2
  Module.Basis.mk hbL_lin hbL_span.ge

@[simp]
lemma basisFractionRing_apply {A T K L : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [IsDomain T] [Algebra A T]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra T L] [IsFractionRing T L]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsScalarTower A T L]
    {r : ℕ} (b : Module.Basis (Fin r) A T) (i : Fin r) :
    basisFractionRing (K := K) (L := L) b i = algebraMap T L (b i) := by
  simp [basisFractionRing]

/-- Any finite-dimensional field extension `L / K` has `DualMod K L ≃ₗ[L] L`. -/
def dualModFieldEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (hr : 0 < r) (bL : Module.Basis (Fin r) K L) :
    DualMod K L ≃ₗ[L] L :=
  let τ : DualMod K L := ⟨bL.coord ⟨0, hr⟩⟩
  have hτ0 : τ.toFun (bL ⟨0, hr⟩) = 1 := by simp [τ]
  let scaleτ : L →ₗ[L] DualMod K L :=
    { toFun := fun x ↦ x • τ
      map_add' := fun x y ↦ add_smul x y τ
      map_smul' := fun c x ↦ mul_smul c x τ }
  have hscaleτ_inj : Function.Injective scaleτ := fun x y hxy ↦ by
    have hxy' : x • τ = y • τ := hxy
    have h0 : (x - y) • τ = 0 := by rw [sub_smul, sub_eq_zero]; exact hxy'
    by_contra hne
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
    have h1 := congrArg (fun φ : DualMod K L ↦ φ.toFun ((x - y)⁻¹ * bL ⟨0, hr⟩)) h0
    simp only [DualMod.smul_toFun, DualMod.zero_toFun, ← mul_assoc, mul_inv_cancel₀ hd,
      one_mul, hτ0] at h1
    exact one_ne_zero h1
  let scaleτK : L →ₗ[K] (L →ₗ[K] K) :=
    { toFun := fun x ↦ (scaleτ x).toFun
      map_add' := fun x y ↦ by simp [map_add]; rfl
      map_smul' := fun c x ↦ by
        ext z
        change ((c • x) • τ).toFun z = c * (x • τ).toFun z
        rw [DualMod.smul_toFun, DualMod.smul_toFun, Algebra.smul_mul_assoc,
          τ.toFun.map_smul, smul_eq_mul] }
  haveI : Module.Finite K L := Module.Finite.of_basis bL
  have hfin_eq : Module.finrank K L = Module.finrank K (L →ₗ[K] K) := by
    rw [Module.finrank_eq_card_basis bL, Module.finrank_eq_card_basis bL.dualBasis]
  have hscaleτK_inj : Function.Injective scaleτK := fun x y h ↦
    hscaleτ_inj (DualMod.ext h)
  have hscaleτ_bij : Function.Bijective scaleτ :=
    ⟨hscaleτ_inj, fun ψ ↦ by
      obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
        hscaleτK_inj ψ.toFun
      exact ⟨x, DualMod.ext hx⟩⟩
  (LinearEquiv.ofBijective scaleτ hscaleτ_bij).symm

end

end UFDHelpers

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
