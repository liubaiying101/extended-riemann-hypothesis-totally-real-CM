module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
public import Lib.General.Algebra.AdicCompletion
import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.LocalFields
import Lib.General.Groups.ProfiniteCharacters
import Lib.General.NumberTheory.PadicLimitsValuation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuous unramified local Galois characters

This file constructs the unique continuous unramified character
`η : decompGroup Gal(New.Ω/F) A →* K'ˣ` sending every geometric Frobenius `s`
(`New.IsFrob A v.q s.val⁻¹`) to a unit `α ∈ K'` with `‖ιK α‖ = 1`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New Filter Topology
open scoped NumberField

section UnramifiedChar

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [Algebra F New.Ω]
  {A : New.ClosurePlace}

/-- View `New.IsFrob A q s.val⁻¹` as `New.IsFrob A q s⁻¹` for `s : decompGroup Gal(New.Ω/F) A`. -/
private lemma isFrob_decompGroup_inv {q : ℕ} {s : New.decompGroup Gal(New.Ω/F) A}
    (hs : New.IsFrob A q s.val⁻¹) : New.IsFrob A q s⁻¹ :=
  ⟨s⁻¹.property, fun x hx ↦ hs.2 x hx⟩

variable [NumberField F] {v : New.FinPlace F}

/-- For a finite-order unit `u` of a finite ring `R`, an unramified `ℚ/ℤ`-character of
`decompGroup Gal(New.Ω/F) A` killed by `orderOf u` lifts to a homomorphism `D →* Rˣ` with open
kernel. -/
private lemma exists_hom_quotient (hAv : New.IsPlaceOver A v)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    {R : Type*} [CommRing R] [Finite R] (u : Rˣ) :
    ∃ ψ : New.decompGroup Gal(New.Ω/F) A →* Rˣ,
      ψ.ker.IsOpen ∧
      (∀ g ∈ New.inertiaGroup (New.decompGroup Gal(New.Ω/F) A) A, ψ g = 1) ∧
      ψ s₀ = u := by
  let _ : New.IsLocalGalois (New.decompGroup Gal(New.Ω/F) A)
      (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A :=
    hAv.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hcard : New.residueCard (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A = v.q :=
    hAv.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)
  have hφ : New.IsFrob A (New.residueCard (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A)
      s₀⁻¹ := by
    rw [hcard]
    exact isFrob_decompGroup_inv hs₀
  set m : ℕ := orderOf u
  have hm_pos : 0 < m := orderOf_pos u
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let χ : New.QZChar (New.decompGroup Gal(New.Ω/F) A) :=
    New.unramifiedCharOfFrobValue hφ (New.QZ.ofZMod m (-1))
  have hχ_spec := New.unramifiedCharOfFrobValue_spec hφ (New.QZ.ofZMod m (-1))
  have hχ_kill (g : New.decompGroup Gal(New.Ω/F) A) : m • χ.val g = 0 := by
    have h0 : m • χ = 0 := by
      change m • New.unramifiedCharOfFrobValue hφ (New.QZ.ofZMod m (-1)) = 0
      rw [← map_nsmul, ← map_nsmul]
      have hm_neg : m • (-1 : ZMod m) = 0 := by simp [nsmul_eq_mul, ZMod.natCast_self]
      rw [hm_neg, map_zero, map_zero]
    exact congrArg (fun f : New.QZChar _ ↦ f.val g) h0
  choose c hc using fun g ↦ New.QZ.exists_ofZMod (hχ_kill g)
  have hc_mul (g h : New.decompGroup Gal(New.Ω/F) A) : c (g * h) = c g + c h := by
    apply New.QZ.ofZMod_injective (n := m)
    rw [map_add, hc, hc, hc]
    exact congrArg Multiplicative.toAdd ((New.QZChar.toHom χ).map_mul g h)
  have hc_one : c 1 = 0 := by
    apply New.QZ.ofZMod_injective (n := m)
    rw [map_zero, hc]
    exact congrArg Multiplicative.toAdd (New.QZChar.toHom χ).map_one
  have hc_s₀ : c s₀ = 1 := by
    apply New.QZ.ofZMod_injective (n := m)
    rw [hc]
    have hinv : χ.val s₀ + χ.val s₀⁻¹ = 0 := by
      have h1 := congrArg Multiplicative.toAdd ((New.QZChar.toHom χ).map_mul s₀ s₀⁻¹)
      rw [mul_inv_cancel, map_one] at h1
      exact h1.symm
    rw [hχ_spec.2] at hinv
    have h2 : χ.val s₀ = -New.QZ.ofZMod m (-1) := eq_neg_of_add_eq_zero_left hinv
    rw [h2, ← map_neg, neg_neg]
  have hc_inert : ∀ g ∈ New.inertiaGroup (New.decompGroup Gal(New.Ω/F) A) A, c g = 0 := by
    intro g hg
    apply New.QZ.ofZMod_injective (n := m)
    rw [map_zero, hc]
    exact hχ_spec.1 g hg
  let ψ : New.decompGroup Gal(New.Ω/F) A →* Rˣ :=
    { toFun := fun g ↦ u ^ (c g).val
      map_one' := by simp [hc_one]
      map_mul' := fun g h ↦ by
        rw [hc_mul, ← pow_add, pow_eq_pow_iff_modEq]
        exact (ZMod.val_add (c g) (c h)).symm ▸ Nat.mod_modEq _ m }
  refine ⟨ψ, ?_, fun g hg ↦ by simp [ψ, hc_inert g hg], ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := New.QZChar.ker χ) (fun g hg ↦ ?_) (New.QZChar.isOpen_ker χ)
    have hcg : c g = 0 := by
      apply New.QZ.ofZMod_injective (n := m)
      rw [map_zero, hc]
      exact congrArg Multiplicative.toAdd hg
    simp [ψ, MonoidHom.mem_ker, hcg]
  · change u ^ (c s₀).val = u
    rw [hc_s₀]
    conv_rhs => rw [← pow_one u]
    rw [pow_eq_pow_iff_modEq]
    change (1 : ZMod m).val ≡ 1 [MOD m]
    rw [← Nat.cast_one (R := ZMod m), ZMod.val_natCast]
    exact Nat.mod_modEq 1 m

variable {K' : Type} [Field K'] [Algebra ℚ_[ℓ] K']

/-- Any two continuous unramified homomorphisms `decompGroup →* K'ˣ` taking the same value at a
geometric Frobenius are equal. -/
lemma unramifiedChar_eq_of_continuous (hAv : New.IsPlaceOver A v)
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    {η₁ η₂ : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (h₁_cont : Continuous (fun g ↦ ιK (η₁ g : K')))
    (h₂_cont : Continuous (fun g ↦ ιK (η₂ g : K')))
    (h₁_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η₁ g = 1)
    (h₂_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η₂ g = 1)
    (h_frob : η₁ s₀ = η₂ s₀) :
    η₁ = η₂ := by
  let _ : New.IsLocalGalois (New.decompGroup Gal(New.Ω/F) A)
      (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A :=
    hAv.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hcard : New.residueCard (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A = v.q :=
    hAv.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)
  have hφ : New.IsFrob A (New.residueCard (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)) A)
      s₀⁻¹ := by
    rw [hcard]
    exact isFrob_decompGroup_inv hs₀
  have h_dense := (hAv.isLocalGalois_decompGroup Gal(New.Ω/F)).denseRange_frob_pow_mul_inertia hφ
  have h_eq_fun : (fun g ↦ ιK (η₁ g : K')) = (fun g ↦ ιK (η₂ g : K')) := by
    refine h_dense.equalizer h₁_cont h₂_cont (funext fun ⟨n, i⟩ ↦ ?_)
    have hi₁ : η₁ i.1 = 1 := h₁_inert i.1 i.2
    have hi₂ : η₂ i.1 = 1 := h₂_inert i.1 i.2
    simp [map_mul, map_pow, map_inv, hi₁, hi₂, h_frob]
  ext g
  exact ιK.injective (congrFun h_eq_fun g)

/-- Construct the continuous unramified local character `η : decompGroup Gal(New.Ω/F) A →* K'ˣ`
with `η(s) = α` for every geometric Frobenius `s` (`IsFrob A v.q s⁻¹`), given `‖ιK α‖ = 1`. -/
lemma exists_unramifiedChar [Algebra ℤ_[ℓ] K'] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K']
    [Module.Finite ℚ_[ℓ] K'] (hAv : New.IsPlaceOver A v)
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {α : K'} (hα : ‖ιK α‖ = 1)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹) :
    ∃ η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ,
      Continuous (fun g ↦ ιK (η g : K')) ∧
      Continuous (Units.map ιK.toMonoidHom |>.comp η) ∧
      (∀ g : New.decompGroup Gal(New.Ω/F) A,
        g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1) ∧
      (∀ s : New.decompGroup Gal(New.Ω/F) A,
        New.IsFrob A v.q s.val⁻¹ → (η s : K') = α) := by
  classical
  let D := New.decompGroup Gal(New.Ω/F) A
  let _ : New.IsLocalGalois D (New.fixedFieldOf D) A := hAv.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hcard : New.residueCard (New.fixedFieldOf D) A = v.q :=
    hAv.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)
  have hφ : New.IsFrob A (New.residueCard (New.fixedFieldOf D) A) s₀⁻¹ := by
    rw [hcard]
    exact isFrob_decompGroup_inv hs₀
  have h_dense := (hAv.isLocalGalois_decompGroup Gal(New.Ω/F)).denseRange_frob_pow_mul_inertia hφ
  let bK := Module.finBasis ℚ_[ℓ] K'
  obtain ⟨O, hO⟩ := New.CoeffRing.exists_mem_of_mem_adjoin (ℓ := ℓ)
    (Finset.univ.image fun i ↦ ιK (bK i))
  have h_in_O (x : K') (hx : ‖ιK x‖ ≤ 1) : ιK x ∈ O.val := by
    refine hO (ιK x) ?_ hx
    have h_eq : ιK x = ∑ i, bK.repr x i • ιK (bK i) := by
      conv_lhs => rw [← bK.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul ιK _ _
    rw [h_eq]
    refine sum_mem fun i _ ↦ ?_
    have hmem : ιK (bK i) ∈ (Finset.univ.image (fun j ↦ ιK (bK j)) : Set (PadicAlgCl ℓ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun j ↦ ιK (bK j)) (Finset.mem_univ i))
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem _ (bK.repr x i)) (IntermediateField.subset_adjoin ℚ_[ℓ] _ hmem)
  let uO : (↑O)ˣ := ((New.CoeffRing.isUnit_iff_norm_eq_one ⟨ιK α, h_in_O α hα.le⟩).mpr hα).unit
  let I (n : ℕ) : Ideal ↑O := Ideal.span {(ℓ : ↑O) ^ n}
  have hI_ne (n : ℕ) : I n ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨(ℓ : ↑O) ^ n, Ideal.mem_span_singleton_self _, pow_ne_zero n ?_⟩
    intro h0
    have h1 : ((ℓ : ↑O) : PadicAlgCl ℓ) = 0 := congrArg Subtype.val h0
    exact (Fact.out : ℓ.Prime).ne_zero (by simpa using h1)
  have _ (n : ℕ) : Finite (↑O ⧸ I n) := Ring.HasFiniteQuotients.finiteQuotient (hI_ne n)
  have hψ_exists (n : ℕ) :
      ∃ ψ : D →* (↑O ⧸ I n)ˣ,
        ψ.ker.IsOpen ∧
        (∀ g ∈ New.inertiaGroup D A, ψ g = 1) ∧
        ψ s₀ = Units.map (Ideal.Quotient.mk (I n)).toMonoidHom uO :=
    exists_hom_quotient hAv hs₀ (Units.map (Ideal.Quotient.mk (I n)).toMonoidHom uO)
  choose ψ hψ_open hψ_inert hψ_frob using hψ_exists
  have hψ_compat {n m : ℕ} (hnm : n ≤ m) (g : D) :
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ℓ : ↑O) hnm))
        (ψ m g : ↑O ⧸ I m) = (ψ n g : ↑O ⧸ I n) := by
    let fac := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ℓ : ↑O) hnm))
    let _ : TopologicalSpace (↑O ⧸ I n) := ⊥
    have _ : DiscreteTopology (↑O ⧸ I n) := ⟨rfl⟩
    let _ : TopologicalSpace (↑O ⧸ I m) := ⊥
    have _ : DiscreteTopology (↑O ⧸ I m) := ⟨rfl⟩
    have hc₁ : Continuous (fun x : D ↦ fac (ψ m x : ↑O ⧸ I m)) :=
      continuous_of_discreteTopology.comp (Units.continuous_val.comp ((ψ m).continuous_of_isOpen_ker (hψ_open m)))
    have hc₂ : Continuous (fun x : D ↦ (ψ n x : ↑O ⧸ I n)) :=
      Units.continuous_val.comp ((ψ n).continuous_of_isOpen_ker (hψ_open n))
    have h_eq := h_dense.equalizer hc₁ hc₂ (funext fun ⟨k, i⟩ ↦ ?_)
    · exact congrFun h_eq g
    · have hi₁ : ψ m i.1 = 1 := hψ_inert m i.1 i.2
      have hi₂ : ψ n i.1 = 1 := hψ_inert n i.1 i.2
      have hf₁ : ψ m s₀⁻¹ = (Units.map (Ideal.Quotient.mk (I m)).toMonoidHom uO)⁻¹ := by
        rw [map_inv, hψ_frob m]
      have hf₂ : ψ n s₀⁻¹ = (Units.map (Ideal.Quotient.mk (I n)).toMonoidHom uO)⁻¹ := by
        rw [map_inv, hψ_frob n]
      simp only [Function.comp_apply, map_mul, map_pow, hi₁, hi₂, hf₁, hf₂, mul_one,
        Units.val_pow_eq_pow_val]
      congr 1
  choose a ha using fun (n : ℕ) (g : D) ↦ Ideal.Quotient.mk_surjective (I := I n) (ψ n g : ↑O ⧸ I n)
  have h_norm_ell : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    have h1 : ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (ℓ : ℚ_[ℓ])‖ = ‖(ℓ : ℚ_[ℓ])‖ :=
      norm_algebraMap' (PadicAlgCl ℓ) (ℓ : ℚ_[ℓ])
    rw [map_natCast] at h1
    rw [h1, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
  have h_mem_I {n : ℕ} {x : ↑O} : x ∈ I n ↔ ‖x.val‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n := by
    simp only [I, Ideal.mem_span_singleton, New.CoeffRing.dvd_iff_norm_le, SubmonoidClass.coe_pow,
      norm_pow]
    rfl
  have h_cauchy (g : D) : CauchySeq (fun n ↦ a n g) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h_norm_ell
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h_diff_I : a m g - a n g ∈ I N := by
      have h1 : Ideal.Quotient.mk (I N) (a m g) = (ψ N g : ↑O ⧸ I N) := by
        rw [← hψ_compat hm g, ← ha m g]; rfl
      have h2 : Ideal.Quotient.mk (I N) (a n g) = (ψ N g : ↑O ⧸ I N) := by
        rw [← hψ_compat hn g, ← ha n g]; rfl
      exact Ideal.Quotient.eq.mp (h1.trans h2.symm)
    calc dist (a m g) (a n g) = ‖(a m g - a n g : ↑O).val‖ := by simp [dist_eq_norm]
      _ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ N := h_mem_I.mp h_diff_I
      _ < ε := hN
  let ηO_val (g : D) : ↑O := limUnder Filter.atTop (fun n ↦ a n g)
  have h_tendsto (g : D) : Tendsto (fun n ↦ a n g) atTop (𝓝 (ηO_val g)) :=
    (cauchySeq_tendsto_of_complete (h_cauchy g)).choose_spec |> fun h ↦
      tendsto_nhds_limUnder ⟨_, h⟩
  have h_mod (n : ℕ) (g : D) : Ideal.Quotient.mk (I n) (ηO_val g) = (ψ n g : ↑O ⧸ I n) := by
    rw [← ha n g, Ideal.Quotient.eq]
    have h_closed : IsClosed {x : ↑O | ‖(x - a n g : ↑O).val‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n} :=
      isClosed_le (continuous_norm.comp (continuous_subtypeVal.comp (continuous_id.sub continuous_const)))
        continuous_const
    have h_ev : ∀ᶠ m in atTop, ‖(a m g - a n g : ↑O).val‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n := by
      filter_upwards [Filter.eventually_ge_atTop n] with m hnm
      refine h_mem_I.mp (Ideal.Quotient.eq.mp ?_)
      rw [ha n g, ← hψ_compat hnm g, ← ha m g]; rfl
    exact h_mem_I.mpr (h_closed.mem_of_tendsto (h_tendsto g) h_ev)
  have h_eq_of_mod {x y : ↑O} (h : ∀ n : ℕ, Ideal.Quotient.mk (I n) x = Ideal.Quotient.mk (I n) y) :
      x = y := by
    apply Subtype.ext
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h_norm_ell
    have h_le : ‖(x - y : ↑O).val‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n :=
      h_mem_I.mp (Ideal.Quotient.eq.mp (h n))
    exact h_le.trans (hn.le.trans (by linarith))
  have h_one : ηO_val 1 = 1 :=
    h_eq_of_mod fun n ↦ by rw [h_mod n 1, map_one, Units.val_one, map_one]
  have h_mul (g h : D) : ηO_val (g * h) = ηO_val g * ηO_val h :=
    h_eq_of_mod fun n ↦ by rw [h_mod n, map_mul, map_mul, Units.val_mul, h_mod n, h_mod n]
  have h_cont_O : Continuous ηO_val := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h_norm_ell
    have h_open : IsOpen {h : D | ψ n h = ψ n g} := by
      have h_eq : {h : D | ψ n h = ψ n g} = (fun h ↦ g⁻¹ * h) ⁻¹' (ψ n).ker := by
        ext h
        change ψ n h = ψ n g ↔ ψ n (g⁻¹ * h) = 1
        rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
      rw [h_eq]
      exact (hψ_open n).preimage (continuous_const.mul continuous_id)
    filter_upwards [h_open.mem_nhds rfl] with h hh
    have h_mod_eq : Ideal.Quotient.mk (I n) (ηO_val h) = Ideal.Quotient.mk (I n) (ηO_val g) := by
      rw [h_mod n h, h_mod n g, hh]
    calc dist (ηO_val h) (ηO_val g) = ‖(ηO_val h - ηO_val g : ↑O).val‖ := by simp [dist_eq_norm]
      _ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n := h_mem_I.mp (Ideal.Quotient.eq.mp h_mod_eq)
      _ < ε := hn
  have h_inert_O (g : D) (hg : g ∈ New.inertiaGroup D A) : ηO_val g = 1 :=
    h_eq_of_mod fun n ↦ by rw [h_mod n g, hψ_inert n g hg, Units.val_one, map_one]
  have h_frob_O : ηO_val s₀ = uO.val :=
    h_eq_of_mod fun n ↦ by rw [h_mod n s₀, hψ_frob n]; rfl
  let RK : Submodule ℤ_[ℓ] ↑O :=
    (ιK.range.toSubmodule.restrictScalars ℤ_[ℓ]).comap O.val.val.toLinearMap
  have _ : Module.Finite ℤ_[ℓ] RK := Module.Finite.of_injective RK.subtype Subtype.val_injective
  have hRK_closed : IsClosed (RK : Set ↑O) :=
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian RK)).isClosed
  have h_mem_range (g : D) : (ηO_val g).val ∈ ιK.range := by
    have hS_closed : IsClosed {x : D | x ∈ ηO_val ⁻¹' (RK : Set ↑O)} :=
      hRK_closed.preimage h_cont_O
    refine isClosed_property h_dense hS_closed (fun ⟨k, i⟩ ↦ ?_) g
    have h_s₀_inv : ηO_val s₀⁻¹ = ((uO⁻¹ : (↑O)ˣ) : ↑O) := by
      have : ηO_val s₀⁻¹ * ηO_val s₀ = 1 := by rw [← h_mul, inv_mul_cancel, h_one]
      rw [h_frob_O] at this
      exact uO.isUnit.mul_right_cancel (this.trans uO.inv_mul.symm)
    have h_val : ηO_val (s₀⁻¹ ^ k * i.1) = ((uO⁻¹ : (↑O)ˣ) : ↑O) ^ k := by
      have hpow : ∀ m : ℕ, ηO_val (s₀⁻¹ ^ m) = ((uO⁻¹ : (↑O)ˣ) : ↑O) ^ m := by
        intro m
        induction m with
        | zero => simp [h_one]
        | succ m ih => rw [pow_succ, h_mul, ih, h_s₀_inv, pow_succ]
      rw [h_mul, hpow, h_inert_O i.1 i.2, mul_one]
    change (ηO_val (s₀⁻¹ ^ k * i.1)).val ∈ ιK.range
    rw [h_val, SubmonoidClass.coe_pow]
    refine pow_mem ?_ k
    have h_inv_eq : (((uO⁻¹ : (↑O)ˣ) : ↑O) : PadicAlgCl ℓ) = ιK α⁻¹ := by
      have hα_ne : ιK α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hα; exact zero_ne_one hα
      apply mul_left_cancel₀ hα_ne
      have hmul : (uO.val : ↑O).val * (((uO⁻¹ : (↑O)ˣ) : ↑O) : PadicAlgCl ℓ) = 1 := by
        exact_mod_cast congrArg Subtype.val uO.mul_inv
      calc ιK α * (((uO⁻¹ : (↑O)ˣ) : ↑O) : PadicAlgCl ℓ)
          = (uO.val : ↑O).val * (((uO⁻¹ : (↑O)ˣ) : ↑O) : PadicAlgCl ℓ) := rfl
        _ = 1 := hmul
        _ = ιK α * ιK α⁻¹ := by
            rw [← map_mul, mul_inv_cancel₀ (fun h0 ↦ hα_ne (by simp [h0])), map_one]
    rw [h_inv_eq]
    exact ⟨α⁻¹, rfl⟩
  choose η_fun hη_fun using h_mem_range
  have hη_one : η_fun 1 = 1 := ιK.injective (by rw [hη_fun, h_one, map_one]; rfl)
  have hη_mul (g h : D) : η_fun (g * h) = η_fun g * η_fun h :=
    ιK.injective (by rw [hη_fun, h_mul, map_mul, hη_fun, hη_fun]; rfl)
  let η : D →* K'ˣ :=
    MonoidHom.toHomUnits { toFun := η_fun, map_one' := hη_one, map_mul' := hη_mul }
  have hη_val (g : D) : ιK (η g : K') = (ηO_val g).val := hη_fun g
  have hη_cont : Continuous (fun g : D ↦ ιK (η g : K')) := by
    have h_eq : (fun g : D ↦ ιK (η g : K')) = Subtype.val ∘ ηO_val := funext hη_val
    rw [h_eq]
    exact continuous_subtypeVal.comp h_cont_O
  have hη_units_cont : Continuous ((Units.map ιK.toMonoidHom).comp η) := by
    rw [Units.continuous_iff]
    refine ⟨hη_cont, ?_⟩
    have h_inv_fn : (fun g : D ↦ ((((Units.map ιK.toMonoidHom).comp η g)⁻¹ : (PadicAlgCl ℓ)ˣ) :
        PadicAlgCl ℓ)) = fun g : D ↦ ιK (η g⁻¹ : K') := by
      ext g
      simp [map_inv]
    rw [h_inv_fn]
    exact hη_cont.comp continuous_inv
  have hη_inert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1 := by
    intro g hg
    apply Units.ext
    apply ιK.injective
    change ιK (η g : K') = ιK (1 : K')
    rw [hη_val, h_inert_O g hg, map_one]
    rfl
  have hη_s₀ : (η s₀ : K') = α := by
    apply ιK.injective
    change ιK (η s₀ : K') = ιK α
    rw [hη_val, h_frob_O]
    rfl
  refine ⟨η, hη_cont, hη_units_cont, hη_inert, fun s hs ↦ ?_⟩
  have h_diff : (s₀ * s⁻¹).val ∈ New.inertiaGroup Gal(New.Ω/F) A := by
    have h1 := hs₀.inv_mul_mem_inertiaGroup hs
    simpa [mul_inv_rev] using h1
  have h_eq : η (s₀ * s⁻¹) = 1 := hη_inert (s₀ * s⁻¹) h_diff
  have h_eq' : η s = η s₀ := by
    rw [map_mul, map_inv, mul_inv_eq_one] at h_eq
    exact h_eq.symm
  rw [h_eq', hη_s₀]

end UnramifiedChar

end Lib.HilbertGalois.Local
