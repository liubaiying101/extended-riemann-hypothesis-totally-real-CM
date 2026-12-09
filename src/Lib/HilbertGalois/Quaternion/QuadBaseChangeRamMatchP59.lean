module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma resField_sq_add_mul_sq_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {u_Δ t_u : New.ResField (w.below F)}
    (hu_ne : u_Δ ≠ 0) (ht_ne : t_u ≠ 0)
    (hu : ¬ IsSquare (-u_Δ)) (ht : ¬ IsSquare t_u) :
    ∃ x y : New.ResField (w.below F), x ≠ 0 ∧ x ^ 2 + u_Δ * y ^ 2 = t_u := by
  let v := w.below F
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have h2_res : (2 : New.ResField v) ≠ 0 := by
    intro h0
    have hres0 : IsLocalRing.residue (New.LocInt v) 2 = 0 := by simpa only [map_ofNat] using h0
    have hlt : Valued.v (2 : New.LocField v) < 1 :=
      (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff (2 : New.LocInt v)).mp hres0)
    exact hlt.ne h2v
  have hnonsq_div {a b : New.ResField v} (ha_ne : a ≠ 0) (hb_ne : b ≠ 0)
      (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a / b) := by
    obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective a
    obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective b
    have ha₀_v : Valued.v (a₀ : New.LocField v) = 1 := by
      by_contra! hne
      have hlt : Valued.v (a₀ : New.LocField v) < 1 := lt_of_le_of_ne a₀.2 hne
      exact ha_ne (ha₀ ▸ (IsLocalRing.residue_eq_zero_iff a₀).mpr
        ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt))
    have hb₀_v : Valued.v (b₀ : New.LocField v) = 1 := by
      by_contra! hne
      have hlt : Valued.v (b₀ : New.LocField v) < 1 := lt_of_le_of_ne b₀.2 hne
      exact hb_ne (hb₀ ▸ (IsLocalRing.residue_eq_zero_iff b₀).mpr
        ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt))
    let au : (New.LocField v)ˣ := Units.mk0 a₀.1 (Valued.v.zero_iff.not.mp (ha₀_v ▸ one_ne_zero))
    let bu : (New.LocField v)ˣ := Units.mk0 b₀.1 (Valued.v.zero_iff.not.mp (hb₀_v ▸ one_ne_zero))
    have hχa : localQuadChar F d w hwσ au = -1 := by
      rcases localQuadChar_sq w hwσ au with h1 | hm1
      · exact absurd (ha₀ ▸ (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram au ha₀_v).mp h1) ha
      · exact hm1
    have hχb : localQuadChar F d w hwσ bu = -1 := by
      rcases localQuadChar_sq w hwσ bu with h1 | hm1
      · exact absurd (hb₀ ▸ (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram bu hb₀_v).mp h1) hb
      · exact hm1
    have hχbinv : localQuadChar F d w hwσ bu⁻¹ = -1 := by
      have hmul := localQuadChar_mul hd hd8 hσ w hwσ hram bu bu⁻¹
      have h1 : localQuadChar F d w hwσ 1 = 1 := by
        simp only [localQuadChar]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp⟩ h
      rw [mul_inv_cancel, h1, hχb] at hmul
      rcases localQuadChar_sq w hwσ bu⁻¹ with h | h
      · rw [h] at hmul; norm_num at hmul
      · exact h
    have hab_v : Valued.v ((au * bu⁻¹ : (New.LocField v)ˣ) : New.LocField v) = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      simp only [au, bu, Units.val_mk0, ha₀_v, hb₀_v, inv_one, mul_one]
    have hχab : localQuadChar F d w hwσ (au * bu⁻¹) = 1 := by
      rw [localQuadChar_mul hd hd8 hσ w hwσ hram, hχa, hχbinv]; norm_num
    have hsq := (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram (au * bu⁻¹) hab_v).mp hχab
    have hres_eq : IsLocalRing.residue (New.LocInt v) ⟨(au * bu⁻¹).1, hab_v.le⟩ = a / b := by
      have hmul_b : IsLocalRing.residue (New.LocInt v) ⟨(au * bu⁻¹).1, hab_v.le⟩ * b = a := by
        rw [← hb₀, ← map_mul, ← ha₀]
        congr 1; apply Subtype.ext
        change (au.1 * bu.1⁻¹) * b₀.1 = a₀.1
        dsimp only [au, bu]
        rw [Units.val_mk0, Units.val_mk0, mul_assoc, inv_mul_cancel₀
          (Valued.v.zero_iff.not.mp (hb₀_v ▸ one_ne_zero)), mul_one]
      exact eq_div_of_mul_eq hb_ne hmul_b
    rwa [hres_eq] at hsq
  by_cases hdiv : IsSquare (t_u / u_Δ)
  · obtain ⟨y₀, hy₀⟩ := hdiv
    have hu_ns : ¬ IsSquare u_Δ := fun ⟨r, hr⟩ ↦ ht ⟨r * y₀, calc
      t_u = u_Δ * (t_u / u_Δ) := (mul_div_cancel₀ _ hu_ne).symm
      _ = (r * r) * (y₀ * y₀) := by rw [← hy₀, hr]
      _ = (r * y₀) * (r * y₀) := by ring⟩
    have hm1_sq : IsSquare (-1 : New.ResField v) := by
      simpa [neg_div, div_self hu_ne] using hnonsq_div (neg_ne_zero.mpr hu_ne) hu_ne hu hu_ns
    have h1t_ne : 1 + t_u ≠ 0 := fun h0 ↦ ht (by
      rw [show t_u = -1 from eq_neg_of_add_eq_zero_right h0]; exact hm1_sq)
    refine ⟨2 * t_u / (1 + t_u), y₀ * (1 - t_u) / (1 + t_u),
      div_ne_zero (mul_ne_zero h2_res ht_ne) h1t_ne, ?_⟩
    have huy₀ : u_Δ * (y₀ * y₀) = t_u := by rw [← hy₀, mul_div_cancel₀ _ hu_ne]
    field_simp [h1t_ne]
    linear_combination (1 - t_u) ^ 2 * huy₀
  · let S : Finset (New.ResField v) := Finset.univ.image (fun x : New.ResField v ↦ x ^ 2)
    let T : Finset (New.ResField v) := Finset.univ.image (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2)
    have hS0 : (0 : New.ResField v) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hT0 : t_u ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hS_sum : ∑ s ∈ S, (Finset.univ.filter (fun x : New.ResField v ↦ x ^ 2 = s)).card =
        Fintype.card (New.ResField v) := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun x : New.ResField v ↦ x ^ 2)
        (fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)).symm
    have hT_sum : ∑ t' ∈ T, (Finset.univ.filter (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2 = t')).card =
        Fintype.card (New.ResField v) := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2)
        (fun y _ ↦ Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)).symm
    have hS_fib0 : (Finset.univ.filter (fun x : New.ResField v ↦ x ^ 2 = 0)).card = 1 := by
      rw [show Finset.univ.filter (fun x : New.ResField v ↦ x ^ 2 = 0) = {0} by
        ext x; simp]
      simp
    have hS_fib_nz {s : New.ResField v} (hs : s ∈ S.erase 0) :
        (Finset.univ.filter (fun x : New.ResField v ↦ x ^ 2 = s)).card = 2 := by
      rw [Finset.mem_erase] at hs
      obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hs.2
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hs.1 (by rw [← hx₀, h0, zero_pow two_ne_zero])
      have hne_neg : x₀ ≠ -x₀ := fun heq ↦ hx₀_ne ((mul_eq_zero.mp (by linear_combination heq : 2 * x₀ = 0)).resolve_left h2_res)
      rw [show Finset.univ.filter (fun x : New.ResField v ↦ x ^ 2 = s) = {x₀, -x₀} by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hx₀, sq_eq_sq_iff_eq_or_eq_neg]]
      exact Finset.card_pair hne_neg
    have hT_fib0 : (Finset.univ.filter (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2 = t_u)).card = 1 := by
      rw [show Finset.univ.filter (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2 = t_u) = {0} by
        ext y; simp [sub_eq_self, mul_eq_zero, hu_ne]]
      simp
    have hT_fib_nz {t' : New.ResField v} (ht' : t' ∈ T.erase t_u) :
        (Finset.univ.filter (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2 = t')).card = 2 := by
      rw [Finset.mem_erase] at ht'
      obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp ht'.2
      have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ ht'.1 (by rw [← hy₀, h0]; ring)
      have hne_neg : y₀ ≠ -y₀ := fun heq ↦ hy₀_ne ((mul_eq_zero.mp (by linear_combination heq : 2 * y₀ = 0)).resolve_left h2_res)
      rw [show Finset.univ.filter (fun y : New.ResField v ↦ t_u - u_Δ * y ^ 2 = t') = {y₀, -y₀} by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hy₀]
        constructor
        · intro heq
          have hsq : y ^ 2 = y₀ ^ 2 := (mul_left_cancel₀ hu_ne (by linear_combination -heq : u_Δ * y ^ 2 = u_Δ * y₀ ^ 2))
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · rintro (rfl | rfl) <;> ring]
      exact Finset.card_pair hne_neg
    have hS_eq : 1 + 2 * (S.card - 1) = Fintype.card (New.ResField v) := by
      rw [← hS_sum, ← Finset.add_sum_erase S _ hS0, hS_fib0,
        Finset.sum_congr rfl fun s hs ↦ hS_fib_nz hs, Finset.sum_const,
        Finset.card_erase_of_mem hS0, smul_eq_mul, mul_comm]
    have hT_eq : 1 + 2 * (T.card - 1) = Fintype.card (New.ResField v) := by
      rw [← hT_sum, ← Finset.add_sum_erase T _ hT0, hT_fib0,
        Finset.sum_congr rfl fun t' ht' ↦ hT_fib_nz ht', Finset.sum_const,
        Finset.card_erase_of_mem hT0, smul_eq_mul, mul_comm]
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hS0⟩
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨t_u, hT0⟩
    have hgt : Fintype.card (New.ResField v) < S.card + T.card := by omega
    have hnd : ¬ Disjoint S T := fun hd_st ↦
      (hgt.trans_le (by rw [← Finset.card_union_of_disjoint hd_st]; exact Finset.card_le_univ _)).false
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨z, hzS, hzT⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨y, _, hyz⟩ := Finset.mem_image.mp hzT
    have hsum : x ^ 2 + u_Δ * y ^ 2 = t_u := by linear_combination -hyz
    have hx_ne : x ≠ 0 := fun h0 ↦ hdiv ⟨y, by
      rw [h0, zero_pow two_ne_zero, zero_add] at hsum
      exact (eq_div_of_mul_eq hu_ne (by linear_combination hsum : (y * y) * u_Δ = t_u)).symm⟩
    exact ⟨x, y, hx_ne, hsum⟩

lemma elliptic_twisted_canon_conj {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {t Δ : New.LocField (w.below F)}
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ γ₀' : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hnorm₀' : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀' * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀')
    (hΔ_nsw : ¬ IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    ∃ H : GL (Fin 2) (New.LocField w),
      H⁻¹ * γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) H = γ₀' ∧
      ∀ z ∈ Subgroup.centralizer {δ₀},
        H * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) z =
          Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) z * H := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  have hΔw_ne : ι Δ ≠ 0 := fun h0 ↦ hΔ_nsw ⟨0, by dsimp [ι] at h0; simp [h0]⟩
  have hι_δ₀ : (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [ι_loc, hδ₀]
  have hreg_w : (ι_loc δ₀).1.trace ^ 2 ≠ 4 * (ι_loc δ₀).1.det := by
    rw [hι_δ₀, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    intro h0
    exact hΔw_ne ((mul_eq_zero.mp (by linear_combination h0 : 4 * ι Δ = 0)).resolve_left (by norm_num))
  have hγ₀_comm : γ₀ * ι_loc δ₀ = ι_loc δ₀ * γ₀ := γ_mul_incl_eq hσ w hwσ γ₀ δ₀ hnorm₀
  have hγ₀'_comm : γ₀' * ι_loc δ₀ = ι_loc δ₀ * γ₀' := γ_mul_incl_eq hσ w hwσ γ₀' δ₀ hnorm₀'
  have hσγ₀'_comm : σ_loc γ₀' * ι_loc δ₀ = ι_loc δ₀ * σ_loc γ₀' := by
    have hσδ : σ_loc (ι_loc δ₀) = ι_loc δ₀ := gl_map_gal_comp_incl w hwσ δ₀
    calc σ_loc γ₀' * ι_loc δ₀ = σ_loc γ₀' * σ_loc (ι_loc δ₀) := by rw [hσδ]
      _ = σ_loc (γ₀' * ι_loc δ₀) := (map_mul σ_loc _ _).symm
      _ = σ_loc (ι_loc δ₀ * γ₀') := by rw [hγ₀'_comm]
      _ = σ_loc (ι_loc δ₀) * σ_loc γ₀' := map_mul σ_loc _ _
      _ = ι_loc δ₀ * σ_loc γ₀' := by rw [hσδ]
  have hσ_sq : ∀ x : GL (Fin 2) (New.LocField w), σ_loc (σ_loc x) = x := fun x ↦ by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact locMap_gal_sq hσ w hwσ (x.1 i j)
  have hσγ₀_comm : σ_loc γ₀ * ι_loc δ₀ = ι_loc δ₀ * σ_loc γ₀ := by
    have hσδ : σ_loc (ι_loc δ₀) = ι_loc δ₀ := gl_map_gal_comp_incl w hwσ δ₀
    calc σ_loc γ₀ * ι_loc δ₀ = σ_loc γ₀ * σ_loc (ι_loc δ₀) := by rw [hσδ]
      _ = σ_loc (γ₀ * ι_loc δ₀) := (map_mul σ_loc _ _).symm
      _ = σ_loc (ι_loc δ₀ * γ₀) := by rw [hγ₀_comm]
      _ = ι_loc δ₀ * σ_loc γ₀ := by rw [map_mul, hσδ]
  have hcomm_pair (A B : GL (Fin 2) (New.LocField w))
      (hA : A * ι_loc δ₀ = ι_loc δ₀ * A) (hB : B * ι_loc δ₀ = ι_loc δ₀ * B) :
      A * B = B * A :=
    Units.ext (mat_comm_comm hreg_w (congrArg Units.val hA) (congrArg Units.val hB))
  have hγ₀'_σγ₀' : γ₀' * σ_loc γ₀' = σ_loc γ₀' * γ₀' :=
    hcomm_pair γ₀' (σ_loc γ₀') hγ₀'_comm hσγ₀'_comm
  by_cases hsum0 : γ₀.1 + (σ_loc γ₀').1 = 0
  · obtain ⟨π, _, _, hπσ, _, _⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
    let H : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) π * γ₀
    have hσπ : σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) π) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (-π) := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      have h00 : (Matrix.GeneralLinearGroup.scalar (Fin 2) π).1 0 0 = (π : New.LocField w) := rfl
      have h01 : (Matrix.GeneralLinearGroup.scalar (Fin 2) π).1 0 1 = 0 := rfl
      have h10 : (Matrix.GeneralLinearGroup.scalar (Fin 2) π).1 1 0 = 0 := rfl
      have h11 : (Matrix.GeneralLinearGroup.scalar (Fin 2) π).1 1 1 = (π : New.LocField w) := rfl
      have hm00 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 0 0 = -(π : New.LocField w) := rfl
      have hm01 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 0 1 = 0 := rfl
      have hm10 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 1 0 = 0 := rfl
      have hm11 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 1 1 = -(π : New.LocField w) := rfl
      change σ ((Matrix.GeneralLinearGroup.scalar (Fin 2) π).1 i j) =
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hm00, hm01, hm10, hm11]
      · exact hπσ
      · exact hπσ
    have hγ₀'_eq : γ₀' = -σ_loc γ₀ := by
      have h1 : σ_loc γ₀' = -γ₀ := by
        apply Units.ext; exact eq_neg_of_add_eq_zero_right hsum0
      have h2 := congrArg σ_loc h1
      rw [hσ_sq] at h2
      apply Units.ext
      change γ₀'.1 = -(σ_loc γ₀).1
      have hval := congrArg Units.val h2
      change γ₀'.1 = ((-γ₀).1).map σ at hval
      rw [hval]
      refine Matrix.ext fun i j ↦ map_neg σ _
    refine ⟨H, ?_, fun z hz ↦ ?_⟩
    · apply Units.ext
      change (H⁻¹ * γ₀ * σ_loc H).1 = γ₀'.1
      have hs_val (a : (New.LocField w)ˣ) (i j : Fin 2) :
          (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1 i j = if i = j then (a : New.LocField w) else 0 := rfl
      have hsc_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) π⁻¹ := by
        refine inv_eq_iff_mul_eq_one.mpr ?_
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_two, hs_val, hs_val, hs_val, hs_val]
        fin_cases i <;> fin_cases j <;> simp [π.ne_zero]
      have hsc_m1 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)).1 = (-1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
        rw [hsc_inv, Units.val_mul]
        refine Matrix.ext fun i j ↦ ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two, hs_val, hs_val, hs_val, hs_val]
        fin_cases i <;> fin_cases j <;> simp [π.ne_zero]
      have hG_eq : H⁻¹ * γ₀ * σ_loc H =
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹ *
            Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)) * σ_loc γ₀ := by
        calc H⁻¹ * γ₀ * σ_loc H
            = γ₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹ * γ₀) *
                Matrix.GeneralLinearGroup.scalar (Fin 2) (-π) * σ_loc γ₀ := by
                  dsimp only [H]; rw [mul_inv_rev, map_mul, hσπ]; simp only [mul_assoc]
          _ = γ₀⁻¹ * (γ₀ * (Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹) *
                Matrix.GeneralLinearGroup.scalar (Fin 2) (-π) * σ_loc γ₀ := by
                  rw [hsc_inv, scalar_comm_gl w π⁻¹ γ₀]
          _ = ((Matrix.GeneralLinearGroup.scalar (Fin 2) π)⁻¹ *
                Matrix.GeneralLinearGroup.scalar (Fin 2) (-π)) * σ_loc γ₀ := by
                  rw [hsc_inv]; simp only [mul_assoc, inv_mul_cancel_left]
      rw [hG_eq, Units.val_mul, hsc_m1, Matrix.neg_mul, Matrix.one_mul, hγ₀'_eq, Units.val_neg]
    · have hzδ : ι_loc z * ι_loc δ₀ = ι_loc δ₀ * ι_loc z := by
        rw [← map_mul, ← map_mul, hz δ₀ rfl]
      have hsc_comm : Matrix.GeneralLinearGroup.scalar (Fin 2) π * ι_loc z =
          ι_loc z * Matrix.GeneralLinearGroup.scalar (Fin 2) π :=
        scalar_comm_gl w π (ι_loc z)
      calc H * ι_loc z = Matrix.GeneralLinearGroup.scalar (Fin 2) π * (γ₀ * ι_loc z) := by
            dsimp only [H]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) π * (ι_loc z * γ₀) := by
            rw [hcomm_pair γ₀ (ι_loc z) hγ₀_comm hzδ]
        _ = ι_loc z * H := by
            dsimp only [H]; rw [← mul_assoc, hsc_comm, mul_assoc]
  · let M : Matrix (Fin 2) (Fin 2) (New.LocField w) := γ₀.1 + (σ_loc γ₀').1
    have hM_comm : M * (ι_loc δ₀).1 = (ι_loc δ₀).1 * M := by
      dsimp only [M]
      rw [add_mul, mul_add, ← Units.val_mul, hγ₀_comm, ← Units.val_mul, hσγ₀'_comm,
        Units.val_mul, Units.val_mul]
    have hM_form : M 1 1 = M 0 0 ∧ M 0 1 = ι Δ * M 1 0 := by
      have h00 := congrFun (congrFun hM_comm 0) 0
      have h10 := congrFun (congrFun hM_comm 1) 0
      rw [hι_δ₀] at h00 h10
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h10
      exact ⟨by linear_combination h10, by linear_combination h00⟩
    have hM_det : M.det ≠ 0 := by
      rw [Matrix.det_fin_two, hM_form.1, hM_form.2]
      intro hdet
      by_cases h10 : M 1 0 = 0
      · have h00 : M 0 0 = 0 := by
          simp [h10] at hdet; exact hdet
        apply hsum0
        refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
          simp [M, h00, h10, hM_form.1, hM_form.2]
      · apply hΔ_nsw
        refine ⟨M 0 0 / M 1 0, ?_⟩
        field_simp [h10]
        linear_combination -hdet
    let H : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM_det)
    have hσM : (σ_loc H).1 = (σ_loc γ₀).1 + γ₀'.1 := by
      have hσ_g (i j : Fin 2) : σ ((σ_loc γ₀').1 i j) = γ₀'.1 i j := by
        change (σ_loc (σ_loc γ₀')).1 i j = γ₀'.1 i j
        rw [hσ_sq γ₀']
      refine Matrix.ext fun i j ↦ ?_
      change σ (M i j) = (σ_loc γ₀).1 i j + γ₀'.1 i j
      dsimp only [M]
      rw [Matrix.add_apply, map_add, hσ_g i j]
      rfl
    have hH_mul : γ₀.1 * (σ_loc H).1 = H.1 * γ₀'.1 := by
      have h1 : γ₀.1 * (σ_loc γ₀).1 = (σ_loc γ₀').1 * γ₀'.1 := by
        rw [← Units.val_mul, ← Units.val_mul, ← hnorm₀, hnorm₀', hγ₀'_σγ₀']
      rw [hσM, mul_add, show H.1 = γ₀.1 + (σ_loc γ₀').1 from rfl, add_mul, h1, ← Units.val_mul, add_comm]
    refine ⟨H, ?_, fun z hz ↦ ?_⟩
    · apply Units.ext
      calc (H⁻¹ * γ₀ * σ_loc H).1 = H⁻¹.1 * (γ₀.1 * (σ_loc H).1) := by
            rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
        _ = H⁻¹.1 * (H.1 * γ₀'.1) := by rw [hH_mul]
        _ = γ₀'.1 := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    · have hzδ : ι_loc z * ι_loc δ₀ = ι_loc δ₀ * ι_loc z := by
        rw [← map_mul, ← map_mul, hz δ₀ rfl]
      exact Units.ext (mat_comm_comm hreg_w hM_comm (congrArg Units.val hzδ))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
