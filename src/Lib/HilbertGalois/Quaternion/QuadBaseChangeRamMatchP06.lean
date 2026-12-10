module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RamHeckeDecomp
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localConv_fiber_sum {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (Ksub U : Subgroup (GL (Fin 2) (New.LocField v))) (hKU : Ksub ≤ U)
    (hU_open : IsOpen (U : Set (GL (Fin 2) (New.LocField v))))
    (hfin_U : Finite (U ⧸ Ksub.subgroupOf U))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : ∀ g, ∀ k ∈ Ksub, φ₁ (g * k) = φ₁ g)
    (hφ₂ : ∀ g, ∀ k ∈ Ksub, φ₂ (k * g) = φ₂ g)
    {S : Set (GL (Fin 2) (New.LocField v))} (hS : IsCompact S) (hsupp : ∀ g, φ₁ g ≠ 0 → g ∈ S)
    (g : GL (Fin 2) (New.LocField v)) :
    letI := Fintype.ofFinite (U ⧸ Ksub.subgroupOf U)
    localConv v Ksub φ₁ φ₂ g =
      ∑' q : GL (Fin 2) (New.LocField v) ⧸ U,
        ∑ u : U ⧸ Ksub.subgroupOf U, φ₁ (q.out * u.out.1) * φ₂ ((q.out * u.out.1)⁻¹ * g) := by
  let _ := Fintype.ofFinite (U ⧸ Ksub.subgroupOf U)
  let G := GL (Fin 2) (New.LocField v)
  let e := quotientTowerEquiv Ksub U hKU
  let Fterm : (G ⧸ U) × (U ⧸ Ksub.subgroupOf U) → ℂ :=
    fun p ↦ φ₁ (p.1.out * p.2.out.1) * φ₂ ((p.1.out * p.2.out.1)⁻¹ * g)
  have hterm : ∀ p : (G ⧸ U) × (U ⧸ Ksub.subgroupOf U),
      φ₁ (e p).out * φ₂ ((e p).out⁻¹ * g) = Fterm p := fun ⟨q, u⟩ ↦ by
    have heq : e (q, u) = QuotientGroup.mk (q.out * u.out.1) := by
      conv_lhs => rw [← Quotient.out_eq' u]
      rfl
    have hk : (q.out * u.out.1)⁻¹ * (e (q, u)).out ∈ Ksub :=
      QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e (q, u))).symm)
    have h1 : (e (q, u)).out = (q.out * u.out.1) * ((q.out * u.out.1)⁻¹ * (e (q, u)).out) := by
      group
    have h2 : (e (q, u)).out⁻¹ * g =
        ((q.out * u.out.1)⁻¹ * (e (q, u)).out)⁻¹ * ((q.out * u.out.1)⁻¹ * g) := by
      group
    change φ₁ (e (q, u)).out * φ₂ ((e (q, u)).out⁻¹ * g) = _
    conv_lhs => arg 1; rw [h1, hφ₁ _ _ hk]
    conv_lhs => arg 2; rw [h2, hφ₂ _ _ (Ksub.inv_mem hk)]
  have hfin_q : {q : G ⧸ U | ∃ u : U ⧸ Ksub.subgroupOf U, Fterm (q, u) ≠ 0}.Finite := by
    refine (finite_coset_of_isCompact_isOpen U hU_open hS).subset fun q ⟨u, hu⟩ ↦ ?_
    exact ⟨u.out.1, u.out.2, hsupp _ (left_ne_zero_of_mul hu)⟩
  have hfin_p : (Function.support Fterm).Finite := by
    refine (hfin_q.prod Set.finite_univ).subset fun ⟨q, u⟩ hp ↦ ?_
    exact ⟨⟨u, hp⟩, Set.mem_univ _⟩
  have hsum : Summable Fterm := summable_of_ne_finset_zero (s := hfin_p.toFinset) fun x hx ↦ by
    simpa [Set.Finite.mem_toFinset, Function.mem_support] using hx
  calc localConv v Ksub φ₁ φ₂ g
      = ∑' p : (G ⧸ U) × (U ⧸ Ksub.subgroupOf U), φ₁ (e p).out * φ₂ ((e p).out⁻¹ * g) :=
        (Equiv.tsum_eq e fun r ↦ φ₁ r.out * φ₂ (r.out⁻¹ * g)).symm
    _ = ∑' p : (G ⧸ U) × (U ⧸ Ksub.subgroupOf U), Fterm p := tsum_congr hterm
    _ = ∑' q : G ⧸ U, ∑' u : U ⧸ Ksub.subgroupOf U, Fterm (q, u) :=
        hsum.tsum_prod' (fun q ↦ Summable.of_finite)
    _ = ∑' q : G ⧸ U, ∑ u : U ⧸ Ksub.subgroupOf U, Fterm (q, u) :=
        tsum_congr fun q ↦ tsum_fintype _

lemma localConv_support_mul {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    {S₁ S₂ : Set (GL (Fin 2) (New.LocField v))}
    (h1 : ∀ g, φ₁ g ≠ 0 → g ∈ S₁) (h2 : ∀ g, φ₂ g ≠ 0 → g ∈ S₂)
    {g : GL (Fin 2) (New.LocField v)} (hg : localConv v U φ₁ φ₂ g ≠ 0) :
    g ∈ S₁ * S₂ := by
  have hex : ∃ r : GL (Fin 2) (New.LocField v) ⧸ U, φ₁ r.out * φ₂ (r.out⁻¹ * g) ≠ 0 := by
    by_contra! h0
    exact hg (by simp [localConv, h0])
  obtain ⟨r, hr⟩ := hex
  exact ⟨r.out, h1 _ (left_ne_zero_of_mul hr), r.out⁻¹ * g, h2 _ (right_ne_zero_of_mul hr),
    by simp⟩

lemma doubleCoset_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (d : G) {U : Subgroup G} (hU : IsCompact (U : Set G)) :
    IsCompact (DoubleCoset.doubleCoset d (U : Set G) (U : Set G)) := by
  have h_eq : DoubleCoset.doubleCoset d (U : Set G) (U : Set G) =
      ((U : Set G) * ({d} : Set G)) * (U : Set G) := by
    ext g
    simp only [DoubleCoset.mem_doubleCoset, Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a * d, ⟨a, ha, d, rfl, rfl⟩, b, hb, rfl⟩
    · rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [h_eq]
  exact (hU.mul isCompact_singleton).mul hU

noncomputable def localIwahoriU1 (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (g : GL (Fin 2) (New.LocField (w.below F))) : ℂ :=
  let v := w.below F
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  if g ∈ DoubleCoset.doubleCoset d₁ (localIwahori v) (localIwahori v) then
    localQuadCharVal F d w hwσ ((g.det : New.LocField v) / g.1 1 1) else 0

noncomputable def localIwahoriU2 (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (g : GL (Fin 2) (New.LocField (w.below F))) : ℂ :=
  let v := w.below F
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  if g ∈ DoubleCoset.doubleCoset d₂ (localIwahori v) (localIwahori v) then
    localQuadCharVal F d w hwσ (g.1 0 0) else 0

noncomputable def localIwahoriTPow (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ℕ → GL (Fin 2) (New.LocField (w.below F)) → ℂ
  | 0 => fun g ↦ if g ∈ localIwahori (w.below F) then localQuadCharVal F d w hwσ (g.1 0 0) else 0
  | n + 1 => localConv (w.below F) (localIwahori (w.below F))
      (fun g ↦ localIwahoriU1 F d w hwσ g + localIwahoriU2 F d w hwσ g)
      (localIwahoriTPow F d w hwσ n)

lemma localIwahoriU_biEquiv {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    let v := w.below F
    let I_v := localIwahori v
    (∀ (u g : GL (Fin 2) (New.LocField v)), u ∈ I_v →
      localIwahoriU1 F d w hwσ (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * localIwahoriU1 F d w hwσ g ∧
      localIwahoriU1 F d w hwσ (g * u) =
        localIwahoriU1 F d w hwσ g * localQuadCharVal F d w hwσ (u.1 0 0) ∧
      localIwahoriU2 F d w hwσ (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * localIwahoriU2 F d w hwσ g ∧
      localIwahoriU2 F d w hwσ (g * u) =
        localIwahoriU2 F d w hwσ g * localQuadCharVal F d w hwσ (u.1 0 0)) := by
  intro v I_v u g hu
  have huI := localIwahori_diag_v_eq_one hu
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  have hd₁_dc (h : g ∈ DoubleCoset.doubleCoset d₁ I_v I_v) :
      Valued.v (g.1 1 1) = 1 ∧ Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 0 1) ≤ 1 := by
    rcases DoubleCoset.mem_doubleCoset.mp h with ⟨a, ha, b, hb, rfl⟩
    have haI := localIwahori_diag_v_eq_one ha
    have hbI := localIwahori_diag_v_eq_one hb
    have hd1_val : (d₁ : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
        Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1] := rfl
    have hϖ_v : Valued.v (New.uniformizer v : New.LocField v) = WithZero.exp (-1) :=
      New.v_uniformizer v
    have hϖ_lt : Valued.v (New.uniformizer v : New.LocField v) < 1 := by
      rw [hϖ_v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    have h11 : Valued.v ((a * d₁ * b).1 1 1) = 1 := by
      have hmul : (a * d₁ * b).1 1 1 =
          a.1 1 0 * (New.uniformizer v : New.LocField v) * b.1 0 1 + a.1 1 1 * b.1 1 1 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd1_val]
      have hterm1 : Valued.v (a.1 1 0 * (New.uniformizer v : New.LocField v) * b.1 0 1) < 1 := by
        rw [map_mul, map_mul]
        calc Valued.v (a.1 1 0) * Valued.v (New.uniformizer v : New.LocField v) * Valued.v (b.1 0 1)
            ≤ 1 * Valued.v (New.uniformizer v : New.LocField v) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right haI.2.2.1.le zero_le) (hbI.2.2.2 0 1)
          _ < 1 := by simp
      have hterm2 : Valued.v (a.1 1 1 * b.1 1 1) = 1 := by
        rw [map_mul, haI.2.1, hbI.2.1, mul_one]
      rw [hmul, Valued.v.map_add_of_distinct_val (by rw [hterm2]; exact hterm1.ne), hterm2]
      exact max_eq_right hterm1.le
    have h10 : Valued.v ((a * d₁ * b).1 1 0) < 1 := by
      have hmul : (a * d₁ * b).1 1 0 =
          a.1 1 0 * (New.uniformizer v : New.LocField v) * b.1 0 0 + a.1 1 1 * b.1 1 0 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd1_val]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, map_mul, hbI.1, mul_one]
        calc Valued.v (a.1 1 0) * Valued.v (New.uniformizer v : New.LocField v)
            ≤ 1 * Valued.v (New.uniformizer v : New.LocField v) :=
              mul_le_mul_of_nonneg_right haI.2.2.1.le zero_le
          _ < 1 := by simp
      · rw [map_mul, haI.2.1, one_mul]; exact hbI.2.2.1
    have h01 : Valued.v ((a * d₁ * b).1 0 1) ≤ 1 := by
      have hmul : (a * d₁ * b).1 0 1 =
          a.1 0 0 * (New.uniformizer v : New.LocField v) * b.1 0 1 + a.1 0 1 * b.1 1 1 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd1_val]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, haI.1, one_mul]
        exact (mul_le_mul_of_nonneg_left (hbI.2.2.2 0 1) zero_le).trans (by simp)
      · rw [map_mul, hbI.2.1, mul_one]; exact haI.2.2.2 0 1
    exact ⟨h11, h10, h01⟩
  have hd₂_dc (h : g ∈ DoubleCoset.doubleCoset d₂ I_v I_v) :
      Valued.v (g.1 0 0) = 1 ∧ Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 0 1) ≤ 1 := by
    rcases DoubleCoset.mem_doubleCoset.mp h with ⟨a, ha, b, hb, rfl⟩
    have haI := localIwahori_diag_v_eq_one ha
    have hbI := localIwahori_diag_v_eq_one hb
    have hd2_val : (d₂ : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
        Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)] := rfl
    have hϖ_v : Valued.v (New.uniformizer v : New.LocField v) = WithZero.exp (-1) :=
      New.v_uniformizer v
    have hϖ_lt : Valued.v (New.uniformizer v : New.LocField v) < 1 := by
      rw [hϖ_v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    have h00 : Valued.v ((a * d₂ * b).1 0 0) = 1 := by
      have hmul : (a * d₂ * b).1 0 0 =
          a.1 0 0 * b.1 0 0 + a.1 0 1 * (New.uniformizer v : New.LocField v) * b.1 1 0 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd2_val]
      have hterm1 : Valued.v (a.1 0 0 * b.1 0 0) = 1 := by rw [map_mul, haI.1, hbI.1, mul_one]
      have hterm2 : Valued.v (a.1 0 1 * (New.uniformizer v : New.LocField v) * b.1 1 0) < 1 := by
        rw [map_mul, map_mul]
        calc Valued.v (a.1 0 1) * Valued.v (New.uniformizer v : New.LocField v) * Valued.v (b.1 1 0)
            ≤ 1 * Valued.v (New.uniformizer v : New.LocField v) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right (haI.2.2.2 0 1) zero_le) hbI.2.2.1.le
          _ < 1 := by simp
      rw [hmul, Valued.v.map_add_of_distinct_val (by rw [hterm1]; exact hterm2.ne'), hterm1]
      exact max_eq_left hterm2.le
    have h10 : Valued.v ((a * d₂ * b).1 1 0) < 1 := by
      have hmul : (a * d₂ * b).1 1 0 =
          a.1 1 0 * b.1 0 0 + a.1 1 1 * (New.uniformizer v : New.LocField v) * b.1 1 0 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd2_val]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, hbI.1, mul_one]; exact haI.2.2.1
      · rw [map_mul, map_mul, haI.2.1, one_mul]
        exact (mul_le_mul_of_nonneg_right hϖ_lt.le zero_le).trans_lt (by simpa using hbI.2.2.1)
    have h01 : Valued.v ((a * d₂ * b).1 0 1) ≤ 1 := by
      have hmul : (a * d₂ * b).1 0 1 =
          a.1 0 0 * b.1 0 1 + a.1 0 1 * (New.uniformizer v : New.LocField v) * b.1 1 1 := by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hd2_val]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, haI.1, one_mul]; exact hbI.2.2.2 0 1
      · rw [map_mul, map_mul, hbI.2.1, mul_one]
        exact (mul_le_mul_of_nonneg_left hϖ_lt.le zero_le).trans (by simpa using haI.2.2.2 0 1)
    exact ⟨h00, h10, h01⟩
  have hχ_u_det : localQuadChar F d w hwσ u.det =
      localQuadCharVal F d w hwσ (u.1 0 0) * localQuadCharVal F d w hwσ (u.1 1 1) :=
    localQuadCharVal_iwahori_det hd hd8 hσ w hwσ hram hu
  have hu11_sq : localQuadCharVal F d w hwσ (u.1 1 1) ^ 2 = 1 := by
    have hne : u.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [huI.2.1]; exact one_ne_zero)
    simp only [localQuadCharVal, hne, ↓reduceDIte]
    rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 1 1) hne) with h | h <;> simp [h]
  have hdc_left (d₀ : GL (Fin 2) (New.LocField v)) :
      u * g ∈ DoubleCoset.doubleCoset d₀ I_v I_v ↔ g ∈ DoubleCoset.doubleCoset d₀ I_v I_v := by
    constructor <;> intro hg'
    · rcases DoubleCoset.mem_doubleCoset.mp hg' with ⟨a, ha, b, hb, hEq⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨u⁻¹ * a, I_v.mul_mem (I_v.inv_mem hu) ha, b, hb, by
        calc g = u⁻¹ * (u * g) := by group
          _ = u⁻¹ * (a * d₀ * b) := by rw [hEq]
          _ = u⁻¹ * a * d₀ * b := by simp only [mul_assoc]⟩
    · rcases DoubleCoset.mem_doubleCoset.mp hg' with ⟨a, ha, b, hb, rfl⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨u * a, I_v.mul_mem hu ha, b, hb, by group⟩
  have hdc_right (d₀ : GL (Fin 2) (New.LocField v)) :
      g * u ∈ DoubleCoset.doubleCoset d₀ I_v I_v ↔ g ∈ DoubleCoset.doubleCoset d₀ I_v I_v := by
    constructor <;> intro hg'
    · rcases DoubleCoset.mem_doubleCoset.mp hg' with ⟨a, ha, b, hb, hEq⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u⁻¹, I_v.mul_mem hb (I_v.inv_mem hu), by
        calc g = (g * u) * u⁻¹ := by group
          _ = (a * d₀ * b) * u⁻¹ := by rw [hEq]
          _ = a * d₀ * (b * u⁻¹) := by group⟩
    · rcases DoubleCoset.mem_doubleCoset.mp hg' with ⟨a, ha, b, hb, rfl⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u, I_v.mul_mem hb hu, by group⟩
  have hinv1 (x : New.LocField v) (hx : x ≠ 0) :
      localQuadCharVal F d w hwσ x⁻¹ = localQuadCharVal F d w hwσ x := by
    simp only [localQuadCharVal, inv_ne_zero hx, hx, ↓reduceDIte]
    rw [show Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ from Units.ext rfl]
    exact localQuadChar_inv hd hd8 hσ w hwσ hram (Units.mk0 x hx)
  have hval_det (x : GL (Fin 2) (New.LocField v)) :
      localQuadCharVal F d w hwσ (x.det : New.LocField v) = localQuadChar F d w hwσ x.det := by
    simp only [localQuadCharVal]
    split_ifs with h
    · exact (x.det.ne_zero h).elim
    · congr 1; exact Units.ext rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (if u * g ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0) =
        localQuadCharVal F d w hwσ (u.1 0 0) *
        (if g ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₁ I_v I_v
    · simp only [hg, (hdc_left d₁).mpr hg, ↓reduceIte]
      have hgI := hd₁_dc hg
      have h11_sub : Valued.v ((u * g).1 1 1 - u.1 1 1 * g.1 1 1) < 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm (u.1 1 0 * g.1 0 1),
          add_sub_cancel_left, map_mul]
        exact (mul_le_mul_of_nonneg_left hgI.2.2 zero_le).trans_lt (by simpa using huI.2.2.1)
      have h11_char := localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram huI.2.1 hgI.1 h11_sub
      have hg11_ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hgI.1]; exact one_ne_zero)
      have hug11_ne : (u * g).1 1 1 ≠ 0 := fun h0 ↦ by
        simp only [localQuadCharVal, h0, ↓reduceDIte] at h11_char
        have hu11_ne : u.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [huI.2.1]; exact one_ne_zero)
        rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 1 1) hu11_ne) with h | h <;>
          rcases localQuadChar_sq w hwσ (Units.mk0 (g.1 1 1) hg11_ne) with h' | h' <;>
          simp [hu11_ne, hg11_ne, h, h'] at h11_char
      rw [div_eq_mul_inv, localQuadCharVal_mul hd hd8 hσ w hwσ hram,
        div_eq_mul_inv, localQuadCharVal_mul hd hd8 hσ w hwσ hram,
        hinv1 _ hug11_ne, hinv1 _ hg11_ne, h11_char]
      have hdet_eq : localQuadCharVal F d w hwσ ((u * g).det : New.LocField v) =
          localQuadChar F d w hwσ u.det * localQuadCharVal F d w hwσ (g.det : New.LocField v) := by
        rw [map_mul, Units.val_mul, localQuadCharVal_mul hd hd8 hσ w hwσ hram, hval_det u]
      rw [hdet_eq, hχ_u_det]
      calc localQuadCharVal F d w hwσ (u.1 0 0) * localQuadCharVal F d w hwσ (u.1 1 1) *
              localQuadCharVal F d w hwσ (g.det : New.LocField v) *
              (localQuadCharVal F d w hwσ (u.1 1 1) * localQuadCharVal F d w hwσ (g.1 1 1))
          = localQuadCharVal F d w hwσ (u.1 0 0) * (localQuadCharVal F d w hwσ (u.1 1 1) ^ 2) *
              (localQuadCharVal F d w hwσ (g.det : New.LocField v) *
                localQuadCharVal F d w hwσ (g.1 1 1)) := by ring
        _ = localQuadCharVal F d w hwσ (u.1 0 0) *
              (localQuadCharVal F d w hwσ (g.det : New.LocField v) *
                localQuadCharVal F d w hwσ (g.1 1 1)) := by rw [hu11_sq, mul_one]
    · simp [hg, (hdc_left d₁).not.mpr hg]
  · change (if g * u ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0) =
        (if g ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0) *
        localQuadCharVal F d w hwσ (u.1 0 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₁ I_v I_v
    · simp only [hg, (hdc_right d₁).mpr hg, ↓reduceIte]
      have hgI := hd₁_dc hg
      have h11_sub : Valued.v ((g * u).1 1 1 - g.1 1 1 * u.1 1 1) < 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm (g.1 1 0 * u.1 0 1),
          add_sub_cancel_left, map_mul]
        calc Valued.v (g.1 1 0) * Valued.v (u.1 0 1) ≤ Valued.v (g.1 1 0) * 1 :=
              mul_le_mul_of_nonneg_left (huI.2.2.2 0 1) zero_le
          _ < 1 := by simpa using hgI.2.1
      have h11_char := localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hgI.1 huI.2.1 h11_sub
      have hg11_ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hgI.1]; exact one_ne_zero)
      have hgu11_ne : (g * u).1 1 1 ≠ 0 := fun h0 ↦ by
        simp only [localQuadCharVal, h0, ↓reduceDIte] at h11_char
        have hu11_ne : u.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [huI.2.1]; exact one_ne_zero)
        rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 1 1) hu11_ne) with h | h <;>
          rcases localQuadChar_sq w hwσ (Units.mk0 (g.1 1 1) hg11_ne) with h' | h' <;>
          simp [hu11_ne, hg11_ne, h, h'] at h11_char
      rw [div_eq_mul_inv, localQuadCharVal_mul hd hd8 hσ w hwσ hram,
        div_eq_mul_inv, localQuadCharVal_mul hd hd8 hσ w hwσ hram,
        hinv1 _ hgu11_ne, hinv1 _ hg11_ne, h11_char]
      have hdet_eq : localQuadCharVal F d w hwσ ((g * u).det : New.LocField v) =
          localQuadCharVal F d w hwσ (g.det : New.LocField v) * localQuadChar F d w hwσ u.det := by
        rw [map_mul, Units.val_mul, localQuadCharVal_mul hd hd8 hσ w hwσ hram, hval_det u]
      rw [hdet_eq, hχ_u_det]
      calc localQuadCharVal F d w hwσ (g.det : New.LocField v) *
              (localQuadCharVal F d w hwσ (u.1 0 0) * localQuadCharVal F d w hwσ (u.1 1 1)) *
              (localQuadCharVal F d w hwσ (g.1 1 1) * localQuadCharVal F d w hwσ (u.1 1 1))
          = (localQuadCharVal F d w hwσ (g.det : New.LocField v) *
              localQuadCharVal F d w hwσ (g.1 1 1)) *
              localQuadCharVal F d w hwσ (u.1 0 0) * (localQuadCharVal F d w hwσ (u.1 1 1) ^ 2) := by ring
        _ = (localQuadCharVal F d w hwσ (g.det : New.LocField v) *
              localQuadCharVal F d w hwσ (g.1 1 1)) *
              localQuadCharVal F d w hwσ (u.1 0 0) := by rw [hu11_sq, mul_one]
    · simp [hg, (hdc_right d₁).not.mpr hg]
  · change (if u * g ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0) =
        localQuadCharVal F d w hwσ (u.1 0 0) *
        (if g ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₂ I_v I_v
    · simp only [hg, (hdc_left d₂).mpr hg, ↓reduceIte]
      have hgI := hd₂_dc hg
      have h00_sub : Valued.v ((u * g).1 0 0 - u.1 0 0 * g.1 0 0) < 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_left, map_mul]
        calc Valued.v (u.1 0 1) * Valued.v (g.1 1 0) ≤ 1 * Valued.v (g.1 1 0) :=
              mul_le_mul_of_nonneg_right (huI.2.2.2 0 1) zero_le
          _ < 1 := by simp [hgI.2.1]
      exact localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram huI.1 hgI.1 h00_sub
    · simp [hg, (hdc_left d₂).not.mpr hg]
  · change (if g * u ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0) =
        (if g ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0) *
        localQuadCharVal F d w hwσ (u.1 0 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₂ I_v I_v
    · simp only [hg, (hdc_right d₂).mpr hg, ↓reduceIte]
      have hgI := hd₂_dc hg
      have h00_sub : Valued.v ((g * u).1 0 0 - g.1 0 0 * u.1 0 0) < 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_left, map_mul]
        calc Valued.v (g.1 0 1) * Valued.v (u.1 1 0) ≤ 1 * Valued.v (u.1 1 0) :=
              mul_le_mul_of_nonneg_right hgI.2.2 zero_le
          _ < 1 := by simp [huI.2.2.1]
      exact localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hgI.1 huI.1 h00_sub
    · simp [hg, (hdc_right d₂).not.mpr hg]

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
