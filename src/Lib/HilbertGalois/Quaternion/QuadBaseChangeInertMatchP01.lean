module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.Adelic.Adeles.IdeleModulus
import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI


section InertLocalField

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
lemma quadExtSqrtMem_sq_inert (d : ℕ) :
    (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
  Subtype.ext (Rational.realQuadSqrt_sq d)

lemma locSigma_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField w) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ
      (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = x := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  refine (HeightOneSpectrum.denseRange_algebraMap (quadExtField F d) w).eq
    (f := fun y ↦ σ (σ y)) (g := id) (fun a ↦ ?_)
    ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ hwσ)) continuous_id x
  change σ (σ (algebraMap (quadExtField F d) (New.LocField w) a)) = _
  rw [New.locMap_algebraMap, New.locMap_algebraMap]
  change algebraMap (quadExtField F d) (New.LocField w)
    (quadExtGalAut F d (quadExtGalAut F d a)) = _
  rw [quadExtGalAut_sq F hσ a]; rfl

lemma locSigma_comp_locIncl {d : ℕ}
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField (w.below F)) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ
      (New.locMap (algebraMap F (quadExtField F d)) rfl x) =
      New.locMap (algebraMap F (quadExtField F d)) rfl x := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  refine (HeightOneSpectrum.denseRange_algebraMap F (w.below F)).eq
    (f := fun y ↦ σ (ι y)) (g := ι) (fun a ↦ ?_)
    ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ rfl))
    (New.continuous_locMap _ rfl) x
  change σ (ι (algebraMap F (New.LocField (w.below F)) a)) = ι (algebraMap F _ a)
  rw [New.locMap_algebraMap, New.locMap_algebraMap]
  change algebraMap (quadExtField F d) (New.LocField w)
    (quadExtGalAut F d (algebraMap F (quadExtField F d) a)) = _
  rw [(quadExtGalAut F d).commutes a, ← New.locMap_algebraMap (algebraMap F (quadExtField F d)) rfl a]

lemma locSigma_ne_id {d : ℕ} (hd : d.Prime)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ∃ x : New.LocField w,
      New.locMap (quadExtGalAut F d).toRingHom hwσ x ≠ x := by
  refine ⟨algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d), fun h ↦ ?_⟩
  rw [New.locMap_algebraMap] at h
  change algebraMap (quadExtField F d) (New.LocField w) (quadExtGalAut F d (quadExtSqrtMem F d)) = _ at h
  rw [hσ, map_neg] at h
  have h0 : algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d) = 0 :=
    (mul_eq_zero.mp (by linear_combination -h :
      (2 : New.LocField w) * algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d) = 0)).resolve_left
      two_ne_zero
  have hsq : quadExtSqrtMem F d = 0 :=
    (map_eq_zero (algebraMap (quadExtField F d) (New.LocField w))).mp h0
  have hd0 : (d : quadExtField F d) = 0 := by rw [← quadExtSqrtMem_sq_inert F d, hsq, zero_pow two_ne_zero]
  exact hd.ne_zero (Nat.cast_injective (R := quadExtField F d) (by simpa using hd0))

lemma v_locSigma {d : ℕ}
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField w) :
    Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = Valued.v x :=
  New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective x

lemma finrank_locField_inert {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    letI : Algebra (New.LocField (w.below F)) (New.LocField w) :=
      (New.locMap (algebraMap F (quadExtField F d)) rfl).toAlgebra
    Module.finrank (New.LocField (w.below F)) (New.LocField w) = 2 := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let _ : Algebra (New.LocField (w.below F)) (New.LocField w) := ι.toAlgebra
  have hfin : Module.Finite (New.LocField (w.below F)) (New.LocField w) :=
    (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).1
  have hle : Module.finrank (New.LocField (w.below F)) (New.LocField w) ≤ 2 := by
    let ιE := algebraMap (quadExtField F d) (New.LocField w)
    let S : Submodule (New.LocField (w.below F)) (New.LocField w) :=
      Submodule.span (New.LocField (w.below F)) {1, ιE (quadExtSqrtMem F d)}
    have hS_closed : IsClosed (S : Set (New.LocField w)) := by
      let r := ιE (quadExtSqrtMem F d)
      have hrσ : New.locMap (quadExtGalAut F d).toRingHom hwσ r = -r := by
        change New.locMap (quadExtGalAut F d).toRingHom hwσ
            (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) = _
        rw [New.locMap_algebraMap]
        change algebraMap (quadExtField F d) (New.LocField w)
            (quadExtGalAut F d (quadExtSqrtMem F d)) = _
        rw [hσ, map_neg]
      have h2_ne : (2 : New.LocField w) ≠ 0 := two_ne_zero
      have hr_ne : r ≠ 0 := fun hr0 ↦ by
        have hsq : quadExtSqrtMem F d = 0 := (map_eq_zero ιE).mp hr0
        have hd0 : (d : quadExtField F d) = 0 := by
          rw [← quadExtSqrtMem_sq_inert F d, hsq, zero_pow two_ne_zero]
        exact hd.ne_zero (Nat.cast_injective (R := quadExtField F d) (by simpa using hd0))
      have hS_mem : ∀ z : New.LocField w, z ∈ S ↔
          ∃ a b : New.LocField (w.below F), z = ι a + ι b * r := fun z ↦ by
        rw [Submodule.mem_span_pair]
        refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩⟩
        · rw [← hab, Algebra.smul_def, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
        · rw [hab, Algebra.smul_def, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
      obtain ⟨e, he0, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d))
        (w := w) rfl
      have h_pow : ∀ x : New.LocField (w.below F), Valued.v (ι x) = Valued.v x ^ e := he_pow
      have h_cauchy : ∀ (f : ℕ → New.LocField (w.below F)),
          (∀ K : ℕ, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
            Valued.v (ι (f m - f n)) < WithZero.exp (-(K : ℤ))) →
          CauchySeq f := fun f hf ↦ by
        rw [(Valued.hasBasis_uniformity (New.LocField (w.below F)) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
        rintro γ -
        obtain ⟨K, hK⟩ : ∃ K : ℕ, WithZero.exp (-(K : ℤ)) <
            MonoidWithZeroHom.ValueGroup₀.embedding γ.val :=
          WithZero.exists_exp_neg_natCast_lt (by simp)
        obtain ⟨N, hN⟩ := hf (K * e)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hlt := hN n hn m hm
        rw [h_pow] at hlt
        have hexp : WithZero.exp (-((K * e : ℕ) : ℤ)) = (WithZero.exp (-(K : ℤ))) ^ e := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
        rw [hexp] at hlt
        change Valued.v.restrict (f n - f m) < γ.val
        rw [Valued.v.restrict_lt_iff_lt_embedding]
        exact (lt_of_pow_lt_pow_left' e hlt).trans hK
      refine isSeqClosed_iff_isClosed.mp ?_
      intro f z hf_mem hz_lim
      choose a b hab using fun n ↦ (hS_mem (f n)).mp (hf_mem n)
      have hf_cauchy : CauchySeq f := hz_lim.cauchySeq
      have h_diff (m n : ℕ) :
          Valued.v (ι (a m - a n)) * Valued.v (2 : New.LocField w) ≤ Valued.v (f m - f n) ∧
          Valued.v (ι (b m - b n)) * (Valued.v (2 : New.LocField w) * Valued.v r) ≤
            Valued.v (f m - f n) := by
        let d_mn := f m - f n
        have hd_eq : d_mn = ι (a m - a n) + ι (b m - b n) * r := by
          simp only [d_mn, hab, map_sub]; ring
        have hσd : New.locMap (quadExtGalAut F d).toRingHom hwσ d_mn =
            ι (a m - a n) - ι (b m - b n) * r := by
          rw [hd_eq, map_add, map_mul, locSigma_comp_locIncl, locSigma_comp_locIncl, hrσ]
          ring
        have hvσ : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ d_mn) = Valued.v d_mn :=
          v_locSigma F hwσ d_mn
        have ha_le : Valued.v (2 * ι (a m - a n)) ≤ Valued.v d_mn := by
          have heq : 2 * ι (a m - a n) = d_mn + New.locMap (quadExtGalAut F d).toRingHom hwσ d_mn := by
            nth_rw 1 [hd_eq]; rw [hσd]; ring
          rw [heq]
          exact (Valuation.map_add_le_max' _ _ _).trans (max_le le_rfl hvσ.le)
        have hb_le : Valued.v (2 * (ι (b m - b n) * r)) ≤ Valued.v d_mn := by
          have heq : 2 * (ι (b m - b n) * r) =
              d_mn - New.locMap (quadExtGalAut F d).toRingHom hwσ d_mn := by
            nth_rw 1 [hd_eq]; rw [hσd]; ring
          rw [heq, sub_eq_add_neg]
          have hneg : Valued.v (-(New.locMap (quadExtGalAut F d).toRingHom hwσ d_mn)) = Valued.v d_mn :=
            (Valuation.map_neg _ _).trans hvσ
          exact (Valuation.map_add_le_max' _ _ _).trans (max_le le_rfl hneg.le)
        rw [map_mul, mul_comm (Valued.v (2 : New.LocField w))] at ha_le
        rw [map_mul, map_mul, mul_comm (Valued.v (2 : New.LocField w)), mul_assoc,
          mul_comm (Valued.v r) (Valued.v (2 : New.LocField w))] at hb_le
        exact ⟨ha_le, hb_le⟩
      have h_f_small : ∀ L : ℕ, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
          Valued.v (f m - f n) < WithZero.exp (-(L : ℤ)) := fun L ↦ by
        let πL : New.LocField w := (New.uniformizer w).val ^ L
        have hπL_ne : Valued.v.restrict πL ≠ 0 := by
          simp [πL, Valued.v.restrict_eq_zero_iff]
        obtain ⟨N, hN⟩ := ((Valued.hasBasis_uniformity (New.LocField w)
            (WithZero (Multiplicative ℤ))).cauchySeq_iff.mp hf_cauchy)
          (Units.mk0 _ hπL_ne) trivial
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hlt := hN n hn m hm
        change Valued.v.restrict (f m - f n) < Valued.v.restrict πL at hlt
        rw [Valued.v.restrict_lt_iff] at hlt
        rwa [show Valued.v πL = WithZero.exp (-(L : ℤ)) by
          simp [πL, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul]] at hlt
      have h2_ne_v : Valued.v (2 : New.LocField w) ≠ 0 := Valued.v.ne_zero_iff.mpr h2_ne
      have hr_ne_v : Valued.v r ≠ 0 := Valued.v.ne_zero_iff.mpr hr_ne
      have ha_cauchy : CauchySeq a := h_cauchy a fun K ↦ by
        obtain ⟨L, hL⟩ := WithZero.exists_exp_neg_natCast_lt
          (mul_pos (WithZero.exp_pos (a := -(K : ℤ))) (Valued.v.pos_iff.mpr h2_ne)).ne'
        obtain ⟨N, hN⟩ := h_f_small L
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 : Valued.v (ι (a m - a n)) * Valued.v (2 : New.LocField w) <
            WithZero.exp (-(K : ℤ)) * Valued.v (2 : New.LocField w) :=
          (h_diff m n).1.trans_lt ((hN m hm n hn).trans hL)
        exact lt_of_mul_lt_mul_right h1 zero_le
      have hb_cauchy : CauchySeq b := h_cauchy b fun K ↦ by
        obtain ⟨L, hL⟩ := WithZero.exists_exp_neg_natCast_lt
          (mul_pos (WithZero.exp_pos (a := -(K : ℤ)))
            (mul_pos (Valued.v.pos_iff.mpr h2_ne) (Valued.v.pos_iff.mpr hr_ne))).ne'
        obtain ⟨N, hN⟩ := h_f_small L
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 : Valued.v (ι (b m - b n)) * (Valued.v (2 : New.LocField w) * Valued.v r) <
            WithZero.exp (-(K : ℤ)) * (Valued.v (2 : New.LocField w) * Valued.v r) :=
          (h_diff m n).2.trans_lt ((hN m hm n hn).trans hL)
        exact lt_of_mul_lt_mul_right h1 zero_le
      obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete ha_cauchy
      obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete hb_cauchy
      have h_lim_eq : Filter.Tendsto f Filter.atTop (nhds (ι a₀ + ι b₀ * r)) := by
        have h1 : Filter.Tendsto (fun n ↦ ι (a n) + ι (b n) * r) Filter.atTop
            (nhds (ι a₀ + ι b₀ * r)) :=
          (((New.continuous_locMap _ rfl).tendsto a₀).comp ha₀).add
            ((((New.continuous_locMap _ rfl).tendsto b₀).comp hb₀).mul tendsto_const_nhds)
        exact h1.congr fun n ↦ (hab n).symm
      rw [tendsto_nhds_unique hz_lim h_lim_eq]
      exact (hS_mem _).mpr ⟨a₀, b₀, rfl⟩
    have hS_range : ∀ a : quadExtField F d, ιE a ∈ S := fun a ↦ by
      let pb : PowerBasis F (quadExtField F d) :=
        IntermediateField.adjoin.powerBasis
          ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero,
            by simp [Rational.realQuadSqrt_sq]⟩
      have hdim : pb.dim = 2 := by rw [← pb.finrank, h2]
      obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval a
      have hf_lt : f.natDegree < 2 := hdim ▸ hf_deg
      have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
        ext k; rcases k with _ | _ | k <;> [simp; simp;
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < k + 2 by omega)]]
      have hpb_gen : pb.gen = quadExtSqrtMem F d := Subtype.ext rfl
      have ha_eq : a = algebraMap F (quadExtField F d) (f.coeff 0) +
          algebraMap F (quadExtField F d) (f.coeff 1) * quadExtSqrtMem F d := by
        rw [hf]; nth_rw 1 [hf_eq]
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, hpb_gen]
      rw [ha_eq, map_add, map_mul]
      have h0 : ιE (algebraMap F (quadExtField F d) (f.coeff 0)) ∈ S := by
        have h1 : ιE (algebraMap F (quadExtField F d) (f.coeff 0)) =
            (algebraMap F (New.LocField (w.below F)) (f.coeff 0)) • (1 : New.LocField w) := by
          change _ = ι _ * 1
          rw [New.locMap_algebraMap, mul_one]
        rw [h1]; exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      have h1 : ιE (algebraMap F (quadExtField F d) (f.coeff 1)) * ιE (quadExtSqrtMem F d) ∈ S := by
        have h1' : ιE (algebraMap F (quadExtField F d) (f.coeff 1)) * ιE (quadExtSqrtMem F d) =
            (algebraMap F (New.LocField (w.below F)) (f.coeff 1)) • ιE (quadExtSqrtMem F d) := by
          change _ = ι _ * _
          rw [New.locMap_algebraMap]
        rw [h1']; exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      exact S.add_mem h0 h1
    have hS_top : S = ⊤ := eq_top_iff.mpr fun x _ ↦
      closure_minimal (Set.range_subset_iff.mpr hS_range) hS_closed
        ((HeightOneSpectrum.denseRange_algebraMap (quadExtField F d) w).closure_range ▸ Set.mem_univ x)
    calc Module.finrank (New.LocField (w.below F)) (New.LocField w)
        = Module.finrank (New.LocField (w.below F)) S := by rw [hS_top, finrank_top]
      _ ≤ ({1, ιE (quadExtSqrtMem F d)} : Set (New.LocField w)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ 2 := by simpa using Finset.card_le_two
  have hge : 2 ≤ Module.finrank (New.LocField (w.below F)) (New.LocField w) := by
    by_contra! hlt
    have hpos : 0 < Module.finrank (New.LocField (w.below F)) (New.LocField w) :=
      Module.finrank_pos
    have h1 : Module.finrank (New.LocField (w.below F)) (New.LocField w) = 1 := by omega
    obtain ⟨x, hx⟩ := locSigma_ne_id F hd hσ hwσ
    have hlin : Module.finrank (New.LocField (w.below F)) (New.LocField w) = 1 →
        ∀ y : New.LocField w, ∃ c : New.LocField (w.below F),
          y = ι c := fun h y ↦ by
      have hspan : Submodule.span (New.LocField (w.below F)) {(1 : New.LocField w)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, h])
      have hy : y ∈ Submodule.span (New.LocField (w.below F)) {(1 : New.LocField w)} :=
        hspan ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
      rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at hc
      exact ⟨c, hc.symm⟩
    obtain ⟨c, rfl⟩ := hlin h1 x
    exact hx (locSigma_comp_locIncl F hwσ c)
  omega

lemma v_locIncl_inert {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (x : New.LocField (w.below F)) :
    Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl x) = Valued.v x := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  refine New.v_locMap_eq_of_isUnit_log _ rfl ⟨(New.uniformizer (w.below F) : New.LocField (w.below F)), ?_⟩ x
  let _ : Algebra (New.LocField (w.below F)) (New.LocField w) := ι.toAlgebra
  have hfin2 := finrank_locField_inert F hd h2 hσ hwσ
  have hnorm_u := (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).2
    (Units.map ι.toMonoidHom (New.uniformizer (w.below F)))
  have hv_norm := New.v_localNorm (K := F) (w := w) (f := 2) hinert.symm
    (Units.map ι.toMonoidHom (New.uniformizer (w.below F)))
  rw [hnorm_u, Units.coe_map, Units.coe_map] at hv_norm
  change Valued.v (Algebra.norm (New.LocField (w.below F))
      (ι (New.uniformizer (w.below F)).val)) =
    Valued.v (ι (New.uniformizer (w.below F)).val) ^ 2 at hv_norm
  change IsUnit (Valued.v (ι (New.uniformizer (w.below F)).val)).log
  rw [← RingHom.algebraMap_toAlgebra ι] at hv_norm ⊢
  change Valued.v (Algebra.norm (New.LocField (w.below F))
      (algebraMap (New.LocField (w.below F)) (New.LocField w) (New.uniformizer (w.below F)).val)) = _ at hv_norm
  rw [Algebra.norm_algebraMap, hfin2, map_pow, New.v_uniformizer] at hv_norm
  have hlog_eq : Valued.v (algebraMap (New.LocField (w.below F)) (New.LocField w)
      (New.uniformizer (w.below F)).val) = WithZero.exp (-1) :=
    ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp hv_norm).symm
  rw [hlog_eq, WithZero.log_exp]
  exact isUnit_neg_one

lemma fixedPoints_locSigma {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : New.LocField w) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ x = x ↔
      x ∈ Set.range (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let _ : Algebra (New.LocField (w.below F)) (New.LocField w) := ι.toAlgebra
    have _ : Module.Finite (New.LocField (w.below F)) (New.LocField w) :=
      (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).1
    have hfin2 := finrank_locField_inert F hd h2 hσ hwσ
    let σ_lin : New.LocField w →ₗ[New.LocField (w.below F)] New.LocField w :=
      { toFun := σ
        map_add' := map_add σ
        map_smul' := fun c y ↦ by
          change σ (ι c * y) = ι c * σ y
          rw [map_mul, locSigma_comp_locIncl F hwσ c] }
    let K_fix : Submodule (New.LocField (w.below F)) (New.LocField w) :=
      LinearMap.ker (σ_lin - LinearMap.id)
    have h1_mem : (1 : New.LocField w) ∈ K_fix := by
      simp [K_fix, LinearMap.mem_ker, σ_lin, map_one]
    have h_ne_top : K_fix ≠ ⊤ := fun htop ↦ by
      obtain ⟨y, hy⟩ := locSigma_ne_id F hd hσ hwσ
      have hy_mem : y ∈ K_fix := htop ▸ Submodule.mem_top
      exact hy (sub_eq_zero.mp (LinearMap.mem_ker.mp hy_mem))
    have h_lt : Module.finrank (New.LocField (w.below F)) K_fix < 2 := by
      rw [← hfin2]
      exact Submodule.finrank_lt h_ne_top
    have h_ge : 1 ≤ Module.finrank (New.LocField (w.below F)) K_fix := by
      have _ : Nontrivial K_fix := ⟨⟨1, h1_mem⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
      exact Module.finrank_pos
    have h_eq1 : Module.finrank (New.LocField (w.below F)) K_fix = 1 := by omega
    let R_base : Submodule (New.LocField (w.below F)) (New.LocField w) :=
      Submodule.span (New.LocField (w.below F)) {1}
    have h_le : R_base ≤ K_fix :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1_mem)
    have h_eq : R_base = K_fix :=
      Submodule.eq_of_le_of_finrank_eq h_le
        (by rw [finrank_span_singleton one_ne_zero, h_eq1])
    have hx_mem : x ∈ K_fix := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)
    rw [← h_eq] at hx_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_mem
    rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at hc
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    exact locSigma_comp_locIncl F hwσ c

end InertLocalField

section Unfolding

end Unfolding

end Lib.HilbertGalois.QBCI
