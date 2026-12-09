module

public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import TauCeti.Algebra.Quaternion.NormForm
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.Carayol.CarayolLocalNormWitness
import Lib.HilbertGalois.Carayol.CarayolQuatLocalSplitAux
import Lib.HilbertGalois.Carayol.CarayolWeakApprox
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global-from-Local Norm Surjectivity for Indefinite Signed Quaternion Algebras

Proves `exists_quat_norm_eq_of_signs`: for a totally real number field `F` with distinguished real
place `τ₀` and global units `qa qb c : Fˣ` satisfying `qa, qb > 0` at `τ₀` and `qa < 0, qb < 0, c > 0`
at all `τ ≠ τ₀`, there exists `y : ℍ[F, qa, 0, qb]` with `normForm qa 0 qb y = c`.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology Algebra Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatLocalSplitGlobal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma denseRange_algebraMap_locField {K : Type} [Field K] [NumberField K]
    (w : New.FinPlace K) : DenseRange (algebraMap K (New.LocField w)) := by
  intro y
  rw [Metric.mem_closure_iff]
  rw [← Metric.mem_closure_iff, _root_.mem_closure_iff]
  intro U hU hyU
  have hopen : IsOpen ((New.evalAt w) ⁻¹' U) := hU.preimage (New.continuous_evalAt w)
  have hmem : New.singleAdele w y ∈ (New.evalAt w) ⁻¹' U := by
    simpa [New.singleAdele_same] using hyU
  obtain ⟨_, hz, z, rfl⟩ :=
    _root_.mem_closure_iff.mp (New.denseRange_algebraMap_finAdele (New.singleAdele w y))
      _ hopen hmem
  exact ⟨_, hz, ⟨z, rfl⟩⟩

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_ball_sub_of_continuousAt (v : New.FinPlace F)
    {f : New.LocField v → New.LocField v} {x₀ y₀ : New.LocField v}
    (hf : ContinuousAt f x₀) (hfx : f x₀ = y₀) {δ : WithZero (Multiplicative ℤ)} (hδ : 0 < δ) :
    ∃ η : WithZero (Multiplicative ℤ), 0 < η ∧ ∀ t : New.LocField v,
      Valued.v (t - x₀) < η → Valued.v (f t - y₀) < δ := by
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hδ.ne'
  let π_v : New.LocField v := (New.uniformizer v).val ^ ((Multiplicative.toAdd g).natAbs + 1)
  have hπ0 : π_v ≠ 0 := pow_ne_zero _ (New.uniformizer v).ne_zero
  have hπ_lt : Valued.v π_v < δ := by
    rw [map_pow, New.v_uniformizer, ← hg]
    change ((Multiplicative.ofAdd (-1 : ℤ) ^ ((Multiplicative.toAdd g).natAbs + 1) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) < ((Multiplicative.ofAdd (Multiplicative.toAdd g) : Multiplicative ℤ) : _)
    rw [WithZero.coe_lt_coe, ← ofAdd_nsmul, Multiplicative.ofAdd_lt]; simp only [nsmul_eq_mul, mul_neg_one]; omega
  have hU : {y : New.LocField v | Valued.v (y - y₀) < Valued.v π_v} ∈ nhds y₀ := Filter.mem_of_superset
    (((Valued.isOpen_ball (New.LocField v) (Valued.v.restrict π_v)).preimage (continuous_id.sub continuous_const)).mem_nhds
      (by change Valued.v.restrict (y₀ - y₀) < _; rw [sub_self, Valued.v.restrict_lt_iff, map_zero, pos_iff_ne_zero]; simp [hπ0]))
    (fun _ hy ↦ Valued.v.restrict_lt_iff.mp hy)
  have h_nhds : {t : New.LocField v | Valued.v (f t - y₀) < Valued.v π_v} ∈ nhds x₀ := by
    subst hfx; exact hf.preimage_mem_nhds hU
  have hpre : {z : New.LocField v | Valued.v (f (x₀ + z) - y₀) < Valued.v π_v} ∈ nhds (0 : New.LocField v) :=
    ((continuous_const_add x₀).continuousAt (x := 0)).preimage_mem_nhds
      (show {t | Valued.v (f t - y₀) < Valued.v π_v} ∈ nhds (x₀ + 0) from (add_zero x₀).symm ▸ h_nhds)
  obtain ⟨γ, _, hγ_sub⟩ := (Valued.hasBasis_nhds_zero (New.LocField v) (WithZero (Multiplicative ℤ))).mem_iff.mp hpre
  let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := (Valued.v : Valuation (New.LocField v) _).toMonoidWithZeroHom)
  refine ⟨(Units.map emb.toMonoidHom γ).val, pos_iff_ne_zero.mpr (Units.map emb.toMonoidHom γ).ne_zero, fun t ht ↦ ?_⟩
  have h_in := hγ_sub ((Valuation.restrict_lt_iff_lt_embedding Valued.v).mpr (by convert ht; rfl))
  change Valued.v (f (x₀ + (t - x₀)) - y₀) < Valued.v π_v at h_in
  rw [add_sub_cancel] at h_in; exact h_in.trans hπ_lt

private lemma quadNorm_apply {K : Type*} [Field K] (a : K) [Fact (∀ r : K, r ^ 2 ≠ a + 0 * r)]
    (x : QuadraticAlgebra K a 0) : Algebra.norm K x = x.re ^ 2 - a * x.im ^ 2 := by
  rw [Algebra.norm_apply]
  have hlm : Algebra.lmul K (QuadraticAlgebra K a 0) x =
      DistribSMul.toLinearMap K (QuadraticAlgebra K a 0) x := LinearMap.ext fun _ ↦ rfl
  rw [hlm, QuadraticAlgebra.det_toLinearMap_eq_norm]; simp [QuadraticAlgebra.norm, ← sq]; ring

private lemma hasse_norm_quad {K : Type} [Field K] [NumberField K] (a : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + 0 * r)] (b : Kˣ)
    (hb_pos : New.IsTotallyPositive (b : K))
    (hloc_rs : ∀ w : New.FinPlace K, ∃ r s : New.LocField w,
      r ^ 2 - algebraMap K (New.LocField w) a * s ^ 2 = algebraMap K (New.LocField w) b) :
    ∃ z : (QuadraticAlgebra K a 0)ˣ, z.val.re ^ 2 - a * z.val.im ^ 2 = b := by
  let L := QuadraticAlgebra K a 0
  have : NumberField L := .of_module_finite K _
  have : Algebra.IsQuadraticExtension K L := .mk (QuadraticAlgebra.finrank_eq_two _ 0)
  have hloc (w : New.FinPlace K) :
      algebraMap K (New.LocField w) (b : K) ∈ closure
        (Set.range fun y : L ↦ algebraMap K (New.LocField w) (Algebra.norm K y)) := by
    obtain ⟨r, s, hrs⟩ := hloc_rs w
    let g : New.LocField w × New.LocField w → New.LocField w :=
      fun p ↦ p.1 ^ 2 - algebraMap K (New.LocField w) a * p.2 ^ 2
    have hg_cont : Continuous g := (continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2))
    rw [_root_.mem_closure_iff]
    intro U hU hmem
    obtain ⟨U₁, U₂, hU₁, hU₂, hr₁, hs₂, hprod⟩ :=
      isOpen_prod_iff.mp (hU.preimage hg_cont) r s (by simpa [g, hrs] using hmem)
    obtain ⟨r₀, hr₀, rK, hr₀_eq⟩ := _root_.mem_closure_iff.mp
      ((denseRange_algebraMap_locField w) r) U₁ hU₁ hr₁
    obtain ⟨s₀, hs₀, sK, hs₀_eq⟩ := _root_.mem_closure_iff.mp
      ((denseRange_algebraMap_locField w) s) U₂ hU₂ hs₂
    have hmem_g : g (algebraMap K (New.LocField w) rK, algebraMap K (New.LocField w) sK) ∈ U := by
      rw [hr₀_eq, hs₀_eq]; exact hprod ⟨hr₀, hs₀⟩
    have hnorm_eq : algebraMap K (New.LocField w) (Algebra.norm K (⟨rK, sK⟩ : L)) =
        g (algebraMap K (New.LocField w) rK, algebraMap K (New.LocField w) sK) := by
      rw [quadNorm_apply a ⟨rK, sK⟩, map_sub, map_mul, map_pow, map_pow]
    exact ⟨_, by change (algebraMap K (New.LocField w)) _ ∈ U; rw [hnorm_eq]; exact hmem_g, ⟨⟨rK, sK⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := New.hasse_norm (K := K) (L := L) b hloc hb_pos
  exact ⟨z, (quadNorm_apply a z.val).symm.trans (congrArg Units.val hz)⟩

omit [Algebra F New.Ω] in
private lemma solve_via_quad_field {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F New.Ω] {τ₀ : InfinitePlace F} {K : Type} [Field K] [NumberField K] [Algebra F K]
    (qa qb c : Fˣ) (x₀ δ_F : F) (hδ_eq : δ_F = x₀ ^ 2 - (c : F))
    (rt : K) (hrt : rt ^ 2 = algebraMap F K δ_F)
    (hspan : ∀ x : K, ∃ u v : F, x = algebraMap F K u + algebraMap F K v * rt)
    (hrt_nmem : ∀ u : F, rt ≠ algebraMap F K u)
    (hqb₀ : 0 < realEmb τ₀ qb) (hc_pos : ∀ τ : InfinitePlace F, τ ≠ τ₀ → 0 < realEmb τ c)
    (hinf_neg : ∀ τ : InfinitePlace F, 0 < realEmb τ c → realEmb τ δ_F < 0)
    (hqa_sq : ¬ IsSquare (algebraMap F K (qa : F))) (S₀ : Finset (New.FinPlace F))
    (hS₀_spec : ∀ v ∉ S₀, Valued.v (2 : New.LocField v) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (qa : F)) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (qb : F)) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (c : F)) = 1)
    (a_v b_v c_v : ∀ v : S₀, New.LocField v.1)
    (hloc_sq : ∀ v : S₀, algebraMap F (New.LocField v.1) qa * a_v v ^ 2 +
      algebraMap F (New.LocField v.1) qb * b_v v ^ 2 -
      algebraMap F (New.LocField v.1) qa * algebraMap F (New.LocField v.1) qb * c_v v ^ 2 =
      algebraMap F (New.LocField v.1) δ_F)
    (hloc_nz : ∀ v : S₀, a_v v ≠ 0 ∨ b_v v ≠ 0 ∨ c_v v ≠ 0) :
    ∃ y : ℍ[F, (qa : F), 0, (qb : F)],
      QuaternionAlgebra.normForm (qa : F) 0 (qb : F) y = (c : F) := by
  have : Fact (∀ r : K, r ^ 2 ≠ algebraMap F K qa + 0 * r) :=
    ⟨fun r hr ↦ hqa_sq ⟨r, by simpa [sq] using hr.symm⟩⟩
  have hqb_posK : New.IsTotallyPositive (algebraMap F K (qb : F)) := fun φ ↦ by
    let ψ : F →+* ℂ := Complex.ofRealHom.comp (φ.comp (algebraMap F K))
    let τ : InfinitePlace F := InfinitePlace.mk ψ
    have hτ_emb (z : F) : realEmb τ z = φ (algebraMap F K z) := by
      apply Complex.ofReal_injective
      have hem : τ.embedding z = Complex.ofReal (φ (algebraMap F K z)) := by
        rcases InfinitePlace.embedding_mk_eq ψ with h | h <;>
          simpa [τ, ψ, ComplexEmbedding.conjugate] using congrArg (· z) h
      rw [← hem]; simp [realEmb, InfinitePlace.embedding_of_isReal]
    have hτ_eq : τ = τ₀ := by
      by_contra hne
      have hneg := hinf_neg τ (hc_pos τ hne)
      have hpos : 0 ≤ realEmb τ δ_F := by rw [hτ_emb, ← hrt, map_pow]; exact sq_nonneg _
      linarith
    rw [← hτ_emb, hτ_eq]; exact hqb₀
  obtain ⟨z, hnorm_z⟩ := hasse_norm_quad (algebraMap F K qa)
    (Units.map (algebraMap F K : F →* K) qb) hqb_posK fun w ↦ by
    let v := w.below F; let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F K) rfl
    have hι_F (z : F) : ι (algebraMap F (New.LocField v) z) = algebraMap K (New.LocField w) (algebraMap F K z) :=
      New.locMap_algebraMap (algebraMap F K) (rfl : w.below F = v) z
    by_cases hvS : v ∈ S₀
    · let v' : S₀ := ⟨v, hvS⟩; let a := ι (a_v v'); let b := ι (b_v v'); let c' := ι (c_v v')
      let qaW := algebraMap K (New.LocField w) (algebraMap F K (qa : F))
      let qbW := algebraMap K (New.LocField w) (algebraMap F K (qb : F))
      let rtW : New.LocField w := algebraMap K (New.LocField w) rt
      have hrt2 : rtW ^ 2 = algebraMap K (New.LocField w) (algebraMap F K δ_F) := by rw [← map_pow, hrt]
      have h_p_w : qaW * a ^ 2 + qbW * b ^ 2 - qaW * qbW * c' ^ 2 = rtW ^ 2 := by
        have h := congrArg ι (hloc_sq v')
        simp only [map_sub, map_add, map_mul, map_pow] at h
        rw [hι_F, hι_F, hι_F, ← hrt2] at h; exact h
      have hqaW0 : qaW ≠ 0 := (map_ne_zero_iff _ (algebraMap K (New.LocField w)).injective).mpr
        ((map_ne_zero_iff _ (algebraMap F K).injective).mpr qa.ne_zero)
      by_cases hden : b ^ 2 - qaW * c' ^ 2 = 0
      · have hqa_sqW : ∃ s₀ : New.LocField w, s₀ ^ 2 = qaW := by
          by_cases hc0 : c' = 0
          · have hb0 : b = 0 := sq_eq_zero_iff.mp (by simpa [hc0] using hden)
            have ha0 : a ≠ 0 := by
              rcases hloc_nz v' with h | h | h
              · exact (map_ne_zero_iff _ ι.injective).mpr h
              · exact absurd (ι.injective (by simpa [b] using hb0)) h
              · exact absurd h (by simpa [c'] using hc0)
            refine ⟨rtW / a, ?_⟩
            rw [hc0, hb0] at h_p_w; rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0)]; linear_combination h_p_w.symm
          · refine ⟨b / c', ?_⟩; rw [div_pow, div_eq_iff (pow_ne_zero 2 hc0)]; linear_combination hden
        obtain ⟨s₀, hs₀⟩ := hqa_sqW
        have hs₀_ne : s₀ ≠ 0 := fun h ↦ hqaW0 (by simpa [h] using hs₀.symm)
        refine ⟨(qbW + 1) / 2, (qbW - 1) / (2 * s₀), ?_⟩
        change ((qbW + 1) / 2) ^ 2 - qaW * ((qbW - 1) / (2 * s₀)) ^ 2 = qbW
        rw [div_pow, div_pow, mul_pow, hs₀]; field_simp [hs₀_ne]; ring
      · refine ⟨(rtW * b - qaW * a * c') / (b ^ 2 - qaW * c' ^ 2),
            (a * b - rtW * c') / (b ^ 2 - qaW * c' ^ 2), ?_⟩
        have hid : rtW ^ 2 - qaW * a ^ 2 = qbW * (b ^ 2 - qaW * c' ^ 2) := by linear_combination -h_p_w
        change _ - qaW * _ = qbW; field_simp [hden]; linear_combination (b ^ 2 - qaW * c' ^ 2) * hid
    · obtain ⟨h2, hqa_v, hqb_v, _⟩ := hS₀_spec v hvS
      obtain ⟨_, _, hpow⟩ := New.exists_v_locMap_eq_pow (algebraMap F K) (rfl : w.below F = v)
      let g_u : F →* New.LocField w := ((algebraMap K (New.LocField w)).comp (algebraMap F K)).toMonoidHom
      let qaW_u := Units.map g_u qa; let qbW_u := Units.map g_u qb
      have hv2 : Valued.v (2 : New.LocField w) = 1 := by simpa [ι, map_ofNat] using (hpow 2).trans (by rw [h2, one_pow])
      have hvqa : Valued.v (qaW_u : New.LocField w) = 1 := by change Valued.v (algebraMap K _ (algebraMap F K qa)) = 1; rw [← hι_F, hpow, hqa_v, one_pow]
      have hvqb : Valued.v (qbW_u : New.LocField w) = 1 := by change Valued.v (algebraMap K _ (algebraMap F K qb)) = 1; rw [← hι_F, hpow, hqb_v, one_pow]
      exact exists_goodPlace_quad_norm w hv2 hvqa hvqb
  obtain ⟨r₀, r₁, hr_eq⟩ := hspan z.val.re; obtain ⟨s₀, s₁, hs_eq⟩ := hspan z.val.im
  have hlin : algebraMap F K ((r₀ ^ 2 + δ_F * r₁ ^ 2) - (qa : F) * (s₀ ^ 2 + δ_F * s₁ ^ 2) - (qb : F)) +
      algebraMap F K (2 * (r₀ * r₁ - (qa : F) * s₀ * s₁)) * rt = 0 := by
    have hnorm_rw : z.val.re ^ 2 - algebraMap F K (qa : F) * z.val.im ^ 2 - algebraMap F K (qb : F) = 0 :=
      sub_eq_zero.mpr (by simpa using hnorm_z)
    have hsq_step (u v : F) : (algebraMap F K u + algebraMap F K v * rt) ^ 2 =
        algebraMap F K (u ^ 2 + δ_F * v ^ 2) + algebraMap F K (2 * (u * v)) * rt := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; linear_combination (algebraMap F K v) ^ 2 * hrt
    rw [hr_eq, hs_eq, hsq_step r₀ r₁, hsq_step s₀ s₁] at hnorm_rw
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hnorm_rw ⊢; linear_combination hnorm_rw
  have hcoeff : (r₀ ^ 2 + δ_F * r₁ ^ 2) - (qa : F) * (s₀ ^ 2 + δ_F * s₁ ^ 2) - (qb : F) = 0 ∧
      2 * (r₀ * r₁ - (qa : F) * s₀ * s₁) = 0 := by
    by_cases h2 : 2 * (r₀ * r₁ - (qa : F) * s₀ * s₁) = 0
    · refine ⟨(algebraMap F K).injective ?_, h2⟩
      rw [h2, map_zero, zero_mul, add_zero] at hlin; simpa using hlin
    · exfalso
      apply hrt_nmem (-((r₀ ^ 2 + δ_F * r₁ ^ 2) - (qa : F) * (s₀ ^ 2 + δ_F * s₁ ^ 2) - (qb : F)) /
        (2 * (r₀ * r₁ - (qa : F) * s₀ * s₁)))
      rw [map_div₀, map_neg]
      exact eq_div_of_mul_eq (mt ((map_eq_zero _).mp) h2) (by rw [mul_comm]; linear_combination hlin)
  have hre_id : (r₀ ^ 2 + δ_F * r₁ ^ 2) - (qa : F) * (s₀ ^ 2 + δ_F * s₁ ^ 2) = (qb : F) := sub_eq_zero.mp hcoeff.1
  have him_id : r₀ * r₁ - (qa : F) * s₀ * s₁ = 0 := by linear_combination hcoeff.2 / 2
  let Nv : F := r₁ ^ 2 - (qa : F) * s₁ ^ 2
  by_cases hNv0 : Nv = 0
  · by_cases hrs1 : r₁ = 0 ∧ s₁ = 0
    · exact exists_quat_norm_eq_of_isotropic (qa : F) (qb : F) (c : F) qa.ne_zero qb.ne_zero
        ⟨r₀, s₀, 1, 0⟩ (fun heq ↦ one_ne_zero (congrArg QuaternionAlgebra.imJ heq))
        (by simpa [QuaternionAlgebra.normForm_apply_coordinates, hrs1.1, hrs1.2] using sub_eq_zero.mpr hre_id)
    · exact exists_quat_norm_eq_of_isotropic (qa : F) (qb : F) (c : F) qa.ne_zero qb.ne_zero
        ⟨r₁, s₁, 0, 0⟩ (fun heq ↦ hrs1 ⟨congrArg QuaternionAlgebra.re heq, congrArg QuaternionAlgebra.imI heq⟩)
        (by simpa [QuaternionAlgebra.normForm_apply_coordinates, Nv] using hNv0)
  · refine ⟨⟨x₀, (s₀ * r₁ - r₀ * s₁) / Nv, r₁ / Nv, s₁ / Nv⟩, ?_⟩
    simp only [QuaternionAlgebra.normForm_apply_coordinates, zero_mul, sub_zero, add_zero]
    have hid1 : (qa : F) * (s₀ * r₁ - r₀ * s₁) ^ 2 =
        -(r₀ ^ 2 - (qa : F) * s₀ ^ 2) * Nv + (r₀ * r₁ - (qa : F) * s₀ * s₁) ^ 2 := by dsimp [Nv]; ring
    have hid2 : Nv * ((qa : F) * ((s₀ * r₁ - r₀ * s₁) / Nv) ^ 2 + (qb : F) * (r₁ / Nv) ^ 2 -
        (qa : F) * (qb : F) * (s₁ / Nv) ^ 2) = Nv * δ_F := by
      have hre_eq : (qb : F) = (r₀ ^ 2 - (qa : F) * s₀ ^ 2) + δ_F * Nv := by dsimp [Nv]; linear_combination -hre_id
      field_simp [hNv0]; rw [hid1, him_id, zero_pow two_ne_zero, add_zero]; dsimp [Nv]; linear_combination Nv * hre_eq
    have h_sub := mul_left_cancel₀ hNv0 hid2; rw [hδ_eq] at h_sub; linear_combination -h_sub

/-- **Global-from-Local Signed Quaternion Norm Surjectivity**: for `qa qb c : Fˣ` with `qa, qb > 0`
at `τ₀` and `qa < 0, qb < 0, c > 0` at every `τ ≠ τ₀`, `ℍ[F, qa, 0, qb]` represents `c`. -/
theorem exists_quat_norm_eq_of_signs {τ₀ : InfinitePlace F} {qa qb c : Fˣ}
    (_hqa₀ : 0 < realEmb τ₀ qa) (hqb₀ : 0 < realEmb τ₀ qb)
    (_hqa_neg : ∀ τ : InfinitePlace F, τ ≠ τ₀ → realEmb τ qa < 0)
    (_hqb_neg : ∀ τ : InfinitePlace F, τ ≠ τ₀ → realEmb τ qb < 0)
    (hc_pos : ∀ τ : InfinitePlace F, τ ≠ τ₀ → 0 < realEmb τ c) :
    ∃ y : ℍ[F, (qa : F), 0, (qb : F)],
      QuaternionAlgebra.normForm (qa : F) 0 (qb : F) y = (c : F) := by
  classical
  have h2_fin : {v : New.FinPlace F | (2 : 𝓞 F) ∈ v.asIdeal}.Finite := New.finite_natCast_mem 2
  let S₀ : Finset (New.FinPlace F) :=
    h2_fin.toFinset ∪ (finPlace_unit_cofinite (F := F) qa).toFinset ∪
      (finPlace_unit_cofinite (F := F) qb).toFinset ∪ (finPlace_unit_cofinite (F := F) c).toFinset
  have hS₀_spec (v : New.FinPlace F) (hv : v ∉ S₀) :
      Valued.v (2 : New.LocField v) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (qa : F)) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (qb : F)) = 1 ∧
      Valued.v (algebraMap F (New.LocField v) (c : F)) = 1 := by
    simp only [S₀, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hv
    refine ⟨?_, hv.1.1.2, hv.1.2, hv.2⟩
    simpa [map_ofNat] using New.v_algebraMap_eq_one (w := v) hv.1.1.1
  have loc_sol (v : S₀) :=
    exists_local_quat_norm_eq_nonscalar v.1 qa qb (Units.map (algebraMap F (New.LocField v.1) : F →* New.LocField v.1) c)
  choose y_v hy_norm hy_ns hy_re2 using loc_sol
  have ball_sol (v : S₀) := exists_local_square_ball v.1
    (Units.mk0 (algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2) (hy_re2 v))
  choose δ_v hδ_pos hδ_ball using ball_sol
  have rad_sol (v : S₀) : ∃ η : WithZero (Multiplicative ℤ), 0 < η ∧ ∀ t : New.LocField v.1,
      Valued.v (t - (y_v v).re) < η →
      Valued.v ((algebraMap F (New.LocField v.1) c - t ^ 2) -
        (algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2)) < δ_v v :=
    exists_ball_sub_of_continuousAt v.1 (continuous_const.sub (continuous_pow 2)).continuousAt rfl (hδ_pos v)
  choose η_v hη_pos hη_v using rad_sol
  have haux_nsq : ∃ (v_ns : New.FinPlace F) (x_ns : New.LocField v_ns) (η_ns : WithZero (Multiplicative ℤ)),
      v_ns ∉ S₀ ∧ 0 < η_ns ∧ ∀ t : New.LocField v_ns, Valued.v (t - x_ns) < η_ns →
        ¬ IsSquare (t ^ 2 - algebraMap F (New.LocField v_ns) c) := by
    obtain ⟨v_ns, x_ns, hv_not, -, hnsq⟩ := exists_good_nonSquare_elem S₀ c (fun v hv ↦ (hS₀_spec v hv).2.2.2)
    have hnz : x_ns ^ 2 - algebraMap F (New.LocField v_ns) c ≠ 0 :=
      fun h0 ↦ hnsq ⟨0, by rw [h0, zero_mul]⟩
    let d_ns := Units.mk0 (x_ns ^ 2 - algebraMap F (New.LocField v_ns) c) hnz
    obtain ⟨δ_ns, hδ_ns_pos, hδ_ns⟩ := exists_local_square_ball v_ns d_ns
    obtain ⟨η_ns, hη_ns_pos, hη_ns⟩ := exists_ball_sub_of_continuousAt v_ns
      ((continuous_pow 2).sub continuous_const).continuousAt rfl hδ_ns_pos
    refine ⟨v_ns, x_ns, η_ns, hv_not, hη_ns_pos, fun t ht ⟨r, hr⟩ ↦ ?_⟩
    obtain ⟨s, hs⟩ := hδ_ns (t ^ 2 - algebraMap F (New.LocField v_ns) c) (hη_ns t ht)
    have hs' : (d_ns : New.LocField v_ns) = (r / (s : New.LocField v_ns)) ^ 2 := by
      have htc0 : t ^ 2 - algebraMap F (New.LocField v_ns) c ≠ 0 :=
        fun h0 ↦ s.ne_zero (sq_eq_zero_iff.mp (by rw [hs, h0, zero_div]))
      rw [div_pow, sq r, ← hr, hs, div_div_eq_mul_div, mul_div_cancel_left₀ _ htc0]
    exact hnsq ⟨r / s, by rw [← sq, ← hs']; rfl⟩
  obtain ⟨v_ns, x_ns, η_ns, hv_ns_not, hη_ns_pos, hη_ns⟩ := haux_nsq
  let S_fin : Finset (New.FinPlace F) := insert v_ns S₀
  let x_loc : (v : New.FinPlace F) → v ∈ S_fin → New.LocField v := fun v hv ↦
    if hv0 : v ∈ S₀ then (y_v ⟨v, hv0⟩).re else ((Finset.mem_insert.mp hv).resolve_right hv0) ▸ x_ns
  let η_loc : (v : New.FinPlace F) → v ∈ S_fin → WithZero (Multiplicative ℤ) := fun v hv ↦
    if hv0 : v ∈ S₀ then η_v ⟨v, hv0⟩ else η_ns
  have hη_loc_pos (v : New.FinPlace F) (hv : v ∈ S_fin) : 0 < η_loc v hv :=
    by dsimp [η_loc]; split_ifs with hv0; exact hη_pos _; exact hη_ns_pos
  let δ : WithZero (Multiplicative ℤ) := S_fin.attach.inf' ⟨⟨v_ns, Finset.mem_insert_self _ _⟩, Finset.mem_attach _ _⟩
    (fun v ↦ η_loc v.1 v.2 * WithZero.exp (-1))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun v _ ↦ mul_pos (hη_loc_pos v.1 v.2) (pos_iff_ne_zero.mpr WithZero.coe_ne_zero)
  have hδ_lt (v : New.FinPlace F) (hv : v ∈ S_fin) : δ < η_loc v hv := (Finset.inf'_le _ (Finset.mem_attach S_fin ⟨v, hv⟩)).trans_lt
    (mul_lt_of_lt_one_right (hη_loc_pos v hv) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
  let ε : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty fun τ : InfinitePlace F ↦ if 0 < realEmb τ c then Real.sqrt (realEmb τ c) else 1)
  have hε_pos : 0 < ε := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun τ _ ↦ by split_ifs with hcτ; exact Real.sqrt_pos.mpr hcτ; exact one_pos)
  obtain ⟨x₀, hx₀_fin, hx₀_inf⟩ := exists_weak_approx_fin_and_inf S_fin x_loc (δ := δ) hδ_pos (fun _ ↦ 0) (ε := ε) hε_pos
  have hinf_neg (τ : InfinitePlace F) (hcτ : 0 < realEmb τ c) : realEmb τ (x₀ ^ 2 - c) < 0 := by
    have hε_le : ε ≤ Real.sqrt (realEmb τ c) := (min_le_right _ _).trans (by
      have hmem := Finset.inf'_le (fun τ' : InfinitePlace F ↦ if 0 < realEmb τ' c then Real.sqrt (realEmb τ' c) else 1) (Finset.mem_univ τ)
      simp only [hcτ, ↓reduceIte] at hmem; exact hmem)
    have habs : |realEmb τ x₀| < Real.sqrt (realEmb τ c) := by simpa [sub_zero] using (hx₀_inf τ).trans_le hε_le
    have hsq : realEmb τ x₀ ^ 2 < realEmb τ c := by
      rw [← sq_abs (realEmb τ x₀), ← Real.sq_sqrt hcτ.le]; exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    simp only [map_sub, map_pow]; linarith
  let δ_F : F := x₀ ^ 2 - c
  have hF_nsq : ∀ r : F, r ^ 2 ≠ δ_F + 0 * r := fun r hr ↦ by
    have hsq_eq : r ^ 2 = δ_F := by simpa using hr
    by_cases hcτ₀ : 0 < realEmb τ₀ c
    · have := hinf_neg τ₀ hcτ₀
      linarith [show 0 ≤ realEmb τ₀ (r ^ 2) from by rw [map_pow]; exact sq_nonneg _, show realEmb τ₀ (r ^ 2) = realEmb τ₀ δ_F from congrArg (realEmb τ₀) hsq_eq]
    · by_cases hτ : ∃ τ : InfinitePlace F, τ ≠ τ₀
      · obtain ⟨τ, hτ_ne⟩ := hτ; have := hinf_neg τ (hc_pos τ hτ_ne)
        linarith [show 0 ≤ realEmb τ (r ^ 2) from by rw [map_pow]; exact sq_nonneg _, show realEmb τ (r ^ 2) = realEmb τ δ_F from congrArg (realEmb τ) hsq_eq]
      · have hx_lt : Valued.v (algebraMap F (New.LocField v_ns) x₀ - x_ns) < η_ns := by
          simpa [x_loc, η_loc, hv_ns_not] using (hx₀_fin v_ns (Finset.mem_insert_self _ _)).trans_lt (hδ_lt v_ns (Finset.mem_insert_self _ _))
        exact hη_ns (algebraMap F (New.LocField v_ns) x₀) hx_lt
          ⟨algebraMap F (New.LocField v_ns) r, by simpa [δ_F, sq] using (congrArg (algebraMap F (New.LocField v_ns)) hsq_eq).symm⟩
  have : Fact (∀ r : F, r ^ 2 ≠ δ_F + 0 * r) := ⟨hF_nsq⟩
  let K := QuadraticAlgebra F δ_F 0
  have : NumberField K := .of_module_finite F _
  by_cases hqa_sq : IsSquare (algebraMap F K qa)
  · obtain ⟨s, hs⟩ := hqa_sq
    have hs' : s.re ^ 2 + δ_F * s.im ^ 2 = (qa : F) ∧ 2 * s.re * s.im = 0 := by
      have hre : (s * s).re = (qa : F) := congrArg QuadraticAlgebra.re hs.symm
      have him : (s * s).im = 0 := congrArg QuadraticAlgebra.im hs.symm
      rw [QuadraticAlgebra.re_mul] at hre; rw [QuadraticAlgebra.im_mul] at him
      exact ⟨by linear_combination hre, by linear_combination him⟩
    rcases mul_eq_zero.mp (show s.re * s.im = 0 by linear_combination hs'.2 / 2) with h0 | h0
    · have him0 : s.im ≠ 0 := fun him ↦ qa.ne_zero (by simpa [h0, him] using hs'.1.symm)
      have hδ_eq : δ_F = (qa : F) * (s.im⁻¹) ^ 2 := by
        have h1 : δ_F * s.im ^ 2 = (qa : F) := by simpa [h0] using hs'.1
        field_simp [him0]; linear_combination h1
      refine ⟨⟨x₀, s.im⁻¹, 0, 0⟩, ?_⟩
      simp only [QuaternionAlgebra.normForm_apply_coordinates, mul_zero, zero_mul, sub_zero, add_zero, zero_pow two_ne_zero]
      dsimp [δ_F] at hδ_eq; linear_combination hδ_eq
    · exact exists_quat_norm_eq_of_isotropic (qa : F) (qb : F) (c : F) qa.ne_zero qb.ne_zero
        ⟨s.re, 1, 0, 0⟩ (fun heq ↦ one_ne_zero (congrArg QuaternionAlgebra.imI heq))
        (by simp [QuaternionAlgebra.normForm_apply_coordinates, show s.re ^ 2 = (qa : F) by simpa [h0] using hs'.1])
  · have h_sol (v : S₀) : ∃ (a_v b_v c_v : New.LocField v.1),
        (algebraMap F (New.LocField v.1) qa * a_v ^ 2 + algebraMap F (New.LocField v.1) qb * b_v ^ 2 -
          algebraMap F (New.LocField v.1) qa * algebraMap F (New.LocField v.1) qb * c_v ^ 2 =
          algebraMap F (New.LocField v.1) δ_F) ∧ (a_v ≠ 0 ∨ b_v ≠ 0 ∨ c_v ≠ 0) := by
      have hx_lt : Valued.v (algebraMap F (New.LocField v.1) x₀ - (y_v v).re) < η_v v := by
        have h1 := (hx₀_fin v.1 (Finset.mem_insert_of_mem v.2)).trans_lt (hδ_lt v.1 (Finset.mem_insert_of_mem v.2))
        simpa [x_loc, η_loc, v.2] using h1
      obtain ⟨s_v, hs_v⟩ := hδ_ball v (algebraMap F (New.LocField v.1) c - algebraMap F (New.LocField v.1) x₀ ^ 2)
        (hη_v v (algebraMap F (New.LocField v.1) x₀) hx_lt)
      have h_d_eq : (algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2) * (s_v : New.LocField v.1) ^ 2 =
          -algebraMap F (New.LocField v.1) δ_F := by
        have hs_v' : (s_v : New.LocField v.1) ^ 2 = (algebraMap F (New.LocField v.1) c - algebraMap F (New.LocField v.1) x₀ ^ 2) /
            (algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2) := hs_v
        rw [hs_v', mul_div_cancel₀ _ (show algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2 ≠ 0 from hy_re2 v)]; simp [δ_F]
      refine ⟨(s_v : New.LocField v.1) * (y_v v).imI, (s_v : New.LocField v.1) * (y_v v).imJ,
          (s_v : New.LocField v.1) * (y_v v).imK, ?_, ?_⟩
      · have hy' := hy_norm v
        simp only [QuaternionAlgebra.normForm_apply_coordinates, zero_mul, sub_zero, add_zero] at hy'
        have hsub' : algebraMap F (New.LocField v.1) qa * (y_v v).imI ^ 2 +
            algebraMap F (New.LocField v.1) qb * (y_v v).imJ ^ 2 -
            algebraMap F (New.LocField v.1) qa * algebraMap F (New.LocField v.1) qb * (y_v v).imK ^ 2 =
            -(algebraMap F (New.LocField v.1) c - (y_v v).re ^ 2) := by
          have hc' : (Units.map (algebraMap F (New.LocField v.1) : F →* New.LocField v.1) c : New.LocField v.1) =
              algebraMap F (New.LocField v.1) c := rfl
          rw [hc'] at hy'; linear_combination -hy'
        linear_combination (s_v : New.LocField v.1) ^ 2 * hsub' - h_d_eq
      · rcases hy_ns v with h | h | h
        · exact Or.inl (mul_ne_zero s_v.ne_zero h)
        · exact Or.inr (Or.inl (mul_ne_zero s_v.ne_zero h))
        · exact Or.inr (Or.inr (mul_ne_zero s_v.ne_zero h))
    choose a_v b_v c_v hloc_sq hloc_nz using h_sol
    refine solve_via_quad_field qa qb c x₀ δ_F rfl (⟨0, 1⟩ : K) (by ext <;> simp [sq])
      (fun x ↦ ⟨x.re, x.im, by ext <;> simp⟩) (fun u h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg QuadraticAlgebra.im h))
      hqb₀ hc_pos hinf_neg hqa_sq S₀ hS₀_spec a_v b_v c_v hloc_sq hloc_nz
end QuatLocalSplitGlobal
end Lib.HilbertGalois.Carayol
