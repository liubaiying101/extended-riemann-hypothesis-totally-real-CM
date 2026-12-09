module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.ClassField.Global.NormTheorems
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Totally imaginary quadratic embeddings `F(γ) ↪ D`

Round-2 skeleton split from `EllipticMatching.lean`:
* `IsTotallyImaginaryElliptic γ`: `tr_τ(γ)² < 4 det_τ(γ)` at every real place `τ`.
* `isTotallyImaginaryElliptic_mem_GL2Plus`.
* `exists_quat_embedding_of_totallyImaginaryElliptic`: every totally imaginary elliptic `γ ∈ GL₂(F)`
  embeds into `Dˣ(F)` when `D.ramFinPlaces = ∅`.
* `exists_totallyImaginaryElliptic_of_definite_noncentral`: converse for definite `D`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A matrix `γ ∈ GL₂(F)` is totally imaginary elliptic if `tr_τ(γ)² < 4 det_τ(γ)` at every real
place `τ` of `F` (so `F(γ)` is a totally imaginary quadratic extension of `F`). -/
def IsTotallyImaginaryElliptic (γ : GL (Fin 2) F) : Prop :=
  ∀ τ : InfinitePlace F,
    (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))) ^ 2 < 4 * realEmb τ (γ.det : F)

theorem isTotallyImaginaryElliptic_mem_GL2Plus {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) : γ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
  intro τ _; change 0 < realEmb τ (γ.det : F)
  nlinarith [hγ τ, sq_nonneg (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]

private lemma quat_split_has_trace_norm {k : Type*} [Field k] [CharZero k] (D : QuatAlg k)
    (hsplit : ∃ x y : k, D.a * x ^ 2 + D.b * y ^ 2 = 1) (T N : k) :
    ∃ δ : D.Carrier, D.trd δ = T ∧ D.nrd δ = N := by
  obtain ⟨x, y, hxy⟩ := hsplit
  let e := quatSplitOfConic D.ha D.hb hxy
  let M : Matrix (Fin 2) (Fin 2) k := !![0, -N; 1, T]
  refine ⟨e.symm M, ?_, ?_⟩
  · change 2 * ((M 0 0 + M 1 1) / 2) = T
    simp [M]; ring
  · have hx2 : x ^ 2 = (1 - D.b * y ^ 2) / D.a := by field_simp [D.ha]; linear_combination hxy
    simp [QuatAlg.nrd, quatNrd, e, quatSplitOfConic, M]
    field_simp [D.ha, D.hb]
    ring_nf
    rw [hx2]
    field_simp [D.ha]
    ring

private lemma conic_over_quadratic_of_finSplit {F₀ : Type} [Field F₀] [NumberField F₀]
    (D₀ : QuatAlg F₀) (hfin : ∀ v : New.FinPlace F₀, D₀.IsSplitAtFinPlace v)
    {d : F₀} (hd_sq : ¬ IsSquare d)
    (h_empty_real : IsEmpty (QuadraticAlgebra F₀ d 0 →+* ℝ)) :
    ∃ x y : QuadraticAlgebra F₀ d 0,
      algebraMap F₀ (QuadraticAlgebra F₀ d 0) D₀.a * x ^ 2 +
        algebraMap F₀ (QuadraticAlgebra F₀ d 0) D₀.b * y ^ 2 = 1 := by
  let L₀ := QuadraticAlgebra F₀ d 0
  have : Fact (¬ IsSquare d) := ⟨hd_sq⟩
  have : NumberField L₀ := NumberField.of_module_finite F₀ _
  let aL : L₀ := algebraMap F₀ L₀ D₀.a
  let bL : L₀ := algebraMap F₀ L₀ D₀.b
  have haL : aL ≠ 0 := (map_ne_zero _).mpr D₀.ha
  have hbL : bL ≠ 0 := (map_ne_zero _).mpr D₀.hb
  by_cases ha_sq : IsSquare aL
  · obtain ⟨s, hs⟩ := ha_sq
    have hs0 : s ≠ 0 := fun h ↦ haL (by rw [hs, h, mul_zero])
    refine ⟨s⁻¹, 0, ?_⟩
    change aL * s⁻¹ ^ 2 + bL * 0 ^ 2 = 1
    rw [zero_pow two_ne_zero, mul_zero, add_zero, hs, inv_pow,
      show s * s = s ^ 2 from (sq s).symm, mul_inv_cancel₀ (pow_ne_zero 2 hs0)]
  · let E₀ := QuadraticAlgebra L₀ aL 0
    have : Fact (¬ IsSquare aL) := ⟨ha_sq⟩
    have : NumberField E₀ := NumberField.of_module_finite L₀ _
    have : Algebra.IsQuadraticExtension L₀ E₀ := .mk (QuadraticAlgebra.finrank_eq_two aL 0)
    have hnorm (z : E₀) : Algebra.norm L₀ z = z.norm := QuadraticAlgebra.det_toLinearMap_eq_norm z
    have h_pos : New.IsTotallyPositive bL := fun φ ↦ False.elim (h_empty_real.false φ)
    have h_loc : ∀ w : New.FinPlace L₀,
        algebraMap L₀ (New.LocField w) bL ∈
          closure (Set.range fun y : E₀ ↦
            algebraMap L₀ (New.LocField w) (Algebra.norm L₀ y)) := by
      intro w
      let v := w.below F₀
      obtain ⟨x₀, y₀, hxy₀⟩ := (D₀.isSplitAtFinPlace_iff v).mp (hfin v)
      let f : New.LocField v →+* New.LocField w := New.locMap (algebraMap F₀ L₀) rfl
      let x₁ : New.LocField w := f x₀
      let y₁ : New.LocField w := f y₀
      let aw : New.LocField w := algebraMap L₀ (New.LocField w) aL
      let bw : New.LocField w := algebraMap L₀ (New.LocField w) bL
      have hxy₁ : aw * x₁ ^ 2 + bw * y₁ ^ 2 = 1 := by
        have h1 := congrArg f hxy₀
        simpa [f, x₁, y₁, aw, bw, aL, bL, New.locMap_algebraMap] using h1
      let g : New.LocField w × New.LocField w → New.LocField w := fun p ↦ p.1 ^ 2 - aw * p.2 ^ 2
      have hg_cont : Continuous g := by fun_prop
      have hd_dense : DenseRange (fun p : L₀ × L₀ ↦
          (algebraMap L₀ (New.LocField w) p.1, algebraMap L₀ (New.LocField w) p.2)) :=
        (w.denseRange_algebraMap L₀).prodMap (w.denseRange_algebraMap L₀)
      have h_mem (u₀ v₀ : New.LocField w) :
          g (u₀, v₀) ∈ closure (Set.range fun y : E₀ ↦
            algebraMap L₀ (New.LocField w) (Algebra.norm L₀ y)) := by
        refine map_mem_closure hg_cont (hd_dense (u₀, v₀)) ?_
        rintro _ ⟨p, rfl⟩
        refine ⟨⟨p.1, p.2⟩, ?_⟩
        simp [g, hnorm, QuadraticAlgebra.norm_def, aw, sq]; ring
      by_cases hy₁ : y₁ = 0
      · have hax : aw * x₁ ^ 2 = 1 := by simpa [hy₁] using hxy₁
        have hbw : bw = g ((bw + 1) / 2, x₁ * (bw - 1) / 2) := by
          dsimp [g]
          rw [show aw * (x₁ * (bw - 1) / 2) ^ 2 = (aw * x₁ ^ 2) * ((bw - 1) / 2) ^ 2 by ring, hax]
          ring
        change bw ∈ _
        rw [hbw]
        exact h_mem _ _
      · have hbw : bw = g (y₁⁻¹, x₁ / y₁) := by
          dsimp [g]
          field_simp [hy₁]
          linear_combination hxy₁
        change bw ∈ _
        rw [hbw]
        exact h_mem _ _
    obtain ⟨z, hz⟩ := New.hasse_norm (K := L₀) (L := E₀) (Units.mk0 bL hbL) h_loc h_pos
    have hzn : z.val.re ^ 2 - aL * z.val.im ^ 2 = bL := by
      have h1 : Algebra.norm L₀ z.val = bL := by simpa using congrArg Units.val hz
      rw [hnorm, QuadraticAlgebra.norm_def] at h1
      linear_combination h1
    by_cases hre : z.val.re = 0
    · have him : z.val.im ≠ 0 := fun h ↦ hbL (by rw [hre, h] at hzn; simpa using hzn.symm)
      refine ⟨(1 + aL) / (2 * aL), (1 - aL) / (2 * aL * z.val.im), ?_⟩
      field_simp [haL, him]
      rw [hre] at hzn
      linear_combination -(1 - aL) ^ 2 * hzn
    · refine ⟨z.val.im / z.val.re, (z.val.re)⁻¹, ?_⟩
      field_simp [hre]
      linear_combination -hzn

private lemma quat_elem_of_finSplit_base {F₀ : Type} [Field F₀] [NumberField F₀]
    (D₀ : QuatAlg F₀) (hfin : ∀ v : New.FinPlace F₀, D₀.IsSplitAtFinPlace v)
    (T₀ N₀ : F₀) (h_real : Nonempty (F₀ →+* ℝ))
    (h_neg : ∀ φ : F₀ →+* ℝ, (φ T₀) ^ 2 < 4 * φ N₀) :
    ∃ δ : D₀.Carrier, D₀.trd δ = T₀ ∧ D₀.nrd δ = N₀ := by
  let d : F₀ := (T₀ ^ 2 - 4 * N₀) / 4
  have hd_neg (φ : F₀ →+* ℝ) : φ d < 0 := by
    have h := h_neg φ
    simp only [d, map_div₀, map_sub, map_pow, map_mul, map_ofNat]
    linarith
  have hd_sq : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    obtain ⟨φ₀⟩ := h_real
    have h1 := hd_neg φ₀
    have h2 : φ₀ d = (φ₀ r) ^ 2 := by rw [hr, map_mul, sq]
    linarith [sq_nonneg (φ₀ r)]
  have h_empty_real : IsEmpty (QuadraticAlgebra F₀ d 0 →+* ℝ) := ⟨fun ψ ↦ by
    have h1 := hd_neg (ψ.comp (algebraMap F₀ (QuadraticAlgebra F₀ d 0)))
    have hsq : ψ QuadraticAlgebra.omega ^ 2 =
        ψ (algebraMap F₀ (QuadraticAlgebra F₀ d 0) d) := by
      rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
      simp
    rw [RingHom.comp_apply] at h1
    linarith [sq_nonneg (ψ QuadraticAlgebra.omega), hsq]⟩
  obtain ⟨x, y, hxy⟩ := conic_over_quadratic_of_finSplit D₀ hfin hd_sq h_empty_real
  have hre : D₀.a * (x.re ^ 2 + d * x.im ^ 2) + D₀.b * (y.re ^ 2 + d * y.im ^ 2) = 1 := by
    have h := congrArg QuadraticAlgebra.re hxy
    simp [sq, QuadraticAlgebra.re_one] at h
    linear_combination h
  have him : D₀.a * x.re * x.im + D₀.b * y.re * y.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hxy
    simp [sq, QuadraticAlgebra.im_one] at h
    linear_combination h / 2
  let q₁ : D₀.Carrier := ⟨0, x.re, y.re, 0⟩
  let q₂ : D₀.Carrier := ⟨0, x.im, y.im, 0⟩
  by_cases hn2 : D₀.nrd q₂ = 0
  · have hn' : D₀.a * x.im ^ 2 + D₀.b * y.im ^ 2 = 0 := by
      have h : (q₂ * star q₂).re = 0 := hn2
      simp only [q₂, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        mul_zero, zero_add, zero_mul, add_zero, mul_neg] at h
      linear_combination -h
    by_cases hq2 : q₂ = 0
    · have hx1 : x.im = 0 := congrArg QuaternionAlgebra.imI hq2
      have hy1 : y.im = 0 := congrArg QuaternionAlgebra.imJ hq2
      refine quat_split_has_trace_norm D₀ ⟨x.re, y.re, ?_⟩ T₀ N₀
      simpa [hx1, hy1] using hre
    · have hy1 : y.im ≠ 0 := fun h ↦ hq2 (by
        have hx1 : x.im = 0 := by
          rw [h, zero_pow two_ne_zero, mul_zero, add_zero] at hn'
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hn').resolve_left D₀.ha)
        ext <;> simp [q₂, hx1, h])
      have hx1 : x.im ≠ 0 := fun h ↦ by
        rw [h, zero_pow two_ne_zero, mul_zero, zero_add] at hn'
        exact hy1 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hn').resolve_left D₀.hb))
      refine quat_split_has_trace_norm D₀
        ⟨(1 + D₀.a) / (2 * D₀.a), (1 - D₀.a) * y.im / (2 * D₀.a * x.im), ?_⟩ T₀ N₀
      have hb_eq : D₀.b * y.im ^ 2 = -(D₀.a * x.im ^ 2) := by linear_combination hn'
      rw [show D₀.b * ((1 - D₀.a) * y.im / (2 * D₀.a * x.im)) ^ 2 =
        (D₀.b * y.im ^ 2) * ((1 - D₀.a) / (2 * D₀.a * x.im)) ^ 2 by ring, hb_eq]
      field_simp [D₀.ha, hx1]
      ring
  · let q₂inv : D₀.Carrier := (D₀.nrd q₂)⁻¹ • star q₂
    let δ₀ : D₀.Carrier := (1 + q₁) * q₂inv
    have hre0 : δ₀.re = 0 := by
      have h : δ₀.re = (D₀.nrd q₂)⁻¹ * (-(D₀.a * x.re * x.im + D₀.b * y.re * y.im)) := by
        simp only [δ₀, q₂inv, q₁, q₂, Algebra.mul_smul_comm, QuaternionAlgebra.re_smul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.re_add, QuaternionAlgebra.re_one,
          QuaternionAlgebra.re_star, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_one,
          QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_one,
          QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_one,
          QuaternionAlgebra.imK_star, smul_eq_mul]
        ring
      rw [h, him, neg_zero, mul_zero]
    have hnrd_q2inv : D₀.nrd q₂inv = (D₀.nrd q₂)⁻¹ := by
      have hmul : q₂ * q₂inv = 1 := by
        simp only [q₂inv, Algebra.mul_smul_comm]
        rw [QuaternionAlgebra.mul_star_eq_coe]
        change (D₀.nrd q₂)⁻¹ • algebraMap F₀ D₀.Carrier (D₀.nrd q₂) = 1
        rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hn2, one_smul]
      have h1 := congrArg D₀.nrd hmul
      rw [map_mul, map_one] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hnrd_1q1 : D₀.nrd (1 + q₁) = 1 - (D₀.a * x.re ^ 2 + D₀.b * y.re ^ 2) := by
      simp [QuatAlg.nrd, quatNrd, q₁]; ring
    have hnrd_q2 : D₀.nrd q₂ = -(D₀.a * x.im ^ 2 + D₀.b * y.im ^ 2) := by
      simp [QuatAlg.nrd, quatNrd, q₂]; ring
    have hnrd_δ0 : D₀.nrd δ₀ = -d := by
      rw [show δ₀ = (1 + q₁) * q₂inv from rfl, map_mul, hnrd_q2inv, hnrd_1q1]
      rw [show 1 - (D₀.a * x.re ^ 2 + D₀.b * y.re ^ 2) = -d * D₀.nrd q₂ by
        rw [hnrd_q2]; linear_combination -hre]
      rw [mul_assoc, mul_inv_cancel₀ hn2, mul_one]
    let δ : D₀.Carrier := algebraMap F₀ D₀.Carrier (T₀ / 2) + δ₀
    refine ⟨δ, ?_, ?_⟩
    · change 2 * (T₀ / 2 + δ₀.re) = T₀
      rw [hre0, add_zero]; ring
    · have hnrd_sum : D₀.nrd δ = (T₀ / 2) ^ 2 + D₀.nrd δ₀ := by
        simp [δ, QuatAlg.nrd, quatNrd, hre0]; ring
      rw [hnrd_sum, hnrd_δ0]
      dsimp [d]; ring

/-- Every totally imaginary elliptic `γ ∈ GL₂(F)` embeds into `Dˣ(F)` (with matching reduced trace
and reduced norm) whenever `D` is split at all finite places. -/
theorem exists_quat_embedding_of_totallyImaginaryElliptic (D : QuatAlg F)
    (hfin : D.ramFinPlaces = ∅) {γ : GL (Fin 2) F} (hell : IsTotallyImaginaryElliptic γ) :
    ∃ δ : D.Carrierˣ,
      D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) ∧
      D.nrd δ.val = (γ.det : F) := by
  have h_ne_inf : Nonempty (InfinitePlace F) := by
    have hpos : 0 < Fintype.card (InfinitePlace F) := by
      rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
        ← NumberField.IsTotallyReal.finrank]
      exact Module.finrank_pos
    exact Fintype.card_pos_iff.mp hpos
  let τ₀ : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  let φ₀ : F →+* ℂ := τ₀.embedding
  let F₀ : Type := φ₀.fieldRange
  let f₀ : F →+* F₀ := φ₀.codRestrict φ₀.fieldRange.toSubring fun x ↦ ⟨x, rfl⟩
  let e : F ≃+* F₀ := RingEquiv.ofBijective f₀
    ⟨fun x y h ↦ φ₀.injective (congrArg Subtype.val h),
     fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  let eQ : F ≃ₐ[ℚ] F₀ := { e with commutes' q := by simp }
  have : Module.Finite ℚ F₀ := Module.Finite.equiv eQ.toLinearEquiv
  have : NumberField F₀ := NumberField.of_module_finite ℚ F₀
  let D₀ : QuatAlg F₀ :=
    ⟨e D.a, e D.b, (e.map_ne_zero_iff).mpr D.ha, (e.map_ne_zero_iff).mpr D.hb⟩
  have hfin₀ : ∀ v₀ : New.FinPlace F₀, D₀.IsSplitAtFinPlace v₀ := by
    intro v₀
    let v : New.FinPlace F := v₀.comap e.toRingHom
    have hv_split : D.IsSplitAtFinPlace v := by
      by_contra hns
      have hmem : v ∈ D.ramFinPlaces := hns
      rw [hfin] at hmem
      exact hmem
    obtain ⟨x, y, hxy⟩ := (D.isSplitAtFinPlace_iff v).mp hv_split
    let g : New.LocField v →+* New.LocField v₀ := New.locMap e.toRingHom rfl
    refine (D₀.isSplitAtFinPlace_iff v₀).mpr ⟨g x, g y, ?_⟩
    have h1 := congrArg g hxy
    simpa [g, D₀, New.locMap_algebraMap] using h1
  have h_real₀ : Nonempty (F₀ →+* ℝ) := ⟨(realEmb τ₀).comp e.symm.toRingHom⟩
  have h_neg₀ : ∀ φ : F₀ →+* ℝ,
      (φ (e (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))) ^ 2 < 4 * φ (e (γ.det : F)) := by
    intro φ
    let ψ : F →+* ℝ := φ.comp e.toRingHom
    let τ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp ψ)
    have hτ : τ.embedding = Complex.ofRealHom.comp ψ := by
      have hmk := NumberField.InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding τ)
      rcases hmk with h | h
      · exact h
      · have hc : ComplexEmbedding.conjugate τ.embedding = τ.embedding :=
          NumberField.ComplexEmbedding.isReal_iff.mp
            (InfinitePlace.isReal_iff.mp (NumberField.IsTotallyReal.isReal τ))
        rwa [hc] at h
    have h_emb (x : F) : realEmb τ x = ψ x := by
      apply Complex.ofReal_injective
      change ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal τ) x : ℝ) : ℂ) = (ψ x : ℂ)
      rw [InfinitePlace.embedding_of_isReal_apply, hτ]
      rfl
    simpa [ψ, h_emb] using hell τ
  obtain ⟨δ₀, htr₀, hnrd₀⟩ := quat_elem_of_finSplit_base D₀ hfin₀
    (e (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))) (e (γ.det : F)) h_real₀ h_neg₀
  let δ : D.Carrier := ⟨e.symm δ₀.re, e.symm δ₀.imI, e.symm δ₀.imJ, e.symm δ₀.imK⟩
  have htr : D.trd δ = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) := by
    have h := congrArg e.symm htr₀
    simpa [δ, QuatAlg.trd, quatTrd, map_ofNat] using h
  have hnrd : D.nrd δ = (γ.det : F) := by
    have h := congrArg e.symm hnrd₀
    simpa [δ, QuatAlg.nrd, quatNrd, D₀] using h
  have hN : (γ.det : F) ≠ 0 := γ.det.ne_zero
  let δ_inv : D.Carrier := (γ.det : F)⁻¹ • star δ
  have hmul₁ : δ * δ_inv = 1 := by
    simp only [δ_inv, Algebra.mul_smul_comm]
    rw [QuaternionAlgebra.mul_star_eq_coe]
    change (γ.det : F)⁻¹ • algebraMap F D.Carrier (D.nrd δ) = 1
    rw [hnrd, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hmul₂ : δ_inv * δ = 1 := by
    simp only [δ_inv, Algebra.smul_mul_assoc]
    rw [QuaternionAlgebra.star_mul_eq_coe,
      show (star δ * δ).re = D.nrd δ by simp [QuatAlg.nrd, quatNrd]]
    change (γ.det : F)⁻¹ • algebraMap F D.Carrier (D.nrd δ) = 1
    rw [hnrd, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN, one_smul]
  exact ⟨⟨δ, δ_inv, hmul₁, hmul₂⟩, htr, hnrd⟩

/-- Converse for definite `D`: every non-central `δ ∈ Dˣ(F)` gives a totally imaginary elliptic
element of `GL₂(F)` with matching trace and determinant. -/
theorem exists_totallyImaginaryElliptic_of_definite_noncentral (D : QuatAlg F)
    (hdef : D.IsDefiniteQuat) {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits) :
    ∃ γ : GL (Fin 2) F, IsTotallyImaginaryElliptic γ ∧
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D.trd δ.val ∧
      (γ.det : F) = D.nrd δ.val := by
  have hN : D.nrd δ.val ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : D.Carrierˣ ↦ D.nrd u.val) (mul_inv_cancel δ)
    simp only [Units.val_mul, Units.val_one, map_mul, map_one, h0, zero_mul] at h1
    exact one_ne_zero h1.symm
  let M : Matrix (Fin 2) (Fin 2) F := !![0, -D.nrd δ.val; 1, D.trd δ.val]
  have hdet : M.det = D.nrd δ.val := by simp [M, Matrix.det_fin_two]
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' M (hdet ▸ isUnit_iff_ne_zero.mpr hN)
  have htr : Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D.trd δ.val := by
    simp [γ, M, Matrix.trace_fin_two]
  have hgdet : (γ.det : F) = D.nrd δ.val := by simp [γ, hdet]
  refine ⟨γ, fun τ ↦ ?_, htr, hgdet⟩
  rw [htr, hgdet]
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by
    simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
  have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
  have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
  have hdiff : 4 * realEmb τ (D.nrd δ.val) - (realEmb τ (D.trd δ.val)) ^ 2 =
      4 * ((-realEmb τ D.a) * (realEmb τ δ.val.imI) ^ 2 +
        (-realEmb τ D.b) * (realEmb τ δ.val.imJ) ^ 2 +
        (realEmb τ D.a * realEmb τ D.b) * (realEmb τ δ.val.imK) ^ 2) := by
    simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
  have hnn : 0 ≤ 4 * realEmb τ (D.nrd δ.val) - (realEmb τ (D.trd δ.val)) ^ 2 := by
    have ha' : 0 < -realEmb τ D.a := neg_pos.mpr ha
    have hb' : 0 < -realEmb τ D.b := neg_pos.mpr hb
    have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg ha hb
    rw [hdiff]; positivity
  refine lt_of_sub_pos (lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hnc ?_))
  rw [hdiff] at h0
  have ha' : 0 < -realEmb τ D.a := neg_pos.mpr ha
  have hb' : 0 < -realEmb τ D.b := neg_pos.mpr hb
  have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg ha hb
  have h1 : (-realEmb τ D.a) * (realEmb τ δ.val.imI) ^ 2 = 0 := by
    nlinarith [mul_nonneg hb'.le (sq_nonneg (realEmb τ δ.val.imJ)),
      mul_nonneg hab'.le (sq_nonneg (realEmb τ δ.val.imK))]
  have h2 : (-realEmb τ D.b) * (realEmb τ δ.val.imJ) ^ 2 = 0 := by
    nlinarith [mul_nonneg ha'.le (sq_nonneg (realEmb τ δ.val.imI)),
      mul_nonneg hab'.le (sq_nonneg (realEmb τ δ.val.imK))]
  have h3 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ δ.val.imK) ^ 2 = 0 := by
    nlinarith [mul_nonneg ha'.le (sq_nonneg (realEmb τ δ.val.imI)),
      mul_nonneg hb'.le (sq_nonneg (realEmb τ δ.val.imJ))]
  have hinj := (realEmb τ).injective
  have himI : δ.val.imI = 0 := hinj (by
    rw [map_zero]; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left ha'.ne'))
  have himJ : δ.val.imJ = 0 := hinj (by
    rw [map_zero]; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hb'.ne'))
  have himK : δ.val.imK = 0 := hinj (by
    rw [map_zero]; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hab'.ne'))
  have hre0 : δ.val.re ≠ 0 := fun h ↦ δ.ne_zero (QuaternionAlgebra.ext h himI himJ himK)
  refine ⟨Units.mk0 δ.val.re hre0, Units.ext <| QuaternionAlgebra.ext rfl ?_ ?_ ?_⟩
  · simp [QuatAlg.centerUnitsHom, himI]
  · simp [QuatAlg.centerUnitsHom, himJ]
  · simp [QuatAlg.centerUnitsHom, himK]

end Lib.HilbertGalois
