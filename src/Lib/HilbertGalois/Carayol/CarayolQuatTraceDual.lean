module

public import Lib.HilbertGalois.Carayol.CarayolQuatLattice
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The Euclidean dual of a quaternion lattice is a sign-twisted quaternion lattice

In weighted coordinates, `⟪coords x, S (coords y)⟫ = Tr_{F/ℚ}(polar(x, y))`, where `S` multiplies
each coordinate by the sign of its form coefficient and `polar` is the polar form of `nrd`. The
trace pairing is rational and nondegenerate, so the Euclidean dual of `coords(L)` is `S coords(L♯)`
for the trace-dual lattice `L♯`.

* `quatRealSign`, `quatPolar`.
* `inner_coords_sign_coords`, `quatRealSign_involutive`, `norm_quatRealSign`.
* `exists_quatTraceDual`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms LinearMap.BilinForm
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatTraceDual

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The sign involution `S` of `ℝ^{4g}`: multiply the `(τ, i)` coordinate by the sign of
`quatFormCoeff D τ i`. -/
def quatRealSign (D : QuatAlg F) (y : quatRealSpace F) : quatRealSpace F :=
  WithLp.toLp 2 fun p ↦ (SignType.sign (quatFormCoeff D p.1 p.2) : ℝ) * y p

/-- The polar form `x₀y₀ - a x₁y₁ - b x₂y₂ + ab x₃y₃` of the reduced norm. -/
def quatPolar (D : QuatAlg F) (x y : D.Carrier) : F :=
  x.re * y.re - D.a * x.imI * y.imI - D.b * x.imJ * y.imJ + D.a * D.b * x.imK * y.imK

private lemma sign_quatFormCoeff_sq (D : QuatAlg F) (τ : InfinitePlace F) (i : Fin 4) :
    (SignType.sign (quatFormCoeff D τ i) : ℝ) ^ 2 = 1 := by
  have hne : quatFormCoeff D τ i ≠ 0 := quatFormCoeff_ne_zero D τ i
  rw [_root_.sign_apply]
  split_ifs with h1 h2
  · simp
  · simp
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) hne

omit [NumberField F] in
private lemma sign_quatFormCoeff_mul_abs (D : QuatAlg F) (τ : InfinitePlace F) (i : Fin 4) :
    (SignType.sign (quatFormCoeff D τ i) : ℝ) * |quatFormCoeff D τ i| = quatFormCoeff D τ i := by
  rw [_root_.sign_apply]
  split_ifs with h1 h2
  · simp [abs_of_pos h1]
  · simp [abs_of_neg h2]
  · have h0 : quatFormCoeff D τ i = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [h0]

/-- `S` is an involution. -/
theorem quatRealSign_involutive (D : QuatAlg F) : Function.Involutive (quatRealSign D) := by
  intro y
  ext p
  simp only [quatRealSign, PiLp.toLp_apply, ← mul_assoc, ← sq, sign_quatFormCoeff_sq, one_mul]

/-- `S` preserves norms. -/
theorem norm_quatRealSign (D : QuatAlg F) (y : quatRealSpace F) : ‖quatRealSign D y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [norm_sq_quatRealSpace]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quatRealSign, PiLp.toLp_apply, mul_pow, sign_quatFormCoeff_sq, one_mul]

/-- `S` is additive. -/
theorem quatRealSign_add (D : QuatAlg F) (y z : quatRealSpace F) :
    quatRealSign D (y + z) = quatRealSign D y + quatRealSign D z := by
  ext p
  simp [quatRealSign, mul_add]

private def quatRealSignLin (D : QuatAlg F) : quatRealSpace F →ₗ[ℝ] quatRealSpace F where
  toFun := quatRealSign D
  map_add' := quatRealSign_add D
  map_smul' c y := by
    ext p
    simp only [quatRealSign, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `S` is self-adjoint. -/
theorem inner_quatRealSign (D : QuatAlg F) (y z : quatRealSpace F) :
    inner ℝ (quatRealSign D y) z = inner ℝ y (quatRealSign D z) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quatRealSign]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- The twisted inner product of weighted coordinates is the trace of the polar form. -/
theorem inner_coords_sign_coords (D : QuatAlg F) (x y : D.Carrier) :
    inner ℝ (quatRealCoords D x) (quatRealSign D (quatRealCoords D y)) =
      ∑ τ : InfinitePlace F, realEmb τ (quatPolar D x y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quatRealSign, PiLp.toLp_apply,
    quatRealCoords, quatRealEncode]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hterm (i : Fin 4) :
      (SignType.sign (quatFormCoeff D τ i) : ℝ) *
          (Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (quatToReal D y τ) i) *
          (Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (quatToReal D x τ) i) =
        quatFormCoeff D τ i * quatCoordVec (quatToReal D x τ) i *
          quatCoordVec (quatToReal D y τ) i := by
    calc (SignType.sign (quatFormCoeff D τ i) : ℝ) *
          (Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (quatToReal D y τ) i) *
          (Real.sqrt |quatFormCoeff D τ i| * quatCoordVec (quatToReal D x τ) i)
        = ((SignType.sign (quatFormCoeff D τ i) : ℝ) *
            (Real.sqrt |quatFormCoeff D τ i| * Real.sqrt |quatFormCoeff D τ i|)) *
            quatCoordVec (quatToReal D x τ) i * quatCoordVec (quatToReal D y τ) i := by ring
      _ = ((SignType.sign (quatFormCoeff D τ i) : ℝ) * |quatFormCoeff D τ i|) *
            quatCoordVec (quatToReal D x τ) i * quatCoordVec (quatToReal D y τ) i := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = quatFormCoeff D τ i * quatCoordVec (quatToReal D x τ) i *
            quatCoordVec (quatToReal D y τ) i := by
          rw [sign_quatFormCoeff_mul_abs]
  simp_rw [hterm, Fin.sum_univ_four, quatFormCoeff, quatCoordVec, quatToReal, quatMap, quatPolar]
  simp [map_add, map_sub, map_mul]
  ring

private def quatTracePolar (D : QuatAlg F) : LinearMap.BilinForm ℚ D.Carrier :=
  LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ F (quatPolar D x y))
    (fun x₁ x₂ y ↦ by
      rw [← map_add]
      congr 1
      change (x₁.re + x₂.re) * y.re - D.a * (x₁.imI + x₂.imI) * y.imI -
          D.b * (x₁.imJ + x₂.imJ) * y.imJ + D.a * D.b * (x₁.imK + x₂.imK) * y.imK =
        (x₁.re * y.re - D.a * x₁.imI * y.imI - D.b * x₁.imJ * y.imJ + D.a * D.b * x₁.imK * y.imK) +
        (x₂.re * y.re - D.a * x₂.imI * y.imI - D.b * x₂.imJ * y.imJ + D.a * D.b * x₂.imK * y.imK)
      ring)
    (fun c x y ↦ by
      rw [← map_smul]
      congr 1
      change (c • x.re) * y.re - D.a * (c • x.imI) * y.imI -
          D.b * (c • x.imJ) * y.imJ + D.a * D.b * (c • x.imK) * y.imK =
        c • (x.re * y.re - D.a * x.imI * y.imI - D.b * x.imJ * y.imJ + D.a * D.b * x.imK * y.imK)
      simp only [Algebra.smul_def]
      ring)
    (fun x y₁ y₂ ↦ by
      rw [← map_add]
      congr 1
      change x.re * (y₁.re + y₂.re) - D.a * x.imI * (y₁.imI + y₂.imI) -
          D.b * x.imJ * (y₁.imJ + y₂.imJ) + D.a * D.b * x.imK * (y₁.imK + y₂.imK) =
        (x.re * y₁.re - D.a * x.imI * y₁.imI - D.b * x.imJ * y₁.imJ + D.a * D.b * x.imK * y₁.imK) +
        (x.re * y₂.re - D.a * x.imI * y₂.imI - D.b * x.imJ * y₂.imJ + D.a * D.b * x.imK * y₂.imK)
      ring)
    (fun c x y ↦ by
      rw [← map_smul]
      congr 1
      change x.re * (c • y.re) - D.a * x.imI * (c • y.imI) -
          D.b * x.imJ * (c • y.imJ) + D.a * D.b * x.imK * (c • y.imK) =
        c • (x.re * y.re - D.a * x.imI * y.imI - D.b * x.imJ * y.imJ + D.a * D.b * x.imK * y.imK)
      simp only [Algebra.smul_def]
      ring)

omit [NumberField.IsTotallyReal F] in
private lemma quatTracePolar_symm (D : QuatAlg F) : (quatTracePolar D).IsSymm :=
  ⟨fun x y ↦ by dsimp [quatTracePolar]; congr 1; simp only [quatPolar]; ring⟩

omit [NumberField.IsTotallyReal F] in
private lemma quatTracePolar_nondegenerate (D : QuatAlg F) :
    (quatTracePolar D).Nondegenerate := by
  have hleft : (quatTracePolar D).SeparatingLeft := by
    intro x hx
    have hre : x.re = 0 := by
      refine (_root_.traceForm_nondegenerate ℚ F).1 x.re fun r ↦ ?_
      simpa [quatTracePolar, quatPolar, Algebra.traceForm_apply] using hx ⟨r, 0, 0, 0⟩
    have himI : x.imI = 0 := by
      have h1 : -D.a * x.imI = 0 := by
        refine (_root_.traceForm_nondegenerate ℚ F).1 (-D.a * x.imI) fun r ↦ ?_
        simpa [quatTracePolar, quatPolar, Algebra.traceForm_apply, mul_assoc] using hx ⟨0, r, 0, 0⟩
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr D.ha)
    have himJ : x.imJ = 0 := by
      have h1 : -D.b * x.imJ = 0 := by
        refine (_root_.traceForm_nondegenerate ℚ F).1 (-D.b * x.imJ) fun r ↦ ?_
        simpa [quatTracePolar, quatPolar, Algebra.traceForm_apply, mul_assoc] using hx ⟨0, 0, r, 0⟩
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr D.hb)
    have himK : x.imK = 0 := by
      have h1 : D.a * D.b * x.imK = 0 := by
        refine (_root_.traceForm_nondegenerate ℚ F).1 (D.a * D.b * x.imK) fun r ↦ ?_
        simpa [quatTracePolar, quatPolar, Algebra.traceForm_apply, mul_assoc] using hx ⟨0, 0, 0, r⟩
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero D.ha D.hb)
    exact QuaternionAlgebra.ext hre himI himJ himK
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(quatTracePolar_symm D).eq]; exact hy x⟩

private lemma quatRealCoordsRatLin_smul (D : QuatAlg F) (q : ℚ) (x : D.Carrier) :
    quatRealCoords D (q • x) = (q : ℝ) • quatRealCoords D x := by
  ext p
  have hsm : quatToReal D (q • x) = (q : ℝ) • quatToReal D x := by
    ext τ
    · simp [quatToReal, quatMap, ← IsScalarTower.algebraMap_smul F q x, Algebra.smul_def]
    · simp [quatToReal, quatMap, ← IsScalarTower.algebraMap_smul F q x, Algebra.smul_def]
    · simp [quatToReal, quatMap, ← IsScalarTower.algebraMap_smul F q x, Algebra.smul_def]
    · simp [quatToReal, quatMap, ← IsScalarTower.algebraMap_smul F q x, Algebra.smul_def]
  simp [quatRealCoords, hsm, quatRealEncode_smul]

private def quatRealCoordsRatLin (D : QuatAlg F) : D.Carrier →ₗ[ℚ] quatRealSpace F where
  toFun := quatRealCoords D
  map_add' := quatRealCoords_add D
  map_smul' q x := by
    change quatRealCoords D (q • x) = q • quatRealCoords D x
    rw [quatRealCoordsRatLin_smul]
    ext p
    simp [Rat.smul_def]

private lemma trace_eq_sum_realEmb (u : F) :
    (Algebra.trace ℚ F u : ℝ) = ∑ τ : InfinitePlace F, realEmb τ u := by
  have hC : ((Algebra.trace ℚ F u : ℚ) : ℂ) = ((∑ τ : InfinitePlace F, realEmb τ u : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F u),
      _root_.trace_eq_sum_embeddings (L := F) ℂ (x := u),
      ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ u)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ u) (fun _ ↦ rfl),
      ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ u),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
      rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
    have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by
      simp [InfinitePlace.mk_embedding]
    rw [Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
      Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
    rfl
  exact_mod_cast hC

/-- **Trace duality.** The Euclidean dual of the real image of a quaternion lattice `L` lies in the
sign twist of the real image of another quaternion lattice (the trace dual of `L`). -/
theorem exists_quatTraceDual {D : QuatAlg F} {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ L' : AddSubgroup D.Carrier, IsQuatLattice L' ∧
      ∀ z ∈ dualSubmodule (innerₗ (quatRealSpace F)) (quatRealLattice D L),
        quatRealSign D z ∈ quatRealLattice D L' := by
  have : Module.Finite ℚ D.Carrier := Module.Finite.trans F D.Carrier
  let e := Module.finBasis ℚ D.Carrier
  let eStar := (quatTracePolar D).dualBasis (quatTracePolar_nondegenerate D) e
  have hinner_eq (x y : D.Carrier) :
      inner ℝ (quatRealCoords D x) (quatRealSign D (quatRealCoords D y)) =
        (quatTracePolar D x y : ℝ) := by
    rw [inner_coords_sign_coords, ← trace_eq_sum_realEmb]
    rfl
  have hdual (j i) :
      inner ℝ (quatRealCoords D (e j)) (quatRealSign D (quatRealCoords D (eStar i))) =
        if j = i then 1 else 0 := by
    rw [hinner_eq]
    dsimp only [eStar]
    rw [LinearMap.BilinForm.apply_dualBasis_right (quatTracePolar_nondegenerate D)
      (quatTracePolar_symm D)]
    split_ifs <;> simp
  have hindep : LinearIndependent ℝ (fun i ↦ quatRealCoords D (eStar i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun v ↦ inner ℝ (quatRealCoords D (e j)) (quatRealSignLin D v)) hc
    simp only [map_sum, map_smul, map_zero, inner_sum, inner_smul_right, inner_zero_right] at h0
    change ∑ i, c i * inner ℝ (quatRealCoords D (e j)) (quatRealSign D (quatRealCoords D (eStar i))) = 0 at h0
    simp [hdual] at h0
    exact h0
  have hspan : Submodule.span ℝ (Set.range fun i ↦ quatRealCoords D (eStar i)) = ⊤ := by
    rw [eq_top_iff, ← span_quatRealLattice_eq_top hL]
    refine Submodule.span_le.mpr ?_
    rintro y hy
    rw [SetLike.mem_coe, mem_quatRealLattice_iff] at hy
    obtain ⟨x, -, rfl⟩ := hy
    have hx : x = ∑ i, eStar.repr x i • eStar i := (eStar.sum_repr x).symm
    have hy' : quatRealCoords D x = ∑ i, (eStar.repr x i : ℝ) • quatRealCoords D (eStar i) := by
      change quatRealCoordsRatLin D x = _
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact quatRealCoordsRatLin_smul D (eStar.repr x i) (eStar i)
    rw [hy']
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bR : Module.Basis _ ℝ (quatRealSpace F) := Module.Basis.mk hindep hspan.ge
  choose n hn_pos hn_mem using fun j ↦ hL.2 (e j)
  let N : ℕ := ∏ j, n j
  have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ hn_pos j
  have hN_q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let gens : _ → D.Carrier := fun j ↦ (N : ℚ)⁻¹ • eStar j
  let L'mod : Submodule ℤ D.Carrier := Submodule.span ℤ (Set.range gens)
  let L' : AddSubgroup D.Carrier := L'mod.toAddSubgroup
  refine ⟨L', ⟨(Submodule.fg_iff_addSubgroup_fg L'mod).mp (Submodule.fg_span (Set.finite_range gens)), ?_⟩, ?_⟩
  · intro x
    let d : ℕ := ∏ j, (eStar.repr x j).den
    have hd_pos : 0 < d := Finset.prod_pos fun j _ ↦ (eStar.repr x j).pos
    refine ⟨d, hd_pos, ?_⟩
    have hrat (j) :
        ((d : ℤ) / ((eStar.repr x j).den : ℤ) * (eStar.repr x j).num : ℤ) •
          ((N : ℤ) • gens j) = ((d : ℚ) * eStar.repr x j) • eStar j := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (eStar.repr x j).den) (Finset.mem_univ j)
      have hden0 : ((eStar.repr x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (eStar.repr x j).den_nz
      have hNgens : (N : ℤ) • gens j = eStar j := by
        dsimp only [gens]
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hN_q,
          one_smul]
      have hq : ((eStar.repr x j).num : ℚ) = eStar.repr x j * ((eStar.repr x j).den : ℚ) :=
        (div_eq_iff hden0).mp (Rat.num_div_den (eStar.repr x j))
      rw [hNgens, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1
      have hk_int : (d : ℤ) / ((eStar.repr x j).den : ℤ) = (k : ℤ) := by
        dsimp only [d]
        rw [hk]; push_cast
        rw [mul_comm, Int.mul_ediv_cancel _ (by positivity)]
      have hk_q : ((k : ℤ) : ℚ) * ((eStar.repr x j).den : ℚ) = (d : ℚ) := by
        dsimp only [d]
        rw [hk]
        push_cast
        ring
      rw [Int.cast_mul, hk_int, hq, mul_comm (eStar.repr x j), ← mul_assoc, hk_q, mul_comm]
    have hx_eq : d • x = ∑ j, ((d : ℤ) / ((eStar.repr x j).den : ℤ) * (eStar.repr x j).num : ℤ) •
        ((N : ℤ) • gens j) := by
      simp_rw [hrat, mul_smul, ← Finset.smul_sum, eStar.sum_repr, Nat.cast_smul_eq_nsmul ℚ]
    rw [hx_eq]
    exact AddSubgroup.sum_mem L' fun j _ ↦
      AddSubgroup.zsmul_mem L' (AddSubgroup.zsmul_mem L' (Submodule.subset_span ⟨j, rfl⟩) N) _
  · intro z hz
    set w := quatRealSign D z
    let c := fun i ↦ bR.repr w i
    have hw : w = ∑ i, c i • quatRealCoords D (eStar i) := by
      simpa [c, bR] using (bR.sum_repr w).symm
    have hcoeff (j) : ∃ m : ℤ, c j = (m : ℝ) / (n j : ℝ) := by
      have hmem : quatRealCoords D (n j • e j) ∈ quatRealLattice D L :=
        (mem_quatRealLattice_iff D L _).mpr ⟨n j • e j, hn_mem j, rfl⟩
      rw [mem_dualSubmodule] at hz
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hz _ hmem)
      refine ⟨m, ?_⟩
      have hlin : inner ℝ z (quatRealCoords D (n j • e j)) = (n j : ℝ) * c j := by
        rw [real_inner_comm]
        have hzw : z = quatRealSignLin D w := (quatRealSign_involutive D z).symm
        rw [hzw, hw]
        have hns : quatRealCoords D (n j • e j) = (n j : ℝ) • quatRealCoords D (e j) := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, quatRealCoordsRatLin_smul]
          push_cast
          rfl
        rw [hns, inner_smul_left, conj_trivial, map_sum]
        simp only [map_smul, inner_sum, inner_smul_right]
        change (n j : ℝ) * ∑ i, c i *
            inner ℝ (quatRealCoords D (e j)) (quatRealSign D (quatRealCoords D (eStar i))) =
          (n j : ℝ) * c j
        simp [hdual]
      have hn_ne : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
      have hm' : (m : ℝ) = (n j : ℝ) * c j := by
        change (m : ℝ) = inner ℝ z (quatRealCoords D (n j • e j)) at hm
        exact hm.trans hlin
      exact eq_div_of_mul_eq hn_ne (by linarith)
    choose m hm using hcoeff
    let y : D.Carrier := ∑ j, (m j * ((N / n j : ℕ) : ℤ)) • gens j
    have hy_mem : y ∈ L' := AddSubgroup.sum_mem L' fun j _ ↦
      AddSubgroup.zsmul_mem L' (Submodule.subset_span ⟨j, rfl⟩) _
    refine (mem_quatRealLattice_iff D L' w).mpr ⟨y, hy_mem, ?_⟩
    rw [hw]
    change quatRealCoordsRatLin D y = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdvd : n j ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (n j : ℚ) * ((N / n j : ℕ) : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hn_q : (n j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos j).ne'
    have hy_term : (m j * ((N / n j : ℕ) : ℤ)) • gens j =
        ((m j : ℚ) / (n j : ℚ)) • eStar j := by
      dsimp only [gens]
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp [hn_q, hN_q]
      rw [← hmul]
      ring
    change quatRealCoords D ((m j * ((N / n j : ℕ) : ℤ)) • gens j) = _
    rw [hy_term, quatRealCoordsRatLin_smul, hm j]
    push_cast
    rfl

end QuatTraceDual

end Lib.HilbertGalois.Carayol
