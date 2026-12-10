module

public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Blocker B (Part 6c-i): Local Star-Adjugate Matrix Relation

Proves:
1. `carayolLocalMatAt` & `carayolProIwahoriLevel`: local `GL₂(E_{w₁})` projection and
   `K₀ ∩ proIwahori(w₁)` inside `carayolSimilAdelic D d`.
2. `carayolSplitMatIso_starAdelic`: under `carayolSplitMatIso` at `w₁` and `star w₁`,
   `carayolStarAdelic` corresponds to `Matrix.adjugate ∘ Matrix.map (New.conjLoc (star_star w₁))`.
3. `carayolSimil_mat_star_rel`: for `k ∈ carayolSimilAdelic D d` of scale `1` (`k * k* = ε • 1`),
   `M.det • N = ε_{w₁} • M`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Local `GL₂(E_{w₁})` projection `carayolSimilAdelic D d →* GL₂(E_{w₁})` via `carayolSplitMatIso`. -/
def carayolLocalMatAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w₁) :=
  ((Units.map (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁).toMonoidHom).comp
    (Units.map (carayolEvalAtE D (cmCompositum F d) w₁).toMonoidHom)).comp
      (carayolSimilAdelic D d).subtype

/-- Pro-`p` Iwahori level subgroup `K₀ ∩ proIwahori(w₁)` inside `G'(𝔸_f)`. -/
def carayolProIwahoriLevel {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d)) : Subgroup (carayolSimilAdelic D d) :=
  K₀ ⊓ (New.proIwahori (n := Fin 2) (F := New.LocField w₁)).comap (carayolLocalMatAt w₁ φ₁)

private lemma adjugate_fin_two_eq_trace_sub {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.adjugate = A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace]

private lemma adjugate_fin_two_add {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A + B).adjugate = A.adjugate + B.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring

private lemma adjugate_fin_two_smul {R : Type*} [CommRing R] (c : R) (A : Matrix (Fin 2) (Fin 2) R) :
    (c • A).adjugate = c • A.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma adjugate_fin_two_invol {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.adjugate.adjugate = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma trace_eq_zero_of_anti_comm_unit {K : Type*} [Field K] [CharZero K]
    {A B : Matrix (Fin 2) (Fin 2) K} (hAB : A * B = -(B * A)) (hBu : IsUnit B) :
    A.trace = 0 := by
  obtain ⟨u, rfl⟩ := hBu
  have h1 : (u⁻¹ : _).val * (A * u.val) = -A := by
    rw [hAB, mul_neg, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have htr : ((u⁻¹ : _).val * (A * u.val)).trace = A.trace := by
    rw [Matrix.trace_mul_comm u⁻¹.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
  rw [h1, Matrix.trace_neg] at htr
  have h2 : (2 : K) * A.trace = 0 := by linear_combination -htr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [IsTotallyReal F] [Algebra F New.Ω] in
private def locFieldCast' {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) :
    New.LocField u₂ →+* New.LocField u₁ :=
  { toFun x := h ▸ x, map_one' := by subst h; rfl, map_mul' _ _ := by subst h; rfl,
    map_zero' := by subst h; rfl, map_add' _ _ := by subst h; rfl }

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_locFieldCast' {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) :
    Continuous (locFieldCast' h : New.LocField u₂ → New.LocField u₁) := by
  subst h; exact continuous_id

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma locFieldCast'_algebraMap {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (c : F) :
    locFieldCast' h (algebraMap F (New.LocField u₂) c) = algebraMap F (New.LocField u₁) c := by
  subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma cast_algEquiv_apply {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (φ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂))
    (q : D.atFinPlace u₂) (i j : Fin 2) :
    (h ▸ φ : D.atFinPlace u₁ ≃ₐ[New.LocField u₁] Matrix (Fin 2) (Fin 2) (New.LocField u₁))
      (h ▸ q) i j = locFieldCast' h (φ q i j) := by
  subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma cast_quat_mk {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (a b c e : ℤ) :
    (⟨(a : New.LocField u₁), (b : New.LocField u₁), (c : New.LocField u₁),
      (e : New.LocField u₁)⟩ : D.atFinPlace u₁) =
      h ▸ (⟨(a : New.LocField u₂), (b : New.LocField u₂), (c : New.LocField u₂),
        (e : New.LocField u₂)⟩ : D.atFinPlace u₂) := by
  subst h; rfl

private lemma conjLoc_carayolLocFieldIncl_star' {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (x : New.LocField (w₁.below F)) :
    New.conjLoc (star_star w₁)
      (carayolLocFieldIncl d (star w₁) (locFieldCast' (star_place_below_eq w₁) x)) =
      carayolLocFieldIncl d w₁ x := by
  let E := cmCompositum F d
  refine (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) (v := w₁.below F)).eq
    (fun c : F ↦ ?_) ((New.continuous_locMap _ _).comp ((New.continuous_locMap _ _).comp
      (continuous_locFieldCast' _))) (New.continuous_locMap _ _) x
  change New.conjLoc (star_star w₁) (carayolLocFieldIncl d (star w₁)
    (locFieldCast' (star_place_below_eq w₁) (algebraMap F (New.LocField (w₁.below F)) c))) =
    carayolLocFieldIncl d w₁ (algebraMap F (New.LocField (w₁.below F)) c)
  rw [locFieldCast'_algebraMap,
    show carayolLocFieldIncl d (star w₁) (algebraMap F _ c) =
      algebraMap E (New.LocField (star w₁)) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    show New.conjLoc (star_star w₁) (algebraMap E (New.LocField (star w₁)) (algebraMap F E c)) =
      algebraMap E (New.LocField w₁) (star (algebraMap F E c)) from New.locMap_algebraMap _ _ _,
    show carayolLocFieldIncl d w₁ (algebraMap F _ c) =
      algebraMap E (New.LocField w₁) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    cmCompositum_star_algebraMap]

private lemma isUnit_of_sq_smul_one {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    {c : K} (hc : c ≠ 0) (hsq : M * M = algebraMap K _ c) : IsUnit M := by
  have h1 : M * (c⁻¹ • M) = 1 := by
    rw [mul_smul_comm, hsq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • M) * M = 1 := by
    rw [smul_mul_assoc, hsq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact ⟨⟨M, c⁻¹ • M, h1, h2⟩, rfl⟩

/-- Under `carayolSplitMatIso` at `w₁` and `star w₁`, `carayolStarAdelic` corresponds to
`Matrix.adjugate ∘ Matrix.map (New.conjLoc (star_star w₁))`. -/
theorem carayolSplitMatIso_starAdelic {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (g : carayolAdelicAlg D (cmCompositum F d)) :
    let φ₁' : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)) :=
      star_place_below_eq w₁ ▸ φ₁
    carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
        (carayolEvalAtE D (cmCompositum F d) w₁ (carayolStarAdelic g)) =
      ((carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁'
        (carayolEvalAtE D (cmCompositum F d) (star w₁) g)).map
          (New.conjLoc (star_star w₁))).adjugate := by
  intro φ₁'
  let E := cmCompositum F d
  let σ : New.LocField (star w₁) →+* New.LocField w₁ := New.conjLoc (star_star w₁)
  let x := carayolEvalAtE D E (star w₁) g
  have hx_st : carayolEvalAtE D E w₁ (carayolStarAdelic g) =
      ⟨σ x.re, -σ x.imI, -σ x.imJ, -σ x.imK⟩ :=
    QuaternionAlgebra.ext rfl (map_neg _ _) (map_neg _ _) (map_neg _ _)
  let qI : D.atFinPlace (w₁.below F) := ⟨0, 1, 0, 0⟩
  let qJ : D.atFinPlace (w₁.below F) := ⟨0, 0, 1, 0⟩
  let qK : D.atFinPlace (w₁.below F) := ⟨0, 0, 0, 1⟩
  let mI := carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolLocalQuatIncl D d w₁ qI)
  let mJ := carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolLocalQuatIncl D d w₁ qJ)
  let mK := carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolLocalQuatIncl D d w₁ qK)
  have hdec (u : New.FinPlace E) (ψ : D.atFinPlace (u.below F) ≃ₐ[New.LocField (u.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (u.below F))) (y : carayolLocalAlg D E u) :
      carayolSplitMatIso (F := F) (D := D) d u ψ y =
        y.re • 1 +
        y.imI • carayolSplitMatIso (F := F) (D := D) d u ψ (carayolLocalQuatIncl D d u ⟨0, 1, 0, 0⟩) +
        y.imJ • carayolSplitMatIso (F := F) (D := D) d u ψ (carayolLocalQuatIncl D d u ⟨0, 0, 1, 0⟩) +
        y.imK • carayolSplitMatIso (F := F) (D := D) d u ψ (carayolLocalQuatIncl D d u ⟨0, 0, 0, 1⟩) := by
    have hy : y = y.re • (1 : carayolLocalAlg D E u) +
        y.imI • carayolLocalQuatIncl D d u ⟨0, 1, 0, 0⟩ +
        y.imJ • carayolLocalQuatIncl D d u ⟨0, 0, 1, 0⟩ +
        y.imK • carayolLocalQuatIncl D d u ⟨0, 0, 0, 1⟩ := by
      have hq (a b c e : New.LocField (u.below F)) :
          carayolLocalQuatIncl D d u ⟨a, b, c, e⟩ =
            ⟨carayolLocFieldIncl d u a, carayolLocFieldIncl d u b,
              carayolLocFieldIncl d u c, carayolLocFieldIncl d u e⟩ := rfl
      have hsm (t a b c e : New.LocField u) :
          t • (⟨a, b, c, e⟩ : carayolLocalAlg D E u) = ⟨t * a, t * b, t * c, t * e⟩ := rfl
      have h1 : (1 : carayolLocalAlg D E u) = ⟨1, 0, 0, 0⟩ := rfl
      rw [h1, hq, hq, hq]
      simp only [map_zero, map_one, hsm, mul_one, mul_zero]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
      · change y.re = y.re + 0 + 0 + 0; ring
      · change y.imI = 0 + y.imI + 0 + 0; ring
      · change y.imJ = 0 + 0 + y.imJ + 0; ring
      · change y.imK = 0 + 0 + 0 + y.imK; ring
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, map_one]
  have hmap_q (q : D.atFinPlace (w₁.below F)) :
      (carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁'
        (carayolLocalQuatIncl D d (star w₁) (star_place_below_eq w₁ ▸ q))).map σ =
      carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolLocalQuatIncl D d w₁ q) := by
    rw [carayolSplitMatIso_localQuatIncl, carayolSplitMatIso_localQuatIncl]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]
    rw [cast_algEquiv_apply (star_place_below_eq w₁) φ₁ q i j]
    exact conjLoc_carayolLocFieldIncl_star' w₁ (φ₁ q i j)
  have hcast_I : (⟨0, 1, 0, 0⟩ : D.atFinPlace ((star w₁).below F)) = star_place_below_eq w₁ ▸ qI := by
    simpa [qI] using cast_quat_mk (D := D) (star_place_below_eq w₁) 0 1 0 0
  have hcast_J : (⟨0, 0, 1, 0⟩ : D.atFinPlace ((star w₁).below F)) = star_place_below_eq w₁ ▸ qJ := by
    simpa [qJ] using cast_quat_mk (D := D) (star_place_below_eq w₁) 0 0 1 0
  have hcast_K : (⟨0, 0, 0, 1⟩ : D.atFinPlace ((star w₁).below F)) = star_place_below_eq w₁ ▸ qK := by
    simpa [qK] using cast_quat_mk (D := D) (star_place_below_eq w₁) 0 0 0 1
  have hM'_map : (carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁' x).map σ =
      σ x.re • 1 + σ x.imI • mI + σ x.imJ • mJ + σ x.imK • mK := by
    have hmap_entry (q : D.atFinPlace (w₁.below F)) (i j : Fin 2) :
        σ (carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁'
          (carayolLocalQuatIncl D d (star w₁) (star_place_below_eq w₁ ▸ q)) i j) =
        carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ (carayolLocalQuatIncl D d w₁ q) i j :=
      congrFun (congrFun (hmap_q q) i) j
    rw [hdec (star w₁) φ₁' x, hcast_I, hcast_J, hcast_K]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      hmap_entry qI, hmap_entry qJ, hmap_entry qK]
    fin_cases i <;> fin_cases j <;> simp [mI, mJ, mK]
  have hI_u : IsUnit mI := by
    refine isUnit_of_sq_smul_one (c := carayolLocFieldIncl d w₁ (algebraMap F _ D.a))
      (by rw [map_ne_zero, map_ne_zero]; exact D.ha) ?_
    rw [← map_mul, ← map_mul]
    have h1 : qI * qI = algebraMap (New.LocField (w₁.below F)) _ (algebraMap F _ D.a) := by
      ext <;> simp [qI, Algebra.algebraMap_eq_smul_one]
    rw [h1, show carayolLocalQuatIncl D d w₁ (algebraMap (New.LocField (w₁.below F)) _ (algebraMap F _ D.a)) =
      algebraMap (New.LocField w₁) _ (carayolLocFieldIncl d w₁ (algebraMap F _ D.a)) from
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _), AlgEquiv.commutes]
  have hJ_u : IsUnit mJ := by
    refine isUnit_of_sq_smul_one (c := carayolLocFieldIncl d w₁ (algebraMap F _ D.b))
      (by rw [map_ne_zero, map_ne_zero]; exact D.hb) ?_
    rw [← map_mul, ← map_mul]
    have h1 : qJ * qJ = algebraMap (New.LocField (w₁.below F)) _ (algebraMap F _ D.b) := by
      ext <;> simp [qJ, Algebra.algebraMap_eq_smul_one]
    rw [h1, show carayolLocalQuatIncl D d w₁ (algebraMap (New.LocField (w₁.below F)) _ (algebraMap F _ D.b)) =
      algebraMap (New.LocField w₁) _ (carayolLocFieldIncl d w₁ (algebraMap F _ D.b)) from
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _), AlgEquiv.commutes]
  have hmIJ : mI * mJ = -(mJ * mI) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_neg, ← map_neg]
    congr 2; ext <;> simp [qI, qJ]
  have hmKI : mK * mI = -(mI * mK) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_neg, ← map_neg]
    congr 2; ext <;> simp [qI, qK]
  have htrI : mI.trace = 0 := trace_eq_zero_of_anti_comm_unit hmIJ hJ_u
  have htrJ : mJ.trace = 0 := trace_eq_zero_of_anti_comm_unit (by rw [hmIJ, neg_neg]) hI_u
  have htrK : mK.trace = 0 := trace_eq_zero_of_anti_comm_unit hmKI hI_u
  have hadjI : mI.adjugate = -mI := by rw [adjugate_fin_two_eq_trace_sub, htrI, zero_smul, zero_sub]
  have hadjJ : mJ.adjugate = -mJ := by rw [adjugate_fin_two_eq_trace_sub, htrJ, zero_smul, zero_sub]
  have hadjK : mK.adjugate = -mK := by rw [adjugate_fin_two_eq_trace_sub, htrK, zero_smul, zero_sub]
  rw [hx_st, hdec w₁ φ₁, hM'_map, adjugate_fin_two_add, adjugate_fin_two_add, adjugate_fin_two_add,
    adjugate_fin_two_smul, adjugate_fin_two_smul, adjugate_fin_two_smul, adjugate_fin_two_smul,
    Matrix.adjugate_one, hadjI, hadjJ, hadjK]
  simp only [neg_smul, smul_neg, mI, mJ, mK, qI, qJ, qK]

/-- For `k ∈ carayolSimilAdelic D d` of scale `1` (`k * k* = ε • 1`), the local matrices at `w₁`
and `star w₁` satisfy `M.det • N = ε_{w₁} • M`. -/
theorem carayolSimil_mat_star_rel {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {k : carayolSimilAdelic D d} {ε : (New.Ô ℚ)ˣ}
    (hk_eq : k.val.val * carayolStarAdelic k.val.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ))) :
    let φ₁' : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)) :=
      star_place_below_eq w₁ ▸ φ₁
    let M := carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
      (carayolEvalAtE D (cmCompositum F d) w₁ k.val.val)
    let N := (carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁'
      (carayolEvalAtE D (cmCompositum F d) (star w₁) k.val.val)).map (New.conjLoc (star_star w₁))
    let ε_w₁ : New.LocField w₁ := New.evalAt w₁ (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ))
    M.det • N = ε_w₁ • M := by
  intro φ₁' M N ε_w₁
  have hmul : M * N.adjugate = ε_w₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
    have h1 := congrArg (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ ∘ carayolEvalAtE D _ w₁) hk_eq
    simp only [Function.comp_apply, map_mul, carayolSplitMatIso_starAdelic d w₁ φ₁ k.val.val] at h1
    rw [h1]
    have hcm : carayolEvalAtE D (cmCompositum F d) w₁
        (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ _ (ε.val : New.𝔸f ℚ))) =
        algebraMap (New.LocField w₁) _ ε_w₁ :=
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
    rw [hcm, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  have h2 : M.det • N.adjugate = ε_w₁ • M.adjugate := by
    calc M.det • N.adjugate = (M.det • (1 : Matrix (Fin 2) (Fin 2) _)) * N.adjugate := by
            rw [smul_mul_assoc, one_mul]
      _ = (M.adjugate * M) * N.adjugate := by rw [Matrix.adjugate_mul]
      _ = M.adjugate * (M * N.adjugate) := Matrix.mul_assoc _ _ _
      _ = M.adjugate * (ε_w₁ • 1) := by rw [hmul]
      _ = ε_w₁ • M.adjugate := by rw [mul_smul_comm, mul_one]
  have h3 := congrArg Matrix.adjugate h2
  rwa [adjugate_fin_two_smul, adjugate_fin_two_smul, adjugate_fin_two_invol, adjugate_fin_two_invol] at h3

end Lib.HilbertGalois.Carayol
