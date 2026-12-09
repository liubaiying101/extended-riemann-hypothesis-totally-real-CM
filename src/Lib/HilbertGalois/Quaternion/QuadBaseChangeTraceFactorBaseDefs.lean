module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted2
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnfold
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnram
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.IndefTraceMatchSpan
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Base orbital factorization definitions and local conjugation-invariant test functions

* `baseFactorTau`, `baseFactorTau_ne_zero`: global base torus volume ratio `τ(δ, 𝔫) ≠ 0`.
* `IsLocalConjTestFn`, `isLocalConjTestFn_of_isLocalTestFn`, `isLocalConjTestFn_localKAvg`,
  `isLocalConjTestFn_shift_scalar`: local conjugation-invariant compactly-supported test functions.
* `exists_finset_base_good_places`: finite set `S ⊇ S₀` containing all bad places for `δ, 𝔫, s`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section BaseFactorDefs

variable {F : Type} [Field F] [NumberField F]

/-- Global base torus volume factor `τ(δ, 𝔫) = [T_A : L_A · M_A] / [L_A ∩ M_A : Z_A]`. -/
def baseFactorTau (δ : GL (Fin 2) F) (𝔫 : (Ideal (𝓞 F))⁰) : ℂ :=
  (Nat.card (adelicCent δ ⧸
    (((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔
      (adelicCentMax δ).subgroupOf (adelicCent δ))) : ℂ) /
  (Nat.card (↥((elemCentralizer δ).map diagEmb ⊓ adelicCentMax δ) ⧸
    ((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf _) : ℂ)

def quotSubgroupOfEquiv {G : Type*} [Group G] {T A B Z : Subgroup G} (hAT : A ≤ T) :
    (↥(A.subgroupOf T ⊓ B.subgroupOf T) ⧸ (Z.subgroupOf T).subgroupOf _) ≃
      (↥(A ⊓ B) ⧸ Z.subgroupOf (A ⊓ B)) where
  toFun := Quotient.map' (fun x ↦ ⟨x.1.1, x.2⟩) fun _ _ h ↦
    QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h))
  invFun := Quotient.map' (fun x ↦ ⟨⟨x.1, hAT x.2.1⟩, x.2⟩) fun _ _ h ↦ by
    have h' := QuotientGroup.leftRel_apply.mp h; exact QuotientGroup.leftRel_apply.mpr h'
  left_inv := Quotient.ind' fun _ ↦ rfl
  right_inv := Quotient.ind' fun _ ↦ rfl

lemma adeleEval_algebraMap (v : New.FinPlace F) (x : F) :
    adeleEvalRingHom v (algebraMap F (New.𝔸f F) x) = algebraMap F (New.LocField v) x :=
  FiniteAdeleRing.algebraMap_apply (𝓞 F) F x v

lemma diagEmb_inj_base : Function.Injective (diagEmb (F := F)) := fun _ _ h ↦
  Units.ext (Matrix.ext fun i j ↦ algebraMap_finAdele_injective (F := F) (by
    simpa [diagEmb] using congrFun (congrFun (congrArg (fun u : GL (Fin 2) (New.𝔸f F) ↦ u.1) h) i) j))

lemma elemCentralizer_map_le_adelicCent (δ : GL (Fin 2) F) :
    (elemCentralizer δ).map diagEmb ≤ adelicCent δ := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [adelicCent, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rw [← map_mul, ← map_mul, (ht : t * δ = δ * t)]

lemma gl2CenterUnitsIn_le_elemCentralizer (𝔫 : (Ideal (𝓞 F))⁰) (δ : GL (Fin 2) F) :
    gl2CenterUnitsIn 𝔫 ≤ elemCentralizer δ := by
  rintro z ⟨⟨a, ha⟩, -⟩; rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma gl2CenterUnitsIn_map_comm (𝔫 : (Ideal (𝓞 F))⁰) :
    ∀ z ∈ (gl2CenterUnitsIn 𝔫).map diagEmb, ∀ a : GL (Fin 2) (New.𝔸f F), z * a = a * z := by
  rintro _ ⟨z, ⟨⟨c, hc⟩, -⟩, rfl⟩ a; rw [← hc]; exact Units.ext <| Matrix.ext fun i j ↦ by
    simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma scalar_mem_localIntGL_of_val_eq_one_base (v : New.FinPlace F) {c : (New.LocField v)ˣ}
    (hc : Valued.v (c : New.LocField v) = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ New.localIntGL (Fin 2) v :=
  (mem_localIntGL_iff_det_factor v _).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, hc],
     by simp [hc]⟩

/-- Local `K_v`-conjugation-invariant compactly-supported test function. -/
def IsLocalConjTestFn {v : New.FinPlace F} (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ : GL (Fin 2) (New.LocField v) → ℂ) : Prop :=
  (∀ k ∈ K_v, ∀ g, φ (k⁻¹ * g * k) = φ g) ∧
    ∃ C : Set (GL (Fin 2) (New.LocField v)), IsCompact C ∧ ∀ g, φ g ≠ 0 → g ∈ C

lemma isLocalConjTestFn_of_isLocalTestFn {v : New.FinPlace F}
    {K_v : Subgroup (GL (Fin 2) (New.LocField v))} (hK_cpt : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn K_v φ) :
    IsLocalConjTestFn K_v φ := by
  refine ⟨fun k hk g ↦ by rw [hφ.2.1 k hk, hφ.1 k⁻¹ (K_v.inv_mem hk)], ?_⟩
  let s := hφ.2.2.toFinset
  let C : Set (GL (Fin 2) (New.LocField v)) := ⋃ q ∈ s, (fun k ↦ q.out * k) '' (K_v : Set _)
  refine ⟨C, s.finite_toSet.isCompact_biUnion fun _ _ ↦ hK_cpt.image (continuous_const.mul continuous_id),
    fun g hg ↦ ?_⟩
  let r : GL (Fin 2) (New.LocField v) ⧸ K_v := QuotientGroup.mk g
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K_v g
  have hr : r ∈ s := hφ.2.2.mem_toFinset.mpr (by
    change φ (QuotientGroup.mk g).out ≠ 0; rw [hk, hφ.2.1 k.1 k.2]; exact hg)
  refine Set.mem_iUnion₂.mpr ⟨r, hr, k.1⁻¹, K_v.inv_mem k.2, ?_⟩
  change r.out * k.1⁻¹ = g; dsimp only [r]; rw [hk]; group

lemma isLocalConjTestFn_localKAvg {v : New.FinPlace F}
    {U : Subgroup (GL (Fin 2) (New.LocField v))} (hU : U ≤ New.localIntGL (Fin 2) v)
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) :
    IsLocalConjTestFn (New.localIntGL (Fin 2) v) (localKAvg v U φ) := by
  let K_v := New.localIntGL (Fin 2) v
  have hK_eq : localK1 (1 : (Ideal (𝓞 F))⁰) v = K_v :=
    localK1_eq_localIntGL_of_not_dvd_factor 1 fun h ↦ v.isMaximal.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h))
  have hK_cpt : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))) :=
    hK_eq ▸ isCompact_localK1_factor 1 v
  refine ⟨fun k hk g ↦ ?_, ?_⟩
  · dsimp only [localKAvg]; congr 1
    let e : (K_v ⧸ U.subgroupOf K_v) ≃ (K_v ⧸ U.subgroupOf K_v) :=
      MulAction.toPerm (⟨k, hk⟩ : K_v)
    conv_rhs => rw [← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have hmk : QuotientGroup.mk ((⟨k, hk⟩ : K_v) * q.out) = e q :=
      congrArg ((⟨k, hk⟩ : K_v) • ·) (QuotientGroup.out_eq' q)
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf K_v) ((⟨k, hk⟩ : K_v) * q.out)
    have hqout : (e q).out.1 = k * q.out.1 * u.1.1 := by
      have h1 : (e q).out = (⟨k, hk⟩ : K_v) * q.out * u := by rw [← hmk]; exact hu
      exact congrArg (fun x : K_v ↦ x.1) h1
    rw [hqout, show (k * q.out.1 * u.1.1)⁻¹ * g * (k * q.out.1 * u.1.1) =
      u.1.1⁻¹ * (q.out.1⁻¹ * (k⁻¹ * g * k) * q.out.1) * u.1.1 by group,
      hφ.2.1 u.1.1 u.2, hφ.1 u.1.1⁻¹ (U.inv_mem u.2)]
  · let s := hφ.2.2.toFinset
    let C₀ : Set (GL (Fin 2) (New.LocField v)) := ⋃ q ∈ s, (fun x ↦ q.out * x) '' (K_v : Set _)
    have hC₀ : IsCompact C₀ :=
      s.finite_toSet.isCompact_biUnion fun _ _ ↦ hK_cpt.image (continuous_const.mul continuous_id)
    let C : Set (GL (Fin 2) (New.LocField v)) :=
      (fun p : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v) ↦ p.1 * p.2 * p.1⁻¹) ''
        ((K_v : Set _) ×ˢ C₀)
    refine ⟨C, (hK_cpt.prod hC₀).image ((continuous_fst.mul continuous_snd).mul continuous_fst.inv),
      fun g hg ↦ ?_⟩
    have hne0 : (∑' q : K_v ⧸ U.subgroupOf K_v, φ (q.out.1⁻¹ * g * q.out.1)) ≠ 0 :=
      fun h0 ↦ hg (by dsimp only [localKAvg]; rw [h0, mul_zero])
    obtain ⟨q, hq⟩ : ∃ q : K_v ⧸ U.subgroupOf K_v, φ (q.out.1⁻¹ * g * q.out.1) ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne0 (by simp [hnone])
    let x := q.out.1⁻¹ * g * q.out.1
    let r : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk x
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U x
    have hr : r ∈ s := hφ.2.2.mem_toFinset.mpr (by
      change φ (QuotientGroup.mk x).out ≠ 0; rw [hu, hφ.2.1 u.1 u.2]; exact hq)
    have hxC₀ : x ∈ C₀ := Set.mem_iUnion₂.mpr ⟨r, hr, u.1⁻¹, hU (U.inv_mem u.2), by
      change r.out * u.1⁻¹ = x; dsimp only [r]; rw [hu]; group⟩
    exact ⟨(q.out.1, x), ⟨q.out.2, hxC₀⟩, by dsimp only [x]; group⟩

lemma isLocalConjTestFn_shift_scalar {v : New.FinPlace F}
    {K_v : Subgroup (GL (Fin 2) (New.LocField v))} {φ : GL (Fin 2) (New.LocField v) → ℂ}
    (hφ : IsLocalConjTestFn K_v φ) (c : (New.LocField v)ˣ) :
    IsLocalConjTestFn K_v (fun g ↦ φ (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g)) := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) c
  have hs_comm (g : GL (Fin 2) (New.LocField v)) : s * g = g * s := Units.ext <| Matrix.ext fun i j ↦ by
    simp [s, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  obtain ⟨hconj, C, hC, hsupp⟩ := hφ
  refine ⟨fun k hk g ↦ by
      dsimp only
      rw [show s * (k⁻¹ * g * k) = k⁻¹ * (s * g) * k by
        rw [← mul_assoc, ← mul_assoc, hs_comm k⁻¹]; group, hconj k hk],
    (fun x ↦ s⁻¹ * x) '' C, hC.image (continuous_const.mul continuous_id), fun g hg ↦
      ⟨s * g, hsupp _ hg, by simp⟩⟩

lemma adelicPureTensor_conj_K1_of_conj (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F))
    {f : ∀ v, GL (Fin 2) (New.LocField v) → ℂ}
    (hfS : ∀ v ∈ S, ∀ k ∈ localK1 𝔫 v, ∀ g, f v (k⁻¹ * g * k) = f v g)
    {k : GL (Fin 2) (New.𝔸f F)} (hk : k ∈ K1 𝔫) (x : GL (Fin 2) (New.𝔸f F)) :
    adelicPureTensor S f (k⁻¹ * x * k) = adelicPureTensor S f x := by
  have hk_loc : ∀ v, evalGL v k ∈ localK1 𝔫 v := (mem_K1_iff_forall_evalAt_factor 𝔫 k).mp hk
  have hk_int (v : New.FinPlace F) : evalGL v k ∈ New.localIntGL (Fin 2) v :=
    ((mem_localK1_iff_factor 𝔫 v (evalGL v k)).mp (hk_loc v)).1
  have hiff : (∀ v ∉ S, evalGL v (k⁻¹ * x * k) ∈ New.localIntGL (Fin 2) v) ↔
      (∀ v ∉ S, evalGL v x ∈ New.localIntGL (Fin 2) v) := forall₂_congr fun v _ ↦ by
    rw [map_mul, map_mul, map_inv]
    exact ⟨fun h ↦ by
        have h1 := (New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem (hk_int v) h)
          ((New.localIntGL (Fin 2) v).inv_mem (hk_int v))
        rwa [show evalGL v k * ((evalGL v k)⁻¹ * evalGL v x * evalGL v k) * (evalGL v k)⁻¹ = evalGL v x by group] at h1,
      fun h ↦ (New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem
        ((New.localIntGL (Fin 2) v).inv_mem (hk_int v)) h) (hk_int v)⟩
  simp only [adelicPureTensor, hiff]; split_ifs
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [map_mul, map_mul, map_inv, hfS v hv _ (hk_loc v)]
  · rfl

lemma finite_doubleCoset_support_of_isLocalConjTestFn (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (δ : GL (Fin 2) (New.LocField v)) (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalConjTestFn K_v φ) :
    {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
      φ (q.out⁻¹ * δ * q.out) ≠ 0}.Finite := by
  obtain ⟨_, C, hC, hsupp⟩ := hφ
  have hsub : {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
      φ (q.out⁻¹ * δ * q.out) ≠ 0} ⊆
      {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
        q.out⁻¹ * δ * q.out ∈ C} := fun _ hq ↦ hsupp _ hq
  by_cases hsplit : ∃ lam₁ : New.LocField v, lam₁ ^ 2 - δ.1.trace * lam₁ + (δ.det : New.LocField v) = 0
  · obtain ⟨lam₁, hlam₁⟩ := hsplit
    exact (QBCS.regular_doubleCoset_finite_split F v K_v hK_open δ hreg C hC lam₁ hlam₁).subset hsub
  · exact (QBCS.regular_doubleCoset_finite_nonsplit F v K_v hK_open δ hreg C hC hsplit).subset hsub

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- `baseFactorTau δ 𝔫 ≠ 0` when `δ` is totally imaginary elliptic. -/
theorem baseFactorTau_ne_zero {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (𝔫 : (Ideal (𝓞 F))⁰) : baseFactorTau δ 𝔫 ≠ 0 := by
  have _ := finite_adelicCent_quot_sup_max hδ 𝔫; have _ := finite_adelicCent_quot_LM hδ 𝔫
  exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- Existence of a finite set `S` containing `S₀` and all bad/ramified/support places for `δ, 𝔫, s`. -/
lemma exists_finset_base_good_places (δ : GL (Fin 2) F) (hδ : IsTotallyImaginaryElliptic δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (s : (New.𝔸f F)ˣ) (S₀ : Finset (New.FinPlace F)) :
    ∃ S : Finset (New.FinPlace F), S₀ ⊆ S ∧ (∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) ∧
      (∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S) ∧
      (∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S) ∧
      (∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
        4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S) ∧
      (∀ v, Valued.v (s.1 v) ≠ 1 → v ∈ S) := by
  have hfin_n : {v : New.FinPlace F | v.asIdeal ∣ 𝔫.1}.Finite :=
    Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have hfin_δ : {v : New.FinPlace F | evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v}.Finite := by
    have hint (h : GL (Fin 2) (New.𝔸f F)) (i j : Fin 2) :
        {v : New.FinPlace F | (evalGL v h).1 i j ∉ New.LocInt v}.Finite :=
      Filter.eventually_cofinite.mp (by
        filter_upwards [(h.1 i j).2] with v hv
        exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hv)
    refine ((Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ hint (diagEmb δ) i j).union
      (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ hint (diagEmb δ)⁻¹ i j)).subset fun v hv ↦ ?_
    by_contra hnot; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
    exact hv (New.mem_intGL.mpr ⟨fun i j ↦ not_not.mp (hnot.1 i j),
      fun i j ↦ by simpa [map_inv] using not_not.mp (hnot.2 i j)⟩)
  have hfin_ae (x : F) (hx : x ≠ 0) :
      {v : New.FinPlace F | Valued.v (algebraMap F (New.LocField v) x) ≠ 1}.Finite :=
    (New.finite_setOf_valued_val_ne_one (New.principalIdele (Units.mk0 x hx))).subset fun v hv ↦ by
      change Valued.v (algebraMap F (New.𝔸f F) x v) ≠ 1
      rwa [FiniteAdeleRing.algebraMap_apply]
  have hfin_2 : {v : New.FinPlace F | Valued.v (2 : New.LocField v) ≠ 1}.Finite :=
    (hfin_ae 2 two_ne_zero).subset fun v hv ↦ by simpa [map_ofNat] using hv
  have hfin_Δ : {v : New.FinPlace F | Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1}.Finite :=
    (hfin_ae (δ.1.trace ^ 2 - 4 * (δ.det : F)) (sub_ne_zero.mpr (reg_of_isTotallyImaginaryElliptic hδ).1)).subset
      fun v hv ↦ by simpa [evalGL, diagEmb, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, adeleEval_algebraMap, map_sub, map_pow, map_mul, map_ofNat] using hv
  have hfin_s : {v : New.FinPlace F | Valued.v (s.1 v) ≠ 1}.Finite := New.finite_setOf_valued_val_ne_one s
  refine ⟨S₀ ∪ hfin_n.toFinset ∪ hfin_δ.toFinset ∪ hfin_2.toFinset ∪ hfin_Δ.toFinset ∪ hfin_s.toFinset,
    ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;> simp_all [Set.Finite.mem_toFinset]

end TotallyReal
end BaseFactorDefs
end Lib.HilbertGalois
